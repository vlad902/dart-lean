module

public import DartLean.Slop.FreeField.UniversalField
public import DartLean.Slop.FreeAlgebra.WeakAlgorithmTransduction
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

/-!
# The tensor ring on a right-free bimodule

Let `K` be a ring and `M` a `K`-bimodule which is free as a right `K`-module on a basis
`(m_β)_{β ∈ B}`. The left action is then determined by the coefficients
`k · m_β = ∑_γ m_γ · δ k β γ`. This file constructs the **tensor ring**
`K[M] = K ⊕ M ⊕ (M ⊗_K M) ⊕ ⋯` (P. M. Cohn, *Free Ideal Rings and Localization in General Rings*,
CUP 2006, §2.5 (4); *Skew Fields*, CUP 1995, §5.4 (8)) together with its **normal form**: the
words `m_{β₁} ⋯ m_{βₙ}` form a right `K`-basis (Cohn, *FIR* §2.5, (5)–(6)).

Mathlib's `TensorAlgebra` needs a commutative base ring, so we build the ring concretely.

* `V K B := List B →₀ K`: the word `[β₁, …, βₙ]` with coefficient `c` stands for
  `m_{β₁} ⋯ m_{βₙ} c`.
* `lam k : V →+ V` is left multiplication by `k ∈ K`, defined by recursion on the word:
  `k · (β :: w, c) = ∑_γ γ :: (δ k β γ · (w, c))`. `preW w` prefixes the word `w`.
* `TensorRing.T M` is the subring of `AddMonoid.End V` consisting of the operators
  `ρ v = ∑_w preW w ∘ lam (v w)`. It is closed under products because
  `lam k ∘ pre β = ∑_γ pre γ ∘ lam (δ k β γ)` (`lam_mul_pre`).
* `toV : T M ≃+ V` (evaluation at the empty word) is the normal form, and
  `toV (x * y) = ρ (toV x) (toV y)`.

The weak algorithm, and hence the semifir property and the universal field of fractions, is
proved below.
-/

namespace DartLean

universe u

/-- A `K`-bimodule that is free as a right `K`-module on a basis indexed by `B`. It is given by
the coefficients of the left action: `k · m_β = ∑_γ m_γ · δ k β γ`. -/
structure RightFreeBimod (K : Type u) [Ring K] (B : Type u) where
  /-- `δ k β` is the column of coefficients of `k · m_β`. -/
  δ : K → B → B →₀ K
  δ_add : ∀ k k' β, δ (k + k') β = δ k β + δ k' β
  δ_one : ∀ β, δ 1 β = Finsupp.single β 1
  δ_mul : ∀ k k' β γ, δ (k * k') β γ = (δ k' β).sum fun d c => δ k d γ * c

namespace TensorRing

variable {K : Type u} [Ring K] {B : Type u}

/-- The underlying right `K`-module of the tensor ring: finitely supported functions on words. -/
abbrev V (K : Type u) [Ring K] (B : Type u) : Type u := List B →₀ K

/-- Prefixing the word `w`. -/
noncomputable def preW (w : List B) : AddMonoid.End (V K B) := Finsupp.mapDomain.addMonoidHom (w ++ ·)

@[simp] theorem endAdd_apply (f g : AddMonoid.End (V K B)) (x : V K B) :
    (f + g) x = f x + g x := rfl

@[simp] theorem endMul_apply (f g : AddMonoid.End (V K B)) (x : V K B) :
    (f * g) x = f (g x) := rfl

@[simp] theorem endOne_apply (x : V K B) : (1 : AddMonoid.End (V K B)) x = x := rfl

@[simp] theorem endZero_apply (x : V K B) : (0 : AddMonoid.End (V K B)) x = 0 := rfl

theorem endExt {f g : AddMonoid.End (V K B)}
    (h : ∀ w c, f (Finsupp.single w c) = g (Finsupp.single w c)) : f = g :=
  Finsupp.addHom_ext h

theorem endSum_apply {ι : Type*} (s : Finset ι) (g : ι → AddMonoid.End (V K B)) (x : V K B) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem endFinsuppSum_apply {ι : Type*} (f : ι →₀ K) (g : ι → K → AddMonoid.End (V K B))
    (x : V K B) : (f.sum g) x = f.sum fun i c => g i c x :=
  endSum_apply _ _ _

theorem preW_apply (w : List B) (x : V K B) : preW w x = Finsupp.mapDomain (w ++ ·) x := rfl

theorem preW_single (w w' : List B) (c : K) :
    preW w (Finsupp.single w' c) = Finsupp.single (w ++ w') c := by
  rw [preW_apply, Finsupp.mapDomain_single]

theorem preW_nil : (preW [] : AddMonoid.End (V K B)) = 1 := by
  refine endExt fun w c => ?_
  rw [preW_single]
  rfl

theorem preW_append (w w' : List B) :
    (preW (w ++ w') : AddMonoid.End (V K B)) = preW w * preW w' := by
  refine endExt fun x c => ?_
  change preW (w ++ w') (Finsupp.single x c) = preW w (preW w' (Finsupp.single x c))
  rw [preW_single, preW_single, preW_single, List.append_assoc]

theorem preW_cons (β : B) (w : List B) :
    (preW (β :: w) : AddMonoid.End (V K B)) = preW [β] * preW w := by
  rw [← preW_append]
  rfl

theorem preW_singleton_apply (β : B) (x : V K B) :
    preW [β] x = Finsupp.mapDomain (List.cons β) x := rfl

variable (M : RightFreeBimod K B)

/-- Left multiplication by `k` on the basis vector `(w, c)`. -/
noncomputable def lamW : List B → K → K → V K B
  | [], k, c => Finsupp.single [] (k * c)
  | β :: w, k, c => (M.δ k β).sum fun γ d => preW [γ] (lamW w d c)

@[simp] theorem lamW_nil (k c : K) : lamW M [] k c = Finsupp.single [] (k * c) := rfl

theorem lamW_cons (β : B) (w : List B) (k c : K) :
    lamW M (β :: w) k c = (M.δ k β).sum fun γ d => preW [γ] (lamW M w d c) := rfl

theorem lamW_add_right (w : List B) (k c c' : K) :
    lamW M w k (c + c') = lamW M w k c + lamW M w k c' := by
  induction w generalizing k with
  | nil => simp [mul_add]
  | cons β w ih =>
    simp only [lamW_cons, ih, map_add, Finsupp.sum_add]

theorem lamW_zero_right (w : List B) (k : K) : lamW M w k 0 = 0 := by
  have h := lamW_add_right M w k 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem M_δ_zero (β : B) : M.δ 0 β = 0 := by
  have h := M.δ_add 0 0 β
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem lamW_add_left (w : List B) (k k' c : K) :
    lamW M w (k + k') c = lamW M w k c + lamW M w k' c := by
  induction w generalizing k k' c with
  | nil => simp [add_mul]
  | cons β w ih =>
    rw [lamW_cons, lamW_cons, lamW_cons, M.δ_add]
    refine Finsupp.sum_add_index' (fun γ => ?_) (fun γ d d' => ?_)
    · have h := ih 0 0 c
      rw [add_zero] at h
      rw [left_eq_add.1 h, map_zero]
    · rw [ih, map_add]

theorem lamW_zero_left (w : List B) (c : K) : lamW M w 0 c = 0 := by
  have h := lamW_add_left M w 0 0 c
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- `lamW M w k` as an additive map in the coefficient. -/
noncomputable def lamWHom (w : List B) (k : K) : K →+ V K B where
  toFun := lamW M w k
  map_zero' := lamW_zero_right M w k
  map_add' := lamW_add_right M w k

/-- Left multiplication by `k ∈ K` on `V`. -/
noncomputable def lam (k : K) : AddMonoid.End (V K B) := Finsupp.liftAddHom fun w => lamWHom M w k

theorem lam_single (k : K) (w : List B) (c : K) :
    lam M k (Finsupp.single w c) = lamW M w k c := by
  change (Finsupp.liftAddHom fun w => lamWHom M w k : V K B →+ V K B) (Finsupp.single w c) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem lam_add (k k' : K) : lam M (k + k') = lam M k + lam M k' := by
  refine endExt fun w c => ?_
  simp only [endAdd_apply, lam_single, lamW_add_left]

theorem lam_zero : lam M (0 : K) = 0 := by
  refine endExt fun w c => ?_
  simp [lam_single, lamW_zero_left]

/-- `k · m_e · x = ∑_γ m_γ · (δ k e γ · x)`. -/
theorem lam_preW_singleton (k : K) (e : B) (x : V K B) :
    lam M k (preW [e] x) = (M.δ k e).sum fun γ d => preW [γ] (lam M d x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Finsupp.sum_add]
    simp only [map_add]
  | single w c =>
    rw [preW_single, lam_single]
    simp only [lam_single]
    rfl

theorem lamW_one (w : List B) (c : K) : lamW M w 1 c = Finsupp.single w c := by
  induction w with
  | nil => simp
  | cons β w ih =>
    rw [lamW_cons, M.δ_one, Finsupp.sum_single_index (by rw [lamW_zero_left, map_zero]), ih,
      preW_single]
    rfl

theorem lam_one : lam M (1 : K) = 1 := by
  refine endExt fun w c => ?_
  rw [lam_single, lamW_one]
  rfl

/-- `δ (k * k') β` as a sum of right multiples of the columns of `δ k`. -/
theorem δ_mul_eq (k k' : K) (β : B) :
    M.δ (k * k') β = (M.δ k' β).sum fun d c =>
      Finsupp.mapRange (· * c) (zero_mul c) (M.δ k d) := by
  ext γ
  rw [M.δ_mul, Finsupp.sum_apply]
  rfl

theorem lamW_mul (w : List B) (k k' c : K) :
    lamW M w (k * k') c = lam M k (lamW M w k' c) := by
  induction w generalizing k k' with
  | nil => simp [lam_single, mul_assoc]
  | cons β w ih =>
    -- the additive map `f ↦ ∑_γ m_γ · (f γ · (w, c))`
    let G : (B →₀ K) →+ V K B :=
      Finsupp.liftAddHom fun γ => (preW [γ]).comp
        { toFun := fun d => lamW M w d c
          map_zero' := lamW_zero_left M w c
          map_add' := fun d d' => lamW_add_left M w d d' c }
    have hG : ∀ f : B →₀ K, G f = f.sum fun γ d => preW [γ] (lamW M w d c) := fun f => rfl
    rw [lamW_cons, lamW_cons, ← hG, δ_mul_eq, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun e _ => ?_
    rw [lam_preW_singleton, hG, Finsupp.sum_mapRange_index
      (fun γ => by rw [lamW_zero_left, map_zero])]
    refine Finsupp.sum_congr fun γ _ => ?_
    rw [ih]

theorem lam_mul (k k' : K) : lam M (k * k') = lam M k * lam M k' := by
  refine endExt fun w c => ?_
  change lam M (k * k') (Finsupp.single w c) = lam M k (lam M k' (Finsupp.single w c))
  rw [lam_single, lam_single, lamW_mul]

/-- The commutation rule `k · m_e = ∑_γ m_γ · δ k e γ`, as operators. -/
theorem lam_mul_preW (k : K) (e : B) :
    lam M k * preW [e] = (M.δ k e).sum fun γ d => preW [γ] * lam M d := by
  ext x : 1
  change lam M k (preW [e] x) = _
  rw [lam_preW_singleton, endFinsuppSum_apply]
  rfl

/-- The words `lamW M w k c` are all of length `w.length`. -/
theorem length_of_mem_support_lamW (w : List B) (k c : K) {x : List B}
    (hx : x ∈ (lamW M w k c).support) : x.length = w.length := by
  classical
  induction w generalizing k x with
  | nil =>
    rw [lamW_nil] at hx
    have := Finsupp.support_single_subset hx
    rw [Finset.mem_singleton.1 this]
  | cons β w ih =>
    rw [lamW_cons] at hx
    obtain ⟨γ, -, hγ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hx)
    rw [preW_singleton_apply] at hγ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
    rw [List.length_cons, List.length_cons, ih _ hy]

/-! ### The operators `ρ v` and the ring `T M` -/

/-- `ρ v = ∑_w preW w ∘ lam (v w)`: the operator of left multiplication by the element with
normal form `v`. -/
noncomputable def ρ : V K B →+ AddMonoid.End (V K B) :=
  Finsupp.liftAddHom fun w =>
    { toFun := fun c => preW w * lam M c
      map_zero' := by rw [lam_zero, mul_zero]
      map_add' := fun c c' => by rw [lam_add, mul_add] }

theorem ρ_single (w : List B) (c : K) : ρ M (Finsupp.single w c) = preW w * lam M c := by
  rw [ρ, Finsupp.liftAddHom_apply_single]
  rfl

theorem ρ_preW (w : List B) (z : V K B) : ρ M (preW w z) = preW w * ρ M z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | single w' c => rw [preW_single, ρ_single, ρ_single, preW_append, mul_assoc]

theorem ρ_lamW (w : List B) (c c' : K) :
    ρ M (lamW M w c c') = lam M c * preW w * lam M c' := by
  induction w generalizing c c' with
  | nil => rw [lamW_nil, ρ_single, preW_nil, lam_mul, mul_one, one_mul]
  | cons β w ih =>
    rw [lamW_cons, map_finsuppSum, preW_cons, ← mul_assoc, lam_mul_preW, Finsupp.sum_mul,
      Finsupp.sum_mul]
    refine Finsupp.sum_congr fun γ _ => ?_
    rw [ρ_preW, ih, mul_assoc, mul_assoc, mul_assoc]

theorem ρ_apply_ρ (x y : V K B) : ρ M x * ρ M y = ρ M (ρ M x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, add_mul, hx, hx', endAdd_apply, map_add]
  | single w c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, mul_add, hy, hy', map_add, map_add]
    | single w' c' =>
      rw [ρ_single, ρ_single]
      change _ = ρ M (preW w (lam M c (Finsupp.single w' c')))
      rw [ρ_preW, lam_single, ρ_lamW]
      simp only [mul_assoc]

theorem ρ_apply_nil (v : V K B) : ρ M v (Finsupp.single [] 1) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, endAdd_apply, hx, hy]
  | single w c =>
    rw [ρ_single]
    change preW w (lam M c (Finsupp.single [] 1)) = _
    rw [lam_single, lamW_nil, mul_one, preW_single, List.append_nil]

/-- **The tensor ring** `K[M]`, as a ring of operators on `V`. -/
noncomputable def T : Subring (AddMonoid.End (V K B)) where
  carrier := Set.range (ρ M)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, (ρ_apply_ρ M x y).symm⟩
  one_mem' := ⟨Finsupp.single [] 1, by rw [ρ_single, preW_nil, lam_one, one_mul]⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, map_neg _ _⟩

/-- The **normal form**: `T M ≃+ V`, `x ↦ x (single [] 1)`. -/
noncomputable def toV : T M ≃+ V K B where
  toFun x := (x : AddMonoid.End (V K B)) (Finsupp.single [] 1)
  invFun v := ⟨ρ M v, v, rfl⟩
  left_inv := by
    rintro ⟨_, v, rfl⟩
    exact Subtype.ext (by simp only [ρ_apply_nil])
  right_inv v := ρ_apply_nil M v
  map_add' x y := rfl

theorem coe_eq_ρ_toV (x : T M) : (x : AddMonoid.End (V K B)) = ρ M (toV M x) := by
  obtain ⟨_, v, rfl⟩ := x
  change ρ M v = ρ M (ρ M v (Finsupp.single [] 1))
  rw [ρ_apply_nil]

theorem toV_symm_coe (v : V K B) :
    ((toV M).symm v : AddMonoid.End (V K B)) = ρ M v := rfl

theorem toV_mul (x y : T M) : toV M (x * y) = ρ M (toV M x) (toV M y) := by
  change (x : AddMonoid.End (V K B)) ((y : AddMonoid.End (V K B)) (Finsupp.single [] 1)) = _
  rw [coe_eq_ρ_toV M x]
  rfl

theorem toV_one : toV M (1 : T M) = Finsupp.single [] 1 := rfl

theorem toV_injective : Function.Injective (toV M) := (toV M).injective

/-- `K → K[M]`. -/
noncomputable def lamT : K →+* T M where
  toFun c := (toV M).symm (Finsupp.single [] c)
  map_one' := Subtype.ext (by
    rw [toV_symm_coe, ρ_single, preW_nil, lam_one, one_mul]
    rfl)
  map_mul' c c' := (toV M).injective (by
    rw [toV_mul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ρ_single, preW_nil, one_mul, lam_single, lamW_nil])
  map_zero' := by simp
  map_add' c c' := by simp

theorem toV_lamT (c : K) : toV M (lamT M c) = Finsupp.single [] c :=
  show toV M ((toV M).symm _) = _ from (toV M).apply_symm_apply _

/-- The generator `m_β ∈ K[M]`. -/
noncomputable def preT (β : B) : T M := (toV M).symm (Finsupp.single [β] 1)

theorem toV_preT (β : B) : toV M (preT M β) = Finsupp.single [β] 1 :=
  (toV M).apply_symm_apply _

theorem toV_preT_mul_lamT (β : B) (c : K) :
    toV M (preT M β * lamT M c) = Finsupp.single [β] c := by
  rw [toV_mul, toV_preT, toV_lamT, ρ_single]
  change preW [β] (lam M 1 (Finsupp.single [] c)) = _
  rw [lam_one]
  change preW [β] (Finsupp.single [] c) = _
  rw [preW_single, List.append_nil]

/-- **The defining relation** `k · m_β = ∑_γ m_γ · δ k β γ` in `K[M]`. -/
theorem lamT_mul_preT (k : K) (β : B) :
    lamT M k * preT M β = (M.δ k β).sum fun γ d => preT M γ * lamT M d := by
  refine (toV M).injective ?_
  rw [toV_mul, toV_lamT, toV_preT, ρ_single, preW_nil, one_mul, lam_single, lamW_cons,
    map_finsuppSum]
  refine Finsupp.sum_congr fun γ _ => ?_
  rw [toV_preT_mul_lamT, lamW_nil, mul_one, preW_single, List.singleton_append]

/-- A scalar `c` with `c · m_β = m_β · c` for all `β` acts diagonally on words. -/
theorem lamW_of_δ_single (c : K) (hc : ∀ β, M.δ c β = Finsupp.single β c) (w : List B) (d : K) :
    lamW M w c d = Finsupp.single w (c * d) := by
  induction w with
  | nil => rfl
  | cons β w ih =>
    rw [lamW_cons, hc, Finsupp.sum_single_index (by rw [lamW_zero_left, map_zero]), ih,
      preW_single]
    rfl

/-- A central scalar `c` of `K` with `c · m_β = m_β · c` for all `β` is central in `K[M]`. -/
theorem commute_lamT (c : K) (hc : ∀ β, M.δ c β = Finsupp.single β c)
    (hcent : ∀ k : K, c * k = k * c) (x : T M) : Commute (lamT M c) x := by
  refine (toV M).injective ?_
  rw [toV_mul, toV_mul, toV_lamT, ρ_single, preW_nil, one_mul]
  induction toV M x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add, endAdd_apply]
  | single w d =>
    rw [lam_single, lamW_of_δ_single M c hc, ρ_single, endMul_apply, lam_single, lamW_nil,
      preW_single, List.append_nil, hcent]

end TensorRing

/-!
## The tensor ring over a skew field has the weak algorithm

Let `K` be a skew field and `M` a `K`-bimodule that is free as a right `K`-module
(`DartLean.RightFreeBimod`). Then the tensor ring `K[M]` (`DartLean.TensorRing.T M`) satisfies the
weak algorithm for its natural filtration (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, CUP 2006, Corollary 2.5.2). It is therefore a fir
(Theorem 2.4.6), in particular a semifir. So it has a universal field of fractions (Cohn, *Skew
Fields*, CUP 1995, Cor. 4.5.9), into which it embeds.

* `TensorRing.degV v` is the length of the longest word in `v`, and `TensorRing.filtration M` is
  the natural filtration `deg x = degV (toV x)`.
* `TensorRing.strip u` is Cohn's **right transduction** for the word `u`: it strips the prefix
  `u` (§2.5). Its properties `degV_strip_add_le` and `degV_strip_ρ_sub_lt` (Cohn's congruence
  (2)) feed `Filtration.hasWeakAlgorithm_of_transductions`.
* `TensorRing.aug M : T M →+* K`, the constant term, gives invariant basis number.
* `TensorRing.P_15_T`, `TensorRing.hasUniversalFieldOfFractions`.
-/

namespace TensorRing

open Finsupp

variable {K : Type u} [DivisionRing K] {B : Type u}

/-! ### Degree of a normal form -/

/-- The length of the longest word occurring in `v` (`⊥` for `v = 0`). -/
noncomputable def degV (v : V K B) : WithBot ℕ := v.support.sup fun w => (w.length : WithBot ℕ)

theorem degV_le_iff {v : V K B} {n : WithBot ℕ} :
    degV v ≤ n ↔ ∀ w ∈ v.support, (w.length : WithBot ℕ) ≤ n := Finset.sup_le_iff

theorem le_degV {v : V K B} {w : List B} (hw : w ∈ v.support) : (w.length : WithBot ℕ) ≤ degV v :=
  Finset.le_sup (f := fun w : List B => (w.length : WithBot ℕ)) hw

theorem degV_eq_bot_iff {v : V K B} : degV v = ⊥ ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.2 hv
    have := le_degV hw
    rw [h] at this
    exact WithBot.coe_ne_bot (le_bot_iff.1 this)
  · rintro rfl
    simp [degV]

@[simp] theorem degV_zero : degV (0 : V K B) = ⊥ := degV_eq_bot_iff.2 rfl

theorem bot_lt_degV {v : V K B} (hv : v ≠ 0) : ⊥ < degV v :=
  lt_of_le_of_ne bot_le (Ne.symm (mt degV_eq_bot_iff.1 hv))

theorem degV_add_le (v v' : V K B) : degV (v + v') ≤ max (degV v) (degV v') := by
  classical
  rw [degV_le_iff]
  intro w hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
  · exact le_trans (le_degV h) (le_max_left _ _)
  · exact le_trans (le_degV h) (le_max_right _ _)

@[simp] theorem degV_neg (v : V K B) : degV (-v) = degV v := by
  simp [degV, Finsupp.support_neg]

theorem degV_sub_le (v v' : V K B) : degV (v - v') ≤ max (degV v) (degV v') := by
  rw [sub_eq_add_neg]
  simpa using degV_add_le v (-v')

theorem degV_single_le (w : List B) (c : K) : degV (Finsupp.single w c) ≤ w.length := by
  rw [degV_le_iff]
  intro x hx
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]

theorem degV_single (w : List B) {c : K} (hc : c ≠ 0) :
    degV (Finsupp.single w c) = w.length := by
  rw [degV, Finsupp.support_single _ hc, Finset.sup_singleton]

theorem degV_sum_le {ι : Type*} (s : Finset ι) (f : ι → V K B) {n : WithBot ℕ}
    (h : ∀ i ∈ s, degV (f i) ≤ n) : degV (∑ i ∈ s, f i) ≤ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (degV_add_le _ _) (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem degV_sum_lt {ι : Type*} (s : Finset ι) (f : ι → V K B) {n : WithBot ℕ} (hn : ⊥ < n)
    (h : ∀ i ∈ s, degV (f i) < n) : degV (∑ i ∈ s, f i) < n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hn
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (degV_add_le _ _) (max_lt (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

variable (M : RightFreeBimod K B)

theorem lam_apply (k : K) (v : V K B) : lam M k v = v.sum fun w c => lamW M w k c := by
  change (Finsupp.liftAddHom fun w => lamWHom M w k : V K B →+ V K B) v = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem degV_lam_le (k : K) (v : V K B) : degV (lam M k v) ≤ degV v := by
  classical
  rw [lam_apply, degV_le_iff]
  intro x hx
  obtain ⟨w, hw, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hx)
  rw [length_of_mem_support_lamW M w k _ hx']
  exact le_degV hw

theorem degV_preW_le (w : List B) (v : V K B) : degV (preW w v) ≤ w.length + degV v := by
  classical
  rw [degV_le_iff]
  intro x hx
  rw [preW_apply] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  rw [List.length_append, Nat.cast_add]
  exact add_le_add le_rfl (le_degV hy)

theorem ρ_apply (x y : V K B) : ρ M x y = x.sum fun w c => preW w (lam M c y) := by
  change (Finsupp.liftAddHom _ : V K B →+ AddMonoid.End (V K B)) x y = _
  rw [Finsupp.liftAddHom_apply, endFinsuppSum_apply]
  rfl

theorem degV_ρ_le (x y : V K B) : degV (ρ M x y) ≤ degV x + degV y := by
  rw [ρ_apply]
  refine degV_sum_le _ _ fun w hw => ?_
  refine le_trans (degV_preW_le w _) (add_le_add (le_degV hw) (degV_lam_le M _ _))

/-! ### The natural filtration -/

/-- The **natural filtration** of the tensor ring (Cohn, *FIR* §2.5): the degree of an element
is the length of the longest word in its normal form. -/
noncomputable def filtration : Filtration (T M) where
  deg x := degV (toV M x)
  deg_eq_bot x := by
    rw [degV_eq_bot_iff]
    exact ⟨fun h => (toV M).injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  deg_one := by
    rw [toV_one, degV_single _ one_ne_zero]
    rfl
  deg_sub_le x y := by
    rw [map_sub]
    exact degV_sub_le _ _
  deg_mul_le x y := by
    rw [toV_mul]
    exact degV_ρ_le M _ _

theorem filtration_deg (x : T M) : (filtration M).deg x = degV (toV M x) := rfl

/-! ### Right transductions -/

open Classical in
/-- Cohn's **right transduction** for the word `u` (*FIR* §2.5): strip the prefix `u`, and kill
words that do not start with `u`. -/
noncomputable def strip (u : List B) : V K B →+ V K B :=
  Finsupp.liftAddHom fun w =>
    if u <+: w then Finsupp.singleAddHom (w.drop u.length) else 0

open Classical in
theorem strip_single (u w : List B) (c : K) :
    strip u (Finsupp.single w c) =
      if u <+: w then Finsupp.single (w.drop u.length) c else 0 := by
  rw [strip, Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

open Classical in
theorem strip_apply (u : List B) (v : V K B) :
    strip u v = v.sum fun w c => if u <+: w then Finsupp.single (w.drop u.length) c else 0 := by
  rw [strip, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun w _ => ?_
  split_ifs <;> rfl

theorem mem_support_strip {u : List B} {v : V K B} {x : List B} (hx : x ∈ (strip u v).support) :
    ∃ w ∈ v.support, u <+: w ∧ x = w.drop u.length := by
  classical
  rw [strip_apply] at hx
  obtain ⟨w, hw, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hx)
  by_cases hp : u <+: w
  · rw [ite_eq_left hp] at hx'
    exact ⟨w, hw, hp, Finset.mem_singleton.1 (Finsupp.support_single_subset hx')⟩
  · rw [ite_eq_right hp] at hx'
    simp at hx'

theorem degV_strip_add_le (u : List B) (v : V K B) :
    degV (strip u v) + (u.length : WithBot ℕ) ≤ degV v := by
  classical
  by_cases h0 : strip u v = 0
  · rw [h0, degV_zero, WithBot.bot_add]
    exact bot_le
  obtain ⟨x, hx, hxd⟩ := Finset.exists_mem_eq_sup _ (Finsupp.support_nonempty_iff.2 h0)
    fun w : List B => (w.length : WithBot ℕ)
  rw [degV, hxd]
  obtain ⟨w, hw, hp, rfl⟩ := mem_support_strip hx
  refine le_trans (le_of_eq ?_) (le_degV hw)
  rw [List.length_drop, ← Nat.cast_add]
  congr 1
  have := hp.length_le
  omega

theorem strip_preW_append (u w : List B) (z : V K B) :
    strip u (preW (u ++ w) z) = preW w z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single x c =>
    rw [preW_single, preW_single, strip_single, ite_eq_left (by
      rw [List.append_assoc]; exact List.prefix_append _ _)]
    congr 1
    rw [List.append_assoc, List.drop_left]

/-- **Cohn's congruence** (*FIR* §2.5, (2)): `(a b)* ≡ a* b` modulo terms of degree
`< deg b`, on normal forms. -/
theorem degV_strip_ρ_sub_lt (u : List B) (v y : V K B) (hy : y ≠ 0) :
    degV (strip u (ρ M v y) - ρ M (strip u v) y) < degV y := by
  classical
  have hbot := bot_lt_degV hy
  induction v using Finsupp.induction_linear with
  | zero => simpa using hbot
  | add a b ha hb =>
    simp only [map_add, endAdd_apply]
    rw [add_sub_add_comm]
    exact lt_of_le_of_lt (degV_add_le _ _) (max_lt ha hb)
  | single w c =>
    rw [ρ_single, strip_single]
    change degV (strip u (preW w (lam M c y)) - _) < _
    by_cases hp : u <+: w
    · rw [ite_eq_left hp, ρ_single]
      obtain ⟨w₂, rfl⟩ := hp
      rw [strip_preW_append, List.drop_left]
      change degV (preW w₂ (lam M c y) - preW w₂ (lam M c y)) < _
      simpa using hbot
    · rw [ite_eq_right hp, map_zero, endZero_apply, sub_zero]
      rw [degV, Finset.sup_lt_iff hbot]
      intro x hx
      obtain ⟨w', hw', hp', rfl⟩ := mem_support_strip hx
      rw [preW_apply] at hw'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw')
      have hlen : w.length < u.length := by
        rcases Nat.lt_or_ge w.length u.length with h | h
        · exact h
        · exact absurd (List.prefix_of_prefix_length_le hp' (List.prefix_append w z) h) hp
      have hz' : (z.length : WithBot ℕ) ≤ degV y :=
        le_trans (le_degV hz) (degV_lam_le M c y)
      refine lt_of_lt_of_le ?_ hz'
      have hpl := hp'.length_le
      rw [List.length_append] at hpl
      rw [List.length_drop, List.length_append]
      exact_mod_cast (by omega : w.length + z.length - u.length < z.length)

/-- At a longest word `u` of `v`, the transduction returns the leading coefficient. -/
theorem strip_of_length_eq {v : V K B} {u : List B}
    (hlen : degV v = u.length) : strip u v = Finsupp.single [] (v u) := by
  classical
  rw [strip_apply, Finsupp.sum_eq_single u]
  · rw [ite_eq_left (List.prefix_refl u), List.drop_length]
  · intro w hw hwu
    rw [ite_eq_right]
    intro hp
    have h1 : (w.length : WithBot ℕ) ≤ u.length := hlen ▸ le_degV (Finsupp.mem_support_iff.2 hw)
    have h2 := hp.length_le
    exact hwu (hp.eq_of_length (by exact_mod_cast le_antisymm h2 (by exact_mod_cast h1))).symm
  · intro _
    simp

/-- The transduction on `T M`. -/
noncomputable def trans (u : List B) : T M →+ T M :=
  (toV M).symm.toAddMonoidHom.comp ((strip u).comp (toV M).toAddMonoidHom)

theorem toV_trans (u : List B) (x : T M) : toV M (trans M u x) = strip u (toV M x) :=
  (toV M).apply_symm_apply _

/-- **The tensor ring satisfies the weak algorithm** (Cohn, *FIR* Corollary 2.5.2, in the
repository's left-handed convention). -/
theorem hasWeakAlgorithm : (filtration M).HasWeakAlgorithm := by
  refine (filtration M).hasWeakAlgorithm_of_transductions fun x hx => ?_
  have hv : toV M x ≠ 0 := fun h => hx ((toV M).injective (h.trans (map_zero _).symm))
  obtain ⟨u, hu, hud⟩ := Finset.exists_mem_eq_sup _ (Finsupp.support_nonempty_iff.2 hv)
    fun w : List B => (w.length : WithBot ℕ)
  have hc : toV M x u ≠ 0 := Finsupp.mem_support_iff.1 hu
  refine ⟨trans M u, u.length, lamT M (toV M x u), lamT M (toV M x u)⁻¹, hud, ?_, ?_, ?_, ?_, ?_⟩
  · refine (toV M).injective ?_
    rw [toV_trans, strip_of_length_eq hud, toV_lamT]
  · rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  · rw [filtration_deg, toV_lamT]
    exact le_trans (degV_single_le _ _) (by simp)
  · intro z
    rw [filtration_deg, filtration_deg, toV_trans]
    exact degV_strip_add_le u _
  · intro z y hy
    have hy' : toV M y ≠ 0 := fun h => hy ((toV M).injective (h.trans (map_zero _).symm))
    rw [filtration_deg, filtration_deg, map_sub, toV_trans, toV_mul, toV_mul, toV_trans]
    exact degV_strip_ρ_sub_lt M u _ _ hy'

/-! ### The augmentation, IBN, and the universal field of fractions -/

theorem lam_apply_nil (k : K) (v : V K B) : lam M k v [] = k * v [] := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, mul_add]
  | single w c =>
    rw [lam_single]
    cases w with
    | nil => simp
    | cons β w =>
      rw [Finsupp.single_eq_of_ne (by simp), mul_zero]
      by_contra h
      have := length_of_mem_support_lamW M (β :: w) k c (Finsupp.mem_support_iff.2 h)
      simp at this

theorem ρ_apply_nil' (x y : V K B) : ρ M x y [] = x [] * y [] := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, endAdd_apply, Finsupp.add_apply, ha, hb, Finsupp.add_apply,
      add_mul]
  | single w c =>
    rw [ρ_single, endMul_apply, preW_apply]
    cases w with
    | nil =>
      rw [Finsupp.single_eq_same, ← lam_apply_nil M c y]
      congr 1
      exact Finsupp.mapDomain_id
    | cons β w =>
      rw [Finsupp.single_eq_of_ne (by simp), zero_mul, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨z, hz⟩
      simp at hz

/-- The **augmentation** `K[M] → K`, the constant term. -/
noncomputable def aug : T M →+* K where
  toFun x := toV M x []
  map_one' := by rw [toV_one, Finsupp.single_eq_same]
  map_mul' x y := by rw [toV_mul, ρ_apply_nil']
  map_zero' := by simp
  map_add' x y := by simp

theorem aug_lamT (c : K) : aug M (lamT M c) = c := by
  change toV M (lamT M c) [] = c
  rw [toV_lamT, Finsupp.single_eq_same]

theorem invariantBasisNumber : InvariantBasisNumber (T M) :=
  invariantBasisNumber_of_ringHom (aug M)

/-- **The tensor ring over a skew field is a semifir** (indeed a fir: every left ideal is free). -/
theorem P_15_T : P_15 (T M) :=
  ⟨fun I _ => (filtration M).free_of_hasWeakAlgorithm (hasWeakAlgorithm M) I,
    invariantBasisNumber M⟩

/-- **The tensor ring over a skew field has a universal field of fractions.** -/
theorem hasUniversalFieldOfFractions : FreeField.HasUniversalFieldOfFractions (T M) :=
  FreeField.hasUniversalFieldOfFractions_of_P_15 (P_15_T M)

end TensorRing

end DartLean
