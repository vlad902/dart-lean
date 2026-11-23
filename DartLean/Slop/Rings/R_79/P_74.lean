module

public import DartLean.Slop.Radicals.PrimitiveFixedVector
public import DartLean.Slop.Rings.R_79.Words
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.LinearAlgebra.End.Basic

@[expose] public section

namespace DartLean

/-! # `RING_000079` is left and right primitive (`PROP_000074`)

A module twisted by conjugation.  (0-based indices below;
`a_{ij}` is `Sum.inl (i, j)`, `b_{hk}` is `Sum.inr (h, k)`.)

Let `V` be a module and `τ = φ(·) v₀` a rank-one operator.  With `G = [[1, 0], [τ, 1]]`, the
matrices `A' = G⁻¹ A`, `B' = B G` again satisfy `A'B' = 1`, `B'A' = 1`, so they define a new
`R`-module structure on `V`.  Only the letters `a'_{1j} = a_{1j} - τ a_{0j}` and
`b'_{h0} = b_{h0} + b_{h1} τ` change.

Enumerate `R = R_79` as `r₀, r₁, …`; let `u_k` be a word in the normal form of `r_k`, with
coefficient `c_k ≠ 0`, `d_k = deg r_k`, `T_k = d_k + 1`, and `X_k = b₁₁ a₀₂^k b₁₁` (a code word,
free of twisted letters).  Put `e_k = a₁₁ b₂₁^{T_k} r_k X_k ∈ R r_k R`, `L₀ = Σ_k R_ℚ e_k`, and let
`φ` read off `-1/c_k` at the word `target_k = a₀₁ b₂₁^{T_k} u_k X_k`.  On `V = R_ℚ / L₀`
(`R_ℚ = ℚ ⊗ R`, needed so that `φ` can take the value `1/c_k`):

* `φ(L₀) = 0` and `1 ∉ L₀`: a word of `q e_k` is `P a₁₁ b₂₁^{T_k} W X_k`; it contains `a₁₁`, and it
  is not a target (the `X`-suffix forces the index, and then `a₁₁` would sit inside `u_k`);
* `X_k` and `r_k` act regularly on `v₀ = 1 + L₀` (no intermediate word is a target, by length);
* the final letter `a'₁₁` produces `-φ(a₀₁ b₂₁^{T_k} r_k X_k) v₀ = v₀`, its regular part `e_k`
  lying in `L₀`.

So every nonzero `r` has `e ∈ RrR` fixing `v₀ ≠ 0`, and `R` is left primitive
(`PrimitiveFixedVector.P_74_left_of_fixed`).  The right side follows from the transpose
involution. -/

namespace R_79.Prim

open CohnPres CohnNF R_79

/-! ### Letters and words -/

abbrev G : Type := CohnGen 2 3

/-- `a₀₁`. -/
def a01 : G := .inl (0, 1)
/-- `a₁₁`. -/
def a11 : G := .inl (1, 1)
/-- `a₀₂`. -/
def a02 : G := .inl (0, 2)
/-- `b₂₁`. -/
def b21 : G := .inr (2, 1)
/-- `b₁₁`. -/
def b11 : G := .inr (1, 1)

/-- A generator that never starts a forbidden factor. -/
def NBF (g : G) : Prop := ∀ h : G, ¬ Bad g h

theorem nbf_inl (i : Fin 2) (v : Fin 3) (hv : (v : ℕ) ≠ 0) : NBF (.inl (i, v)) := by
  rintro (⟨j, w⟩ | ⟨w, l⟩) hb
  · simp only [Bad] at hb
  · simp only [Bad] at hb
    exact hv hb.1

theorem nbf_inr (v : Fin 3) (i : Fin 2) (hi : (i : ℕ) ≠ 0) : NBF (.inr (v, i)) := by
  rintro (⟨j, w⟩ | ⟨w, l⟩) hb
  · simp only [Bad] at hb
    exact hi hb.1
  · simp only [Bad] at hb

theorem nbf_a01 : NBF a01 := nbf_inl 0 1 (by decide)
theorem nbf_a11 : NBF a11 := nbf_inl 1 1 (by decide)
theorem nbf_a02 : NBF a02 := nbf_inl 0 2 (by decide)
theorem nbf_b21 : NBF b21 := nbf_inr 2 1 (by decide)
theorem nbf_b11 : NBF b11 := nbf_inr 1 1 (by decide)

theorem not_bad_b11 (h : G) : ¬ Bad h b11 := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad, b11]

theorem not_bad_a11 (h : G) : ¬ Bad h a11 := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad, a11]

theorem irr_replicate {g : G} (hg : NBF g) : ∀ n : ℕ, Irr (List.replicate n g)
  | 0 => irr_nil
  | n + 1 => by
    rw [List.replicate_succ]
    exact irr_cons (irr_replicate hg n) fun h _ => hg h

/-- The code word `X_k = b₁₁ a₀₂^k b₁₁`. -/
def X (k : ℕ) : List G := b11 :: (List.replicate k a02 ++ [b11])

theorem irr_X (k : ℕ) : Irr (X k) := by
  refine irr_cons ?_ fun h _ => nbf_b11 h
  exact irr_append_iff.2 ⟨irr_replicate nbf_a02 k, irr_singleton _,
    fun g hg h _ => by
      rw [List.getLast?_replicate] at hg
      split_ifs at hg
      · simp at hg
      · obtain rfl := Option.some_injective _ hg
        exact nbf_a02 h⟩

theorem irr_append_X {W : List G} (hW : Irr W) (k : ℕ) : Irr (W ++ X k) :=
  irr_append_iff.2 ⟨hW, irr_X k, fun _ _ h hh => by
    simp only [X, List.head?_cons, Option.mem_def, Option.some.injEq] at hh
    subst hh
    exact not_bad_b11 _⟩

theorem irr_nbf_append {P W : List G} (hP : Irr P) (hl : ∀ g ∈ P.getLast?, NBF g)
    (hW : Irr W) : Irr (P ++ W) :=
  irr_append_iff.2 ⟨hP, hW, fun g hg h _ => hl g hg h⟩

theorem rep_cons_inj {α : Type*} {a b : α} (hab : b ≠ a) : ∀ {k k' : ℕ} {A B : List α},
    List.replicate k a ++ b :: A = List.replicate k' a ++ b :: B → k = k' ∧ A = B
  | 0, 0, A, B, h => ⟨rfl, by simpa using h⟩
  | 0, k' + 1, A, B, h => by simp [List.replicate_succ, hab] at h
  | k + 1, 0, A, B, h => by simp [List.replicate_succ, Ne.symm hab] at h
  | k + 1, k' + 1, A, B, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := rep_cons_inj hab h
      exact ⟨by rw [h1], h2⟩

theorem reverse_append_X (A : List G) (k : ℕ) :
    (A ++ X k).reverse = b11 :: (List.replicate k a02 ++ b11 :: A.reverse) := by
  simp [X, List.reverse_append, List.reverse_replicate]

theorem append_X_inj {A B : List G} {k k' : ℕ} (h : A ++ X k = B ++ X k') :
    k = k' ∧ A = B := by
  have h' := congrArg List.reverse h
  rw [reverse_append_X, reverse_append_X, List.cons.injEq] at h'
  obtain ⟨h1, h2⟩ := rep_cons_inj (by decide) h'.2
  exact ⟨h1, List.reverse_injective h2⟩

/-- A letter `x ≠ y` cannot sit inside `yⁿ U` with `U` short. -/
theorem not_append_cons {α : Type*} {x y : α} (hxy : x ≠ y) {P Y U : List α} {n : ℕ}
    (h : P ++ x :: Y = List.replicate n y ++ U) (hU : U.length < n) (hY : n ≤ Y.length) :
    False := by
  by_cases hP : P.length < n
  · have h' := congrArg (fun l : List α => l[P.length]?) h
    rw [List.getElem?_append_right (le_refl _), List.getElem?_append_left (by simpa using hP),
      Nat.sub_self, List.getElem?_cons_zero, List.getElem?_replicate] at h'
    simp [hP, hxy] at h'
  · have h' := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_replicate] at h'
    omega

/-! ### The enumeration, the targets and the functional `φ` -/

/-- An enumeration of `R_79`. -/
noncomputable def enum : ℕ → R_79 := (exists_surjective_nat R_79).choose

theorem enum_surjective : Function.Surjective enum := (exists_surjective_nat R_79).choose_spec

/-- `T_k = deg r_k + 1`. -/
noncomputable def T (k : ℕ) : ℕ := dg (enum k) + 1

theorem exists_top_word (k : ℕ) : ∃ W : List G, W.length ≤ dg (enum k) ∧
    (enum k ≠ 0 → W ∈ (cf (enum k)).support) := by
  by_cases h : enum k = 0
  · exact ⟨[], by simp, fun h' => absurd h h'⟩
  · obtain ⟨W, hW⟩ := Finsupp.support_nonempty_iff.2 (fun h0 => h (cf_eq_zero_iff.1 h0))
    exact ⟨W, length_le_dg hW, fun _ => hW⟩

/-- A word of the normal form of `r_k` (any one works: only `|u_k| ≤ deg r_k` is used). -/
noncomputable def u (k : ℕ) : List G := (exists_top_word k).choose

theorem u_length (k : ℕ) : (u k).length ≤ dg (enum k) := (exists_top_word k).choose_spec.1

theorem u_mem (k : ℕ) (h : enum k ≠ 0) : u k ∈ (cf (enum k)).support :=
  (exists_top_word k).choose_spec.2 h

/-- The coefficient of `u_k` in `r_k`. -/
noncomputable def ca (k : ℕ) : ℤ := cf (enum k) (u k)

/-- `b₂₁^{T_k}`. -/
noncomputable def M (k : ℕ) : List G := List.replicate (T k) b21

/-- `target_k = a₀₁ b₂₁^{T_k} u_k X_k`. -/
noncomputable def target (k : ℕ) : List G := (a01 :: (M k ++ u k)) ++ X k

theorem target_inj {k k' : ℕ} (h : target k = target k') : k = k' := (append_X_inj h).1

open Classical in
/-- The weights of `φ`: `-1/c_k` on `target_k`, `0` elsewhere. -/
noncomputable def c (Z : List G) : ℚ :=
  if h : ∃ k, target k = Z then -((ca h.choose : ℚ))⁻¹ else 0

theorem c_target (k : ℕ) : c (target k) = -((ca k : ℚ))⁻¹ := by
  unfold c
  split_ifs with h
  · rw [target_inj h.choose_spec]
  · exact absurd ⟨k, rfl⟩ h

theorem c_eq_zero {Z : List G} (h : ∀ k, Z ≠ target k) : c Z = 0 := by
  unfold c
  split_ifs with h'
  · obtain ⟨k, hk⟩ := h'
    exact absurd hk.symm (h k)
  · rfl

/-- The words of `q e_k`. -/
noncomputable def e (k : ℕ) : R_79 :=
  cohnPres_79.mon (a11 :: M k) * enum k * cohnPres_79.mon (X k)

theorem irr_a11M (k : ℕ) : Irr (a11 :: M k) :=
  irr_cons (irr_replicate nbf_b21 _) fun h _ => nbf_a11 h

theorem getLast_cons_M {x : G} (hx : NBF x) (k : ℕ) : ∀ g ∈ (x :: M k).getLast?, NBF g := by
  intro g hg
  rw [List.getLast?_cons, M, List.getLast?_replicate] at hg
  split_ifs at hg
  · simp only [Option.mem_def, Option.some.injEq] at hg; subst hg; exact hx
  · simp only [Option.mem_def, Option.some.injEq] at hg; subst hg; exact nbf_b21

theorem getLast_a11M (k : ℕ) : ∀ g ∈ (a11 :: M k).getLast?, NBF g := getLast_cons_M nbf_a11 k

theorem key_support (q : R_79) (k : ℕ) {Z : List G} (hZ : Z ∈ (cf (q * e k)).support) :
    a11 ∈ Z ∧ ∀ k', Z ≠ target k' := by
  have hq : q * e k = ∑ P ∈ (cf q).support,
      cf q P • (cohnPres_79.mon (P ++ a11 :: M k) * enum k * cohnPres_79.mon (X k)) := by
    conv_lhs => rw [eq_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [e, smul_mul_assoc, cohnPres_79.mon_append, mul_assoc, mul_assoc, mul_assoc]
  rw [hq, cf_sum] at hZ
  have hZ' := Finsupp.mem_support_iff.1 hZ
  rw [Finsupp.finsetSum_apply] at hZ'
  obtain ⟨P, hP, hZP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ'
  rw [cf_zsmul, Finsupp.smul_apply] at hZP
  have hZP' : Z ∈ (cf (cohnPres_79.mon (P ++ a11 :: M k) * enum k *
      cohnPres_79.mon (X k))).support :=
    Finsupp.mem_support_iff.2 fun h0 => hZP (by rw [h0, smul_zero])
  rw [cf_mon_mul_mul_mon] at hZP'
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hZP')
    refine ⟨by simp, fun k' hk' => ?_⟩
    rw [target, show P ++ a11 :: M k ++ W ++ X k = (P ++ a11 :: (M k ++ W)) ++ X k by simp]
      at hk'
    obtain ⟨rfl, h2⟩ := append_X_inj hk'
    cases P with
    | nil => simp [a11, a01] at h2
    | cons p P' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      refine not_append_cons (by decide : a11 ≠ b21) (n := T k) h2.2 ?_ (by simp [M])
      have := u_length k
      unfold T
      omega
  · intro W hW
    refine irr_append_X ?_ k
    rw [show P ++ a11 :: M k ++ W = (P ++ (a11 :: M k)) ++ W by simp]
    refine irr_nbf_append (irr_append_iff.2 ⟨irr_of_mem hP, irr_a11M k, fun _ _ h hh => ?_⟩)
      ?_ (irr_of_mem hW)
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
      subst hh
      exact not_bad_a11 _
    · intro g hg
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hg
      exact getLast_a11M k g hg

/-! ### The module `V = (ℚ ⊗ R) / L₀` -/

open TensorProduct

/-- The normal-form module (a free `ℤ`-module on the irreducible words, `≅ R`). -/
abbrev NZ : Type := ↥(CohnNF.Nsub 2 3)

/-- `ℚ ⊗ R`. -/
abbrev VQ : Type := ℚ ⊗[ℤ] NZ

/-- Left multiplication on `ℚ ⊗ R`. -/
noncomputable def Lm : R_79 →+* Module.End ℚ VQ where
  toFun x := (cohnPres_79.rep x).baseChange ℚ
  map_one' := by rw [map_one]; exact LinearMap.baseChange_one ℤ NZ
  map_mul' x y := by rw [map_mul]; exact LinearMap.baseChange_mul _ _
  map_zero' := by rw [map_zero]; exact LinearMap.baseChange_zero
  map_add' x y := by rw [map_add]; exact LinearMap.baseChange_add _ _

/-- `x ↦ 1 ⊗ x`. -/
noncomputable def ι1 (x : R_79) : VQ := (1 : ℚ) ⊗ₜ[ℤ] cohnPres_79.ev x

theorem Lm_ι1 (y x : R_79) : Lm y (ι1 x) = ι1 (y * x) := by
  rw [ι1, ι1, cohnPres_79.ev_mul_eq]
  exact LinearMap.baseChange_tmul _ _ _

/-- `L₀ = Σ ℚ (q e_k)`. -/
noncomputable def L0 : Submodule ℚ VQ :=
  Submodule.span ℚ (Set.range fun p : R_79 × ℕ => ι1 (p.1 * e p.2))

theorem ι1_mem_L0 (q : R_79) (k : ℕ) : ι1 (q * e k) ∈ L0 :=
  Submodule.subset_span ⟨(q, k), rfl⟩

theorem L0_le (g : R_79) : L0 ≤ L0.comap (Lm g) := by
  rw [L0, Submodule.span_le]
  rintro _ ⟨⟨q, k⟩, rfl⟩
  change Lm g (ι1 (q * e k)) ∈ L0
  rw [Lm_ι1, ← mul_assoc]
  exact ι1_mem_L0 _ _

/-- The space `V`. -/
abbrev V : Type := VQ ⧸ L0

/-- `[x] = 1 ⊗ x + L₀`. -/
noncomputable def vec (x : R_79) : V := L0.mkQ (ι1 x)

theorem V_ext {f g : Module.End ℚ V} (h : ∀ v : VQ, f (L0.mkQ v) = g (L0.mkQ v)) : f = g :=
  Submodule.linearMap_qext L0 (LinearMap.ext h)

/-- Left multiplication on `V`. -/
noncomputable def lmul : R_79 →+* Module.End ℚ V where
  toFun g := L0.mapQ L0 (Lm g) (L0_le g)
  map_one' := V_ext fun v => by simp
  map_mul' x y := V_ext fun v => by simp [mul_apply_eq_comp]
  map_zero' := V_ext fun v => by simp
  map_add' x y := V_ext fun v => by simp

theorem lmul_vec (g x : R_79) : lmul g (vec x) = vec (g * x) := by
  change L0.mapQ L0 (Lm g) (L0_le g) (L0.mkQ (ι1 x)) = L0.mkQ (ι1 (g * x))
  rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Lm_ι1]
  rfl

/-- `φ` on the normal-form module. -/
noncomputable def φZ : NZ →ₗ[ℤ] ℚ := (Finsupp.linearCombination ℤ c) ∘ₗ (CohnNF.Nsub 2 3).subtype

theorem φZ_ev (x : R_79) : φZ (cohnPres_79.ev x) = ∑ Z ∈ (cf x).support, (cf x Z : ℚ) * c Z := by
  simp [φZ, Finsupp.linearCombination_apply, Finsupp.sum, cf, zsmul_eq_mul]

theorem φZ_eq_zero {x : R_79} (h : ∀ Z ∈ (cf x).support, ∀ k, Z ≠ target k) :
    φZ (cohnPres_79.ev x) = 0 := by
  rw [φZ_ev]
  exact Finset.sum_eq_zero fun Z hZ => by rw [c_eq_zero (h Z hZ), mul_zero]

/-- `φ` on `ℚ ⊗ R`. -/
noncomputable def φQ : VQ →ₗ[ℚ] ℚ := φZ.liftBaseChange ℚ

theorem φQ_ι1 (x : R_79) : φQ (ι1 x) = φZ (cohnPres_79.ev x) :=
  LinearMap.liftBaseChange_one_tmul ℚ φZ _

theorem L0_le_ker : L0 ≤ LinearMap.ker φQ := by
  rw [L0, Submodule.span_le]
  rintro _ ⟨⟨q, k⟩, rfl⟩
  change φQ (ι1 (q * e k)) = 0
  rw [φQ_ι1]
  exact φZ_eq_zero fun Z hZ => (key_support q k hZ).2

/-- `φ` on `V`. -/
noncomputable def φbar : V →ₗ[ℚ] ℚ := L0.liftQ φQ L0_le_ker

theorem φbar_vec (x : R_79) : φbar (vec x) = φZ (cohnPres_79.ev x) := by
  rw [vec, φbar, Submodule.mkQ_apply, Submodule.liftQ_apply, φQ_ι1]

/-- `v₀ = [1]`. -/
noncomputable def v0 : V := vec 1

/-- The coefficient of the empty word. -/
noncomputable def ψZ : NZ →ₗ[ℤ] ℚ :=
  (Int.castAddHom ℚ).toIntLinearMap ∘ₗ (Finsupp.lapply []) ∘ₗ (CohnNF.Nsub 2 3).subtype

theorem v0_ne_zero : v0 ≠ 0 := by
  intro h0
  have hmem : ι1 1 ∈ L0 := (Submodule.Quotient.mk_eq_zero _).1 h0
  have hle : L0 ≤ LinearMap.ker (ψZ.liftBaseChange ℚ) := by
    rw [L0, Submodule.span_le]
    rintro _ ⟨⟨q, k⟩, rfl⟩
    change ψZ.liftBaseChange ℚ (ι1 (q * e k)) = 0
    rw [ι1, LinearMap.liftBaseChange_one_tmul]
    have hnot : [] ∉ (cf (q * e k)).support := fun h => by
      simpa using (key_support q k h).1
    simp only [ψZ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Finsupp.lapply_apply]
    have h0 := Finsupp.notMem_support_iff.1 hnot
    simp only [cf] at h0
    rw [h0]
    simp
  have h1 := hle hmem
  rw [LinearMap.mem_ker, ι1, LinearMap.liftBaseChange_one_tmul] at h1
  simp only [ψZ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Finsupp.lapply_apply] at h1
  have : (cohnPres_79.ev (1 : R_79) : CohnNF.Mod 2 3) = Finsupp.single [] 1 := by
    simp [CohnPres.ev]
  rw [this] at h1
  simp at h1

theorem vec_add (x y : R_79) : vec (x + y) = vec x + vec y := by
  rw [vec, vec, vec, ι1, ι1, ι1, cohnPres_79.ev_add, TensorProduct.tmul_add, map_add]

theorem vec_zsmul (n : ℤ) (x : R_79) : vec (n • x) = n • vec x := by
  rw [vec, vec, ι1, ι1, cohnPres_79.ev_zsmul, TensorProduct.tmul_smul, map_zsmul]

theorem vec_sum {ι : Type*} (S : Finset ι) (f : ι → R_79) : vec (∑ i ∈ S, f i) = ∑ i ∈ S, vec (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [vec, ι1, cohnPres_79.ev_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, vec_add, ih, Finset.sum_insert ha]

theorem vec_e (k : ℕ) : vec (e k) = 0 := by
  rw [vec, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simpa using ι1_mem_L0 1 k

/-! ### The twisted representation -/

/-- `τ = φ(·) v₀`. -/
noncomputable def τ : Module.End ℚ V := LinearMap.smulRight φbar v0

theorem τ_vec (x : R_79) : τ (vec x) = φZ (cohnPres_79.ev x) • v0 := by
  rw [τ, LinearMap.smulRight_apply, φbar_vec]

/-- `A` acting on `V`. -/
noncomputable def A0 : Matrix (Fin 2) (Fin 3) (Module.End ℚ V) := A_79.map lmul
/-- `B` acting on `V`. -/
noncomputable def B0 : Matrix (Fin 3) (Fin 2) (Module.End ℚ V) := B_79.map lmul

theorem A0_mul_B0 : A0 * B0 = 1 := by
  rw [A0, B0, ← Matrix.map_mul, A_mul_B_79, Matrix.map_one _ (map_zero lmul) (map_one lmul)]

theorem B0_mul_A0 : B0 * A0 = 1 := by
  rw [A0, B0, ← Matrix.map_mul, B_mul_A_79, Matrix.map_one _ (map_zero lmul) (map_one lmul)]

/-- `G = [[1, 0], [τ, 1]]`. -/
noncomputable def Gm : Matrix (Fin 2) (Fin 2) (Module.End ℚ V) := !![1, 0; τ, 1]
/-- `G⁻¹ = [[1, 0], [-τ, 1]]`. -/
noncomputable def Gi : Matrix (Fin 2) (Fin 2) (Module.End ℚ V) := !![1, 0; -τ, 1]

theorem Gm_mul_Gi : Gm * Gi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gm, Gi, Matrix.mul_apply, Fin.sum_univ_two]

theorem Gi_mul_Gm : Gi * Gm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gm, Gi, Matrix.mul_apply, Fin.sum_univ_two]

/-- `A' = G⁻¹ A`. -/
noncomputable def A' : Matrix (Fin 2) (Fin 3) (Module.End ℚ V) := Gi * A0
/-- `B' = B G`. -/
noncomputable def B' : Matrix (Fin 3) (Fin 2) (Module.End ℚ V) := B0 * Gm

theorem A'_mul_B' : A' * B' = 1 := by
  rw [A', B', Matrix.mul_assoc, ← Matrix.mul_assoc A0, A0_mul_B0, Matrix.one_mul, Gi_mul_Gm]

theorem B'_mul_A' : B' * A' = 1 := by
  rw [A', B', Matrix.mul_assoc, ← Matrix.mul_assoc Gm, Gm_mul_Gi, Matrix.one_mul, B0_mul_A0]

/-- The twisted generators. -/
noncomputable def gen' : Gen_79 → Module.End ℚ V
  | .inl (i, j) => A' i j
  | .inr (k, l) => B' k l

/-- On the free algebra. -/
noncomputable def ρF : F_79 →ₐ[ℤ] Module.End ℚ V := FreeAlgebra.lift ℤ gen'

theorem map_A_free : A_free.map (ρF : F_79 →+* Module.End ℚ V) = A' := by
  ext i j
  simp [A_free, ρF, gen', Matrix.map_apply]

theorem map_B_free : B_free.map (ρF : F_79 →+* Module.End ℚ V) = B' := by
  ext i j
  simp [B_free, ρF, gen', Matrix.map_apply]

theorem rel_map : ∀ ⦃x y : F_79⦄, Rel_79 x y →
    (ρF : F_79 →+* Module.End ℚ V) x = (ρF : F_79 →+* Module.End ℚ V) y := by
  rintro _ _ (⟨i, j⟩ | ⟨i, j⟩)
  · have h : ((A_free * B_free).map (ρF : F_79 →+* Module.End ℚ V)) i j =
        (1 : Matrix (Fin 2) (Fin 2) (Module.End ℚ V)) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, A'_mul_B']
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have h : ((B_free * A_free).map (ρF : F_79 →+* Module.End ℚ V)) i j =
        (1 : Matrix (Fin 3) (Fin 3) (Module.End ℚ V)) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, B'_mul_A']
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The twisted representation `ρ : R_79 → End_ℚ V`. -/
noncomputable def ρ : R_79 →+* Module.End ℚ V :=
  RingQuot.lift ⟨(ρF : F_79 →+* Module.End ℚ V), rel_map⟩

/-- The value of a generator in `R_79`. -/
noncomputable abbrev lv (g : G) : R_79 := cohnPres_79.φ (FreeAlgebra.ι ℤ g)

theorem ρ_lv (g : G) : ρ (lv g) = gen' g := by
  change ρ (π_79 (FreeAlgebra.ι ℤ g)) = _
  rw [ρ, π_79, RingQuot.lift_mkRingHom_apply]
  simp [ρF]

theorem A_79_eq (i : Fin 2) (j : Fin 3) : A_79 i j = lv (.inl (i, j)) := rfl
theorem B_79_eq (h : Fin 3) (l : Fin 2) : B_79 h l = lv (.inr (h, l)) := rfl

theorem gen'_a0 (j : Fin 3) : gen' (.inl (0, j)) = lmul (A_79 0 j) := by
  simp [gen', A', Gi, A0, Matrix.mul_apply, Fin.sum_univ_two]

theorem gen'_a1 (j : Fin 3) : gen' (.inl (1, j)) = -τ * lmul (A_79 0 j) + lmul (A_79 1 j) := by
  simp [gen', A', Gi, A0, Matrix.mul_apply, Fin.sum_univ_two]

theorem gen'_b0 (h : Fin 3) : gen' (.inr (h, 0)) = lmul (B_79 h 0) + lmul (B_79 h 1) * τ := by
  simp [gen', B', Gm, B0, Matrix.mul_apply, Fin.sum_univ_two]

theorem gen'_b1 (h : Fin 3) : gen' (.inr (h, 1)) = lmul (B_79 h 1) := by
  simp [gen', B', Gm, B0, Matrix.mul_apply, Fin.sum_univ_two]

/-- The twisting terms vanish for the letter `g` acting on `[x]`. -/
def Quiet (g : G) (x : R_79) : Prop :=
  (∀ j : Fin 3, g = .inl (1, j) → φZ (cohnPres_79.ev (A_79 0 j * x)) = 0) ∧
    (∀ h : Fin 3, g = .inr (h, 0) → φZ (cohnPres_79.ev x) = 0)

theorem ρ_letter (g : G) (x : R_79) (hq : Quiet g x) : ρ (lv g) (vec x) = vec (lv g * x) := by
  rw [ρ_lv]
  rcases g with ⟨i, j⟩ | ⟨h, l⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [gen'_a0, lmul_vec]
      rfl
    · rw [gen'_a1, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, lmul_vec,
        τ_vec, hq.1 j rfl, zero_smul, neg_zero, zero_add, lmul_vec]
      rfl
  · obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    · rw [gen'_b0, LinearMap.add_apply, mul_apply_eq_comp, τ_vec, hq.2 h rfl, zero_smul,
        map_zero, add_zero, lmul_vec]
      rfl
    · rw [gen'_b1, lmul_vec]
      rfl

theorem ρ_mon (x : R_79) : ∀ (w : List G),
    (∀ A g W', w = A ++ g :: W' → Quiet g (cohnPres_79.mon W' * x)) →
      ρ (cohnPres_79.mon w) (vec x) = vec (cohnPres_79.mon w * x)
  | [], _ => by rw [cohnPres_79.mon_nil, map_one, one_apply_eq_self, one_mul]
  | g :: w, hq => by
    rw [cohnPres_79.mon_cons, map_mul, mul_apply_eq_comp,
      ρ_mon x w (fun A g' W' h => hq (g :: A) g' W' (by rw [h]; rfl)),
      ρ_letter g _ (hq [] g w rfl), mul_assoc]

theorem quiet_of_not_twisted {g : G} (h1 : ∀ j, g ≠ .inl (1, j)) (h2 : ∀ h, g ≠ .inr (h, 0))
    (x : R_79) : Quiet g x :=
  ⟨fun j hj => absurd hj (h1 j), fun h hh => absurd hh (h2 h)⟩

theorem mem_X {k : ℕ} {g : G} (hg : g ∈ X k) : g = b11 ∨ g = a02 := by
  simp only [X, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil] at hg
  tauto

/-- `X_k` acts regularly. -/
theorem ρ_X (k : ℕ) (x : R_79) :
    ρ (cohnPres_79.mon (X k)) (vec x) = vec (cohnPres_79.mon (X k) * x) := by
  refine ρ_mon x _ fun A g W' h => quiet_of_not_twisted ?_ ?_ _
  · intro j hj
    have hg : g ∈ X k := h ▸ List.mem_append_right A List.mem_cons_self
    rcases mem_X hg with rfl | rfl <;> simp [b11, a02] at hj
  · intro h' hh
    have hg : g ∈ X k := h ▸ List.mem_append_right A List.mem_cons_self
    rcases mem_X hg with rfl | rfl <;> simp [b11, a02] at hh

/-- `b₂₁^{T}` acts regularly. -/
theorem ρ_M (k : ℕ) (x : R_79) :
    ρ (cohnPres_79.mon (M k)) (vec x) = vec (cohnPres_79.mon (M k) * x) := by
  refine ρ_mon x _ fun A g W' h => quiet_of_not_twisted ?_ ?_ _
  · intro j hj
    have hg : g ∈ M k := h ▸ List.mem_append_right A List.mem_cons_self
    unfold M at hg
    rw [List.eq_of_mem_replicate hg] at hj
    simp [b21] at hj
  · intro h' hh
    have hg : g ∈ M k := h ▸ List.mem_append_right A List.mem_cons_self
    unfold M at hg
    rw [List.eq_of_mem_replicate hg] at hh
    simp [b21] at hh

theorem cf_lv_mul (g : G) (y : R_79) : cf (lv g * y) = op g (cf y) := by
  rw [cf, cohnPres_79.ev_mul_eq, cohnPres_79.rep_φ, rho_ι, opN_coe]
  rfl

/-- The twisting terms vanish while `r_k` acts on `[X_k]`. -/
theorem quiet_enum (k : ℕ) {W : List G} (hW : W ∈ (cf (enum k)).support) (A : List G) (g : G)
    (W' : List G) (h : W = A ++ g :: W') : Quiet g (cohnPres_79.mon W' * cohnPres_79.mon (X k)) := by
  have hWi := irr_of_mem hW
  rw [h] at hWi
  have hW' : Irr W' := (irr_append_iff.1 hWi).2.1.tail
  have hlen : W'.length + 1 ≤ dg (enum k) := by
    have := length_le_dg hW
    rw [h] at this
    simp only [List.length_append, List.length_cons] at this
    omega
  have hT : T k = dg (enum k) + 1 := rfl
  rw [← cohnPres_79.mon_append]
  refine ⟨fun j _ => φZ_eq_zero fun Z hZ k' hk' => ?_, fun h' _ => φZ_eq_zero fun Z hZ k' hk' => ?_⟩
  · rw [A_79_eq, cf_lv_mul, cf_mon (irr_append_X hW' k), op_single, one_smul] at hZ
    cases W' with
    | nil =>
      rw [List.nil_append, X, actw_of_not_bad _ _ (fun h' hh' => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh'
        subst hh'
        exact not_bad_b11 _)] at hZ
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hZ)] at hk'
      rw [target, show (Sum.inl (0, j) :: b11 :: (List.replicate k a02 ++ [b11]) : List G) =
        [Sum.inl (0, j)] ++ X k from rfl] at hk'
      obtain ⟨rfl, h2⟩ := append_X_inj hk'
      have := congrArg List.length h2
      simp [M] at this
      omega
    | cons h0 t =>
      rw [List.cons_append] at hZ
      obtain ⟨pre, hpre, rfl⟩ := support_actw _ h0 (t ++ X k) hZ
      rw [target, ← List.append_assoc] at hk'
      obtain ⟨rfl, h2⟩ := append_X_inj hk'
      have := congrArg List.length h2
      simp only [List.length_append, List.length_cons, M, List.length_replicate] at this hlen
      omega
  · rw [cf_mon (irr_append_X hW' k)] at hZ
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hZ), target] at hk'
    obtain ⟨rfl, h2⟩ := append_X_inj hk'
    have := congrArg List.length h2
    simp only [List.length_append, List.length_cons, M, List.length_replicate] at this
    omega

/-- `r_k` acts regularly on `[X_k]`. -/
theorem ρ_enum (k : ℕ) :
    ρ (enum k) (vec (cohnPres_79.mon (X k))) = vec (enum k * cohnPres_79.mon (X k)) := by
  conv_lhs => rw [eq_sum (enum k)]
  conv_rhs => rw [eq_sum (enum k)]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_mul, vec_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_mul_assoc, vec_zsmul,
    ρ_mon _ W (fun A g W' h => quiet_enum k hW A g W' h)]

/-- `φ(a₀₁ b₂₁^{T_k} r_k X_k) = -1`. -/
theorem φ_main (k : ℕ) (hk : enum k ≠ 0) :
    φZ (cohnPres_79.ev (A_79 0 1 *
      (cohnPres_79.mon (M k) * (enum k * cohnPres_79.mon (X k))))) = -1 := by
  have e1 : A_79 0 1 * (cohnPres_79.mon (M k) * (enum k * cohnPres_79.mon (X k))) =
      cohnPres_79.mon (a01 :: M k) * enum k * cohnPres_79.mon (X k) := by
    rw [cohnPres_79.mon_cons, A_79_eq]
    simp only [mul_assoc]
    rfl
  have hirr : ∀ W ∈ (cf (enum k)).support, Irr (a01 :: M k ++ W ++ X k) := by
    intro W hW
    refine irr_append_X (irr_nbf_append (irr_cons (irr_replicate nbf_b21 _)
      fun h _ => nbf_a01 h) (getLast_cons_M nbf_a01 k) (irr_of_mem hW)) k
  rw [e1]
  change Finsupp.linearCombination ℤ c (cf _) = -1
  rw [cf_mon_mul_mul_mon _ _ _ hirr, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single (u k)]
  · rw [Function.comp_apply, show a01 :: M k ++ u k ++ X k = target k by simp [target],
      c_target, zsmul_eq_mul]
    have hca : (ca k : ℚ) ≠ 0 := by
      exact_mod_cast Finsupp.mem_support_iff.1 (u_mem k hk)
    change (ca k : ℚ) * -((ca k : ℚ))⁻¹ = -1
    rw [mul_neg, mul_inv_cancel₀ hca]
  · intro W _ hWu
    rw [Function.comp_apply, c_eq_zero, smul_zero]
    intro k' hk'
    rw [target] at hk'
    obtain ⟨rfl, h2⟩ := append_X_inj hk'
    apply hWu
    simpa using h2
  · intro h
    exact absurd (u_mem k hk) h

theorem ρ_e (k : ℕ) (hk : enum k ≠ 0) : ρ (e k) v0 = v0 := by
  rw [e, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, v0, ρ_X, mul_one,
    ρ_enum, cohnPres_79.mon_cons, map_mul, mul_apply_eq_comp, ρ_M, ρ_lv]
  change gen' (.inl (1, 1)) _ = _
  rw [gen'_a1, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, lmul_vec, τ_vec,
    lmul_vec, φ_main k hk]
  have he : A_79 1 1 * (cohnPres_79.mon (M k) * (enum k * cohnPres_79.mon (X k))) = e k := by
    rw [e, cohnPres_79.mon_cons, A_79_eq]
    simp only [mul_assoc]
    rfl
  rw [he, vec_e, add_zero, neg_smul, one_smul, neg_neg]
  rfl

end R_79.Prim

/-- **`RING_000079` is left primitive** (`PROP_000074`), via a conjugation-twisted module. -/
@[dart_ring_property]
theorem P_74_left_R_79 : P_74.left R_79 :=
  PrimitiveFixedVector.P_74_left_of_fixed R_79.Prim.ρ R_79.Prim.v0 R_79.Prim.v0_ne_zero
    fun r hr => by
      obtain ⟨k, rfl⟩ := R_79.Prim.enum_surjective r
      exact ⟨cohnPres_79.mon (R_79.Prim.a11 :: R_79.Prim.M k), cohnPres_79.mon (R_79.Prim.X k),
        R_79.Prim.ρ_e k hr⟩

end DartLean
