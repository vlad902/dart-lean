module

public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.Framework.StarChirality
public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraLengthGraded
public import DartLean.Slop.Rings.R_59.P_163
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section

namespace DartLean

/-! # `RING_000059` (Malcev's domain) is left and right primitive

**Criterion** (`P_74_left_of_fixed`).  If a ring `R` acts on `V` with a vector `v₀ ≠ 0` such that
every nonzero `r` has `s, t` with `(s r t) v₀ = v₀`, then `R` is left primitive: the annihilator
`L` of `v₀` is a proper left ideal, any maximal left ideal `M ⊇ L` has zero core (if `r R ⊆ M`
then `s r t ∈ M` and `1 - s r t ∈ L ⊆ M`), so `R ⧸ M` is faithful and simple
(`PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot`).

**The twisted regular module.**  Letters `a, b, c, d, x, y, u, v` are `0, …, 7`; normal words
avoid `by, dy, bv`, and a product of normal words is their concatenation unless the junction is
`(b or d)(y or v)` (`nf59_mul_of_safe`).  Enumerate `R ∖ 0` as `r₀, r₁, …`; let `u_k` be a
longest word of `r_k`, `T_k = |u_k| + 1`, `X_k = c xᵏ c` and
`e_k = a c^{T_k} r_k X_k ∈ R r_k R`.  Put `L₀ = Σ R e_k`, `target_k = c^{T_k} u_k X_k` and
`φ(z) = Σ_k z(target_k) / r_k(u_k)`.  On `V = R ⧸ L₀` every letter acts by left multiplication,
except `a`, which acts by `z ↦ a z + φ(z)·1`.
* *Relations*: `ax = by`, `au = bv` need `φ(xR) = φ(uR) = 0` — targets start with `c`.
* *`φ(L₀) = 0` and `1 ∉ L₀`*: a word of `L₀` is `p a c^{T_m} w X_m`; equal to `target_k` it would
  force `m = k` (the `X`-suffix) and `a c^{T_k}` inside `u_k`, too long.
* *`e_k · [1] = [1]`*: `X_k` and `c^{T_k}` act regularly; while `r_k` acts, each `a` meets a vector
  `s X_k` with `|s| < T_k`, never a target; the final `a` contributes `φ(c^{T_k} r_k X_k) = 1`, and
  the regular part `e_k` lies in `L₀`.

The right side follows from the involution (`R_59.Inv.starRing`). -/

namespace R_59.Prim

open MonoidAlgebra (single single_mul_single coeff_single support_coeff_mul_subset one_def
  coeff_add coeff_smul sum_coeff_single smul_single)

/-! ### The criterion -/

/-- **A fixed vector of `R r R` for every `r ≠ 0` makes `R` left primitive.** -/
theorem P_74_left_of_fixed {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : R →+* Module.End ℚ V) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (h : ∀ r : R, r ≠ 0 → ∃ s t : R, ρ (s * r * t) v₀ = v₀) : P_74.left R := by
  let L : Ideal R :=
    { carrier := {r | ρ r v₀ = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at hx hy ⊢
        rw [hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_apply_eq_comp] at hx ⊢
        rw [hx, map_zero] }
  have hL : L ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ L := htop ▸ Submodule.mem_top
    exact hv₀ (by simpa [L] using h1)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hM fun r hr => ?_
  obtain ⟨s, t, hst⟩ := h r hr
  refine ⟨t, fun hrt => hM.ne_top ?_⟩
  have h1 : s * (r * t) ∈ M := M.mul_mem_left s hrt
  have h2 : 1 - s * r * t ∈ M := hLM (show ρ (1 - s * r * t) v₀ = 0 by
    rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, hst, sub_self])
  rw [Ideal.eq_top_iff_one]
  have := M.add_mem h2 h1
  rwa [← mul_assoc, sub_add_cancel] at this

/-! ### Words and normal forms -/

/-- `R_59` as a monoid algebra. -/
abbrev A := MonoidAlgebra ℚ M_59

/-- The element of `M_59` spelled by a list of letters. -/
def wd (l : List (Fin 8)) : M_59 := PresentedMonoid.mk Rel59 (FreeMonoid.ofList l)

theorem wd_nil : wd [] = 1 := rfl

theorem wd_cons (i : Fin 8) (l : List (Fin 8)) : wd (i :: l) = m59 i * wd l := by
  rw [wd, FreeMonoid.ofList_cons, map_mul]
  rfl

theorem nf59_wd {l : List (Fin 8)} (h : R_59.Normal l) : nf59 (wd l) = l := by
  rw [wd, nf59_mk, FreeMonoid.toList_ofList, R_59.nf_eq_self h]

theorem wd_nf59 (m : M_59) : wd (nf59 m) = m :=
  PresentedMonoid.inductionOn (δ := fun m => wd (nf59 m) = m) m fun w => by
    rw [nf59_mk]
    exact mk59_nf w

theorem fixP_of_left (i j : Fin 8) (h : i ≠ 1 ∧ i ≠ 3) : R_59.fixP i j = (i, j) := by
  revert h; revert i j; decide

theorem fixP_of_right (i j : Fin 8) (h : j ≠ 5 ∧ j ≠ 7) : R_59.fixP i j = (i, j) := by
  revert h; revert i j; decide

theorem normal_of_mem {l : List (Fin 8)} (h : ∀ i ∈ l, i ≠ 1 ∧ i ≠ 3) : R_59.Normal l := by
  induction l with
  | nil => exact List.isChain_nil
  | cons i l ih =>
    cases l with
    | nil => exact List.isChain_singleton i
    | cons j l =>
      exact List.isChain_cons_cons.mpr ⟨fixP_of_left i j (h i (by simp)),
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- A product of normal words is their concatenation when the junction is safe. -/
theorem nf59_mul_of_safe {m n : M_59}
    (h : ∀ i ∈ (nf59 m).getLast?, ∀ j ∈ (nf59 n).head?, R_59.fixP i j = (i, j)) :
    nf59 (m * n) = nf59 m ++ nf59 n := by
  rw [nf59_mul]
  exact R_59.mulN_eq_append (List.isChain_append.mpr ⟨normal_nf59 m, normal_nf59 n, h⟩)

theorem nf59_mul_of_last {m n : M_59} (h : ∀ i ∈ (nf59 m).getLast?, i ≠ 1 ∧ i ≠ 3) :
    nf59 (m * n) = nf59 m ++ nf59 n :=
  nf59_mul_of_safe fun i hi j _ => fixP_of_left i j (h i hi)

theorem nf59_mul_of_head {m n : M_59} (h : ∀ j ∈ (nf59 n).head?, j ≠ 5 ∧ j ≠ 7) :
    nf59 (m * n) = nf59 m ++ nf59 n :=
  nf59_mul_of_safe fun i _ j hj => fixP_of_right i j (h j hj)

theorem nf59_m59 (i : Fin 8) : nf59 (m59 i) = [i] := rfl

theorem head_nf59_m59_mul (i : Fin 8) (hi : i ≠ 1 ∧ i ≠ 3) (w : M_59) :
    (nf59 (m59 i * w)).head? = some i := by
  rw [nf59_mul_of_last (by rw [nf59_m59]; simpa using hi), nf59_m59]
  rfl

/-- `c xᵏ c`. -/
def Xl (k : ℕ) : List (Fin 8) := 2 :: (List.replicate k 4 ++ [2])

/-- `cⁿ`. -/
def Cl (n : ℕ) : List (Fin 8) := List.replicate n 2

theorem normal_Xl (k : ℕ) : R_59.Normal (Xl k) := by
  refine normal_of_mem fun i hi => ?_
  have : i = 2 ∨ i = 4 := by simp [Xl] at hi; tauto
  rcases this with rfl | rfl <;> decide

theorem normal_Cl (n : ℕ) : R_59.Normal (Cl n) := by
  refine normal_of_mem fun i hi => ?_
  rw [Cl, List.mem_replicate] at hi
  rw [hi.2]; decide

theorem Xl_ne_nil (k : ℕ) : Xl k ≠ [] := List.cons_ne_nil _ _

theorem head_Xl (k : ℕ) : (Xl k).head? = some 2 := rfl

theorem replicate_four_append {k k' : ℕ} {L L' : List (Fin 8)}
    (h : List.replicate k 4 ++ 2 :: L = List.replicate k' 4 ++ 2 :: L') : k = k' ∧ L = L' := by
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => simpa using h
    | succ k' => simp [List.replicate_succ] at h
  | succ k ih =>
    cases k' with
    | zero => simp [List.replicate_succ] at h
    | succ k' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by rw [h1], h2⟩

/-- The suffix `c xᵏ c` determines `k` and the prefix. -/
theorem Xl_suffix {l l' : List (Fin 8)} {k k' : ℕ} (h : l ++ Xl k = l' ++ Xl k') :
    k = k' ∧ l = l' := by
  have hr := congrArg List.reverse h
  simp only [Xl, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append, List.cons.injEq, true_and] at hr
  obtain ⟨h1, h2⟩ := replicate_four_append hr
  exact ⟨h1, List.reverse_injective h2⟩

/-! ### The enumeration and the twisting data -/

instance : Countable A := R_59_countable

theorem exists_enum : ∃ f : ℕ → {z : A // z ≠ 0}, Function.Surjective f := by
  have : Nonempty {z : A // z ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  exact exists_surjective_nat _

/-- An enumeration of the nonzero elements of `R_59`. -/
noncomputable def r (k : ℕ) : A := (Classical.choose exists_enum k).val

theorem r_ne_zero (k : ℕ) : r k ≠ 0 := (Classical.choose exists_enum k).property

theorem exists_r {z : A} (hz : z ≠ 0) : ∃ k, r k = z := by
  obtain ⟨k, hk⟩ := Classical.choose_spec exists_enum ⟨z, hz⟩
  exact ⟨k, congrArg Subtype.val hk⟩

theorem exists_u (k : ℕ) : ∃ w ∈ (r k).coeff.support, ∀ w' ∈ (r k).coeff.support,
    (nf59 w').length ≤ (nf59 w).length :=
  Finset.exists_max_image _ _ (MonoidAlgebraLength.support_nonempty (r_ne_zero k))

/-- A longest word of `r k`. -/
noncomputable def u (k : ℕ) : M_59 := Classical.choose (exists_u k)

theorem u_mem (k : ℕ) : u k ∈ (r k).coeff.support := (Classical.choose_spec (exists_u k)).1

theorem le_u (k : ℕ) {w : M_59} (hw : w ∈ (r k).coeff.support) :
    (nf59 w).length ≤ (nf59 (u k)).length :=
  (Classical.choose_spec (exists_u k)).2 w hw

/-- The padding length. -/
noncomputable def T (k : ℕ) : ℕ := (nf59 (u k)).length + 1

/-- `c xᵏ c ∈ M_59`. -/
def Xw (k : ℕ) : M_59 := wd (Xl k)

/-- `cⁿ ∈ M_59`. -/
def Cw (n : ℕ) : M_59 := wd (Cl n)

theorem nf59_Xw (k : ℕ) : nf59 (Xw k) = Xl k := nf59_wd (normal_Xl k)

theorem nf59_Cw (n : ℕ) : nf59 (Cw n) = Cl n := nf59_wd (normal_Cl n)

theorem last_Cl {n : ℕ} : ∀ i ∈ (Cl n).getLast?, i ≠ 1 ∧ i ≠ 3 := by
  intro i hi
  have := List.mem_of_getLast? hi
  rw [Cl, List.mem_replicate] at this
  rw [this.2]; decide

/-- `cⁿ · w · c xᵏ c` is a concatenation. -/
theorem nf59_C_mul_mul_X (n k : ℕ) (w : M_59) :
    nf59 (Cw n * w * Xw k) = (Cl n ++ nf59 w) ++ Xl k := by
  rw [nf59_mul_of_head (by rw [nf59_Xw, head_Xl]; simp), nf59_Xw,
    nf59_mul_of_last (by rw [nf59_Cw]; exact last_Cl), nf59_Cw]

/-- The target words `c^{T_k} u_k c xᵏ c`. -/
noncomputable def target (k : ℕ) : M_59 := Cw (T k) * u k * Xw k

theorem nf59_target (k : ℕ) : nf59 (target k) = (Cl (T k) ++ nf59 (u k)) ++ Xl k :=
  nf59_C_mul_mul_X _ _ _

theorem target_injective : Function.Injective target := fun j k h => by
  have := congrArg nf59 h
  rw [nf59_target, nf59_target] at this
  exact (Xl_suffix this).1

theorem head_target (k : ℕ) : (nf59 (target k)).head? = some 2 := by
  rw [nf59_target, T, Cl, List.replicate_succ]
  rfl

/-- A word `s · X_k` with `|s| < T_k` is never a target. -/
theorem ne_target_of_short {m : M_59} {s : List (Fin 8)} {k : ℕ}
    (hm : nf59 m = s ++ Xl k) (hs : s.length < T k) (j : ℕ) : target j ≠ m := by
  intro h
  rw [← h, nf59_target] at hm
  obtain ⟨rfl, h2⟩ := Xl_suffix hm
  have := congrArg List.length h2
  simp only [Cl, List.length_append, List.length_replicate] at this
  omega

/-- The coefficient of `u_k` in `r_k`. -/
noncomputable def κ (k : ℕ) : ℚ := (r k).coeff (u k)

theorem κ_ne_zero (k : ℕ) : κ k ≠ 0 := Finsupp.mem_support_iff.mp (u_mem k)

open Classical in
/-- `ψ(target_k) = 1 / κ_k`, and `ψ = 0` off the targets. -/
noncomputable def ψ (w : M_59) : ℚ :=
  if h : ∃ k, target k = w then (κ (Classical.choose h))⁻¹ else 0

theorem ψ_target (k : ℕ) : ψ (target k) = (κ k)⁻¹ := by
  have h : ∃ j, target j = target k := ⟨k, rfl⟩
  rw [ψ, dite_eq_left h, target_injective (Classical.choose_spec h)]

theorem ψ_eq_zero {w : M_59} (h : ∀ k, target k ≠ w) : ψ w = 0 := by
  rw [ψ, dite_eq_right]
  rintro ⟨k, hk⟩
  exact h k hk

theorem ψ_eq_zero_of_head {w : M_59} (h : (nf59 w).head? ≠ some 2) : ψ w = 0 :=
  ψ_eq_zero fun k hk => h (by rw [← hk, head_target])

/-- The twisting functional. -/
noncomputable def φ : A →ₗ[ℚ] ℚ where
  toFun z := Finsupp.linearCombination ℚ ψ z.coeff
  map_add' x y := by rw [coeff_add, map_add]
  map_smul' c x := by rw [coeff_smul, map_smul]; rfl

theorem φ_single (m : M_59) (c : ℚ) : φ (single m c) = c * ψ m := by
  change Finsupp.linearCombination ℚ ψ (single m c).coeff = _
  rw [coeff_single, Finsupp.linearCombination_single, smul_eq_mul]

theorem φ_eq_zero {z : A} (h : ∀ w ∈ z.coeff.support, ψ w = 0) : φ z = 0 := by
  change Finsupp.linearCombination ℚ ψ z.coeff = 0
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun w hw => by rw [h w hw, smul_zero]

/-- The generator `gᵢ ∈ A`. -/
noncomputable def g (i : Fin 8) : A := single (m59 i) 1

/-- `φ` kills `xR` and `uR`. -/
theorem φ_g_mul (i : Fin 8) (hi : i ≠ 1 ∧ i ≠ 3) (hi2 : i ≠ 2) (z : A) : φ (g i * z) = 0 := by
  classical
  refine φ_eq_zero fun w hw => ψ_eq_zero_of_head ?_
  obtain ⟨p, hp, q, -, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hw)
  rw [g, coeff_single] at hp
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hp), head_nf59_m59_mul i hi]
  simpa using hi2

/-! ### The left ideal `L₀` -/

/-- `e_k = a c^{T_k} r_k X_k`. -/
noncomputable def e (k : ℕ) : A := single (m59 0 * Cw (T k)) 1 * r k * single (Xw k) 1

/-- `L₀ = Σ R e_k`. -/
noncomputable def L0 : Submodule A A := Submodule.span A (Set.range e)

/-- Words occurring in `L₀`: no target, not `1`. -/
def Good (w : M_59) : Prop := (∀ k, target k ≠ w) ∧ w ≠ 1

theorem good_word (p : M_59) (k : ℕ) (w : M_59) : Good (p * (m59 0 * Cw (T k)) * w * Xw k) := by
  set P := nf59 p
  set W := nf59 w
  have h1 : nf59 (m59 0 * Cw (T k)) = 0 :: Cl (T k) := by
    rw [nf59_mul_of_last (by rw [nf59_m59]; simp), nf59_m59, nf59_Cw]; rfl
  have h2 : nf59 (p * (m59 0 * Cw (T k))) = P ++ 0 :: Cl (T k) := by
    rw [nf59_mul_of_head (by rw [h1]; simp), h1]
  have h3 : nf59 (p * (m59 0 * Cw (T k)) * w) = (P ++ 0 :: Cl (T k)) ++ W := by
    refine (nf59_mul_of_last fun i hi => ?_).trans (by rw [h2])
    rw [h2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hi
    have := List.mem_of_getLast? hi
    simp only [Cl, List.mem_cons, List.mem_replicate] at this
    rcases this with rfl | ⟨-, rfl⟩ <;> decide
  have h4 : nf59 (p * (m59 0 * Cw (T k)) * w * Xw k) = ((P ++ 0 :: Cl (T k)) ++ W) ++ Xl k := by
    rw [nf59_mul_of_head (by rw [nf59_Xw, head_Xl]; simp), h3, nf59_Xw]
  refine ⟨fun j hj => ?_, fun h1' => ?_⟩
  · have hj' := congrArg nf59 hj
    rw [h4, nf59_target] at hj'
    obtain ⟨rfl, h5⟩ := Xl_suffix hj'
    -- `h5 : Cl (T j) ++ U_j = (P ++ 0 :: Cl (T j)) ++ W`
    have hlen := congrArg List.length h5
    simp only [Cl, List.length_append, List.length_cons, List.length_replicate] at hlen
    have hT : T j = (nf59 (u j)).length + 1 := rfl
    by_cases hP : P.length < T j
    · have hidx := congrArg (fun l : List (Fin 8) => l[P.length]?) h5
      simp only [Cl, List.append_assoc] at hidx
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        ite_eq_left hP, List.getElem?_append_right le_rfl, Nat.sub_self] at hidx
      simp at hidx
    · omega
  · have := congrArg nf59 h1'
    rw [h4, nf59_one] at this
    simp at this

theorem good_of_mem_mul_e (f : A) (k : ℕ) {w : M_59} (hw : w ∈ (f * e k).coeff.support) :
    Good w := by
  classical
  rw [e, ← mul_assoc, ← mul_assoc] at hw
  obtain ⟨q, hq, x, hx, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hw)
  rw [coeff_single] at hx
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
  obtain ⟨q', hq', w', hw', rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hq)
  obtain ⟨p, -, y, hy, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hq')
  rw [coeff_single] at hy
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
  exact good_word p k w'

theorem good_of_mem_L0 {z : A} (hz : z ∈ L0) : ∀ w ∈ z.coeff.support, Good w := by
  classical
  suffices H : ∀ f : A, ∀ w ∈ (f * z).coeff.support, Good w by simpa using H 1
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact fun f w hw => good_of_mem_mul_e f k hw
  | zero => intro f w hw; simp at hw
  | add x y _ _ hx hy =>
    intro f w hw
    rw [mul_add, coeff_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    exacts [hx f w h, hy f w h]
  | smul c x _ hx =>
    intro f w hw
    rw [smul_eq_mul, ← mul_assoc] at hw
    exact hx _ w hw

theorem φ_L0 {z : A} (hz : z ∈ L0) : φ z = 0 :=
  φ_eq_zero fun w hw => ψ_eq_zero (good_of_mem_L0 hz w hw).1

theorem one_notMem_L0 : (1 : A) ∉ L0 := by
  intro h
  have h1 : (1 : M_59) ∈ (1 : A).coeff.support := by
    rw [one_def, coeff_single]; simp
  exact (good_of_mem_L0 h 1 h1).2 rfl

/-! ### The twisted module `V = R ⧸ L₀` -/

/-- `L₀` as a `ℚ`-subspace. -/
noncomputable def L0q : Submodule ℚ A := L0.restrictScalars ℚ

/-- The module. -/
abbrev V := A ⧸ L0q

/-- The twisted action of `a`: `z ↦ a z + φ(z)·1`. -/
noncomputable def tw : A →ₗ[ℚ] A := LinearMap.mulLeft ℚ (g 0) + LinearMap.smulRight φ (1 : A)

/-- The action of a letter on `A`. -/
noncomputable def opL (i : Fin 8) : A →ₗ[ℚ] A := if i = 0 then tw else LinearMap.mulLeft ℚ (g i)

theorem opL_apply (i : Fin 8) (z : A) :
    opL i z = g i * z + (if i = 0 then φ z else 0) • (1 : A) := by
  by_cases hi : i = 0
  · subst hi; simp [opL, tw]
  · simp [opL, hi]

theorem opL_le (i : Fin 8) : L0q ≤ L0q.comap (opL i) := by
  intro z hz
  rw [L0q, Submodule.restrictScalars_mem] at hz
  rw [Submodule.mem_comap, L0q, Submodule.restrictScalars_mem, opL_apply, φ_L0 hz,
    ite_self, zero_smul, add_zero]
  exact L0.smul_mem (g i) hz

/-- The operator of a letter on `V`. -/
noncomputable def Λ (i : Fin 8) : Module.End ℚ V := L0q.mapQ L0q (opL i) (opL_le i)

theorem Λ_mk (i : Fin 8) (z : A) : Λ i (L0q.mkQ z) = L0q.mkQ (opL i z) := rfl

theorem g_mul_g {i j i' j' : Fin 8} (h : m59 i * m59 j = m59 i' * m59 j') :
    g i * g j = g i' * g j' := by
  rw [g, g, g, g, single_mul_single, single_mul_single, h]

theorem Λ_rel {i j i' j' : Fin 8} (h : m59 i * m59 j = m59 i' * m59 j') (hj : φ ∘ₗ opL j = 0)
    (hj' : i' ≠ 0) (hj'' : j' ≠ 0) (hjj : j ≠ 0) : Λ i * Λ j = Λ i' * Λ j' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mul_apply_eq_comp]
  change Λ i (Λ j (L0q.mkQ z)) = Λ i' (Λ j' (L0q.mkQ z))
  rw [Λ_mk, Λ_mk, Λ_mk, Λ_mk, opL_apply i, opL_apply j, opL_apply i', opL_apply j',
    ite_eq_right hjj, ite_eq_right hj', ite_eq_right hj'']
  have hφ : φ (opL j z) = 0 := LinearMap.congr_fun hj z
  rw [opL_apply j, ite_eq_right hjj, zero_smul, add_zero] at hφ
  simp only [zero_smul, add_zero, hφ, ite_self, ← mul_assoc, g_mul_g h]

theorem φ_comp_opL (j : Fin 8) (hj : j = 4 ∨ j = 6) : φ ∘ₗ opL j = 0 := by
  refine LinearMap.ext fun z => ?_
  have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
  rw [LinearMap.comp_apply, opL_apply, ite_eq_right hj0, zero_smul, add_zero, LinearMap.zero_apply]
  exact φ_g_mul j (by rcases hj with rfl | rfl <;> decide) (by rcases hj with rfl | rfl <;> decide) z

theorem rel (p q : FreeMonoid (Fin 8)) (h : Rel59 p q) :
    FreeMonoid.lift Λ p = FreeMonoid.lift Λ q := by
  cases h <;> simp only [g59, map_mul, FreeMonoid.lift_eval_of]
  · exact Λ_rel m59_ax_by (φ_comp_opL 4 (Or.inl rfl)) (by decide) (by decide) (by decide)
  · exact Λ_rel m59_cx_dy (φ_comp_opL 4 (Or.inl rfl)) (by decide) (by decide) (by decide)
  · exact Λ_rel m59_au_bv (φ_comp_opL 6 (Or.inr rfl)) (by decide) (by decide) (by decide)

/-- `M_59` acting on `V`. -/
noncomputable def ρM : M_59 →* Module.End ℚ V := PresentedMonoid.lift Λ rel

/-- `R_59` acting on `V`. -/
noncomputable def ρ : A →ₐ[ℚ] Module.End ℚ V := MonoidAlgebra.lift ℚ (Module.End ℚ V) M_59 ρM

theorem ρM_m59 (i : Fin 8) : ρM (m59 i) = Λ i := rfl

theorem ρM_wd_cons (i : Fin 8) (l : List (Fin 8)) : ρM (wd (i :: l)) = Λ i * ρM (wd l) := by
  rw [wd_cons, map_mul, ρM_m59]

/-- A word acts regularly as long as each `a` meets a vector killed by `φ`. -/
theorem ρM_wd_mk (l : List (Fin 8)) (z : A)
    (h : ∀ j (hj : j < l.length), l.get ⟨j, hj⟩ = 0 →
      φ (single (wd (l.drop (j + 1))) 1 * z) = 0) :
    ρM (wd l) (L0q.mkQ z) = L0q.mkQ (single (wd l) 1 * z) := by
  induction l with
  | nil => rw [wd_nil, map_one, one_apply_eq_self, ← one_def, one_mul]
  | cons i l ih =>
    rw [ρM_wd_cons, mul_apply_eq_comp,
      ih fun j hj hl => h (j + 1) (by simp; omega) (by simpa using hl), Λ_mk, opL_apply]
    have htw : (if i = 0 then φ (single (wd l) 1 * z) else 0) = 0 := by
      split_ifs with hi
      · exact h 0 (by simp) (by simpa using hi)
      · rfl
    rw [htw, zero_smul, add_zero, wd_cons, g, ← mul_assoc, single_mul_single, one_mul]

theorem ρM_wd_mk_of_notMem (l : List (Fin 8)) (hl : (0 : Fin 8) ∉ l) (z : A) :
    ρM (wd l) (L0q.mkQ z) = L0q.mkQ (single (wd l) 1 * z) :=
  ρM_wd_mk l z fun j hj h0 => absurd (h0 ▸ List.get_mem l ⟨j, hj⟩) hl

theorem ρ_single (m : M_59) : ρ (single m 1) = ρM m := by
  rw [ρ, MonoidAlgebra.lift_single, one_smul]

/-- Extending word-by-word regularity linearly. -/
theorem ρ_mk (z y : A) (h : ∀ w ∈ z.coeff.support, ρM w (L0q.mkQ y) = L0q.mkQ (single w 1 * y)) :
    ρ z (L0q.mkQ y) = L0q.mkQ (z * y) := by
  conv_rhs => rw [← sum_coeff_single z]
  rw [ρ, MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [LinearMap.smul_apply, h w hw, ← map_smul, ← smul_mul_assoc, smul_single, smul_eq_mul,
    mul_one]

/-! ### `e_k` fixes `[1]` -/

theorem notMem_Xl (k : ℕ) : (0 : Fin 8) ∉ Xl k := by
  simp only [Xl, List.mem_cons, List.mem_append, List.mem_replicate, not_or]
  refine ⟨by decide, fun h => by simp at h, by decide⟩

theorem notMem_Cl (n : ℕ) : (0 : Fin 8) ∉ Cl n := by
  rw [Cl, List.mem_replicate]; simp

theorem φ_C_r_X (k : ℕ) : φ (single (Cw (T k)) 1 * (r k * single (Xw k) 1)) = 1 := by
  classical
  have hexp : single (Cw (T k)) 1 * (r k * single (Xw k) 1) =
      ∑ w ∈ (r k).coeff.support, single (Cw (T k) * w * Xw k) ((r k).coeff w) := by
    conv_lhs => rw [← sum_coeff_single (r k)]
    rw [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [single_mul_single, one_mul, mul_one, mul_assoc]
  rw [hexp, map_sum]
  simp only [φ_single]
  rw [Finset.sum_eq_single (u k)]
  · change (r k).coeff (u k) * ψ (target k) = 1
    rw [ψ_target]
    exact mul_inv_cancel₀ (κ_ne_zero k)
  · intro w _ hwu
    rw [ψ_eq_zero, mul_zero]
    intro j hj
    have := congrArg nf59 hj
    rw [nf59_target, nf59_C_mul_mul_X] at this
    obtain ⟨rfl, h2⟩ := Xl_suffix this
    exact hwu (nf59_injective (List.append_cancel_left h2)).symm
  · intro h; exact absurd (u_mem k) h

theorem ρ_r_mk (k : ℕ) :
    ρ (r k) (L0q.mkQ (single (Xw k) 1)) = L0q.mkQ (r k * single (Xw k) 1) := by
  refine ρ_mk _ _ fun w hw => ?_
  conv_lhs => rw [← wd_nf59 w]
  conv_rhs => rw [← wd_nf59 w]
  refine ρM_wd_mk _ _ fun j hj _ => ?_
  set s := (nf59 w).drop (j + 1)
  have hs : R_59.Normal s := (normal_nf59 w).drop _
  rw [single_mul_single, one_mul, φ_single, one_mul]
  refine ψ_eq_zero (ne_target_of_short (s := s) (k := k) ?_ ?_)
  · rw [nf59_mul_of_head (by rw [nf59_Xw, head_Xl]; simp), nf59_wd hs, nf59_Xw]
  · have := le_u k hw
    simp only [s, List.length_drop, T]
    omega

theorem ρ_e_mk_one (k : ℕ) : ρ (e k) (L0q.mkQ 1) = L0q.mkQ 1 := by
  have hX : ρ (single (Xw k) 1) (L0q.mkQ 1) = L0q.mkQ (single (Xw k) 1) := by
    rw [ρ_single, Xw, ρM_wd_mk_of_notMem _ (notMem_Xl k), mul_one]
  have hC : ∀ y : A, ρ (single (Cw (T k)) 1) (L0q.mkQ y) = L0q.mkQ (single (Cw (T k)) 1 * y) :=
    fun y => by rw [ρ_single, Cw, ρM_wd_mk_of_notMem _ (notMem_Cl _)]
  have hsplit : (single (m59 0 * Cw (T k)) 1 : A) = g 0 * single (Cw (T k)) 1 := by
    rw [g, single_mul_single, one_mul]
  rw [e, hsplit, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, hX, ρ_r_mk, hC, g, ρ_single, ρM_m59, Λ_mk, opL_apply, ite_eq_left rfl,
    φ_C_r_X, one_smul, map_add]
  have hmem : g 0 * (single (Cw (T k)) 1 * (r k * single (Xw k) 1)) ∈ L0q := by
    rw [L0q, Submodule.restrictScalars_mem]
    have : g 0 * (single (Cw (T k)) 1 * (r k * single (Xw k) 1)) = e k := by
      rw [e, hsplit]; simp only [mul_assoc]
    rw [this]
    exact Submodule.subset_span ⟨k, rfl⟩
  rw [Submodule.mkQ_apply _ (g 0 * _), (Submodule.Quotient.mk_eq_zero _).mpr hmem, zero_add]

/-- **`R_59` is left primitive.** -/
theorem P_74_left : P_74.left A := by
  refine P_74_left_of_fixed ρ.toRingHom (L0q.mkQ 1) ?_ fun z hz => ?_
  · intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, L0q,
      Submodule.restrictScalars_mem] at h
    exact one_notMem_L0 h
  · obtain ⟨k, rfl⟩ := exists_r hz
    refine ⟨single (m59 0 * Cw (T k)) 1, single (Xw k) 1, ?_⟩
    exact ρ_e_mk_one k

end R_59.Prim

/-- **`RING_000059` is left primitive** (`PROP_000074`): a twisted regular module
(`R_59.Prim`). -/
@[dart_ring_property]
theorem P_74_left_R_59 : P_74.left R_59 := R_59.Prim.P_74_left

/-- **`RING_000059` is right primitive** (`PROP_000074`), via the involution. -/
@[dart_ring_property]
theorem P_74_right_R_59 : P_74.right R_59 :=
  RingProperty.right_of_starRing R_59.Inv.starRing P_74_left_R_59

end DartLean
