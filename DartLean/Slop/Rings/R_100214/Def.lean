module

public import DartLean.Slop.Rings.R_100214.LocalizationSocleFree
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

/-! # A socle-free ring whose completion along an idempotent ideal has a 2-dimensional socle

`D = K[ℚ≥0]` (monomials `t^q`, `q ∈ ℚ≥0`) is a domain whose augmentation ideal
`J = ker (t^q ↦ [q = 0])` is idempotent (`t^q = t^{q/2} · t^{q/2}`).  The trivial extension
`R = D ⋉ D²` has **no simple ideals** (multiplication by `t` never generates back), so it is
simple-injective (`P_107`) vacuously.  The ideal `J ⋉ J²` is the kernel of the surjection
`R → K ⋉ K²` induced by the augmentation and is idempotent, so the completion of `R` along it is
`K ⋉ K²` (`not_MP_13_of_surjective_ker_mul_self`): local with `𝔪² = 0` and two-dimensional socle,
hence not simple-injective (`not_P_107_left_of_socle_pair`).

This refutes `MP_13 P_107`.  The completion *creates* the socle: the ideal is not finitely
generated (no idempotent ideal of a domain other than `0`, `1` is). -/

noncomputable section

namespace DartLean

namespace R_100214.IdealizationIdem

open AddMonoidAlgebra TrivSqZeroExt

universe u

variable (K : Type u) [Field K]

/-- `D = K[ℚ≥0]`. -/
abbrev D : Type u := AddMonoidAlgebra K ℚ≥0

/-- `R = D ⋉ D²`. -/
abbrev R : Type u := TrivSqZeroExt (D K) (D K × D K)

/-- `L = K ⋉ K²`. -/
abbrev L : Type u := TrivSqZeroExt K (K × K)

/-- `t^q ↦ [q = 0]`. -/
def εF : Multiplicative ℚ≥0 →* K where
  toFun m := if Multiplicative.toAdd m = 0 then 1 else 0
  map_one' := by simp
  map_mul' m m' := by
    simp only [toAdd_mul, add_eq_zero]
    by_cases h : Multiplicative.toAdd m = 0 <;> by_cases h' : Multiplicative.toAdd m' = 0 <;>
      simp [h, h']

/-- The augmentation `ε : K[ℚ≥0] → K`. -/
def ε : D K →ₐ[K] K := lift K K ℚ≥0 (εF K)

variable {K}

theorem ε_single (q : ℚ≥0) (c : K) : ε K (single q c) = if q = 0 then c else 0 := by
  rw [ε, lift_single]
  by_cases hq : q = 0 <;> simp [εF, hq]

/-- A monomial of positive degree is a product of two monomials of positive degree. -/
theorem single_eq_mul (q : ℚ≥0) (c : K) :
    single q c = single (q / 2) (1 : K) * single (q / 2) c := by
  rw [single_mul_single, add_halves, one_mul]

variable (K)

/-- The comparison map `R → L`, the augmentation on every component. -/
def Φ : R K →+* L K where
  toFun x := inl (ε K x.fst) + inr (ε K x.snd.1, ε K x.snd.2)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [snd_mul, fst_mul, Prod.smul_fst, Prod.smul_snd, map_mul, map_add] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem Φ_surjective : Function.Surjective (Φ K) := by
  intro z
  refine ⟨inl (single 0 z.fst) + inr (single 0 z.snd.1, single 0 z.snd.2), ?_⟩
  ext <;> simp [Φ, ε_single]

variable {K}

theorem mem_ker_Φ {x : R K} :
    x ∈ RingHom.ker (Φ K) ↔ ε K x.fst = 0 ∧ ε K x.snd.1 = 0 ∧ ε K x.snd.2 = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Φ] using congrArg TrivSqZeroExt.fst h
    · simpa [Φ] using congrArg (fun z : L K => z.snd.1) h
    · simpa [Φ] using congrArg (fun z : L K => z.snd.2) h
  · rintro ⟨h1, h2, h3⟩
    ext <;> simp [Φ, h1, h2, h3]

/-- Every `g - ε(g)` is, in each of the three slots, a sum of products of kernel elements. -/
theorem mem_ker_sq (F : D K →+ R K) (hF : ∀ q c, q ≠ 0 →
      F (single q c) ∈ RingHom.ker (Φ K) * RingHom.ker (Φ K)) (g : D K) :
    F (g - single 0 (ε K g)) ∈ RingHom.ker (Φ K) * RingHom.ker (Φ K) := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have : f + g - single 0 (ε K (f + g)) =
        (f - single 0 (ε K f)) + (g - single 0 (ε K g)) := by
      rw [map_add, single_add]; abel
    rw [this, map_add]
    exact Ideal.add_mem _ hf hg
  | single q c =>
    by_cases hq : q = 0
    · subst hq; simp [ε_single]
    · simpa [ε_single, hq] using hF q c hq

/-- **The kernel is idempotent.** -/
theorem ker_mul_self : RingHom.ker (Φ K) * RingHom.ker (Φ K) = RingHom.ker (Φ K) := by
  refine le_antisymm Ideal.mul_le_left fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := mem_ker_Φ.mp hx
  have hdec : x = inl x.fst + inr (x.snd.1, 0) + inr (0, x.snd.2) := by ext <;> simp
  have hmono : ∀ q : ℚ≥0, q ≠ 0 → inl (single (q / 2) (1 : K)) ∈ RingHom.ker (Φ K) := by
    intro q hq
    refine mem_ker_Φ.mpr ⟨?_, ?_, ?_⟩ <;> simp [ε_single, hq]
  -- slot `fst`
  have hA : inl x.fst ∈ RingHom.ker (Φ K) * RingHom.ker (Φ K) := by
    have := mem_ker_sq (inlHom (D K) (D K × D K)).toAddMonoidHom (fun q c hq => by
      change inl (single q c) ∈ _
      rw [single_eq_mul, ← inl_mul_inl]
      refine Ideal.mul_mem_mul (hmono q hq) (mem_ker_Φ.mpr ⟨?_, ?_, ?_⟩) <;>
        simp [ε_single, hq]) x.fst
    simpa [h1] using this
  have hB : (inr (x.snd.1, 0) : R K) ∈ RingHom.ker (Φ K) * RingHom.ker (Φ K) := by
    have := mem_ker_sq ((inrHom (D K) (D K × D K)).toAddMonoidHom.comp
        (AddMonoidHom.inl (D K) (D K))) (fun q c hq => by
      change inr (single q c, 0) ∈ _
      have : (inr (single q c, (0 : D K)) : R K) =
          inl (single (q / 2) (1 : K)) * inr (single (q / 2) c, 0) := by
        rw [inl_mul_inr]; ext <;> simp [single_mul_single, add_halves]
      rw [this]
      refine Ideal.mul_mem_mul (hmono q hq) (mem_ker_Φ.mpr ⟨?_, ?_, ?_⟩) <;>
        simp [ε_single, hq]) x.snd.1
    simpa [h2] using this
  have hC : (inr (0, x.snd.2) : R K) ∈ RingHom.ker (Φ K) * RingHom.ker (Φ K) := by
    have := mem_ker_sq ((inrHom (D K) (D K × D K)).toAddMonoidHom.comp
        (AddMonoidHom.inr (D K) (D K))) (fun q c hq => by
      change inr (0, single q c) ∈ _
      have : (inr ((0 : D K), single q c) : R K) =
          inl (single (q / 2) (1 : K)) * inr (0, single (q / 2) c) := by
        rw [inl_mul_inr]; ext <;> simp [single_mul_single, add_halves]
      rw [this]
      refine Ideal.mul_mem_mul (hmono q hq) (mem_ker_Φ.mpr ⟨?_, ?_, ?_⟩) <;>
        simp [ε_single, hq]) x.snd.2
    simpa [h3] using this
  rw [hdec]
  exact Ideal.add_mem _ (Ideal.add_mem _ hA hB) hC

/-- `t = t¹`. -/
def t : D K := single 1 1

theorem t_ne_zero : (t : D K) ≠ 0 := by simp [t]

theorem one_sub_ne_zero (c : D K) : 1 - c * t ≠ 0 := by
  intro h
  have := congrArg (ε K) h
  simp [t, ε_single] at this

variable (K)

/-- **`R = D ⋉ D²` is simple-injective**: it has no simple ideals. -/
theorem P_107_R : P_107.left (R K) := by
  refine P_107_left_of_no_simple_ideal fun w hw => ⟨inl t, fun h => hw ?_, fun c hc => hw ?_⟩
  · have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg (fun z : R K => z.snd.1) h
    have h3 := congrArg (fun z : R K => z.snd.2) h
    simp only [fst_mul, fst_inl, fst_zero, mul_eq_zero, t_ne_zero, false_or, snd_mul, snd_inl,
      smul_zero, add_zero, Prod.smul_fst, smul_eq_mul, snd_zero, Prod.fst_zero, Prod.smul_snd,
      Prod.snd_zero] at h1 h2 h3
    exact TrivSqZeroExt.ext (by simpa using h1) (Prod.ext (by simpa using h2) (by simpa using h3))
  · have h1 := congrArg TrivSqZeroExt.fst hc
    have h2 := congrArg (fun z : R K => z.snd.1) hc
    have h3 := congrArg (fun z : R K => z.snd.2) hc
    simp only [fst_mul, fst_inl, snd_mul, snd_inl, smul_zero, add_zero, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, op_smul_eq_mul] at h1 h2 h3
    have hw1 : w.fst = 0 := by
      have : (1 - c.fst * t) * w.fst = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (one_sub_ne_zero _)
    simp only [hw1, mul_zero, add_zero] at h2 h3
    refine TrivSqZeroExt.ext hw1 (Prod.ext ?_ ?_)
    · have : (1 - c.fst * t) * w.snd.1 = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left (one_sub_ne_zero _)
    · have : (1 - c.fst * t) * w.snd.2 = 0 := by linear_combination -h3
      exact (mul_eq_zero.mp this).resolve_left (one_sub_ne_zero _)

/-- **`L = K ⋉ K²` is not simple-injective** (two-dimensional socle). -/
theorem not_P_107_L : ¬ P_107.left (L K) := by
  have hx : ∀ a : L K, a * inr (1, 0) = inr (a.fst, 0) := fun a => by ext <;> simp
  have hy : ∀ a : L K, a * inr (0, 1) = inr (0, a.fst) := fun a => by ext <;> simp
  refine not_P_107_left_of_socle_pair (inr (1, 0)) (inr (0, 1)) (fun a => ?_) ?_ (fun c h => ?_)
  · rw [hx, hy]
    constructor
    · intro h; have := congrArg (fun z : L K => z.snd.1) h
      simp only [snd_inr, snd_zero, Prod.fst_zero] at this
      rw [this]; exact inr_zero _
    · intro h; have := congrArg (fun z : L K => z.snd.2) h
      simp only [snd_inr, snd_zero, Prod.snd_zero] at this
      rw [this]; exact inr_zero _
  · have : Ideal.torsionOf (L K) (L K) (inr (0, 1)) =
        RingHom.ker (fstHom K K (K × K)).toRingHom := by
      ext a
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul, hy, RingHom.mem_ker]
      constructor
      · intro h; simpa using congrArg (fun z : L K => z.snd.2) h
      · intro h; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply] at h
        rw [h]; exact inr_zero _
    rw [this]
    exact RingHom.ker_isMaximal_of_surjective _ fun k => ⟨inl k, by simp⟩
  · rw [hx] at h
    simpa using congrArg (fun z : L K => z.snd.2) h

end R_100214.IdealizationIdem

end DartLean
