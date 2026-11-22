module

public import DartLean.Slop.Rings.R_51.Def
public import DartLean.Slop.Rings.R_51.UnitOrNilpotent
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open NNReal AddMonoidAlgebra IsLocalRing

namespace DartLean

/-! # Structure of `RING_000051 = 𝔽₂[ℝ≥0] / (X^g : g > 1)`

Everything DART records about this ring reads off two facts:

* **it is local**, because an element with vanishing constant coefficient is nilpotent
  (`R_51_isNilpotent_of_coeff_zero`, from `UnitOrNilpotent.lean`), and `𝔽₂` has no other residues;
* **every nonzero element is `X^a · unit` with `a ≤ 1`** (`exists_x51_mul_unit`, the chain-ring
  normal form of `MonoidAlgebraChain.exists_single_mul_unit`).

Consequences collected here:

* `x51_one_mem_of_ne_bot` — `X¹` lies in **every** nonzero ideal, i.e. `(X¹)` is the *minimum*
  nonzero ideal.  This is what makes the socle of `R_51` simple and essential
  (`DartLean/Slop/Socle/MinIdealSocle.lean`), unlike `RING_000047`, whose exponents only reach up to
  (but never attain) `1` and whose socle is therefore zero.
* `x51_notMem_span_of_lt` — `X^t ∉ (X^a)` for `t < a`: the exponent of a monomial is visible in
  the ideal it generates.  This drives the annihilator computations. -/

/-- The residue map onto `R_51`, with the target stated as `R_51` rather than as the raw
quotient so that instances registered on `R_51` are found. -/
noncomputable def π_51 : AddMonoidAlgebra (ZMod 2) ℝ≥0 →+* R_51 := Ideal.Quotient.mk I_51

theorem π_51_surjective : Function.Surjective π_51 := Ideal.Quotient.mk_surjective

theorem x51_eq_π_51 (g : ℝ≥0) : x51 g = π_51 (single g 1) := rfl

/-! ### `R_51` is local -/

instance R_51_isLocalRing : IsLocalRing R_51 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_51) a
  by_cases h : g.coeff 0 = 0
  · right
    have hn : IsNilpotent (-(Ideal.Quotient.mk I_51 g)) :=
      (R_51_isNilpotent_of_coeff_zero g h).neg
    simpa [sub_eq_add_neg] using hn.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)
  · left
    have hg1 : g.coeff 0 = 1 := by
      have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact h2 _ h
    have h1 : (g - 1).coeff 0 = 0 := by
      rw [coeff_sub]
      simp [hg1, one_def, coeff_single]
    have hn : IsNilpotent (Ideal.Quotient.mk I_51 g - 1) := by
      simpa using R_51_isNilpotent_of_coeff_zero (g - 1) h1
    simpa using hn.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)

/-! ### The chain-ring normal form -/

theorem R_51_hinv : ∀ c : ZMod 2, c ≠ 0 → IsUnit c := by decide

theorem NNReal_exists_add (a b : ℝ≥0) (h : a ≤ b) : ∃ d : ℝ≥0, a + d = b :=
  ⟨b - a, add_tsub_cancel_of_le h⟩

/-- **Every nonzero element of `R_51` is a monomial times a unit.** -/
theorem exists_x51_mul_unit {z : R_51} (hz : z ≠ 0) :
    ∃ (a : ℝ≥0) (u : R_51), IsUnit u ∧ z = x51 a * u :=
  MonoidAlgebraChain.exists_single_mul_unit (Ideal.Quotient.mk I_51) R_51_hinv
    NNReal_exists_add R_51_isNilpotent_of_coeff_zero Ideal.Quotient.mk_surjective z hz

theorem x51_ne_zero {g : ℝ≥0} (hg : g ≤ 1) : x51 g ≠ 0 := by
  rw [Ne, x51_eq_zero_iff]
  exact not_lt.mpr hg

theorem x51_one_ne_zero : x51 1 ≠ 0 := x51_ne_zero le_rfl

/-! ### `(X¹)` is the minimum nonzero ideal -/

/-- `X¹` lies in every nonzero ideal of `R_51`. -/
theorem x51_one_mem_of_ne_bot {I : Ideal R_51} (hI : I ≠ ⊥) : x51 1 ∈ I := by
  obtain ⟨z, hzI, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨a, u, hu, rfl⟩ := exists_x51_mul_unit hz
  obtain ⟨U, rfl⟩ := hu
  have hxa : x51 a ∈ I := by
    have : x51 a * (U : R_51) * (↑U⁻¹ : R_51) ∈ I := Ideal.mul_mem_right _ _ hzI
    simpa [mul_assoc] using this
  have hane : x51 a ≠ 0 := fun h ↦ hz (by rw [h, zero_mul])
  have ha1 : a ≤ 1 := not_lt.mp fun h ↦ hane (x51_eq_zero_iff.mpr h)
  have : x51 a * x51 (1 - a) = x51 1 := by
    rw [x51_mul, add_tsub_cancel_of_le ha1]
  rw [← this]
  exact Ideal.mul_mem_right _ _ hxa

theorem span_x51_one_ne_bot : (Ideal.span {x51 1} : Ideal R_51) ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact x51_one_ne_zero

theorem span_x51_one_isLeast : ∀ I : Ideal R_51, I ≠ ⊥ → Ideal.span {x51 1} ≤ I := by
  intro I hI
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact x51_one_mem_of_ne_bot hI

/-! ### Monomials see their exponent -/

/-- A product `X^a · h` has no exponent below `a`; in particular `X^t ∉ (X^a)` for `t < a ≤ 1`. -/
theorem x51_notMem_span_of_lt {t a : ℝ≥0} (hta : t < a) (ht : t ≤ 1) :
    x51 t ∉ Ideal.span {x51 a} := by
  classical
  intro hmem
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_51) y
  -- `single t 1 - single a 1 * H ∈ I_51`, but its coefficient at `t ≤ 1` is `1`
  have hsub : single t (1 : ZMod 2) - H * single a 1 ∈ I_51 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul]
    exact hy.symm
  have hzero : (H * single a (1 : ZMod 2)).coeff t = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hmem'
    obtain ⟨b, hb, c, hc, hbc⟩ :=
      Finset.mem_add.mp (support_coeff_mul_subset H (single a 1) hmem')
    rw [coeff_single] at hc
    have hca : c = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hc)
    have hab : a ≤ b + c := by rw [hca]; exact le_add_self
    rw [hbc] at hab
    exact absurd hab (not_le.mpr hta)
  rw [I_51_eq_J_51, mem_J_51] at hsub
  have hts : t ∈ (single t (1 : ZMod 2) - H * single a 1).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_sub]
    simp [hzero, coeff_single]
  exact absurd (hsub t hts) (not_lt.mpr ht)

/-! ### Idempotents (`SUBSET_000004`)

Lives here rather than in `Def.lean` only because of the import direction: it reads off
`R_51_isLocalRing`, which is proved above. -/

end DartLean
