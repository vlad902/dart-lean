module

public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Duo.LamDugasQuasiDuo
public import DartLean.Slop.Regular.BiregularPatching
public import DartLean.Slop.Radicals.MSystem
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingTheorems.T_100013

@[expose] public section

universe u

namespace DartLean

/-! # `T_102025` — right quasi-duo and classical Krull dimension `0` ↔ 2-primal ∧
strongly π-regular

**Statement.** For a nontrivial ring `R`,
`P_96.right R ∧ ringClassicalKrullDim R = 0 ↔ P_34 R ∧ P_45 R`.

**Proof.**

* `⟹`: assume `R` is right quasi-duo and has classical Krull dimension `0`.  We prove the
  left-handed form and apply it to `Rᵐᵒᵖ`.  In a prime two-sided ideal `P`, maximal two-sided
  ideals are prime and every proper two-sided ideal lies below one
  (`DartLean.TwoSidedIdeal.exists_le_coatom`); dimension `0` therefore makes `P` a coatom.
  Hence `R ⧸ P` is simple (`TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom`).
  Quasi-duo passes to quotient rings (`YuQD.P_96_left_of_surjective`), and a simple left
  quasi-duo ring is a division ring (`T_100013_left`, Lam–Dugas (4.1)/(4.2)(1)).
  Thus every prime factor of `R` is a division ring, so every prime two-sided ideal is
  completely prime, giving `P_34 R`.  A division ring is strongly π-regular, so every prime
  factor is strongly π-regular; Fisher–Snider Theorem 2.1
  (`FisherSnider.P_45_of_forall_isPrimeIdeal`) then gives `P_45 R`.
* `⟸`: a 2-primal π-regular ring is left quasi-duo (`LDQD.P_96_left_of_P_34_of_P_46`;
  Lam–Dugas Cor. 4.9(3)), and `P_45 ⟹ P_46` is `T_125`; applying the left statement to
  `Rᵐᵒᵖ` gives right quasi-duo.  Classical Krull dimension `0` is
  `ringClassicalKrullDim_eq_zero_of_P_34_of_P_45` (Hirano's Theorem 1; `T_100452` for the
  π-regular form).

**The `Nontrivial R` hypothesis is needed.**  For the zero ring the left side fails (its
classical Krull dimension is `⊥`, while it is vacuously right quasi-duo) and the right side
holds (both properties are vacuous/trivial), so the equivalence is false there; DaRT's
standing convention is that rings are nonzero.

**Citations.**  It combines Fisher–Snider, *On the von Neumann regularity
of rings with regular prime factor rings*, Pacific J. Math. **54** (1974), 135–144,
Theorem 2.1, with Lam–Dugas, *Quasi-duo rings and stable range descent*, J. Pure Appl.
Algebra **195** (2005), 243–259, Corollary 4.9(3) and Remark (4.2)(1).
-/

variable {R : Type u} [Ring R]

/-- A maximal (coatom) two-sided ideal is prime. -/
private theorem isPrimeIdeal_of_isCoatom {M : TwoSidedIdeal R} (hM : IsCoatom M) :
    IsPrimeIdeal M := by
  refine ⟨hM.1, fun a b hab => ?_⟩
  by_contra h
  rw [not_or] at h
  have ha : a ∉ M := h.1
  have hb : b ∉ M := h.2
  -- For `x ∉ M`, `M ⊔ span{x} = ⊤`, hence `1 = m + y` with `m ∈ M`, `y ∈ span{x}`.
  have hex : ∀ {x : R}, x ∉ M →
      ∃ m ∈ M, ∃ y ∈ TwoSidedIdeal.span ({x} : Set R), m + y = 1 := by
    intro x hx
    have hlt : M < M ⊔ TwoSidedIdeal.span ({x} : Set R) := by
      refine lt_of_le_of_ne le_sup_left fun hEq => hx ?_
      have hxm : x ∈ M ⊔ TwoSidedIdeal.span ({x} : Set R) :=
        TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span rfl)
      rwa [← hEq] at hxm
    have htop : M ⊔ TwoSidedIdeal.span ({x} : Set R) = ⊤ := hM.2 _ hlt
    have h1 : (1 : R) ∈ M ⊔ TwoSidedIdeal.span ({x} : Set R) :=
      htop ▸ TwoSidedIdeal.mem_top R
    obtain ⟨m, hm, y, hy, hmy⟩ := TwoSidedIdeal.mem_sup.mp h1
    exact ⟨m, hm, y, hy, hmy⟩
  obtain ⟨m₁, hm₁, x₁, hx₁, hx₁eq⟩ := hex ha
  obtain ⟨m₂, hm₂, x₂, hx₂, hx₂eq⟩ := hex hb
  have hx₁' : x₁ ∈ TwoSidedIdeal.span ((M : Set R) ∪ {a}) :=
    TwoSidedIdeal.span_mono (by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Set.mem_union_right _ rfl) hx₁
  have hx₂' : x₂ ∈ TwoSidedIdeal.span ((M : Set R) ∪ {b}) :=
    TwoSidedIdeal.span_mono (by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Set.mem_union_right _ rfl) hx₂
  have hx₁x₂ : x₁ * x₂ ∈ M := mul_mem_of_mem_span M hab x₁ hx₁' x₂ hx₂'
  have h1 : (1 : R) ∈ M := by
    have hone : (1 : R) = m₁ * m₂ + m₁ * x₂ + x₁ * m₂ + x₁ * x₂ := by
      calc (1 : R) = (m₁ + x₁) * (m₂ + x₂) := by rw [hx₁eq, hx₂eq, one_mul]
        _ = m₁ * m₂ + m₁ * x₂ + x₁ * m₂ + x₁ * x₂ := by noncomm_ring
    rw [hone]
    exact M.add_mem (M.add_mem (M.add_mem (M.mul_mem_right m₁ m₂ hm₁)
      (M.mul_mem_right m₁ x₂ hm₁)) (M.mul_mem_left x₁ m₂ hm₂)) hx₁x₂
  exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp h1)

/-- In a ring of classical Krull dimension `0`, every prime two-sided ideal is a coatom. -/
private theorem isCoatom_of_isPrimeIdeal_of_ringClassicalKrullDim_eq_zero
    (hdim : ringClassicalKrullDim R = 0) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    IsCoatom P := by
  refine ⟨hP.1, fun Q hPQ => ?_⟩
  by_contra hQ
  obtain ⟨M, hMcoat, hQM⟩ := TwoSidedIdeal.exists_le_coatom hQ
  have hMprime : IsPrimeIdeal M := isPrimeIdeal_of_isCoatom hMcoat
  have hmax := (Order.krullDim_nonpos_iff_forall_isMax.mp hdim.le)
    (⟨P, hP⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P})
  have hPM : P < M := lt_of_lt_of_le hPQ hQM
  have hlt : (⟨P, hP⟩ : {P : TwoSidedIdeal R // IsPrimeIdeal P}) < ⟨M, hMprime⟩ := hPM
  exact hmax.not_lt hlt

/-- A division ring is strongly π-regular. -/
private theorem P_45_of_isDivisionRing {D : Type*} [Ring D] (h : IsDivisionRing D) : P_45 D := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact ⟨1, 0, Nat.succ_pos 0, by simp⟩
  · let _ : DivisionRing D := h.toDivisionRing
    refine ⟨1, x⁻¹, Nat.succ_pos 0, ?_⟩
    rw [pow_one, pow_two, mul_assoc, mul_inv_cancel₀ hx, mul_one]

/-- Every prime quotient of a left quasi-duo ring of classical Krull dimension `0` is a
division ring. -/
private theorem isDivisionRing_ringConQuotient_of_P_96_left_of_dim_zero
    (hqd : P_96.left R) (hdim : ringClassicalKrullDim R = 0)
    {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    IsDivisionRing P.ringCon.Quotient := by
  have hPcoat := isCoatom_of_isPrimeIdeal_of_ringClassicalKrullDim_eq_zero hdim hP
  have hsimple : P_3 P.ringCon.Quotient :=
    TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hPcoat
  have hqdQ : P_96.left P.ringCon.Quotient :=
    YuQD.P_96_left_of_surjective P.ringCon.mk' P.ringCon.mk'_surjective hqd
  exact T_100013_left hqdQ hsimple

/-- Left-handed forward direction: left quasi-duo ∧ classical Krull dimension `0` implies
2-primal ∧ strongly π-regular. -/
private theorem P_34_and_P_45_of_P_96_left_of_ringClassicalKrullDim_eq_zero
    (hqd : P_96.left R) (hdim : ringClassicalKrullDim R = 0) :
    P_34 R ∧ P_45 R := by
  have h34 : P_34 R := by
    intro P hPmin
    have hdiv := isDivisionRing_ringConQuotient_of_P_96_left_of_dim_zero hqd hdim hPmin.1
    let _ : DivisionRing P.ringCon.Quotient := hdiv.toDivisionRing
    refine ⟨(asIdeal_ne_top_iff P).mpr hPmin.1.1, ?_⟩
    intro a b hab
    have hzero : P.ringCon.mk' a * P.ringCon.mk' b = 0 := by
      rw [← map_mul, ← map_zero P.ringCon.mk']
      exact (MarkovMaxPI.mk'_eq_zero_iff P (a * b)).mpr (TwoSidedIdeal.mem_asIdeal.mpr hab)
    rcases mul_eq_zero.mp hzero with ha | hb
    · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mp ((MarkovMaxPI.mk'_eq_zero_iff P a).mp ha))
    · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mp ((MarkovMaxPI.mk'_eq_zero_iff P b).mp hb))
  have h45 : P_45 R := by
    refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
    exact P_45_of_isDivisionRing (D := P.ringCon.Quotient)
      (isDivisionRing_ringConQuotient_of_P_96_left_of_dim_zero hqd hdim hP)
  exact ⟨h34, h45⟩

/-- **T_102025** (`LOG.yaml`): right quasi-duo ∧ classical Krull dimension `0` ↔ 2-primal ∧
strongly π-regular. -/
@[dart_ring_theorem]
theorem T_102025 [Nontrivial R] :
    (P_96.right R ∧ ringClassicalKrullDim R = 0) ↔ (P_34 R ∧ P_45 R) := by
  constructor
  · rintro ⟨hqd, hdim⟩
    have hdimop : ringClassicalKrullDim Rᵐᵒᵖ = 0 := by
      rw [ringClassicalKrullDim_op R]
      exact hdim
    have hres := P_34_and_P_45_of_P_96_left_of_ringClassicalKrullDim_eq_zero
      (R := Rᵐᵒᵖ) hqd hdimop
    exact ⟨(SymmetricRingProperty.symmetric_iff R P_34).mpr hres.1,
      (SymmetricRingProperty.symmetric_iff R P_45).mpr hres.2⟩
  · rintro ⟨h34, h45⟩
    refine ⟨?_, ringClassicalKrullDim_eq_zero_of_P_34_of_P_45 h34 h45⟩
    have h34op : P_34 Rᵐᵒᵖ := P_34.symmetric h34
    have h45op : P_45 Rᵐᵒᵖ := P_45.symmetric h45
    have h46op : P_46 Rᵐᵒᵖ := T_125 h45op
    exact LDQD.P_96_left_of_P_34_of_P_46 h34op h46op

end DartLean
