module

public import DartLean.Slop.CommutativeAlgebra.RegularQuotient
public import MathlibPRs.PR31884.RingTheory.Gorenstein.Defs
public import MathlibPRs.PR32098.RingTheory.Regular.InjectiveDimension

@[expose] public section

universe u

namespace DartLean

open CategoryTheory IsLocalRing

/-! # Gorensteinness lifts along a quotient by a nonzerodivisor

If `f` is a nonzerodivisor in the maximal ideal of a Noetherian local ring `R`, then `R` is
Gorenstein iff `R ⧸ (f)` is (Bruns–Herzog, *Cohen–Macaulay Rings*, Prop. 3.1.19(b); Matsumura,
*Commutative Ring Theory*, Exercise 18.1).  Only the direction "`R ⧸ (f)` Gorenstein `⟹` `R`
Gorenstein" is needed here; it is the Gorenstein analogue of
`TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor` (Algebra 10.106.7 / Stacks 00NU).

The content is Rees' change-of-rings theorem for injective dimension, which is already available
as `injectiveDimension_quotSMulTop_succ_eq_injectiveDimension` (mathlib PR #32098): for a finite
module `M` over a Noetherian local ring `R` and `f` regular on both `R` and `M`,

  `injdim_{R ⧸ (f)} (M ⧸ fM) + 1 = injdim_R M`.

Taking `M = R` turns this into `injdim_{R ⧸ (f)} (R ⧸ (f)) + 1 = injdim_R R`, and
`IsGorensteinLocalRing` is by definition the finiteness of the right-hand side.
-/

open scoped Pointwise in
/-- `f • ⊤ = (f)` as submodules of `R`, packaged as an `(R ⧸ (f))`-linear equivalence
`QuotSMulTop f R ≃ R ⧸ (f)`.  Both sides are the quotient of `R` by the *same* submodule, so the
map is the identity on representatives. -/
def quotSMulTopSelfEquiv {R : Type u} [CommRing R] (f : R) :
    QuotSMulTop f R ≃ₗ[R ⧸ Ideal.span ({f} : Set R)] (R ⧸ Ideal.span ({f} : Set R)) :=
  letI e0 := Submodule.quotEquivOfEq (f • (⊤ : Submodule R R))
    (Ideal.span ({f} : Set R) : Ideal R) (smul_top_eq_span_singleton f)
  { toFun := e0
    invFun := e0.symm
    left_inv := e0.left_inv
    right_inv := e0.right_inv
    map_add' := e0.map_add
    map_smul' := by rintro ⟨c⟩ ⟨x⟩; rfl }

open scoped Pointwise in
/-- **Gorensteinness lifts along a quotient by a nonzerodivisor.**  If `f` is a nonzerodivisor of a
Noetherian local ring `R` and `R ⧸ (f)` is Gorenstein local, then `R` is Gorenstein local
(Bruns–Herzog, *Cohen–Macaulay Rings*, Prop. 3.1.19(b)).

This is the Gorenstein analogue of `TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor`. -/
theorem isGorensteinLocalRing_of_quotient_span_singleton {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R} (hf : f ∈ nonZeroDivisors R)
    (h : IsGorensteinLocalRing (R ⧸ Ideal.span ({f} : Set R))) : IsGorensteinLocalRing R := by
  have hreg : IsSMulRegular R f := by
    intro x y hxy
    simp only [smul_eq_mul] at hxy
    have h0 : f * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    have := (mem_nonZeroDivisors_iff.mp hf).1 (x - y) h0
    exact sub_eq_zero.mp this
  -- `f` lies in the maximal ideal: otherwise `R ⧸ (f)` would be the zero ring, not local.
  have hmem : f ∈ maximalIdeal R := by
    by_contra hc
    have hu : IsUnit f := by
      rw [IsLocalRing.mem_maximalIdeal] at hc
      simpa [mem_nonunits_iff] using hc
    have htop : Ideal.span ({f} : Set R) = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    have : Subsingleton (R ⧸ Ideal.span ({f} : Set R)) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance) this
  have key := injectiveDimension_quotSMulTop_succ_eq_injectiveDimension (R := R)
    (M := ModuleCat.of R R) hreg hreg hmem
  have hiso : injectiveDimension
      (ModuleCat.of (R ⧸ Ideal.span ({f} : Set R)) (QuotSMulTop f (ModuleCat.of R R))) =
      injectiveDimension (ModuleCat.of (R ⧸ Ideal.span ({f} : Set R))
        (R ⧸ Ideal.span ({f} : Set R))) :=
    ModuleCat.injectiveDimension_eq_of_linearEquiv (quotSMulTopSelfEquiv f)
  rw [hiso] at key
  refine (isGorensteinLocalRing_def R).mpr ?_
  rw [← key]
  have hne := (isGorensteinLocalRing_def (R ⧸ Ideal.span ({f} : Set R))).mp h
  generalize injectiveDimension (ModuleCat.of (R ⧸ Ideal.span ({f} : Set R))
    (R ⧸ Ideal.span ({f} : Set R))) = a at hne ⊢
  induction a with
  | bot => simp
  | coe a =>
    induction a with
    | top => simp at hne
    | coe a =>
      -- `↑↑a + 1` is `some (some (a + 1))` while `⊤` is `some none`
      exact Ne.symm (not_eq_of_beq_eq_false rfl)

end DartLean
