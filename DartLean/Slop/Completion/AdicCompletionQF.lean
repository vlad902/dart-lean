module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingTheorems.T_256
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import DartLean.Slop.Completion.AdicCompletionStable

@[expose] public section

/-! # Adic completions of commutative quasi-Frobenius rings

A commutative QF ring `R` is Artinian, so the `I`-adic filtration stabilizes at an idempotent,
finitely generated ideal `Iᴺ = (e)` (`Ideal.isIdempotentElem_iff_of_fg`), and
`R̂ ≅ R ⧸ (e)` (`adicCompletionEquivQuotientOfPowStable`).  `R ⧸ (e) ≅ (1 - e) R` is a direct
factor, and self-injectivity passes to it (`injective_quotient_span_idempotent`, by Baer's
criterion: extend `(1 - e) · g` over `R` and push back down). -/

universe u

namespace DartLean

namespace AdicCompletionQF

/-- **Self-injectivity passes to the direct factor `A ⧸ (e)`.** -/
theorem injective_quotient_span_idempotent {A : Type u} [CommRing A]
    (hA : Module.Injective A A) {e : A} (he : IsIdempotentElem e) :
    Module.Injective (A ⧸ Ideal.span {e}) (A ⧸ Ideal.span {e}) := by
  set K := Ideal.span {e} with hK
  let π := Ideal.Quotient.mk K
  have hbaer : Module.Baer A A := Module.Baer.of_injective hA
  refine Module.Baer.injective fun J g => ?_
  -- `L (π r) = (1 - e) r`
  let L : (A ⧸ K) →ₗ[A] A := Submodule.liftQ K (LinearMap.mulLeft A (1 - e)) (by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    change (1 - e) * (a * e) = 0
    have : (1 - e) * (a * e) = a * (e - e * e) := by ring
    rw [this, he.eq, sub_self, mul_zero])
  have hL : ∀ z : A ⧸ K, π (L z) = z := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change π ((1 - e) * r) = π r
    rw [map_mul, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self e), sub_zero, one_mul]
  let J' : Ideal A := J.comap π
  let ι : J' →ₗ[A] J :=
    { toFun := fun x => ⟨π x.val, x.property⟩
      map_add' := fun x y => Subtype.ext (map_add π x.val y.val)
      map_smul' := fun a x => Subtype.ext (by
        change π (a * x.val) = π a * π x.val
        exact map_mul π a x.val) }
  let G : J' →ₗ[A] A := L ∘ₗ (g.restrictScalars A) ∘ₗ ι
  obtain ⟨G', hG'⟩ := hbaer J' G
  refine ⟨LinearMap.mulRight (A ⧸ K) (π (G' 1)), fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hr : r ∈ J' := hx
  have h1 : G' r = r * G' 1 := by
    rw [← smul_eq_mul, ← G'.map_smul, smul_eq_mul, mul_one]
  have h2 := hG' r hr
  change π r * π (G' 1) = g ⟨π r, hx⟩
  rw [← map_mul, ← h1, h2]
  exact hL _

/-- **The `I`-adic completion of a commutative quasi-Frobenius ring is quasi-Frobenius.** -/
theorem P_19_adicCompletion {R : Type u} [CommRing R] (I : Ideal R) (hR : P_19.left R) :
    P_19.left (AdicCompletion I R) := by
  obtain ⟨hN, hinj⟩ := hR
  have : IsNoetherianRing R := hN
  have hinj' : Module.Injective R R := hinj
  have : IsArtinianRing R := by
    have h : IsArtinianRing Rᵐᵒᵖ := (T_256.mp ⟨hN, hinj⟩).1
    exact (RingEquiv.toOpposite R).symm.isArtinianRing
  obtain ⟨N, hNst⟩ := IsArtinian.monotone_stabilizes
    (⟨(I ^ ·), @Ideal.pow_le_pow_right _ _ _⟩ : ℕ →o (Submodule R R)ᵒᵈ)
  have hst : ∀ n, N ≤ n → I ^ n = I ^ N := fun n h => (hNst n h).symm
  have hidem : IsIdempotentElem (I ^ N) := by
    change I ^ N * I ^ N = I ^ N
    rw [← pow_add, hst _ (by omega)]
  obtain ⟨e, he, hKe⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).mp hidem
  let φ : AdicCompletion I R ≃+* R ⧸ Ideal.span {e} :=
    (adicCompletionEquivQuotientOfPowStable I N hst).trans (Ideal.quotEquivOfEq hKe)
  refine P_19.well_defined φ.symm ⟨?_, ?_⟩
  · change IsNoetherianRing (R ⧸ Ideal.span {e})
    infer_instance
  · exact injective_quotient_span_idempotent hinj' he

end AdicCompletionQF

end DartLean
