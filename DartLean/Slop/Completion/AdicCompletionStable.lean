module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

universe u

namespace DartLean

/-! # Adic completion along a **stabilizing** filtration

Mathlib's `AdicCompletion I R` is the inverse limit of `R ⧸ (I ^ n • ⊤)`, and
`AdicCompletion.evalₐ I n : AdicCompletion I R →ₐ[R] R ⧸ I ^ n` is always *surjective*
(`AdicCompletion.surjective_evalₐ`).  The complementary fact is that
`evalₐ I N` becomes *injective* as soon as the filtration stops moving, i.e. `I ^ n = I ^ N` for
all `n ≥ N` — at which point the inverse limit collapses onto its `N`-th stage and
`AdicCompletion I R ≃+* R ⧸ I ^ N`.

This is the missing ingredient for `MP_13` (`METAPROP_000013`, `I`-adic completion) on
`P_63` (Artinian): the chain `I ⊇ I² ⊇ I³ ⊇ ⋯` is *descending*, so it is the **Artinian**
hypothesis — not the Noetherian one — that makes it stabilize
(`IsArtinian.monotone_stabilizes`).  For Noetherian rings the descending chain need not
stabilize, and `MP_13 P_64` instead goes through the genuine Atiyah–Macdonald 10.26 route
(`IsNoetherianRing (AdicCompletion I R)`, mathlib PR #38331).

`injective_evalₐ_of_pow_stable` and
`adicCompletionEquivQuotientOfPowStable` below are general statements about
`AdicCompletion` with no DART content. -/

variable {R : Type u} [CommRing R]

/-- The canonical map `M ⧸ p →ₗ[R] M ⧸ q` induced by `p ≤ q` is **injective** when `p = q`: it is
then literally `Submodule.quotEquivOfEq`. -/
theorem injective_factor_of_eq {M : Type u} [AddCommGroup M] [Module R M]
    {p q : Submodule R M} (hle : p ≤ q) (heq : p = q) :
    Function.Injective (Submodule.factor hle) := by
  have h : Submodule.factor hle = (Submodule.quotEquivOfEq p q heq).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p x
    rfl
  rw [h]
  exact (Submodule.quotEquivOfEq p q heq).injective

/-- **A stabilizing `I`-adic filtration collapses the completion onto one stage.**

If `I ^ n = I ^ N` for every `n ≥ N`, then `AdicCompletion.evalₐ I N` is injective.

Proof: an element of `AdicCompletion I R` is a compatible family `(x n)`, and compatibility is
`transitionMap (h : m ≤ n) (x n) = x m`.  Below `N` the value `x n` is determined by `x N`
through the transition map; above `N` the transition map `R ⧸ (I ^ n • ⊤) → R ⧸ (I ^ N • ⊤)` is
induced by an *equality* of submodules, hence injective (`injective_factor_of_eq`), so `x n` is
again determined by `x N`. -/
theorem injective_evalₐ_of_pow_stable (I : Ideal R) (N : ℕ)
    (hstab : ∀ n, N ≤ n → I ^ n = I ^ N) :
    Function.Injective (AdicCompletion.evalₐ I N) := by
  intro x y hxy
  have hsmul : ((I ^ N • ⊤ : Ideal R)) = I ^ N := by ext z; simp
  have hN : x.val N = y.val N := (Ideal.quotientEquivAlgOfEq R hsmul).injective hxy
  refine AdicCompletion.ext fun n => ?_
  rcases le_total n N with h | h
  · rw [← x.property h, ← y.property h, hN]
  · exact injective_factor_of_eq _ (by rw [hstab n h])
      (by rw [x.property h, y.property h, hN])

/-- The ring isomorphism `AdicCompletion I R ≃+* R ⧸ I ^ N` supplied by a filtration that has
stabilized at `N`: surjectivity is `AdicCompletion.surjective_evalₐ`, injectivity is
`injective_evalₐ_of_pow_stable`. -/
noncomputable def adicCompletionEquivQuotientOfPowStable (I : Ideal R) (N : ℕ)
    (hstab : ∀ n, N ≤ n → I ^ n = I ^ N) :
    AdicCompletion I R ≃+* R ⧸ I ^ N :=
  RingEquiv.ofBijective (AdicCompletion.evalₐ I N).toRingHom
    ⟨injective_evalₐ_of_pow_stable I N hstab, AdicCompletion.surjective_evalₐ I N⟩

/-- **The `I`-adic completion of a commutative Artinian ring is Artinian**, for *every* ideal `I`.

In an Artinian ring the descending chain `I ⊇ I² ⊇ ⋯` stabilizes
(`IsArtinian.monotone_stabilizes` applied to `(I ^ ·)` viewed in `(Submodule R R)ᵒᵈ`), say at `N`.
By `adicCompletionEquivQuotientOfPowStable` the completion is then just `R ⧸ I ^ N`, a quotient of
an Artinian ring. -/
theorem isArtinianRing_adicCompletion (I : Ideal R) [IsArtinianRing R] :
    IsArtinianRing (AdicCompletion I R) := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes
    (⟨(I ^ ·), @Ideal.pow_le_pow_right _ _ _⟩ : ℕ →o (Submodule R R)ᵒᵈ)
  exact (adicCompletionEquivQuotientOfPowStable I N
    (fun n h => (hN n h).symm)).symm.isArtinianRing

end DartLean
