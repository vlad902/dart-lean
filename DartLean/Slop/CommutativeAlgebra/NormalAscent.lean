module

public import DartLean.Slop.Excellence.FormalFibers
public import DartLean.Slop.Excellence.NormalFiberCriterion
public import DartLean.Slop.RingProperties.P_119.Def
public import TauCeti.RingTheory.RegularLocalRing.Normal
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import MathlibPRs.PR38331.RingTheory.AdicCompletion.Noetherian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

universe u

/-!
# Ascent of normality to the completion

The commutative-algebra content of `T_366` ("local + normal + quasi-excellent ⟹ analytically
normal").  Everything here is proved:

* `IsRegularLocalRing.isIntegrallyClosed` / `IsRegularRing.isNormalRing` — a regular local ring is
  integrally closed, hence a regular ring is normal (Serre's criterion, via TauCeti).
* `isNormalRing_localCompletion` — a Noetherian local normal ring with geometrically regular formal
  fibres has normal completion.  Proved *from* the fibre criterion below, using
  `AdicCompletion.isNoetherianRing` (mathlib PR #38331), `Module.Flat R (AdicCompletion I R)` and
  `HasGeometricallyRegularFormalFibers.isRegularRing_fiber`.

* `IsNormalRing.of_flat_of_normal_fibers` — the **fibre criterion for normality**
  ([Stacks 0C22](https://stacks.math.columbia.edu/tag/0C22) = Lemma 10.163.8; Matsumura,
  *Commutative Ring Theory*, Corollary to Theorem 23.9 (ii), p. 184), in Matsumura's local form.
  It is a one-line consequence of the general, non-local
  `IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing` in
  `DartLean/Slop/Excellence/NormalFiberCriterion.lean`, whose proof is Serre-free.
-/

namespace DartLean

open scoped TensorProduct

/-- **A regular local ring is integrally closed.**

A regular local ring is a regular ring (`TauCeti.isRegularRing_of_isRegularLocalRing`), and a
regular ring is integrally closed by Serre's criterion (`TauCeti.IsRegularRing.isIntegrallyClosed`). -/
theorem IsRegularLocalRing.isIntegrallyClosed (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    IsIntegrallyClosed A :=
  TauCeti.IsRegularRing.isIntegrallyClosed A

/-- **A regular ring is normal** (in the Stacks sense of `IsNormalRing`: every localization at a
prime is an integrally closed domain).  Immediate from `IsRegularLocalRing.isIntegrallyClosed`
applied to each `A_p`, which is regular local by definition of `IsRegularRing`. -/
theorem IsRegularRing.isNormalRing (A : Type u) [CommRing A] [IsRegularRing A] : IsNormalRing A := by
  intro p hp
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_localization p
  have : IsDomain (Localization.AtPrime p) := isDomain_of_isRegularLocalRing _
  exact ⟨inferInstance, IsRegularLocalRing.isIntegrallyClosed _⟩

/-- **The fibre criterion for normality**, in the *local* form of Matsumura, *Commutative Ring
Theory*, Corollary to Theorem 23.9 (ii), p. 184 (verified verbatim against Matsumura 1986;
the non-local form is [Stacks 0C22](https://stacks.math.columbia.edu/tag/0C22) = Lemma 10.163.8):

> Let `(A, m)` and `(B, n)` be Noetherian local rings and `A → B` a local homomorphism with `B`
> flat over `A`.  If both `A` and the fibre rings `B ⊗_A κ(p)`, `p ∈ Spec A`, are normal, then so
> is `B`.

Stated in the local form because that is what `T_366` needs; the locality hypotheses are in fact
unused, and the proof simply invokes the general (non-local) statement
`DartLean.IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing` in
`DartLean/Slop/Excellence/NormalFiberCriterion.lean`.

That proof goes through `DartLean.isNormalRing_of_forall_isPrime`
(`DartLean/Slop/CommutativeAlgebra/NormalityCriterion.lean`) rather than through Serre's criterion and the ascent of
`(Rk)`/`(Sk)` along flat local homomorphisms, which TauCeti does not have. -/
@[stacks 0C22]
theorem IsNormalRing.of_flat_of_normal_fibers (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (hA : IsNormalRing A)
    (hfib : ∀ (p : Ideal A) (_hp : p.IsPrime), IsNormalRing (p.ResidueField ⊗[A] B)) :
    IsNormalRing B :=
  IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing hA hfib

/-- **Ascent of normality to the completion.**  A Noetherian local ring which is normal and whose
formal fibres are geometrically regular has normal `m`-adic completion.

This is [Stacks 0C23](https://stacks.math.columbia.edu/tag/0C23) (Lemma 15.53.6) and the content of
`T_366`.  The ingredients used here are all available: `R̂` is Noetherian (mathlib PR #38331),
`R`-flat (`AdicCompletion.flat_of_isNoetherian`), and each formal fibre `κ(p) ⊗_R R̂` is a regular
ring, hence normal by `IsRegularRing.isNormalRing`.  Only the fibre criterion itself is assumed. -/
theorem isNormalRing_localCompletion {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hnorm : IsNormalRing R) (h : HasGeometricallyRegularFormalFibers R) :
    IsNormalRing (localCompletion R) := by
  refine IsNormalRing.of_flat_of_normal_fibers R (localCompletion R) hnorm ?_
  intro p hp
  have : IsRegularRing (p.ResidueField ⊗[R] localCompletion R) := h.isRegularRing_fiber p
  exact IsRegularRing.isNormalRing _

end DartLean
