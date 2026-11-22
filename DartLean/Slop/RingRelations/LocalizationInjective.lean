module

public import Mathlib.RingTheory.Localization.Defs

/-!
# Injectivity of `IsLocalization.map` between two localizations of injective-image submonoids

If `R`, `P` are commutative rings with `S = Loc_M(R)`, `Q = Loc_T(P)`, a ring hom `g : R →+* P`
with `M ≤ T.comap g`, and both structure maps `algebraMap R S`, `algebraMap P Q` are injective,
then `IsLocalization.map Q g hy : S →+* Q` is injective provided `g` itself is injective.

Used to embed one localization of `ℤ` as a subring of another (`RR_45`, `RR_47`): with `g = id`,
this handles "localizing at a smaller multiplicative set embeds in localizing at a larger one".
-/

@[expose] public section

namespace DartLean

theorem isLocalization_map_injective {R P S Q : Type*} [CommRing R] [CommRing P] [CommRing S]
    [CommRing Q] {M : Submonoid R} {T : Submonoid P} [Algebra R S] [IsLocalization M S]
    [Algebra P Q] [IsLocalization T Q] {g : R →+* P} (hy : M ≤ T.comap g)
    (hg : Function.Injective g) (hMS : Function.Injective (algebraMap R S))
    (hPQ : Function.Injective (algebraMap P Q)) :
    Function.Injective (IsLocalization.map Q g hy : S →+* Q) := by
  rw [IsLocalization.map, IsLocalization.lift_injective_iff]
  intro x y
  rw [hMS.eq_iff, RingHom.comp_apply, RingHom.comp_apply, hPQ.eq_iff, hg.eq_iff]

end DartLean
