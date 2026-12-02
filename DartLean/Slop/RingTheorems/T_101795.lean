module

public import DartLean.Slop.Excellence.J2AlmostMaximalSeparation
public import DartLean.Slop.Divisibility.ACCPOrder
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.RingTheory.LocalProperties.Basic

@[expose] public section

/-! # J-2 almost maximal domains satisfy ACC on principal ideals

The maximal localizations are separated for their maximal-adic filtrations, so the adic orders
give local ACC on principal ideals. In an increasing chain beginning with a nonzero ideal, only
the finitely many maximal ideals containing that ideal contribute nonconstant local chains.
Brandal's Theorem 2.9 supplies the finite character and the local almost maximality used here.
No published source for this implication was found.
-/

universe u

namespace DartLean

open IsLocalRing

private theorem accp_of_isJ2_of_almostMaximal {D : Type u} [CommRing D] [IsDomain D]
    (hJ : IsJ2 D) (hhl : IsHLocal D) (hAMD : IsLocallyAlmostMaximal D) : P_88.left D := by
  classical
  change WellFoundedGT {I : Ideal D // I.IsPrincipal}
  apply wellFoundedGT_iff_monotone_chain_condition.mpr
  intro f
  by_cases hzero : ∀ n : ℕ, (f n).val = ⊥
  · exact ⟨0, fun n _ => Subtype.ext ((hzero 0).trans (hzero n).symm)⟩
  push Not at hzero
  obtain ⟨k, hk⟩ := hzero
  let S := (hhl.finite_maximal (f k).val hk).toFinset
  have stable (m : Ideal D) (hm : m.IsMaximal) :
      ∃ N : ℕ, ∀ n ≥ N,
        ((f N).val.map (algebraMap D (Localization.AtPrime m))) =
          ((f n).val.map (algebraMap D (Localization.AtPrime m))) := by
    let A := Localization.AtPrime m
    let φ := algebraMap D A
    let g : ℕ →o {I : Ideal A // I.IsPrincipal} :=
      ⟨fun n => ⟨(f n).val.map φ, by
        obtain ⟨a, ha⟩ := (f n).property
        refine ⟨φ a, ?_⟩
        change (f n).val.map φ = Ideal.span {φ a}
        change (f n).val = Ideal.span {a} at ha
        rw [ha, Ideal.map_span, Set.image_singleton]⟩,
        fun _ _ h => Ideal.map_mono (f.monotone h)⟩
    have hacc := wellFoundedGT_isPrincipal_of_isLocal (maximalIdeal A)
      (fun a ha => (mem_maximalIdeal a).mpr ha) (J2AlmostMaximal.separated_at_maximal hJ hAMD m)
    obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hacc g
    exact ⟨N, fun n hn => congrArg Subtype.val (hN n hn)⟩
  have stable_on (m : Ideal D) (hm : m ∈ S) :
      ∃ N : ℕ, ∀ n ≥ N,
        letI : m.IsMaximal := ((Set.Finite.mem_toFinset _).mp hm).1
        ((f N).val.map (algebraMap D (Localization.AtPrime m))) =
          ((f n).val.map (algebraMap D (Localization.AtPrime m))) :=
    stable m ((Set.Finite.mem_toFinset _).mp hm).1
  choose T hT using stable_on
  let N := max k (S.attach.sup fun m => T m.val m.property)
  refine ⟨N, fun n hn => Subtype.ext (Ideal.eq_of_localization_maximal fun m hm => ?_)⟩
  by_cases hmS : m ∈ S
  · have hTN : T m hmS ≤ N := (Finset.le_sup (f := fun m : S => T m.val m.property)
        (Finset.mem_attach S ⟨m, hmS⟩)).trans (le_max_right _ _)
    exact (hT m hmS N hTN).symm.trans (hT m hmS n (hTN.trans hn))
  · have hnot : ¬ (f k).val ≤ m := fun hle =>
      hmS ((Set.Finite.mem_toFinset _).mpr ⟨hm, hle⟩)
    have hmap (i : ℕ) (hi : k ≤ i) :
        (f i).val.map (algebraMap D (Localization.AtPrime m)) = ⊤ :=
      IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime m)
        fun hle => hnot (le_trans (f.monotone hi) hle)
    rw [hmap N (le_max_left _ _), hmap n ((le_max_left _ _).trans hn)]

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101795 : P_134 R ∧ P_169 R → P_88.left R := by
  rintro ⟨⟨hc, hJ⟩, hAMD⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨hdom, hhl, hloc⟩ := P_169_iff.mp hAMD
  exact accp_of_isJ2_of_almostMaximal hJ hhl hloc

/-- The right-handed conclusion follows by commutativity. -/
theorem T_101795_right : P_134 R ∧ P_169 R → P_88.right R := by
  intro h
  let _ : IsMulCommutative R := h.1.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_88.well_defined (RingEquiv.toOpposite R) (T_101795 h)

end DartLean
