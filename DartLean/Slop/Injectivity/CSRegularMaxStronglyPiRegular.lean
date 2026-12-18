module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Injectivity.DFRegularSIQuotient
public import DartLean.Slop.Injectivity.SPRRegularSelfInjective
public import DartLean.Slop.Regular.DirectlyInfiniteNotMax
public import DartLean.Slop.Regular.SimpleRegularNotMax
public import DartLean.Slop.RingProperties.P_45.Meta
public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.RingTheorems.T_39
public import DartLean.Slop.Socle.MarkovMaxPI

@[expose] public section

/-! # Regular, CS, max, Dedekind finite rings are strongly π-regular

`CSRegularMax.P_45_of_isCSRing`: a von Neumann regular, left CS, Dedekind finite ring that is a max
ring on either side is strongly π-regular.

No published source is known; the proof combines Goodearl's structure theory of regular
self-injective rings (*Von Neumann Regular Rings*, Pitman, 1979) with
`SimpleRegularNotMax.not_P_148_left` / `not_P_148_right`.

1. `SPRRegularSI.exists_split_abelian` (Goodearl 13.17) splits `S` along a central idempotent into a
   strongly regular corner, which is strongly π-regular (`T_39`), and a left self-injective corner
   `B`, which inherits regularity, Dedekind finiteness and the max condition.
2. Each maximal two-sided quotient of `B` is simple, regular, Dedekind finite, left self-injective
   (`DFRegularSIQuotient.maximal_quotient_isSimple_regular_df_injective`) and max on the given
   side.  Such a ring is Artinian, so `B` is strongly π-regular
   (`DFRegularSIQuotient.P_45_of_forall_maximal_quotient_isArtinian`).
-/

namespace DartLean.CSRegularMax

universe u

variable {S : Type u} [Ring S]

/-- A von Neumann regular, left self-injective, Dedekind finite ring that is a max ring on either
side is strongly π-regular. -/
theorem P_45_of_injective (hreg : IsVonNeumannRegular S) (hinj : Module.Injective S S)
    (hmax : P_148.left S ∨ P_148.right S) (hdf : IsDedekindFiniteMonoid S) : P_45 S := by
  refine DFRegularSIQuotient.P_45_of_forall_maximal_quotient_isArtinian hreg hinj hdf
    fun M hM => ?_
  obtain ⟨hsimM, hregM, hdfM, hinjM⟩ :=
    DFRegularSIQuotient.maximal_quotient_isSimple_regular_df_injective hreg hinj hdf M hM
  by_contra hnotArt
  rcases hmax with h | h
  · exact SimpleRegularNotMax.not_P_148_left hsimM hnotArt hregM hinjM hdfM
      (MarkovMaxPI.P_148_left_of_surjective M.ringCon.mk' M.ringCon.mk'_surjective h)
  · exact SimpleRegularNotMax.not_P_148_right hsimM hnotArt hregM hinjM hdfM
      (MarkovMaxPI.P_148_right_of_surjective M.ringCon.mk' M.ringCon.mk'_surjective h)

/-- A von Neumann regular, left CS, Dedekind finite ring that is a max ring on either side is
strongly π-regular. -/
theorem P_45_of_isCSRing (hreg : IsVonNeumannRegular S) (hcs : IsCSRing S)
    (hmax : P_148.left S ∨ P_148.right S) (hdf : IsDedekindFiniteMonoid S) : P_45 S := by
  obtain ⟨u, hu, huc, h12, hinj⟩ := SPRRegularSI.exists_split_abelian hreg hcs
  exact SPRRegularSI.left_of_central_corners (P := P_45) MP_5_P_45 hu huc (T_39 h12)
    (P_45_of_injective (Corner.isVonNeumannRegular hu.one_sub hreg) hinj
      (hmax.imp (MP_7_P_148 hu.one_sub) (InjectiveNoMaximal.P_148_right_corner hu.one_sub))
      (MP_7_P_41 hu.one_sub hdf))

end DartLean.CSRegularMax
