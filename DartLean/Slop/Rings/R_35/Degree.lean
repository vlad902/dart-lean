module

public import DartLean.Slop.Rings.R_35.Def

@[expose] public section

namespace DartLean

/-! # The normal-form degree of `RING_000035` is additive

`R_35.Norm.deg r` is the greatest length of a reduced word in the normal form of `r`.  The
domain proof in `Def.lean` (Cohn's argument for `U_{2,2}`) actually shows that the top-degree part
of a product is the (nonzero) graded product of the top-degree parts; here that is recorded as
`deg (f g) = deg f + deg g`.  Elements of degree `0` are the rationals. -/

namespace R_35.Norm

open Finsupp

/-- The degree of `r`: the greatest length of a reduced word in its normal form. -/
noncomputable def deg (r : R_35) : ℕ := degM (psi r)

theorem psi_mem_Flt (r : R_35) : psi r ∈ Flt (deg r + 1) := by
  rw [Flt, Finsupp.mem_supported]
  intro W hW
  exact Nat.lt_succ_of_le (le_degM hW)

theorem phi_psi (r : R_35) : phi (psi r) = r := by
  obtain ⟨m, hm, rfl⟩ := exists_rep r
  rw [psi_phi hm]

/-- The top-degree coefficient of a product is nonzero (extracted from
`R_35.Norm.mul_ne_zero_of_ne_zero`). -/
theorem exists_top {f g : R_35} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ P : List (Fin 8), P.length = deg f + deg g ∧ psi (f * g) P ≠ 0 := by
  obtain ⟨a', a'', hae, ha', ha'', ha'0⟩ := split (psi f) (psi_mem_Vred f) (psi_ne_zero hf)
  obtain ⟨b', b'', hbe, hb', hb'', hb'0⟩ := split (psi g) (psi_mem_Vred g) (psi_ne_zero hg)
  obtain ⟨P, hPlen, hPne⟩ := barmul_ne_zero ha' hb' ha'0 hb'0
  have hA' : a' ∈ Flt (degM (psi f) + 1) :=
    (Finsupp.supported_mono fun W hW => by simp [hW.2]) ha'
  have hB' : b' ∈ Flt (degM (psi g) + 1) :=
    (Finsupp.supported_mono fun W hW => by simp [hW.2]) hb'
  set zz : NM := (Tact a' b' - barmul a' b') + Tact a' b'' + Tact a'' b' + Tact a'' b'' with hzz
  have hdecomp : Tact (psi f) (psi g) = barmul a' b' + zz := by
    rw [hzz, hae, hbe]
    simp only [map_add, LinearMap.add_apply]
    abel
  have hz : zz ∈ Flt (degM (psi f) + degM (psi g)) := by
    rw [hzz]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Tact_sub_barmul ha' hb'
    · exact Tact_mem_Flt hA' hb''
    · exact Tact_mem_Flt' ha'' hB'
    · exact Tact_mem_Flt' ha'' ((Flt_mono (Nat.le_succ _)) hb'')
  refine ⟨P, hPlen, ?_⟩
  rw [psi_mul, hdecomp, Finsupp.add_apply, apply_eq_zero_of_mem_Flt hz (by rw [hPlen]),
    add_zero]
  exact hPne

theorem deg_mul {f g : R_35} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f * g) = deg f + deg g := by
  obtain ⟨P, hPlen, hPne⟩ := exists_top hf hg
  refine le_antisymm ?_ (hPlen ▸ le_degM (Finsupp.mem_support_iff.2 hPne))
  have hmem : psi (f * g) ∈ Flt (deg f + deg g + 1) := by
    rw [psi_mul]
    have := Tact_mem_Flt (psi_mem_Flt f) (psi_mem_Flt g)
    rwa [show deg f + (deg g + 1) = deg f + deg g + 1 by omega] at this
  refine Finset.sup_le fun W hW => ?_
  rw [Flt, Finsupp.mem_supported] at hmem
  exact Nat.lt_succ_iff.1 (hmem hW)

/-- A nonzero element of degree `0` is a nonzero rational, hence a unit. -/
theorem isUnit_of_deg_eq_zero {r : R_35} (hr : r ≠ 0) (h0 : deg r = 0) : IsUnit r := by
  have hmem := psi_mem_Flt r
  rw [h0] at hmem
  have hpsi : psi r = single [] (psi r []) := by
    ext W
    cases W with
    | nil => simp
    | cons l W =>
      rw [Finsupp.single_apply, apply_eq_zero_of_mem_Flt hmem (by simp)]
      simp
  have hr' : r = algebraMap ℚ R_35 (psi r []) := by
    conv_lhs => rw [← phi_psi r, hpsi]
    rw [phi, Finsupp.linearCombination_single, fw_nil, map_one, Algebra.algebraMap_eq_smul_one]
  have hc : psi r [] ≠ 0 := fun hc => hr (by rw [hr', hc, map_zero])
  rw [hr']
  exact (IsUnit.mk0 _ hc).map (algebraMap ℚ R_35)

end R_35.Norm

end DartLean
