module

public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.RingProperties.P_44.Def

@[expose] public section

universe u

/-! # `T_100843` — right McCoy ∧ nonzero left socle ⟹ invariant basis number

**Proof.**  Elementary; no literature source is known.  Let `W` be a minimal left ideal
and `0 ≠ w ∈ W`, so `W = R w` and `N = l(w)` is a maximal left ideal with `N w = 0`.  By
`McCoyKaschQD.mul_mem_of_P_156_right` (T_100832: in a right McCoy ring a maximal left ideal with
nonzero right annihilator is two-sided) `N` is two-sided, so `N W = N R w ⊆ N w = 0`: the left
annihilator of the single element `w` already kills `W`.  Then `R / N` embeds in `W`, so it is a
nontrivial left Noetherian ring (in fact a division ring), hence has IBN, and IBN pulls back along
`R ↠ R / N` (`NonIBNSocle.invariantBasisNumber_of_ann`).
-/

namespace DartLean

variable {R : Type u} [Ring R]

/-- **T_100843** (matching `T_100843/LOG.yaml`, side codes `3:156 ∧ 2:100 ⟹ 0:44`): *right McCoy ∧
nonzero left socle ⟹ invariant basis number.* -/
@[dart_ring_theorem]
theorem T_100843 : P_156.right R ∧ P_100.left R → P_44 R := by
  rintro ⟨h156, h100⟩
  obtain ⟨W, hW⟩ := NonIBNSocle.exists_isAtom h100
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  have : IsSimpleModule R W := isSimpleModule_iff_isAtom.mpr hW
  have hw0' : (⟨w, hwW⟩ : W) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let N : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R W ⟨w, hwW⟩)
  have hmemN : ∀ a, a ∈ N ↔ a * w = 0 := fun a => by
    simp [N, Subtype.ext_iff]
  have hN : N.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal R hw0'
  refine NonIBNSocle.invariantBasisNumber_of_ann hW {w} (by simpa using hwW) fun a ha v hv => ?_
  have haN : a ∈ N := (hmemN a).mpr (ha w (Finset.mem_singleton_self w))
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hw0' ⟨v, hv⟩
  have hv' : v = r * w := by
    have := congrArg Subtype.val hr
    simpa using this.symm
  have := McCoyKaschQD.mul_mem_of_P_156_right h156 hN hw0 (fun n hn => (hmemN n).mp hn) a haN r
  rw [hv', ← mul_assoc]
  exact (hmemN _).mp this

/-- **T_100843, mirror** (`2:156 ∧ 3:100 ⟹ 0:44`), applied to `Rᵐᵒᵖ`. -/
theorem T_100843_right : P_156.left R ∧ P_100.right R → P_44 R := fun ⟨h156, h100⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_44).mpr
    (T_100843 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op (P := P_156) R).mp h156, h100⟩)

end DartLean
