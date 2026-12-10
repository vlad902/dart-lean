module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.UniformAnnihilatorHelpers
public import DartLean.Slop.Socle.SocleAtom

/-!
# `T_101920` — right uniform ∧ ACC on right annihilators ∧ nonzero left socle ⟹ local ∧ semiprimary

**Proof.**  Let `Z = Z(R_R)` be the right singular ideal.
1. ACC on right annihilators makes `Z` nilpotent (Mewborn–Winton; Chatters–Hajarnavis, *Rings
   with Chain Conditions*, Theorem 1.6; Lam, *Lectures on Modules and Rings*, Theorem 7.15).
2. Let `Ry` be a minimal left ideal.  If `x * y = 0` then `y ≠ 0` lies in the right annihilator of
   `x`, which is essential by right uniformity, so `x ∈ Z`.  For `a ∉ Z` we get `R a y = R y`, so
   `(1 - b a) y = 0` for some `b`, `1 - b a ∈ Z` is nilpotent and `a` has a left inverse.  Elements
   outside the two-sided ideal `Z` are therefore units and elements of `Z` are nilpotent: `R` is
   local and `J(R) ⊆ Z` (`UniformAnnihilator.isLocalRing_and_jacobson_le`).
3. `J(R)` is nilpotent, and a local ring with nilpotent radical is semiprimary (`T_96`, `T_93`).

This project's own argument.  Lam LMR §7 and Chatters–Hajarnavis Ch. 1 contain only the
Mewborn–Winton ingredient, not this rule.  It compares with `T_101818`, which uses the right
socle (and ACC on principal left ideals) instead of the left socle.
-/

@[expose] public section

namespace DartLean

open GoldieAnnihilatorTransfer UniformAnnihilator

/-- **T_101920**: a right uniform ring with ACC on right annihilators and nonzero left socle is
local and semiprimary. -/
@[dart_ring_theorem]
theorem T_101920 {R : Type*} [Ring R] :
    P_105.right R ∧ P_89.right R ∧ P_100.left R → P_23 R ∧ P_20 R := by
  rintro ⟨h105, h89, h100⟩
  have hsoc : Ring.socle R ≠ ⊥ := h100
  obtain ⟨T, hT, -⟩ := SocleAtom.exists_isAtom_le_of_le_socle le_rfl hsoc
  have hZnil := rightSingularIdeal_nilpotent h89
  obtain ⟨hloc, hJ⟩ :=
    isLocalRing_and_jacobson_le h105 (fun _ hz => isNilpotent_of_mem hZnil hz) hT
  have h23 : P_23 R := hloc
  have hZJ : rightSingularIdeal R ≤ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent
      (fun _ hz => isNilpotent_of_mem hZnil hz)
  have h21 : P_21 R := by
    change IsNilpotent (Ring.jacobson R)
    rw [le_antisymm hJ hZJ]
    exact hZnil
  exact ⟨h23, T_93.mpr ⟨h21, (T_96 h23).1⟩⟩

end DartLean
