module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101880` — left duo with simple right socle ⟹ right mininjective

This project's own proof, adapting W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), p. 550, Remark 1.3 ("If `S_r` is simple as a left ideal then `R` is right
mininjective") to replace commutativity by one-sided duo.  The paper does not state this version.

Proof (left-handed): let `Rk` be minimal and `l(k) ⊆ l(b)`, `b ≠ 0`. Then `Rb` is again minimal
(`x k ↦ x b` is well defined and nonzero on the simple module `Rk`), so both `Rk` and `Rb` are
minimal left ideals inside the simple left socle, hence equal; thus `b = r k ∈ Rk ⊆ kR` by right
duo.  Only right duo is used (the row's left duo is the mirror).  The other-sided variant
(`3:84 ∧ 3:98 ⟹ 3:179`) is false: it clashes with e.g. `R_100135` in the ring table. -/

variable {R : Type u} [Ring R]

/-- **T_101880, left-handed form**: a right duo ring with simple left socle is left
mininjective. -/
theorem T_101880_left (hduo : P_84.right R) (h : P_98.left R) : P_179.left R := by
  have hsoc : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp h
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  have hbatom : IsAtom (Ideal.span ({b} : Set R)) := by
    refine MinInjKasch.isAtom_span_of_forall hb0 fun y hy => ?_
    have hya : y * a ≠ 0 := fun h0 => hy (hb y h0)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (MinInjKasch.mem_span_of_isAtom ha (Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩) hya)
    refine ⟨c, ?_⟩
    have h1 : (1 - c * y) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, hc, sub_self]
    have := hb _ h1
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [← mul_assoc]; exact this.symm
  have hle : ∀ x : R, IsAtom (Ideal.span ({x} : Set R)) → Ideal.span ({x} : Set R) = Ring.socle R :=
    fun x hx => by
      have : Ideal.span ({x} : Set R) ≤ Ring.socle R := by
        rw [socle_eq_sSup_atoms]; exact le_sSup hx
      exact (hsoc.le_iff.mp this).resolve_left hx.1 |>.symm ▸ rfl
  have hbmem : b ∈ Ideal.span ({a} : Set R) := by
    rw [hle a ha, ← hle b hbatom]; exact Ideal.mem_span_singleton_self b
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hbmem
  obtain ⟨c, hc⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo r a
  exact ⟨c, by rw [← hr, hc]⟩

/-- **T_101880** (`2:84 ∧ 3:98 ⟹ 3:179`): left duo with simple right socle ⟹ right mininjective. -/
@[dart_ring_theorem]
theorem T_101880 : P_84.left R ∧ P_98.right R → P_179.right R := fun ⟨h84, h98⟩ =>
  T_101880_left (R := Rᵐᵒᵖ) ((RingProperty.left_iff_right_op R).mp h84) h98

end DartLean
