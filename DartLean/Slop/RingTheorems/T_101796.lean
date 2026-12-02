module

public import DartLean.Slop.Excellence.J2AlmostMaximalSeparation
public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative

@[expose] public section

/-! # J-2 almost maximal domains are semi-Noetherian

At any maximal localization, separation means that an ideal `N` satisfying `𝔪N = N` lies in
every power of the maximal ideal and therefore vanishes. The resulting local semi-Noetherian
property descends to the domain. No published source for this implication was found.
-/

universe u

namespace DartLean

open IsLocalRing

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101796 : P_134 R ∧ P_169 R → P_176.left R := by
  rintro ⟨⟨hc, hJ⟩, hAMD⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨hdom, -, hloc⟩ := P_169_iff.mp hAMD
  obtain ⟨m, hm, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  apply P_176_of_isDomain_of_localization m
  refine P_176_of_forall_exists_maximal_mul_ne fun N hN => ⟨maximalIdeal _, inferInstance, ?_⟩
  intro heq
  have hp : ∀ n : ℕ, N ≤ maximalIdeal _ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← heq]
      exact Ideal.mul_mono_right ih
  exact hN (eq_bot_iff.mpr fun x hx => (Ideal.mem_bot).mpr
    (J2AlmostMaximal.separated_at_maximal hJ hloc m x fun n => hp n hx))

/-- The right-handed conclusion follows by commutativity. -/
theorem T_101796_right : P_134 R ∧ P_169 R → P_176.right R := by
  intro h
  let _ : IsMulCommutative R := h.1.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P_176.well_defined (RingEquiv.toOpposite R) (T_101796 h)

end DartLean
