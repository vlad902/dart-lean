module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.RingProperties.P_84.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101881` — right duo local right mininjective with nonzero right socle ⟹ simple right socle

This project's own proof, adapting W. K. Nicholson and M. F. Yousif, *Mininjective rings*,
J. Algebra 187 (1997), p. 550, Remark 1.4 ("A commutative local ring `R` is mininjective if and
only if `soc(R)` is simple or zero") to replace commutativity by one-sided duo.  The paper does not
state this version.

Proof (left-handed): for minimal left ideals `Ra`, `Rb` the annihilators `l(a)`, `l(b)` are maximal
left ideals (`R/l(a) ≅ Ra`), hence equal since `R` is local.  Left mininjectivity then gives
`b ∈ aR ⊆ Ra` (left duo), so `Rb ≤ Ra` and the two atoms coincide.  So there is exactly one
minimal left ideal, and the socle (their supremum) is it.  Only left duo is used (the row's right
duo is the mirror).  The other-sided variant (`2:84 ∧ 0:23 ∧ 3:179 ∧ 3:100 ⟹ 3:98`) is false: it
clashes with e.g. `RING_38` in the ring table. -/

variable {R : Type u} [Ring R]

/-- In a local ring there is at most one maximal left ideal. -/
theorem isMaximal_unique_of_isLocalRing [IsLocalRing R] {I J : Ideal R} (hI : I.IsMaximal)
    (hJ : J.IsMaximal) : I = J := by
  by_contra hne
  have hsup : I ⊔ J = ⊤ := by
    by_contra hs
    exact hne ((hI.eq_of_le hs le_sup_left).trans (hJ.eq_of_le hs le_sup_right).symm)
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ J)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hxy with h | h
  · exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hx h)
  · exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hy h)

/-- **T_101881, left-handed form**: left duo ∧ local ∧ left mininjective ∧ nonzero left socle ⟹
simple left socle. -/
theorem T_101881_left (hduo : P_84.left R) (hloc : P_23 R) (hmi : P_179.left R)
    (hsoc : P_100.left R) : P_98.left R := by
  have _ : IsLocalRing R := hloc
  change Ring.socle R ≠ ⊥ at hsoc
  change IsSimpleModule R (Ring.socle R)
  rw [isSimpleModule_iff_isAtom]
  rw [socle_eq_sSup_atoms] at hsoc ⊢
  have hne : ∃ p : Ideal R, IsAtom p := by
    by_contra hno
    push Not at hno
    apply hsoc
    rw [sSup_eq_bot]
    exact fun p hp => absurd hp (hno p)
  obtain ⟨p, hp⟩ := hne
  have key : ∀ q : Ideal R, IsAtom q → q = p := by
    intro q hq
    obtain ⟨a, haq, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
    obtain ⟨b, hbq, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq.1
    obtain rfl : Ideal.span ({a} : Set R) = p :=
      (hp.le_iff.1 ((Ideal.span_singleton_le_iff_mem _).2 haq)).resolve_left
        fun h => ha0 (Ideal.span_singleton_eq_bot.1 h)
    obtain rfl : Ideal.span ({b} : Set R) = q :=
      (hq.le_iff.1 ((Ideal.span_singleton_le_iff_mem _).2 hbq)).resolve_left
        fun h => hb0 (Ideal.span_singleton_eq_bot.1 h)
    have heq := isMaximal_unique_of_isLocalRing (MinInjKasch.isMaximal_leftAnnihilator_of_isAtom hp)
      (MinInjKasch.isMaximal_leftAnnihilator_of_isAtom hq)
    obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi a b hp fun x hx => by
      have : x ∈ leftAnnihilator ({a} : Set R) := by simpa using hx
      rw [heq] at this
      simpa using this
    have hle : Ideal.span ({b} : Set R) ≤ Ideal.span ({a} : Set R) := by
      have := hduo (Ideal.span ({a} : Set R))
      rw [Ideal.span_singleton_le_iff_mem, hc]
      exact Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self a)
    exact ((hp.le_iff.1 hle).resolve_left hq.1)
  have : sSup {p : Ideal R | IsAtom p} = p := by
    refine le_antisymm (sSup_le fun q hq => (key q hq).le) (le_sSup hp)
  rw [this]; exact hp

/-- **T_101881** (`3:84 ∧ 0:23 ∧ 3:179 ∧ 3:100 ⟹ 3:98`): a right duo local right mininjective
ring with nonzero right socle has simple right socle. -/
@[dart_ring_theorem]
theorem T_101881 : P_84.right R ∧ P_23 R ∧ P_179.right R ∧ P_100.right R → P_98.right R :=
  fun ⟨h84, h23, h179, h100⟩ =>
    T_101881_left (R := Rᵐᵒᵖ) h84 (P_23.symmetric h23) h179 h100

end DartLean
