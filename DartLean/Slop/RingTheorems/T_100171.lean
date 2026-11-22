module

public import DartLean.Slop.Injectivity.SemiperfectMininjective
public import DartLean.Slop.RingTheorems.T_460
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100171` — semiperfect, right simple-injective, essential right socle

**Citation** (`T_100171/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 6.16, p. 141: a semiperfect, right simple injective
ring with `soc(eR) ≠ 0` for every local idempotent `e` (implied by `Sr ⊆ess R_R`) is right and
left Kasch (1), right dual and left P-injective (3), right continuous (4) and right and left
finitely cogenerated (7).

**Statement vs entry.**  Exactly the entry.  Left-handed core `T_100171_core`:
* left Kasch: `MinInjKasch.P_81_left_of_P_25` (N-Y Theorem 3.12, by counting annihilators);
* left dual and right P-injective: `T_230`, `T_475`;
* right Kasch: T_100152's `MinInjKasch.P_81_right_of_P_107_left`;
* left CS: `MinInjKasch.P_110_left_of_P_25` (N-Y Lemma 4.2), then left continuous by `T_460`;
* finitely cogenerated on both sides: both socles are finite sums of minimal one-sided ideals
  (`MinInjKasch.exists_finset_rightAnn_jacobson`, on `R` and on `Rᵐᵒᵖ`) and essential.

The proof of left Kasch only uses left *mininjectivity*; a candidate generalization is
 (`25 ∧ 95R ∧ 101R ⟹ 81` both sides). -/

open MulOpposite MinInjKasch SimpleInjectiveQF

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_100171`.** -/
theorem T_100171_core (h25 : P_25 R) (h107 : P_107.left R) (h101 : P_101.left R) :
    (P_81.left R ∧ P_81.right R) ∧ P_95.right R ∧ P_92.left R ∧
      (P_103.left R ∧ P_103.right R) ∧ P_91.left R := by
  classical
  have h24 : P_24 R := h25.1
  have hmi : MinInjective R := minInjective_of_P_107 h107
  have h81L : P_81.left R := P_81_left_of_P_25 h25 hmi h101
  have h91L : P_91.left R := T_230 ⟨h81L, h107⟩
  have h95R : P_95.right R := T_475 h91L
  have hmiR : MinInjective Rᵐᵒᵖ := minInjective_of_P_95 h95R
  have h81R : P_81.right R := P_81_right_of_P_107_left h107 h81L h24
  have hlJ : IsEssential (leftAnnihilator (Ring.jacobson R : Set R)) :=
    h101.mono fun s hs => (mem_leftAnnihilator).2 fun j hj => socle_mul_eq_zero hmi hj hs
  have h92L : P_92.left R := T_460 ⟨P_110_left_of_P_25 h25 h91L hlJ, h81R⟩
  -- right finitely cogenerated
  have h103R : P_103.right R := by
    obtain ⟨s, hs, hmem⟩ := exists_finset_rightAnn_jacobson hmi h81L h24
    refine P_103_left_of_le_iSup (R := Rᵐᵒᵖ) s hs fun K hK hbot => ?_
    obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).1 hK
    obtain ⟨c, hc0, hcJ⟩ := exists_mul_mem_rightAnn_jacobson h107 h81L (b := y.unop)
      (by simpa using hy0)
    have h1 : op (y.unop * c) ∈ (⨆ A ∈ s, A) ⊓ K := by
      refine ⟨hmem _ hcJ, ?_⟩
      rw [op_mul, op_unop]
      exact Ideal.mul_mem_left K _ hyK
    rw [hbot, Submodule.mem_bot] at h1
    exact hc0 (op_injective (h1.trans op_zero.symm))
  -- left finitely cogenerated
  have h103L : P_103.left R := by
    obtain ⟨s', hs', hmem'⟩ := exists_finset_rightAnn_jacobson (R := Rᵐᵒᵖ) hmiR h81R
      (P_24.symmetric h24)
    set e := (RingEquiv.opOp R).idealComapOrderIso
    refine P_103_left_of_le_iSup (s'.image e) (fun B hB => ?_) (h101.mono fun x hx => ?_)
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      rcases hs' A hA with h | h
      · exact Or.inl (e.isAtom_iff A |>.2 h)
      · exact Or.inr (by rw [h, map_bot])
    · have hJx : ∀ j ∈ Ring.jacobson Rᵐᵒᵖ, j * op x = 0 := fun j hj => by
        have := socle_mul_eq_zero hmi
          (TauCeti.Ring.mem_jacobson_mulOpposite_iff.1 hj) hx
        rw [← op_unop j, ← op_mul, this, op_zero]
      have h1 : x ∈ e (⨆ A ∈ s', A) := by
        rw [RingEquiv.idealComapOrderIso_apply, Ideal.mem_comap]
        exact hmem' _ hJx
      have hle : e (⨆ A ∈ s', A) ≤ ⨆ B ∈ s'.image e, B := by
        simp only [OrderIso.map_iSup]
        exact iSup₂_le fun A hA => le_biSup (fun B => B) (Finset.mem_image_of_mem e hA)
      exact hle h1
  exact ⟨⟨h81L, h81R⟩, h95R, h92L, ⟨h103L, h103R⟩, h91L⟩

/-- **Generalization of the Kasch part of `T_100171`, not part of its statement** (N-Y Theorem 3.12(1):
right minfull rings are Kasch on both sides): *semiperfect ∧ right P-injective ∧ essential right
socle ⟹ Kasch on both sides* — only right *mininjectivity* is used.  It is new relative to DaRT's rules, with no
ring-table clash.  Not given a `LOG` row here. -/
theorem T_100171_kasch : P_25 R ∧ P_95.right R ∧ P_101.right R →
    P_81.left R ∧ P_81.right R := by
  rintro ⟨h25, h95, h101⟩
  have h25' := P_25.symmetric h25
  exact ⟨(RingProperty.left_iff_right_op R).2
      (P_81_right_of_P_25 (R := Rᵐᵒᵖ) h25' (minInjective_of_P_95 h95) h101),
    P_81_left_of_P_25 (R := Rᵐᵒᵖ) h25' (minInjective_of_P_95 h95) h101⟩

/-- **T_100171** (DaRT side codes `0, 3, 3 ⟹ 1, 2, 3, 1, 3`): *semiperfect ∧ right simple-injective ∧
essential right socle ⟹ Kasch on both sides ∧ left P-injective ∧ right continuous ∧ finitely
cogenerated on both sides ∧ right dual*. -/
@[dart_ring_theorem]
theorem T_100171 : P_25 R ∧ P_107.right R ∧ P_101.right R →
    (P_81.left R ∧ P_81.right R) ∧ P_95.left R ∧ P_92.right R ∧
      (P_103.left R ∧ P_103.right R) ∧ P_91.right R := by
  rintro ⟨h25, h107, h101⟩
  obtain ⟨⟨h81L, h81R⟩, h95R, h92L, ⟨h103L, h103R⟩, h91L⟩ :=
    T_100171_core (R := Rᵐᵒᵖ) (P_25.symmetric h25) h107 h101
  exact ⟨⟨(RingProperty.left_iff_right_op R).2 h81R, h81L⟩,
    (RingProperty.left_iff_right_op R).2 h95R, h92L,
    ⟨(RingProperty.left_iff_right_op R).2 h103R, h103L⟩, h91L⟩

end DartLean
