module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.RingTheorems.T_460
public import DartLean.Slop.RingTheorems.T_61

@[expose] public section

universe u

namespace DartLean

/-! # `T_620` — a right nonsingular, right CS ring is Baer

DART `LOG_000620`: *"ring is nonsingular on the right AND ring is CS on the right ===> ring is
Baer"* (`CITE_000731`: A. W. Chatters and S. M. Khuri, *Endomorphism rings of modules over
non-singular CS rings*, J. London Math. Soc. (2) **21** (1980), 434–444, Theorem 2.1, p. 435).
The same statement is G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions of Rings and
Modules*, Birkhäuser (2013), Theorem 3.3.1 / Example 3.1.4(v).

Side code `3` is transcribed literally as `.right`; the left–right mirror
`DartLean.P_7_of_P_110_left_of_P_73_left` holds too.  `T_620_rickart` replaces *right
nonsingular* by *right Rickart* (BPR Exercise 3.3.6, Birkenmeier–Kim–Park).  That is no new rule:
right Rickart ⟹ right nonsingular is DaRT's own `LOG_000061` (`T_61`).

Proof (left-handed): in a left nonsingular ring every left annihilator is a closed left ideal;
CS puts `l(X)` essentially inside a summand `R e`, and closedness gives `l(X) = R e`
(`exists_isIdempotentElem_leftAnnihilator`).  Baer is left–right symmetric (`P_7` is a
`SymmetricRingProperty`), so the right-handed hypotheses are handled by passing to `Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_620`**: a left CS, left nonsingular ring is Baer. -/
theorem P_7_of_P_110_left_of_P_73_left (h110 : P_110.left R) (h73 : P_73.left R) : P_7 R := by
  intro X
  obtain ⟨e, he, hmem⟩ :=
    exists_isIdempotentElem_leftAnnihilator h73 (isCSRing_of_P_110 h110) X
  refine (P7.isCompl_iff_eq_span _).mpr ⟨e, he, ?_⟩
  ext r
  rw [hmem, Ideal.mem_span_singleton']
  exact ⟨fun h => ⟨r, h⟩, fun ⟨a, ha⟩ => by rw [← ha, mul_assoc, he.eq]⟩

/-- DART `LOG_000620` (Chatters–Khuri, Thm 2.1): a right nonsingular, right CS ring is Baer. -/
@[dart_ring_theorem]
theorem T_620 : P_73.right R ∧ P_110.right R → P_7 R :=
  fun ⟨h73, h110⟩ => (SymmetricRingProperty.symmetric_iff' R P_7).2
    (P_7_of_P_110_left_of_P_73_left (R := Rᵐᵒᵖ) h110 h73)

/-- BPR Exercise 3.3.6: a right CS, right Rickart ring is Baer (and right nonsingular).  This is
`T_620` composed with DaRT's `LOG_000061` (right Rickart ⟹ right nonsingular). -/
theorem T_620_rickart (h110 : P_110.right R) (h72 : P_72.right R) :
    P_7 R ∧ P_73.right R :=
  have h73 : P_73.right R := T_61 (R := Rᵐᵒᵖ) h72
  ⟨T_620 ⟨h73, h110⟩, h73⟩

end DartLean
