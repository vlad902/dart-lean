module

public import DartLean.Slop.FPF.FPFNoetherianIndecomposableQF
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.RingTheorems.T_248
public import DartLean.Slop.RingTheorems.T_637
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_115
public import DartLean.Slop.RingTheorems.T_100421
public import DartLean.Slop.RingTheorems.T_100472

@[expose] public section

universe u

namespace DartLean

/-! # `T_100551` — a directly irreducible Noetherian FPF ring with nonzero socle is QF

**Citation** (`T_100551/CITE.yaml`): T. G. Faticoni, *FPF rings I: The Noetherian case*,
Comm. Algebra 13 (1985) 2119–2136, Theorem 2.4: a directly irreducible ring that is FPF and
Noetherian (on both sides) is semiprime or quasi-Frobenius; together with C. Faith and S. Page,
*FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88,
Cambridge University Press (1984), 3.4(1): a directly irreducible semiprime FPF ring is prime.

**Proof.**
* `FPFNoeth.P_11_or_P_19`: such a ring is semiprime or QF (the non-semiprime half is
  `FPFNoeth.P_19_of_P_38_of_not_P_11` in `DartLean/Slop/FPF/FPFNoetherianIndecomposableQF.lean`).
* In the semiprime branch the ring is prime (`FPFGoldie.P_9_of_fpf_of_P_38`), and a prime ring
  that is Noetherian on both sides with nonzero socle is QF by already formalized rules:
  a nonzero socle on one side is nonzero on the other (`T_248`), hence essential (`T_637_left`);
  Noetherian ⟹ Goldie (`T_10`) ⟹ ACC on annihilators and finite uniform dimension (`T_116`)
  ⟹ f.g. socle (`T_115`); semiprime ∧ f.g. socle ⟹ simple-injective (`T_100421`); and
  simple-injective ∧ ACC on annihilators ∧ essential socle ⟹ QF (`T_100472_left`). -/

variable {R : Type u} [Ring R]

/-- A prime ring, Noetherian on both sides, with nonzero left socle is quasi-Frobenius. -/
theorem T_100551_prime_aux (h9 : P_9 R) (hNl : P_64.left R) (hNr : P_64.right R)
    (hsoc : P_100.left R) : P_19 R := by
  have h101 : P_101.left R := T_637_left ⟨h9, hsoc⟩
  obtain ⟨h89, -⟩ := T_116_mirror.mp (T_10 hNl)
  have h99r : P_99.right R := T_115 (R := Rᵐᵒᵖ) (T_116.mp (T_10 (R := Rᵐᵒᵖ) hNr)).2
  exact T_100472_left ⟨(T_100421 ⟨(T_29 h9), h99r⟩).1, h89, h101⟩

/-- **T_100551**: *FPF (both sides) ∧ Noetherian (both sides) ∧ directly irreducible ∧ nonzero right
socle ⟹ quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_100551 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) ∧ P_38 R ∧
      P_100.right R → P_19 R := by
  rintro ⟨⟨hl, hr⟩, ⟨hNl, hNr⟩, h38, hsoc⟩
  rcases FPFNoeth.P_11_or_P_19 h38 hl hr hNl hNr with hsp | h19
  · have h9 := FPFGoldie.P_9_of_fpf_of_P_38 hsp hl h38
    exact T_100551_prime_aux h9 hNl hNr (T_248 ⟨hsoc, hsp⟩)
  · exact h19

/-- **T_100551** (mirror): the same with a nonzero *left* socle. -/
theorem T_100551_left :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) ∧ P_38 R ∧
      P_100.left R → P_19 R := by
  rintro ⟨⟨hl, hr⟩, ⟨hNl, hNr⟩, h38, hsoc⟩
  rcases FPFNoeth.P_11_or_P_19 h38 hl hr hNl hNr with hsp | h19
  · exact T_100551_prime_aux (FPFGoldie.P_9_of_fpf_of_P_38 hsp hl h38) hNl hNr hsoc
  · exact h19

end DartLean
