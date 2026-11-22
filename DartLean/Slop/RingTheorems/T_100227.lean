module

public import DartLean.Slop.Annihilators.HereditaryBaerOrthFinite
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.RingTheorems.T_620
public import DartLean.Slop.RingTheorems.T_274

@[expose] public section

universe u

namespace DartLean

/-! # `T_100227` — a left hereditary left CS ring is left Noetherian

**Citation** (`T_100227/CITE.yaml`): N. V. Dung, D. V. Huynh, P. F. Smith and R. Wisbauer,
*Extending Modules*, Pitman Research Notes in Mathematics **313**, Longman (1994),
Corollary 10.6(1): any left hereditary left extending (= left CS) ring is left Noetherian.

**Statement vs. entry.**  `T_100227` is exactly the entry; `T_100227_right` is the mirror (so
the row is `symmetric: false`).  The proof isolates a stronger intermediate step that is not in
the source in this form: `T_100227_baer` — **a left hereditary Baer ring is orthogonally finite**
(Osofsky's lemma, DHSW Lemma 10.3, with the Baer property supplying the idempotents `f_A`).

Proof: left hereditary ⟹ left nonsingular (Lam 7.7); left CS + left nonsingular ⟹ Baer
(`T_620`'s left core); left hereditary + Baer ⟹ orthogonally finite (`T_100227_baer`);
orthogonally finite + left CS ⟹ finite left uniform dimension (`CSOrthogonallyFinite.lean`);
left hereditary + finite left uniform dimension ⟹ left Noetherian (Sandomierski, DaRT's
`LOG_000274`, `T_274_mirror`). -/

variable {R : Type u} [Ring R]

/-- Intermediate step of **T_100227**: a left hereditary Baer ring has no infinite set of orthogonal
nonzero idempotents (Osofsky's lemma). -/
@[dart_ring_theorem]
theorem T_100227 :
    P_70.left R ∧ P_7 R → P_39 R :=
  fun ⟨h70, h7⟩ => OsofskyHered.P_39_of_P_70_left_of_P_7 h70 h7

/-- **T_100227** (Dung–Huynh–Smith–Wisbauer, *Extending Modules*, Cor. 10.6(1)): a left hereditary
left CS ring is left Noetherian. -/
theorem T_100227_noetherian :
    P_70.left R ∧ P_110.left R → P_64.left R :=
  fun ⟨h70, h110⟩ => by
  have h73 : P_73.left R := isLeftNonsingular_of_forall_projective h70
  have h39 := T_100227 ⟨h70, (P_7_of_P_110_left_of_P_73_left h110 h73)⟩
  exact T_274_mirror ⟨CSOrthFinite.P_85_left_of_P_110_left h39 h110, h70⟩

/-- Mirror of **T_100227**: a right hereditary right CS ring is right Noetherian. -/
theorem T_100227_right (h70 : P_70.right R) (h110 : P_110.right R) : P_64.right R :=
  T_100227_noetherian (R := Rᵐᵒᵖ) ⟨h70, h110⟩

end DartLean
