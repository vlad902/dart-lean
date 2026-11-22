module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingTheorems.T_100188.PISemiprimeNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100188` — a semiprime PI ring is (left and right) nonsingular

**Citation** (`T_100188/CITE.yaml`): L. H. Rowen, *Ring Theory*, Vol. II, Academic Press (1988),
Corollary 6.1.31, p. 100.  That proof goes through Rowen's theorem that every nonzero ideal of a
semiprime PI ring meets the centre (central polynomials).  The proof formalized here avoids
central polynomials and follows instead L. H. Rowen, *Polynomial Identities in Ring Theory*,
Academic Press (1980), Appendix B, Proposition B.11 (with `V = {a}`) and Theorem B.13(ii), plus
Klein's lemma (L. H. Rowen, *Ring Theory* I, Academic Press (1988), Proposition 2.6.26(i)); see
`DartLean/Slop/RingTheorems/T_100188/PISemiprimeNonsingular.lean`.

**Statement vs. entry.**  Same as the entry; `T_100188_right` records the mirror, and
`T_100188_both` the two-sided form.  Neither hypothesis can be dropped (`ℤ/4` is PI and singular;
semiprimeness is needed).
-/

variable {R : Type u} [Ring R]

/-- **T_100188** (Rowen, *Ring Theory* II, Cor. 6.1.31): a semiprime ring satisfying a polynomial
identity is left nonsingular. -/
@[dart_ring_theorem]
theorem T_100188 :
    P_11 R ∧ P_51 R → P_73.left R :=
  fun ⟨hsp, hpi⟩ => P51.isLeftNonsingular_of_P_11_of_P_51 hsp hpi

/-- The mirror of **T_100188**: a semiprime PI ring is right nonsingular. -/
theorem T_100188_right (hsp : P_11 R) (hpi : P_51 R) : P_73.right R :=
  T_100188 ⟨(P_11.symmetric hsp), (P_51.symmetric hpi)⟩

/-- **T_100188**, two-sided form. -/
theorem T_100188_both (hsp : P_11 R) (hpi : P_51 R) : P_73.left R ∧ P_73.right R :=
  ⟨T_100188 ⟨hsp, hpi⟩, T_100188_right hsp hpi⟩

end DartLean
