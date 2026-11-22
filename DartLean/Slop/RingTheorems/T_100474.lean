module

public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100474` — a P-injective ring is semiprimitive iff it is nonsingular (same side)

Its mirror (left P-injective ⟹ (semiprimitive ⟺ left nonsingular)) is also true and proved below, so
the row is recorded with `symmetric: false` (DaRT adds the mirror).

**Citation.** Entry source: M. Hovey, K. Lockridge, G. Puninski, *The generating hypothesis in the
derived category of a ring*, Math. Z. 256 (2007), proof of Theorem 3.3 (*"If `R` is FP-injective,
or in fact only has `Ext¹(R/aR, R) = 0` for all `a`, then having zero Jacobson radical is
equivalent to being right nonsingular"*), citing W. K. Nicholson, M. F. Yousif, *Principally
injective rings*, J. Algebra 174 (1995), Theorem 2.1 (*"If `R` is right P-injective, then
`J(R) = Z(R_R)`"*). The same theorem is W. K. Nicholson, M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Mathematics 158 (2003), **Theorem 5.14, p. 100** (cited in `CITE.yaml`).
Both directions of the equivalence were checked against N–Y's proof: `Z_r ⊆ J` (so `J = 0` ⟹
nonsingular) and `J ⊆ Z_r` (via N–Y Lemma 1.1(4), `l(bR ∩ r(a)) = l(b) + Ra`), so the iff holds
for every right P-injective ring.

**Statement vs entry.** Same as the entry. It is the `X = 0` instance of `T_100450`
(`J = Z` as subsets), proved directly from `DartLean/Slop/Injectivity/PInjectiveSingular.lean`. -/

variable {R : Type u} [Ring R]

/-- **T_100474, left (mirror) form.** A left P-injective ring is semiprimitive iff it is left
nonsingular. -/
theorem T_100474_left (h : P_95.left R) : P_6 R ↔ P_73.left R := by
  change Ring.jacobson R = ⊥ ↔ IsLeftNonsingular R
  constructor
  · intro hJ x hx
    have := mem_jacobson_of_isEssential_leftAnnihilator_pInjective h hx
    rwa [hJ, Ideal.mem_bot] at this
  · intro hns
    exact eq_bot_iff.mpr fun x hx =>
      (Ideal.mem_bot).mpr (hns x (isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective h hx))

/-- **T_100474.** A right principally injective ring is semiprimitive iff it is right nonsingular
(Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 5.14). -/
@[dart_ring_theorem]
theorem T_100474 :
    P_95.right R ∧ P_6 R ↔ P_95.right R ∧ P_73.right R :=
  and_congr_right_iff.mpr fun h => (SymmetricRingProperty.symmetric_iff' R P_6).trans (T_100474_left (R := Rᵐᵒᵖ) h)

end DartLean
