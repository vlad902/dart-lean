module

public import DartLean.Slop.Divisibility.BezoutMininjective
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101886` — semiperfect left Bezout with ACC on left annihilators is right mininjective

**Statement.**  *"ring is semiperfect AND ring is Bezout on the left AND ring is ACC annihilator on
the left ===> ring is mininjective on the right"* (`T_101886/LOG.yaml`, side codes
`0:25 ∧ 2:67 ∧ 2:89 ⟹ 3:179`).  Without the ACC clause the rule is false.

**Proof.**  Elementary; no published source is known.  See
`DartLean/Slop/Divisibility/BezoutMininjective.lean`.  Let `kR` be a minimal right ideal and `b`
with `r(k) ⊆ r(b)`; we show `b ∈ R k`.

1. `k J = 0` and `b J = 0` (`PIRMininjective.mul_eq_zero_of_isAtom`).  The maximal right ideal
   `r(k)` gives (semiperfect, on the opposite ring) a local idempotent `e` with
   `k e = k` and `b e = b`.
2. A semiperfect left Bezout ring is left serial (`T_100836`) and satisfies the block condition,
   so `R e` is uniserial (`PIRSerial.lchain_of_P_77`).  Using the dichotomy
   (`PIRSerial.dichotomy`) between local idempotents and the simple top of a cyclic submodule of
   `R e` (`BezoutSerial.exists_span_eq_topKer`), `R k = R yₖ` and `R b = R y_b` for nonzero
   `yₖ, y_b` in the corner `A = e R e` (`BezoutMininjective.exists_corner_gen`).
3. `A` is local with its principal left ideals a chain (`PIRMininjective.corner_chain`) and has ACC
   on left annihilators (`MP_7_P_89`); `yₖ J(A) = y_b J(A) = 0`.
4. In `A` the nonzero `yₖ` with `yₖ J = 0` makes `A` right Kasch and `A` is left CS (uniform), so
   `A` is left continuous (`T_100148`) and then semiprimary (`T_100238`, Birkenmeier–Park–Rizvi,
   Thm 2.1.35): `J(A)` is nilpotent.  For a local left chain ring with nilpotent radical,
   `x ∈ Jˢ ∖ Jˢ⁺¹` gives `Jˢ = A x`, and `x J = 0` forces `Jˢ⁺¹ = 0`, so two nonzero elements
   killed by `J` have the same depth and generate the same left ideal
   (`PIRMininjective.exists_mul_eq_of_mul_jacobson_eq_zero`).  Hence `y_b ∈ A yₖ`, so
   `b ∈ R y_b ⊆ R yₖ = R k`. -/

variable {R : Type u} [Ring R]

/-- **T_101886** (`LOG.yaml`, side codes `0:25 ∧ 2:67 ∧ 2:89 ⟹ 3:179`): *a semiperfect left
Bezout ring with ACC on left annihilators is right mininjective.* -/
@[dart_ring_theorem]
theorem T_101886 : P_25 R ∧ P_67.left R ∧ P_89.left R → P_179.right R :=
  fun ⟨h25, h67, h89⟩ => BezoutMininjective.P_179_right_of_semiperfect_bezout h25 h67 h89

end DartLean
