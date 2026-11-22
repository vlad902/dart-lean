module

public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100957` — two-sided chain ∧ co-Hopfian (R) ⟹ principally injective (R)

**Source.** U. Albrecht, F. J. Santillán-Covarrubias, *A note on almost maximal chain rings*,
Rend. Sem. Mat. Univ. Padova 144 (2020) 1–11, Corollary 7, (a) ⟹ (b), (c): for a right and left
chain ring, right co-Hopfian implies `l(r(a)) = Ra` for every `a`, i.e. every homomorphism
`aR → R` is left multiplication by an element of `R`.

**Proof** (in DaRT's right-handed wording).  Fix `a` and `b` with `r(a) ⊆ r(b)`; we show
`b ∈ Ra` (then the map `aR → R`, `a ↦ b`, is left multiplication by the `c` with `b = ca`).
As `R` is a left chain ring, `b ∈ Ra` or `a = sb`.  In the second case, if `b ≠ 0` then `r(s) = 0`:
for `y` with `sy = 0` compare `bR` and `yR` (right chain).  If `y = bt` then `at = sbt = 0`, so
`bt = 0` (since `r(a) ⊆ r(b)`).  If `b = yt` then `a = syt = 0`, so `r(a) = R` and `b = 0`.  By
right co-Hopfian `s` is a unit and `b = s⁻¹ a`.

In Lean the argument runs in `S = Rᵐᵒᵖ`, where `.right` properties of `R` are `.left`
properties of `S`; the left chain condition on `R` becomes comparability of principal right
ideals of `S` (`ChainCoHopfian.p95`'s hypothesis `hR`). -/

namespace ChainCoHopfian

variable {S : Type u} [Ring S]

/-- The annihilator criterion: in `S`, `l(a) ⊆ l(b) ⟹ b ∈ aS`. -/
theorem exists_eq_mul (hL : P_76.toPred S) (hR : ∀ x y : S, (∃ c, x = y * c) ∨ (∃ c, y = x * c))
    (h83 : P_83.toPred S) (a b : S) (hab : ∀ t : S, t * a = 0 → t * b = 0) :
    ∃ c, b = a * c := by
  rcases hR b a with h | ⟨s, hs⟩
  · exact h
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb]⟩
  have hsu : IsUnit s := by
    refine h83 s fun y hy => ?_
    rcases hL (Ideal.span {y}) (Ideal.span {b}) with hle | hle
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self y))
      exact hab t (by rw [hs, ← mul_assoc, hy])
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self b))
      have ha : a = 0 := by rw [hs, mul_assoc, hy, mul_zero]
      exact absurd (by simpa using hab 1 (by simp [ha])) hb
  exact ⟨↑hsu.unit⁻¹, by rw [hs, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

/-- **Core of T_100957**, in `S = Rᵐᵒᵖ`. -/
theorem p95 (hL : P_76.toPred S) (hR : ∀ x y : S, (∃ c, x = y * c) ∨ (∃ c, y = x * c))
    (h83 : P_83.toPred S) : P_95.toPred S := by
  intro a f
  set b := f ⟨a, Ideal.mem_span_singleton_self a⟩ with hbdef
  have hsm : ∀ r : S, f ⟨r * a, Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self a)⟩ =
      r * b := by
    intro r
    exact f.map_smul r ⟨a, Ideal.mem_span_singleton_self a⟩
  obtain ⟨c, hc⟩ := exists_eq_mul hL hR h83 a b fun t ht => by
    rw [← hsm t]
    have : (⟨t * a, Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self a)⟩ :
        (Ideal.span {a} : Ideal S)) = 0 := Subtype.ext ht
    rw [this, map_zero]
  refine ⟨LinearMap.toSpanSingleton S S c, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, hsm r, hc, mul_assoc]

/-- The left chain condition on `R` gives comparability of principal right ideals of `Rᵐᵒᵖ`. -/
theorem principal_right_chain_op {R : Type u} [Ring R] (h : P_76.toPred R) (x y : Rᵐᵒᵖ) :
    (∃ c, x = y * c) ∨ (∃ c, y = x * c) := by
  rcases h (Ideal.span {unop x}) (Ideal.span {unop y}) with hle | hle
  · obtain ⟨c, hc⟩ :=
      Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self (unop x)))
    exact Or.inl ⟨op c, by rw [← op_unop x, ← hc, op_mul, op_unop]⟩
  · obtain ⟨c, hc⟩ :=
      Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self (unop y)))
    exact Or.inr ⟨op c, by rw [← op_unop y, ← hc, op_mul, op_unop]⟩

end ChainCoHopfian

variable {R : Type u} [Ring R]

/-- **T_100957** (matching `T_100957/LOG.yaml`, side codes `2:76 ∧ 3:76 ∧ 3:83 ⟹ 3:95`):
*uniserial on the left ∧ uniserial on the right ∧ co-Hopfian on the right ⟹ principally
injective on the right* (Albrecht–Santillán-Covarrubias 2020, Cor. 7). -/
@[dart_ring_theorem]
theorem T_100957 : P_76.left R ∧ P_76.right R ∧ P_83.right R → P_95.right R :=
  fun ⟨hl, hr, h83⟩ =>
    ChainCoHopfian.p95 hr (ChainCoHopfian.principal_right_chain_op hl) h83

/-- The right chain condition on `R` gives comparability of its principal right ideals. -/
theorem ChainCoHopfian.principal_right_chain_of_right (h : P_76.right R) (x y : R) :
    (∃ c, x = y * c) ∨ (∃ c, y = x * c) := by
  rcases h (Ideal.span {op x}) (Ideal.span {op y}) with hle | hle
  · obtain ⟨c, hc⟩ :=
      Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self (op x)))
    exact Or.inl ⟨unop c, by rw [← unop_op x, ← hc, unop_mul, unop_op]⟩
  · obtain ⟨c, hc⟩ :=
      Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self (op y)))
    exact Or.inr ⟨unop c, by rw [← unop_op y, ← hc, unop_mul, unop_op]⟩

/-- **T_100957, mirror** (side codes `2:76 ∧ 3:76 ∧ 2:83 ⟹ 2:95`). -/
theorem T_100957_left : P_76.left R ∧ P_76.right R ∧ P_83.left R → P_95.left R :=
  fun ⟨hl, hr, h83⟩ => ChainCoHopfian.p95 hl (ChainCoHopfian.principal_right_chain_of_right hr) h83

end DartLean
