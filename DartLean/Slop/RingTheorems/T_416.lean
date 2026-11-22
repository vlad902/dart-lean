module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000416`: "ring is division ring ===> ring is uniserial domain on the left and
right".

Raw DART: `hyps = ring_deduced("has",0,2)`, `concs = ring_deduced("has",1,154)`. `PROP_000002`
(division ring, `P_2`) is a `SymmetricRingProperty` (side code `0`); `PROP_000154` (uniserial
domain, `P_154 := IsDomain ∧ P_76.left`, a plain `RingProperty`) carries side code `1`, "on the
left and right", so the conclusion is `P_154.left R ∧ P_154.right R`.

This is exactly the shape `RingProperty.imp_left_and_right` packages (as already used by `T_1`):
given `∀ S, P_2 S → P_154.left S`, both `.left` and `.right` at `R` follow for free, the `.right`
half via `P_2`'s own `symmetric` field.

## Mathematical content

`P_154.left S = IsDomain S ∧ P_76.left S`. Both conjuncts are immediate for a division ring `S`
(`IsDivisionRing S`, unfolded via `IsDivisionRing.toDivisionRing` to a genuine `DivisionRing S`
instance, noncomputably):

* `IsDomain S`: a `DivisionRing` is automatically `NoZeroDivisors` (its nonzero elements form a
  group under multiplication) and `Nontrivial`, which is exactly `IsDomain`.
* `P_76.left S`, i.e. every two (left) ideals of `S` are comparable: Mathlib's
  `Ideal.eq_bot_or_top` says every ideal of a division ring is `⊥` or `⊤`, and any two ideals each
  equal to one of those two values are trivially comparable.

The domain and the chain-of-ideals conclusion are completely free once `IsDivisionRing` is
unfolded to Mathlib's `DivisionRing`. -/
@[dart_ring_theorem]
theorem T_416 : P_2 R → P_154.left R ∧ P_154.right R := by
  refine SymmetricRingProperty.imp_left_and_right (P₁ := P_154) (P₂ := P_2) fun S _ h => ?_
  let _ : DivisionRing S := h.toDivisionRing
  refine ⟨inferInstance, fun I J => ?_⟩
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

end DartLean
