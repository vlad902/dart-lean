module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_10.Def
public import DartLean.Slop.Rings.R_179.Def

@[expose] public section

namespace DartLean

namespace RR_100021Aux

/-- `R_179` read as the plain product `∏ ℤ/(2ⁱ)` (coordinate `i` is `ZMod (2^(i+1))`). -/
abbrev P : Type := ∀ i : ℕ, ZMod (2 ^ (i + 1))

/-- The idempotent `e₁ ∈ R_179 = ∏ ℤ/(2ⁱ)`: `1` in coordinate `1` (the factor `ℤ/4`), `0`
elsewhere. -/
def e : R_179 := (Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 1 : P)

theorem mul_apply (a b : R_179) (i : ℕ) : ((a * b : R_179) : P) i = (a : P) i * (b : P) i := rfl

theorem e_apply (i : ℕ) : (e : P) i = if i = 1 then 1 else 0 := by
  unfold e
  by_cases h : i = 1
  · subst h; simp
  · simp [h]

theorem e_idem : IsIdempotentElem e := by
  unfold IsIdempotentElem
  funext i
  rw [mul_apply, e_apply]
  split_ifs <;> simp

/-- Coordinate `1` on the corner `e R_179 e`. -/
def ψ : e_idem.Corner →+* R_10 R_10.Param.two_two where
  toFun x := (x.val : P) 1
  map_one' := by
    change (e : P) 1 = 1
    rw [e_apply]; simp
  map_mul' x y := rfl
  map_zero' := rfl
  map_add' x y := rfl

theorem ψ_injective : Function.Injective ψ := by
  intro x y hxy
  have hx := ((Subsemigroup.mem_corner_iff e_idem).mp x.property).1
  have hy := ((Subsemigroup.mem_corner_iff e_idem).mp y.property).1
  refine Subtype.ext <| funext fun n => ?_
  have hxn : (x.val : P) n = (e : P) n * (x.val : P) n := by
    conv_lhs => rw [← hx]
    exact mul_apply _ _ _
  have hyn : (y.val : P) n = (e : P) n * (y.val : P) n := by
    conv_lhs => rw [← hy]
    exact mul_apply _ _ _
  change (x.val : P) n = (y.val : P) n
  rw [hxn, hyn, e_apply]
  by_cases h : n = 1
  · subst h
    simp only [ite_true, one_mul]
    exact hxy
  · simp [h]

theorem ψ_surjective : Function.Surjective ψ := fun n =>
  ⟨⟨(Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 (n : ZMod (2 ^ (1 + 1))) : P), by
    rw [Subsemigroup.mem_corner_iff e_idem]
    refine ⟨?_, ?_⟩
    · funext i
      change (e : P) i * _ = _
      rw [e_apply]
      by_cases h : i = 1
      · subst h; simp
      · simp only [h, ite_false]
        rw [zero_mul]
        exact (Pi.single_eq_of_ne (M := fun i : ℕ => ZMod (2 ^ (i + 1))) h _).symm
    · funext i
      change _ * (e : P) i = _
      rw [e_apply]
      by_cases h : i = 1
      · subst h; simp
      · simp only [h, ite_false]
        rw [mul_zero]
        exact (Pi.single_eq_of_ne (M := fun i : ℕ => ZMod (2 ^ (i + 1))) h _).symm⟩, Pi.single_eq_same (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 _⟩

end RR_100021Aux

open RR_100021Aux in
/-- `RING_000010` (`ℤ/(pᵏ)`, the member `ℤ/4` = `R_10.Param.two_two`)
`CORNER_OF` `RING_000179` (`∏_{i≥1} ℤ/(2ⁱ)`), using the idempotent `e₁` that is `1` in the
`ℤ/4` coordinate and `0` elsewhere: the corner `e R_179 e` is that coordinate. Not in DaRT's
relation table. -/
@[dart_ring_rel]
theorem RR_100021 : CornerOf (R_10 R_10.Param.two_two) R_179 :=
  ⟨e, e_idem, ⟨(RingEquiv.ofBijective ψ ⟨ψ_injective, ψ_surjective⟩).symm⟩⟩

end DartLean
