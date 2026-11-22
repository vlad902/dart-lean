module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100887` — a semicommutative left Bezout ring is left Ore

**Source.**  None; this is the project's own proof.  It contains "reduced ∧ right FPF ∧ right Bezout ⟹ right Ore"
(reduced ⟹ semicommutative).

**Proof.**  Only `(SC)`: `u v = 0 ⟹ u r v = 0` is used.  Fix `a` and a regular `s`.
1. `R a + R s = R d`; write `a = x d`, `s = y d`, `d = α a + β s`.  With `e = 1 - α x - β y`,
   `e d = 0`, so `e y d = e s = 0` by `(SC)`, so `α x + β y = 1`.
2. `y` is regular: `w y = 0 ⟹ w s = 0`; `y w = 0 ⟹ y d w = s w = 0`.
3. `u₀ = 1 - x α` and `v = y α` satisfy `u₀ a = (x β) s`, `v a = (1 - y β) s`.
4. `R u₀ + R v = R g`; then `g a ∈ R s`.
5. `g z = 0 ⟹ u₀ z = v z = 0`; `y (α z) = 0 ⟹ s α z = 0 ⟹ α z = 0`, so `z = u₀ z + x α z = 0`.
6. `z g = 0 ⟹ z u₀ = 0`, `z v = 0` and likewise for `z y`; so `z y = z y x α`, and `(SC)` on
   `(z y) α = 0` gives `z y x α = 0`; hence `z y = 0` and `z = 0`.
So `g` is regular and `g a = a' s`. -/

namespace SemicommBezoutOre

variable {R : Type u} [Ring R]

theorem exists_gen [IsBezout R] (a b : R) :
    ∃ d : R, ∀ z, z ∈ Ideal.span ({a, b} : Set R) ↔ z ∈ Ideal.span ({d} : Set R) := by
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({a, b} : Set R))
    (Submodule.fg_def.mpr ⟨{a, b}, Set.toFinite _, rfl⟩)).principal
  exact ⟨d, fun z => by rw [hd]⟩

/-- The left Ore condition in a semicommutative left Bezout ring. -/
theorem exists_ore [IsBezout R] (hsc : P_32 R) (a s : R) (hs : s ∈ nonZeroDivisors R) :
    ∃ g a' : R, g ∈ nonZeroDivisors R ∧ g * a = a' * s := by
  have hs1 := (mem_nonZeroDivisors_iff.mp hs).1
  have hs2 := (mem_nonZeroDivisors_iff.mp hs).2
  obtain ⟨d, hd⟩ := exists_gen a s
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp ((hd a).mp (Ideal.subset_span (by simp)))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ((hd s).mp (Ideal.subset_span (by simp)))
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp ((hd d).mpr (Ideal.mem_span_singleton_self d))
  -- step 1
  have h1 : α * x + β * y = 1 := by
    have hed : (1 - α * x - β * y) * d = 0 := by
      rw [sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc, hx, hy, ← hαβ]; abel
    have := hsc _ _ hed y
    rw [mul_assoc, hy] at this
    have := hs2 _ this
    rw [sub_sub, sub_eq_zero] at this
    exact this.symm
  -- step 2
  have hy2 : ∀ w, w * y = 0 → w = 0 := fun w hw => hs2 w (by rw [← hy, ← mul_assoc, hw, zero_mul])
  have hy1 : ∀ w, y * w = 0 → w = 0 := fun w hw => hs1 w (by
    have := hsc _ _ hw d; rwa [hy] at this)
  -- step 3
  set u₀ := 1 - x * α
  set v := y * α
  have hu₀a : u₀ * a = (x * β) * s := by
    have : 1 - α * x = β * y := by rw [← h1]; abel
    calc u₀ * a = x * (1 - α * x) * d := by
            simp only [u₀, ← hx, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
      _ = x * β * s := by rw [this, ← hy]; simp only [mul_assoc]
  have hva : v * a = (1 - y * β) * s := by
    have : α * x = 1 - β * y := by rw [← h1]; abel
    calc v * a = y * (α * x) * d := by simp only [v, ← hx, mul_assoc]
      _ = (1 - y * β) * s := by
            rw [this, ← hy]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
  -- step 4
  obtain ⟨g, hg⟩ := exists_gen u₀ v
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp ((hg g).mpr (Ideal.mem_span_singleton_self g))
  obtain ⟨m₁, hm₁⟩ := Ideal.mem_span_singleton'.mp ((hg u₀).mp (Ideal.subset_span (by simp)))
  obtain ⟨m₂, hm₂⟩ := Ideal.mem_span_singleton'.mp ((hg v).mp (Ideal.subset_span (by simp)))
  refine ⟨g, p * (x * β) + q * (1 - y * β), ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · -- step 5
      have hu₀z : u₀ * z = 0 := by rw [← hm₁, mul_assoc, hz, mul_zero]
      have hvz : v * z = 0 := by rw [← hm₂, mul_assoc, hz, mul_zero]
      have hαz : α * z = 0 := by
        apply hs1
        have := hsc _ _ (show y * (α * z) = 0 by rw [← mul_assoc]; exact hvz) d
        rwa [hy] at this
      calc z = u₀ * z + x * (α * z) := by simp only [u₀, sub_mul, one_mul, mul_assoc]; abel
        _ = 0 := by rw [hu₀z, hαz, mul_zero, add_zero]
    · -- step 6
      have key : ∀ w, w * g = 0 → w * u₀ = 0 ∧ w * v = 0 := fun w hw =>
        ⟨by rw [← hm₁, ← mul_assoc]; exact hsc _ _ hw m₁,
         by rw [← hm₂, ← mul_assoc]; exact hsc _ _ hw m₂⟩
      apply hy2
      have h1' := (key (z * y) (hsc _ _ hz y)).1
      have hzyα : z * y * α = 0 := by rw [mul_assoc]; exact (key z hz).2
      have hzyxα := hsc _ _ hzyα x
      have : z * y = z * y * u₀ + z * y * x * α := by
        simp only [u₀, mul_sub, mul_one, mul_assoc]; abel
      rw [this, h1', hzyxα, add_zero]
  · rw [← hpq, add_mul, mul_assoc, mul_assoc, hu₀a, hva, add_mul]
    simp only [mul_assoc]

theorem P_94_left_of_P_67_left_of_P_32 (h67 : P_67.left R) (h32 : P_32 R) : P_94.left R := by
  have : IsBezout R := h67
  classical
  refine ⟨{
    ore_right_cancel := fun r₁ r₂ s h => ⟨1, by
      rw [Submonoid.coe_one, one_mul, one_mul]
      have := (mem_nonZeroDivisors_iff.mp s.property).2 (r₁ - r₂) (by rw [sub_mul, h, sub_self])
      exact sub_eq_zero.mp this⟩
    oreNum := fun a s => (exists_ore h32 a s s.property).choose_spec.choose
    oreDenom := fun a s => ⟨(exists_ore h32 a s s.property).choose,
      (exists_ore h32 a s s.property).choose_spec.choose_spec.1⟩
    ore_eq := fun a s => (exists_ore h32 a s s.property).choose_spec.choose_spec.2 }⟩

end SemicommBezoutOre

variable {R : Type u} [Ring R]

/-- **T_100887**: semicommutative ∧ left Bezout ⟹ left Ore. -/
@[dart_ring_theorem]
theorem T_100887 : P_67.left R ∧ P_32 R → P_94.left R :=
  fun ⟨h67, h32⟩ => SemicommBezoutOre.P_94_left_of_P_67_left_of_P_32 h67 h32

/-- Mirror of **T_100887**: semicommutative ∧ right Bezout ⟹ right Ore. -/
theorem T_100887_right : P_67.right R ∧ P_32 R → P_94.right R :=
  fun ⟨h67, h32⟩ => SemicommBezoutOre.P_94_left_of_P_67_left_of_P_32 (R := Rᵐᵒᵖ) h67
    ((SymmetricRingProperty.symmetric_iff' R P_32).mp h32)

end DartLean
