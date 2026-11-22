module

public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # Distributive Bezout rings: completely prime covers of zero-divisors and the Ore condition

API for `T_100562`, stated **left-handed** (left ideals,
Mathlib's `Ideal R`); the right-handed DaRT versions are obtained by applying them to `Rᵐᵒᵖ`.

* `IsCPSet P`: `P : R → Prop` is (the membership predicate of) a completely prime two-sided ideal.
* `exists_isCPSet_of_mul_eq_zero`: in a left distributive ring, every element `g`
  with `t g = 0` for some `t ≠ 0` lies in a completely prime ideal all of whose elements are left
  annihilated by a nonzero element.  Construction: `M ⊇ l(t)` a maximal left ideal (two-sided,
  completely prime, local Ore; `DistributiveArmendariz.satData`), `K = {x | ∃ d ∉ M, d x = 0}`
  (`DistributiveArmendariz.Z M`), and `L = {x | ∃ w ∉ K, w x ∈ K}`; `R/K` is left uniform by
  Stephenson, which makes `L` a completely prime ideal.  The mirror for `g t = 0` under right
  distributivity is `exists_isCPSet_of_mul_eq_zero'`.
* `P_94_left_of_cover` (**general form**): a left distributive left Bezout ring is left Ore as soon
  as every non-regular element lies in a completely prime ideal omitting any given regular `s`.
  For `s` regular and `a`, Stephenson gives `α a = c s`, `(1 - α) s = q a`; Bezout gives
  `Rα + Rq = Rg`, so `g a ∈ R s`.  If `g ∈ P` (completely prime, `s ∉ P`) then `α, q ∈ P`,
  `(1 - α) s = q a ∈ P`, `1 - α ∈ P` and `1 ∈ P`; so `g` is regular.
-/

namespace DistributiveBezout

open DistributiveArmendariz

variable {R : Type u} [Ring R]

/-- `P` is the membership predicate of a completely prime two-sided ideal. -/
structure IsCPSet (P : R → Prop) : Prop where
  add : ∀ {x y : R}, P x → P y → P (x + y)
  mul_left : ∀ {x : R} (r : R), P x → P (r * x)
  mul_right : ∀ {x : R} (r : R), P x → P (x * r)
  cp : ∀ {x y : R}, P (x * y) → P x ∨ P y
  one : ¬ P 1

/-- The pullback of a completely prime set of `Rᵐᵒᵖ` to `R`. -/
theorem IsCPSet.unop {P : Rᵐᵒᵖ → Prop} (h : IsCPSet P) :
    IsCPSet (fun x : R => P (MulOpposite.op x)) where
  add hx hy := by simpa using h.add hx hy
  mul_left r hx := by simpa using h.mul_right (MulOpposite.op r) hx
  mul_right r hx := by simpa using h.mul_left (MulOpposite.op r) hx
  cp hxy := by
    rw [MulOpposite.op_mul] at hxy
    exact (h.cp hxy).symm
  one := by simpa using h.one

/-! ### The saturation `K = Z M` at a maximal left ideal -/

section Sat

variable {M : Ideal R} (h : SatData M)
include h

theorem z_add {x y : R} (hx : Z M x) (hy : Z M y) : Z M (x + y) := by
  obtain ⟨d₁, hd₁, e₁⟩ := hx
  obtain ⟨d₂, hd₂, e₂⟩ := hy
  obtain ⟨u, v, hu, huv⟩ := h.ore d₁ d₂ hd₂
  refine ⟨u * d₁, h.mul hu hd₁, ?_⟩
  rw [mul_add, mul_assoc, e₁, mul_zero, zero_add, huv, mul_assoc, e₂, mul_zero]

theorem z_mul_left {x : R} (r : R) (hx : Z M x) : Z M (r * x) := by
  obtain ⟨d, hd, e⟩ := hx
  obtain ⟨u, v, hu, huv⟩ := h.ore r d hd
  exact ⟨u, hu, by rw [← mul_assoc, huv, mul_assoc, e, mul_zero]⟩

omit h in
theorem z_mul_right {x : R} (r : R) (hx : Z M x) : Z M (x * r) := by
  obtain ⟨d, hd, e⟩ := hx
  exact ⟨d, hd, by rw [← mul_assoc, e, zero_mul]⟩

omit h in
theorem not_z_one : ¬ Z M (1 : R) := by
  rintro ⟨d, hd, e⟩
  rw [mul_one] at e
  exact hd (e ▸ M.zero_mem)

theorem not_z_mul {x c : R} (hx : ¬ Z M x) (hc : c ∉ M) : ¬ Z M (c * x) := by
  rintro ⟨d, hd, e⟩
  exact hx ⟨d * c, h.mul hd hc, by rw [mul_assoc, e]⟩

/-- `R / K` is left uniform: two elements outside `K` have a common left multiple outside `K`. -/
theorem exists_common_mul {x y : R} (hx : ¬ Z M x) (hy : ¬ Z M y) :
    ∃ a b : R, a * x = b * y ∧ ¬ Z M (a * x) := by
  obtain ⟨t, ht, ⟨r, hr⟩ | ⟨r, hr⟩⟩ := h.comp x y
  · exact ⟨t, r, hr, not_z_mul h hx ht⟩
  · exact ⟨r, t, hr.symm, hr ▸ not_z_mul h hy ht⟩

/-- `L = {x | ∃ w ∉ K, w x ∈ K}` is a completely prime ideal. -/
theorem isCPSet_L : IsCPSet (fun x : R => ∃ w, ¬ Z M w ∧ Z M (w * x)) where
  add := by
    rintro x y ⟨w₁, hw₁, hx⟩ ⟨w₂, hw₂, hy⟩
    obtain ⟨a, b, hab, hne⟩ := exists_common_mul h hw₁ hw₂
    refine ⟨a * w₁, hne, ?_⟩
    have := z_add h (z_mul_left h a hx) (z_mul_left h b hy)
    rwa [← mul_assoc, ← mul_assoc, ← hab, ← mul_add] at this
  mul_left := by
    rintro x c ⟨w, hw, hx⟩
    by_cases hc : Z M c
    · exact ⟨1, not_z_one, by rw [one_mul]; exact z_mul_right _ hc⟩
    · obtain ⟨a, b, hab, hne⟩ := exists_common_mul h hc hw
      refine ⟨a, fun ha => hne (z_mul_right c ha), ?_⟩
      rw [← mul_assoc, hab, mul_assoc]
      exact z_mul_left h b hx
  mul_right := by
    rintro x r ⟨w, hw, hx⟩
    exact ⟨w, hw, by rw [← mul_assoc]; exact z_mul_right r hx⟩
  cp := by
    rintro x y ⟨w, hw, hxy⟩
    by_cases hwx : Z M (w * x)
    · exact Or.inl ⟨w, hw, hwx⟩
    · exact Or.inr ⟨w * x, hwx, by rwa [mul_assoc]⟩
  one := by
    rintro ⟨w, hw, hz⟩
    exact hw (by simpa using hz)

end Sat

/-! ### Completely prime ideals of zero-divisors -/

/-- **Left-handed form.**  In a left distributive ring, if `t g = 0` with `t ≠ 0`, then `g`
lies in a completely prime ideal `P` consisting of elements `x` with `y x = 0` for some `y ≠ 0`. -/
theorem exists_isCPSet_of_mul_eq_zero (hd : P_104.left R) {t g : R} (ht : t ≠ 0)
    (htg : t * g = 0) :
    ∃ P : R → Prop, IsCPSet P ∧ P g ∧ ∀ x, P x → ∃ y ≠ 0, y * x = 0 := by
  set I : Ideal R := LinearMap.ker (LinearMap.mulRight R t)
  have hI : ∀ y, y ∈ I ↔ y * t = 0 := fun y => by simp [I]
  have hItop : I ≠ ⊤ := fun hI' => ht (by simpa using (hI 1).mp (hI' ▸ Submodule.mem_top))
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hItop
  have h := satData hd hM
  refine ⟨_, isCPSet_L h, ⟨t, ?_, ⟨1, h.one, by simp [htg]⟩⟩, ?_⟩
  · rintro ⟨d, hd', e⟩
    exact hd' (hIM ((hI d).mpr e))
  · rintro x ⟨w, hw, d, hdM, e⟩
    refine ⟨d * w, fun h0 => hw ⟨d, hdM, h0⟩, by rw [← e, mul_assoc]⟩

/-- **Mirror.**  In a right distributive ring, if `g t = 0` with `t ≠ 0`, then `g` lies
in a completely prime ideal `P` consisting of elements `x` with `x y = 0` for some `y ≠ 0`. -/
theorem exists_isCPSet_of_mul_eq_zero' (hd : P_104.right R) {t g : R} (ht : t ≠ 0)
    (hgt : g * t = 0) :
    ∃ P : R → Prop, IsCPSet P ∧ P g ∧ ∀ x, P x → ∃ y ≠ 0, x * y = 0 := by
  obtain ⟨P, hP, hg, hz⟩ := exists_isCPSet_of_mul_eq_zero (R := Rᵐᵒᵖ) hd
    (t := MulOpposite.op t) (g := MulOpposite.op g) (by simpa using ht)
    (by rw [← MulOpposite.op_mul, hgt, MulOpposite.op_zero])
  refine ⟨fun x => P (MulOpposite.op x), hP.unop, hg, fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := hz _ hx
  refine ⟨y.unop, by simpa using hy, ?_⟩
  apply MulOpposite.op_injective
  simpa using e

/-! ### The Ore condition from a completely prime cover -/

/-- The Stephenson–Bezout data: `α a = c s`, `(1 - α) s = q a`, `Rα + Rq = Rg`. -/
theorem exists_stephenson_bezout (hd : P_104.left R) (hb : P_67.left R) (a s : R) :
    ∃ α c q g u v x y : R, α * a = c * s ∧ (1 - α) * s = q * a ∧ α = u * g ∧ q = v * g ∧
      g = x * α + y * q := by
  classical
  have : IsBezout R := hb
  obtain ⟨α, c, q, hc, hq⟩ := DistributiveHelpers.exists_stephenson hd a s
  obtain ⟨⟨g, hg⟩⟩ := IsBezout.isPrincipal_of_FG (R := R) (Ideal.span {α, q}) ⟨{α, q}, by simp⟩
  have hmem : ∀ z, z ∈ Ideal.span {α, q} ↔ z ∈ Submodule.span R {g} := fun z => by rw [hg]
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp ((hmem α).mp (Ideal.subset_span (by simp)))
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp ((hmem q).mp (Ideal.subset_span (by simp)))
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp
    ((hmem g).mpr (Submodule.mem_span_singleton_self g))
  exact ⟨α, c, q, g, u, v, x, y, hc, hq, hu.symm, hv.symm, hxy.symm⟩

/-- A completely prime ideal omitting `s` cannot contain the Bezout generator `g`. -/
theorem not_mem_of_stephenson {P : R → Prop} (hP : IsCPSet P) {α a s q g u v : R}
    (hq : (1 - α) * s = q * a) (hα : α = u * g) (hqg : q = v * g) (hs : ¬ P s) (hg : P g) :
    False := by
  have hαP : P α := hα ▸ hP.mul_left u hg
  have hqa : P ((1 - α) * s) := hq ▸ hP.mul_right a (hqg ▸ hP.mul_left v hg)
  have h1α : P (1 - α) := (hP.cp hqa).resolve_right hs
  exact hP.one (by simpa using hP.add h1α hαP)

/-- **General form.**  A left distributive left Bezout ring is left Ore once every non-regular
element lies in a completely prime ideal omitting any given regular element. -/
theorem P_94_left_of_cover (hd : P_104.left R) (hb : P_67.left R)
    (hcover : ∀ g s : R, g ∉ nonZeroDivisors R → s ∈ nonZeroDivisors R →
      ∃ P : R → Prop, IsCPSet P ∧ P g ∧ ¬ P s) : P_94.left R := by
  refine SerialOre.P_94_left_of_forall_exists fun a s hs => ?_
  obtain ⟨α, c, q, g, u, v, x, y, hc, hq, hα, hqg, hg⟩ := exists_stephenson_bezout hd hb a s
  have hreg : g ∈ nonZeroDivisors R := by
    by_contra hg'
    obtain ⟨P, hP, hgP, hsP⟩ := hcover g s hg' hs
    exact not_mem_of_stephenson hP hq hα hqg hsP hgP
  refine ⟨g, hreg, x * c + y * (1 - α), ?_⟩
  rw [hg, add_mul, mul_assoc, hc, mul_assoc, ← hq, add_mul, mul_assoc, mul_assoc]

end DistributiveBezout

end DartLean
