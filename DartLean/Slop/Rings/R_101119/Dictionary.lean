module

public import DartLean.Slop.OreExtension.DiffPolySolutions
public import DartLean.Slop.Rings.R_108.Properties

@[expose] public section

/-! # The solution-space dictionary for `RING_000108`

`T = R_108 prm = k[y; D]` acts on `k` (`DiffPoly.ev`). The one non-trivial fact of the dictionary
needed for `R_101119` is the hard half of (D3):

* `R_108.exists_ev_eq_zero_of_not_isUnit`: a nonzero nonunit `x` kills some `ξ ≠ 0` (Cozzens'
  second condition, `Param.exists_ne_zero_linear_root`; a degree-`0` element is a unit);
* `R_108.exists_mul_add_mul_eq_one`: if `V(a) ∩ V(b) = 0` then `T a + T b = T`. `T` is a principal
  left ideal domain, so `T a + T b = T g` with `V(g) ⊆ V(a) ∩ V(b) = 0`, hence `g` is a unit. -/

namespace DartLean

namespace R_108

universe u

open DiffPoly

variable (prm : Param.{u})

/-- The action of `T = R_108 prm` on `k`, as a ring hom out of `R_108 prm`. -/
noncomputable def act : R_108 prm →+* AddMonoid.End prm.k := ev prm.D

theorem act_mul (x y : R_108 prm) (f : prm.k) : act prm (x * y) f = act prm x (act prm y f) := by
  rw [map_mul]; rfl

@[simp] theorem act_one (f : prm.k) : act prm 1 f = f := by rw [map_one]; rfl

@[simp] theorem act_zero (f : prm.k) : act prm 0 f = 0 := by rw [map_zero]; rfl

theorem act_add (x y : R_108 prm) (f : prm.k) : act prm (x + y) f = act prm x f + act prm y f := by
  rw [map_add]; rfl

theorem act_sub (x y : R_108 prm) (f : prm.k) : act prm (x - y) f = act prm x f - act prm y f := by
  rw [map_sub]; rfl

theorem act_X_pow (n : ℕ) (f : prm.k) : act prm (X prm ^ n) f = (⇑prm.D)^[n] f :=
  ev_X_pow prm.D n f

theorem act_const_mul (x : R_108 prm) {c : prm.k} (hc : prm.D c = 0) (f : prm.k) :
    act prm x (c * f) = c * act prm x f :=
  ev_const_mul prm.D x hc f

theorem eq_C_of_degLe_zero {x : DiffPoly prm.D} (hx : DegLe prm.D x 0) :
    x = DiffPoly.C prm.D (coeff prm.D x 0) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_suppLe_zero (suppLe_sub hx (degLe_C _)) ?_
  change (show ℕ →₀ prm.k from x) 0 - (Finsupp.single 0 (coeff prm.D x 0) : ℕ →₀ prm.k) 0 = 0
  rw [Finsupp.single_eq_same]
  exact sub_self _

/-- A nonzero nonunit of `k[y; D]` has a nonzero zero in `k`. -/
theorem exists_ev_eq_zero_of_not_isUnit {x : DiffPoly prm.D} (hx0 : x ≠ 0) (hu : ¬ IsUnit x) :
    ∃ ξ : prm.k, ξ ≠ 0 ∧ ev prm.D x ξ = 0 := by
  obtain ⟨N, hN, hN0⟩ := exists_degLe_coeff_ne_zero hx0
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · refine absurd ?_ hu
    rw [eq_C_of_degLe_zero prm hN]
    exact ⟨⟨DiffPoly.C prm.D (coeff prm.D x 0), DiffPoly.C prm.D (coeff prm.D x 0)⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hN0, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hN0, map_one]⟩, rfl⟩
  · obtain ⟨ξ, hξ, hsum⟩ := prm.exists_ne_zero_linear_root N (coeff prm.D x) hpos hN0
    exact ⟨ξ, hξ, by rw [ev_eq_sum prm.D hN]; exact hsum⟩

/-- **(D3), hard half**: if `a` and `b` have no common nonzero zero, `T a + T b = T`. -/
theorem exists_mul_add_mul_eq_one (a b : R_108 prm)
    (h : ∀ g : prm.k, act prm a g = 0 → act prm b g = 0 → g = 0) :
    ∃ r s : R_108 prm, r * a + s * b = 1 := by
  have : IsPrincipalIdealRing (R_108 prm) := (P_65_left_R_108 prm).2
  set J : Submodule (R_108 prm) (R_108 prm) := Submodule.span (R_108 prm) {a, b}
  set g := Submodule.IsPrincipal.generator J
  have hg : g ∈ J := Submodule.IsPrincipal.generator_mem J
  have hJ : ∀ z ∈ J, ∃ c : R_108 prm, c * g = z := fun z hz => by
    rw [← Submodule.IsPrincipal.span_singleton_generator J] at hz
    exact Submodule.mem_span_singleton.mp hz
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hg
  obtain ⟨a', ha'⟩ := hJ a (Submodule.subset_span (by simp))
  obtain ⟨b', hb'⟩ := hJ b (Submodule.subset_span (by simp))
  by_cases hu : IsUnit g
  · obtain ⟨u, hu⟩ := hu
    refine ⟨↑u⁻¹ * r, ↑u⁻¹ * s, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add]
    change ↑u⁻¹ * (r • a + s • b) = 1
    rw [hrs, ← hu, Units.inv_mul]
  · exfalso
    by_cases hg0 : g = 0
    · have h1 := h 1 (by rw [← ha', hg0, mul_zero]; exact act_zero prm 1)
        (by rw [← hb', hg0, mul_zero]; exact act_zero prm 1)
      exact one_ne_zero h1
    obtain ⟨ξ, hξ, hgξ⟩ := exists_ev_eq_zero_of_not_isUnit prm hg0 hu
    refine hξ (h ξ ?_ ?_)
    · rw [← ha', act_mul]; exact (congrArg (act prm a') hgξ).trans (map_zero _)
    · rw [← hb', act_mul]; exact (congrArg (act prm b') hgξ).trans (map_zero _)

/-- An antiderivative of `1` in a universal differential field. -/
theorem exists_d_eq_one : ∃ τ : prm.k, prm.D τ = 1 := by
  obtain ⟨τ, hτ⟩ := prm.firstOrderSolvable 0 1
  exact ⟨τ, by simpa using hτ⟩

end R_108

end DartLean
