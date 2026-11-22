module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Rings.R_26.Iso
public import DartLean.Slop.Rings.R_30.ToInt

@[expose] public section

namespace DartLean

/-! # `RING_000026` (`≅ RING_000030`) is not left CS (`PROP_000110`)

In `R_30 = [[ℤ, F₂], [0, F₂]]` take `x = 2E₁₁ + E₁₂` and the left ideal
`C = R x = {[[2k, k̄], [0, 0]]}`.  If `C` is essential in a summand `D` (`D ⊕ D' = R`), write
`1 = e + e'` with `e ∈ D`, `e' ∈ D'`; then `x e' = x - x e ∈ D ∩ D' = 0`, so `x e = x`, which forces
`e₁₁ = e₂₂ = 1`.  Such an `e` is a unit, so `D = R`.  But `C` meets the nonzero left ideal
`R E₁₂ = {[[0, n], [0, 0]]}` trivially, so `C` is not essential in `R`.

Transported to `R_26` along `R_26_ringEquiv_R_30`. -/

theorem not_P_110_left_R_30_aux : ¬ P_110.left R_30 := by
  intro h
  have hspan : ∀ (z y : R_30), y ∈ Ideal.span {z} ↔ ∃ r : R_30, y = r * z := by
    intro z y
    rw [Ideal.mem_span_singleton']
    exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩
  have hx0 : R_30.mk 2 0 1 ≠ 0 := by
    rw [← R_30.mk_zero, Ne, R_30.mk_eq_mk_iff]; decide
  have hE0 : R_30.mk 0 0 1 ≠ 0 := by
    rw [← R_30.mk_zero, Ne, R_30.mk_eq_mk_iff]; decide
  obtain ⟨D, ⟨D', hcompl⟩, hle, hess⟩ := h (Ideal.span {R_30.mk 2 0 1}) (by
    intro hbot
    have hmem : R_30.mk 2 0 1 ∈ Ideal.span {R_30.mk 2 0 1} := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx0 hmem)
  have hxD : R_30.mk 2 0 1 ∈ D := hle (Ideal.subset_span rfl)
  -- `1 = e + e'`
  have h1 : (1 : R_30) ∈ D ⊔ D' := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp h1
  have hxe' : R_30.mk 2 0 1 * e' = 0 := by
    have hD : R_30.mk 2 0 1 * e' ∈ D := by
      have : R_30.mk 2 0 1 * e' = R_30.mk 2 0 1 - R_30.mk 2 0 1 * e := by
        have he'' : e' = 1 - e := by rw [← hee]; abel
        rw [he'', mul_sub, mul_one]
      rw [this]
      exact D.sub_mem hxD (D.smul_mem _ he)
    have hD' : R_30.mk 2 0 1 * e' ∈ D' := D'.smul_mem _ he'
    have := Submodule.mem_inf.mpr ⟨hD, hD'⟩
    rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
  have hxe : R_30.mk 2 0 1 * e = R_30.mk 2 0 1 := by
    have := congrArg (R_30.mk 2 0 1 * ·) hee
    simp only [mul_add, hxe', add_zero, mul_one] at this
    exact this
  rw [R_30.mk_mul, R_30.mk_eq_mk_iff] at hxe
  obtain ⟨ha, -, hb⟩ := hxe
  have ha' : e.fst.1 = 1 := by omega
  have hb' : e.fst.2 = 1 := by
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [this] at hb
    simpa using hb
  -- `e` is a unit, so `D = R`
  have hunit : IsUnit e := by
    have hsq : e * e = 1 := by
      rw [R_30.mul_eq, ha', hb', ← R_30.mk_one, R_30.mk_eq_mk_iff]
      refine ⟨by ring, by ring, ?_⟩
      have : ∀ c : ZMod 2, c + c = 0 := by decide
      simp [this]
    exact ⟨⟨e, e, hsq, hsq⟩, rfl⟩
  have hDtop : D = ⊤ := Ideal.eq_top_of_isUnit_mem D he hunit
  refine hess (Ideal.span {R_30.mk 0 0 1}) (by rw [hDtop]; exact le_top) (by
    intro hbot
    have hmem : R_30.mk 0 0 1 ∈ Ideal.span {R_30.mk 0 0 1} := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hE0 hmem) ?_
  refine eq_bot_iff.mpr fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
  obtain ⟨r, rfl⟩ := (hspan _ _).mp hy1
  obtain ⟨s, hs⟩ := (hspan _ _).mp hy2
  rw [R_30.mul_mk, R_30.mul_mk, R_30.mk_eq_mk_iff] at hs
  have hr : r.fst.1 = 0 := by have := hs.1; omega
  rw [Submodule.mem_bot, R_30.mul_mk, hr, ← R_30.mk_zero, R_30.mk_eq_mk_iff]
  refine ⟨by ring, by ring, ?_⟩
  simp

/-- **`RING_000026` is not left CS** (`PROP_000110`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem not_P_110_left_R_26 : ¬ P_110.left R_26 :=
  fun h => not_P_110_left_R_30_aux (P_110.well_defined R_26_ringEquiv_R_30 h)

end DartLean
