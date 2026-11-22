module

public import DartLean.Slop.Rings.R_145.Frac
public import DartLean.Slop.Idealization.TrivialExtensionOverInt

@[expose] public section

/-!
# `Mod145 = Q/S_ℳ` is a divisible uniserial `R_144`-module

The three module-theoretic facts that Shores–Wiegand's Example 4.5 needs about the square-zero
part of `R_145 = T(R_144, Q/S_ℳ)`:

* `Mod145_divisible` — every nonzero `a : R_144` acts surjectively (`Q` is a field and
  `a·S_ℳ ⊆ S_ℳ`);
* `Mod145_cyclic_comparable` — any two elements are comparable for divisibility, hence
  `Mod145_uniserial`: the submodule lattice is a chain.  This is where the approximation lemma
  `exists_approx` is used: for `q₁, q₂ ∈ Q` with `v₁(q₂) ≥ v₁(q₁)`, the ratio `q₂/q₁` lies in
  `S_ℳ = D₁` and is approximated by some `a ∈ R_144` closely enough that `a·q₁ - q₂ ∈ S_ℳ`;
* `Mod145_exists_x_pow_smul_eq_zero` — every element is killed by a power of `x`, which is a
  unit at the *other* maximal ideal `M144sec`.  This is what makes `Mod145` vanish after
  localizing at `M144sec`.
-/

noncomputable section

namespace DartLean

variable {prm : R_145.Param}

open HahnSeries

/-- The quotient map `Q ↠ Q/S_ℳ`. -/
def mk145 (q : Q145 prm) : Mod145 prm :=
  Submodule.Quotient.mk (p := Subalgebra.toSubmodule (Sloc145 prm)) q

theorem mk145_surjective : Function.Surjective (mk145 (prm := prm)) :=
  Submodule.Quotient.mk_surjective _

@[simp] theorem mk145_eq_zero_iff (q : Q145 prm) : mk145 q = 0 ↔ q ∈ Sloc145 prm :=
  Submodule.Quotient.mk_eq_zero _

@[simp] theorem mk145_zero : mk145 (prm := prm) 0 = 0 := Submodule.Quotient.mk_zero _

theorem mk145_smul (a : R_144 prm) (q : Q145 prm) :
    a • mk145 q = mk145 (algebraMap (R_144 prm) (Q145 prm) a * q) := by
  rw [← Algebra.smul_def]
  rfl

theorem mk145_sub (q₁ q₂ : Q145 prm) : mk145 q₁ - mk145 q₂ = mk145 (q₁ - q₂) := rfl

/-! ## Divisibility -/

theorem Mod145_divisible (a : R_144 prm) (ha : a ≠ 0) (y : Mod145 prm) : ∃ w : Mod145 prm, a • w =
    y := by
  obtain ⟨q, rfl⟩ := mk145_surjective y
  have hmap0 : algebraMap (R_144 prm) (Q145 prm) a ≠ 0 := by
    intro hcon
    exact ha (IsFractionRing.injective (R_144 prm) (Q145 prm) (by simpa using hcon))
  refine ⟨mk145 (q / algebraMap (R_144 prm) (Q145 prm) a), ?_⟩
  rw [mk145_smul]
  congr 1
  field_simp

/-! ## Uniseriality -/

theorem mem_D144₁_of_v144_nonneg {f : F144} (h : (0 : WithTop ℚ) ≤ v144 f) : f ∈ D144₁ := h

theorem v144_eq_order {f : F144} (hf : f ≠ 0) : v144 f = ((f.order : ℚ) : WithTop ℚ) :=
  HahnSeries.addVal_apply_of_ne hf

/-- The one-sided step: if `v₁(L q₂) ≥ v₁(L q₁)` then `mk q₂` is an `R_144`-multiple of
`mk q₁`. -/
theorem mk145_dvd_of_order_le {q₁ q₂ : Q145 prm} (h₁ : L145 prm q₁ ≠ 0) (h₂ : L145 prm q₂ ≠ 0)
    (h : (L145 prm q₁).order ≤ (L145 prm q₂).order) : ∃ a : R_144 prm, a • mk145 q₁ = mk145 q₂ := by
  set g₁ := L145 prm q₁ with hg₁
  set g₂ := L145 prm q₂ with hg₂
  set c : F144 := g₂ * g₁⁻¹ with hc
  have hcne : c ≠ 0 := mul_ne_zero h₂ (inv_ne_zero h₁)
  have hcmem : c ∈ D144₁ := by
    refine (mem_D144₁_iff_order hcne).mpr ?_
    rw [hc, HahnSeries.order_mul h₂ (inv_ne_zero h₁), order_inv144 h₁]
    linarith
  obtain ⟨a, ha⟩ := exists_approx hcmem (-(g₁.order))
  refine ⟨a, ?_⟩
  have hdiff : incl144 prm a * g₁ - g₂ = (incl144 prm a - c) * g₁ := by
    rw [sub_mul, hc]
    field_simp
  have hv : (0 : WithTop ℚ) ≤ v144 (incl144 prm a * g₁ - g₂) := by
    rw [hdiff, AddValuation.map_mul, v144_eq_order h₁]
    have hstep : ((-g₁.order : ℚ) : WithTop ℚ) + ((g₁.order : ℚ) : WithTop ℚ)
        ≤ v144 (incl144 prm a - c) + ((g₁.order : ℚ) : WithTop ℚ) := add_le_add ha le_rfl
    refine le_trans (le_of_eq ?_) hstep
    rw [← WithTop.coe_add]
    norm_num
  have hmem : algebraMap (R_144 prm) (Q145 prm) a * q₁ - q₂ ∈ Sloc145 prm := by
    rw [mem_Sloc145_iff, map_sub, map_mul, L145_algebraMap]
    exact mem_D144₁_of_v144_nonneg hv
  rw [mk145_smul]
  have hzero : mk145 (algebraMap (R_144 prm) (Q145 prm) a * q₁) - mk145 q₂ = 0 := by
    rw [mk145_sub, mk145_eq_zero_iff]
    exact hmem
  exact sub_eq_zero.mp hzero

theorem Mod145_cyclic_comparable (m₁ m₂ : Mod145 prm) :
    (∃ a : R_144 prm, a • m₁ = m₂) ∨ (∃ a : R_144 prm, a • m₂ = m₁) := by
  obtain ⟨q₁, rfl⟩ := mk145_surjective m₁
  obtain ⟨q₂, rfl⟩ := mk145_surjective m₂
  rcases eq_or_ne (L145 prm q₁) 0 with h₁ | h₁
  · have hq₁ : q₁ = 0 := L145_injective (by rw [h₁, map_zero])
    refine Or.inr ⟨0, ?_⟩
    rw [zero_smul, hq₁, mk145_zero]
  rcases eq_or_ne (L145 prm q₂) 0 with h₂ | h₂
  · have hq₂ : q₂ = 0 := L145_injective (by rw [h₂, map_zero])
    refine Or.inl ⟨0, ?_⟩
    rw [zero_smul, hq₂, mk145_zero]
  rcases le_total (L145 prm q₁).order (L145 prm q₂).order with h | h
  · exact Or.inl (mk145_dvd_of_order_le h₁ h₂ h)
  · exact Or.inr (mk145_dvd_of_order_le h₂ h₁ h)

theorem Mod145_uniserial (N₁ N₂ : Submodule (R_144 prm) (Mod145 prm)) : N₁ ≤ N₂ ∨ N₂ ≤ N₁ :=
  submodule_le_total_of_cyclic_comparable Mod145_cyclic_comparable N₁ N₂

/-! ## `Mod145` is `M144`-local -/

theorem Mod145_exists_x_pow_smul_eq_zero (m : Mod145 prm) : ∃ k : ℕ, (x_R144 prm ^ k) • m = 0 := by
  obtain ⟨q, rfl⟩ := mk145_surjective m
  rcases eq_or_ne (L145 prm q) 0 with h | h
  · have hq : q = 0 := L145_injective (by rw [h, map_zero])
    exact ⟨0, by rw [hq, mk145_zero, smul_zero]⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (-(L145 prm q).order)
  refine ⟨k, ?_⟩
  rw [mk145_smul, mk145_eq_zero_iff, mem_Sloc145_iff, map_mul, L145_algebraMap]
  refine mem_D144₁_of_v144_nonneg ?_
  rw [AddValuation.map_mul, v144_incl_x_pow, v144_eq_order h, ← WithTop.coe_add]
  rw [show ((0 : WithTop ℚ)) = ((0 : ℚ) : WithTop ℚ) from rfl, WithTop.coe_le_coe]
  linarith

end DartLean
