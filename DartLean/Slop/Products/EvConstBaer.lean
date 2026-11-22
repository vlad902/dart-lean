module

public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.Products.EventuallyConstSubring

@[expose] public section

universe u

namespace DartLean

/-! # `R(D, S)` is Rickart but not Baer

Nicholson's eventually-constant ring `R(D, S) ⊆ ∏_ℕ D` (`DartLean/Slop/Products/EventuallyConstSubring.lean`)
contains every *finitely supported* sequence, in particular the indicator `1_s` of every finite
`s ⊆ ℕ`, and therefore also `1 - 1_s = 1_{sᶜ}` for every cofinite set.  When `D` has no zero
divisors this is exactly what `DartLean/Slop/Products/PiIndicatorBaer.lean` needs:

* the zero set of a **single** element is finite (eventual value `≠ 0`) or cofinite (eventual value
  `0`), so `R(D, S)` is **Rickart** (`P_72_left_EvConst`);
* the common zero set of the **odd coordinate idempotents** is the set of even numbers, which is
  neither, and no element of `R(D, S)` generates that annihilator — so `R(D, S)` is **not Baer**
  (`not_P_7_EvConst`).

These give DART's `PROP_000072` / `PROP_000007` cells for `RING_000095 = R(ℚ, ℤ_(2))` and
`RING_000096 = R(ℚ, ℤ)` at once. -/

variable {D : Type u} [CommRing D] [NoZeroDivisors D] (S : Subring D)

omit [NoZeroDivisors D] in
theorem coe_EvConst_injective : Function.Injective ((EvConst S).subtype : EvConst S →+* ℕ → D) :=
  fun _ _ h => Subtype.ext h

omit [NoZeroDivisors D] in
theorem ind_mem_EvConst_of_finite {s : Set ℕ} (hs : s.Finite) :
    PiIndicator.ind (D := fun _ : ℕ => D) s ∈ EvConst S := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, N ≤ i → i ∉ s := by
    obtain ⟨t, ht⟩ := hs.exists_finset
    refine ⟨(insert 0 t).max' ⟨0, Finset.mem_insert_self _ _⟩ + 1, fun i hi his => ?_⟩
    have := Finset.le_max' (insert 0 t) i (Finset.mem_insert_of_mem ((ht i).mpr his))
    omega
  exact ⟨0, S.zero_mem, N, fun i hi => PiIndicator.ind_of_notMem (hN i hi)⟩

omit [NoZeroDivisors D] in
theorem evConst_eventually_const (a : EvConst S) :
    ∃ (c : D) (N : ℕ), ∀ n, N ≤ n → (a : ℕ → D) n = c := by
  obtain ⟨b, -, N, hN⟩ := a.property
  exact ⟨b, N, hN⟩

/-- **`R(D, S)` is Rickart.** -/
theorem P_72_left_EvConst : P_72.left (EvConst S) :=
  PiIndicator.P_72_left_of_evConst _ (coe_EvConst_injective S) (evConst_eventually_const S)
    fun _s hs => ⟨⟨_, ind_mem_EvConst_of_finite S hs⟩, rfl⟩

omit [NoZeroDivisors D] in
/-- **`R(D, S)` is not Baer** (needs `D` nontrivial). -/
theorem not_P_7_EvConst [Nontrivial D] : ¬ P_7.left (EvConst S) :=
  PiIndicator.not_P_7_of_evConst _ (coe_EvConst_injective S) (evConst_eventually_const S)
    fun j => ⟨⟨_, ind_mem_EvConst_of_finite S (Set.finite_singleton j)⟩, rfl⟩

end DartLean
