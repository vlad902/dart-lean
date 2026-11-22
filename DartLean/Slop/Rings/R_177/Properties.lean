module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_101.Meta
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

/-! # `R_177`: ring-property facts

Proofs of `P_m` facts about `R_177` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_177 : P_1 R_177 := by
  dsimp [P_1, R_177]
  infer_instance

end

section

namespace R_177

-- The ideal of sequences that vanish before coordinate `n`, i.e. free on `[n, ∞)` and `0` on
-- `[0, n)`. This chain is strictly *decreasing*, witnessing failure of the descending chain
-- condition (`R_177` is not Artinian, hence — since it's automatically finite as a module over
-- itself — not semisimple either).
def K (n : ℕ) : Ideal R_177 := Ideal.pi (fun i => if i < n then ⊥ else ⊤)

theorem mem_K (n : ℕ) (f : R_177) : f ∈ K n ↔ ∀ i < n, f i = 0 := by
  simp only [K]
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · simpa [hi] using h i
  · by_cases hi : i < n
    · simpa [hi] using h i hi
    · simp [hi]

noncomputable def e (n : ℕ) : R_177 := Pi.single n 1

theorem e_mem_K (n : ℕ) : e n ∈ K n := by
  rw [mem_K]
  intro i hi
  simp only [e, Pi.single_apply]
  rw [ite_eq_right (by omega)]

theorem e_not_mem_K_succ (n : ℕ) : e n ∉ K (n + 1) := by
  rw [mem_K]
  intro h
  have := h n (by omega)
  simp [e] at this

theorem K_strictAnti : StrictAnti K := by
  apply strictAnti_nat_of_succ_lt
  intro n
  constructor
  · intro f hf
    rw [mem_K] at hf ⊢
    exact fun i hi => hf i (by omega)
  · intro hle
    exact e_not_mem_K_succ n (hle (e_mem_K n))

theorem not_artinian : ¬ IsArtinianRing R_177 :=
  fun _ => not_strictAnti_of_wellFoundedLT K K_strictAnti

end R_177

@[dart_ring_property]
theorem not_P_5_R_177 : ¬ P_5 R_177 := by
  dsimp [P_5]
  intro h
  have hfin : Module.Finite R_177 R_177 := Module.Finite.self R_177
  exact R_177.not_artinian instIsArtinianOfIsSemisimpleModuleOfFinite

end

section

/-- **`RING_000177 = ∏ ℚ` is self-injective (`PROP_000080`)**: an arbitrary product of
self-injective rings is self-injective (`MP_6_P_80`) and the field `ℚ` is self-injective. -/
@[dart_ring_property]
theorem P_80_left_R_177 : P_80.left R_177 :=
  MP_6_P_80.{0} (fun _ : ℕ => ℚ) fun _ => Module.injective_of_isSemisimpleRing ℚ ℚ

end

section

/-- **`RING_000177 = ∏ ℚ` has essential socle (`PROP_000101`)**: an arbitrary product of rings with
essential socle has essential socle (`MP_6_P_101`), and a field is semisimple, so its socle is the
whole ring. -/
@[dart_ring_property]
theorem P_101_left_R_177 : P_101.left R_177 :=
  MP_6_P_101.{0} (fun _ : ℕ => ℚ) fun _ => isEssential_socle_of_isArtinianRing ℚ

end

end DartLean
