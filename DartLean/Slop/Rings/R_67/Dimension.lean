module

public import DartLean.Slop.EventuallyToeplitz.SterSCardinality
public import DartLean.Slop.EventuallyToeplitz.SterSShift
public import DartLean.Slop.Rings.R_67.P_70
public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.Rings.R_67.Socle
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-! # `DIM_000003` (cardinality) for `RING_000067`: `#F ^ ℵ₀`

DART records no `DIM_000003` cell for `RING_000067` (unlike `RING_000099`, this is a new fact
beyond DaRT's own crosstable), but `R_67.Param`'s field `F` is genuinely unconstrained in
cardinality, so the answer is a formula in `#F`, not a fixed cardinal.

The computation is a sandwich, both directions via `SterSCardinality.lean`:

* **Lower bound**: `#(R_70F prm) ≤ #(R_67 prm)`, via the single-entry embedding `r ↦ mu00 r`
  (`SterSShift.mu00`, `FinEntries (mu00 r)` always holds), read off again at its `(0,0)` entry.
* **`#(R_70F prm) = #F ^ ℵ₀`**, by `SterS.card_sub_self_eq` (`R_70F prm = ↥(SterS.sub F F)`).
* **Upper bound**: `R_67 prm` is (the coercion of) a subring of `SterS.E (R_70F prm)`, so
  `#(R_67 prm) ≤ #(SterS.E (R_70F prm)) ≤ #(R_70F prm) ^ ℵ₀ = (#F ^ ℵ₀) ^ ℵ₀ = #F ^ ℵ₀`
  (`SterS.card_E_le`, then `Cardinal.power_mul`/`Cardinal.aleph0_mul_aleph0` to collapse the
  repeated exponent).

Squeezing `#F ^ ℵ₀ ≤ #(R_67 prm) ≤ #F ^ ℵ₀` gives equality. -/

/-- `mu00 r` lies in `R_67.sub prm`, via the trivial witness `lam = 0`. -/
theorem R_67.mu00_mem_sub (prm : R_67.Param.{u}) (r : R_70F prm) :
    SterS.mu00 r ∈ R_67.sub prm :=
  ⟨0, SterS.mu00 r, SterS.finEntries_mu00 r, by rw [map_zero, zero_add]⟩

/-- **The lower bound `#(R_70F prm) ≤ #(R_67 prm)`**, via `r ↦ mu00 r`. -/
theorem R_67_card_ge (prm : R_67.Param.{u}) :
    Cardinal.mk (R_70F prm) ≤ Cardinal.mk (R_67 prm) := by
  refine Cardinal.mk_le_of_injective
    (f := fun r => (⟨SterS.mu00 r, R_67.mu00_mem_sub prm r⟩ : R_67 prm)) ?_
  intro r r' h
  have h1 := congrArg Subtype.val h
  have h2 := congrArg (fun x => SterS.entry x 0 0) h1
  simpa [SterS.entry_mu00_zero_zero] using h2

/-- **The upper bound `#(R_67 prm) ≤ #F ^ ℵ₀`**, via `R_67 prm ⊆ SterS.E (R_70F prm)`. -/
theorem R_67_card_le (prm : R_67.Param.{u}) :
    Cardinal.mk (R_67 prm) ≤ Cardinal.mk (F_67 prm) ^ Cardinal.aleph0 := by
  have h1 : Cardinal.mk (R_67 prm) ≤ Cardinal.mk (SterS.E (R_70F prm)) :=
    Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun x => x ∈ R_67.sub prm))
  have h2 : Cardinal.mk (SterS.E (R_70F prm)) ≤ Cardinal.mk (R_70F prm) ^ Cardinal.aleph0 :=
    SterS.card_E_le
  have h3 : Cardinal.mk (R_70F prm) = Cardinal.mk (F_67 prm) ^ Cardinal.aleph0 :=
    SterS.card_sub_self_eq
  rw [h3, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0] at h2
  exact h1.trans h2

/-- **DART is missing this cell, but the answer is well-defined: `Cardinal.mk (R_67 prm) =
#F ^ ℵ₀`**, squeezed between `R_67_card_ge`/`R_67_card_le` and `SterS.card_sub_self_eq`. -/
@[dart_ring_fact]
theorem R_67_card_eq (prm : R_67.Param.{u}) :
    Cardinal.mk (R_67 prm) = Cardinal.mk prm.F ^ Cardinal.aleph0 := by
  refine le_antisymm (R_67_card_le prm) ?_
  rw [← SterS.card_sub_self_eq (A := F_67 prm)]
  exact R_67_card_ge prm

/-! # `DIM_000001` (classical Krull dimension) for `RING_000067`: `2`

The two-sided ideals of `R = κ(F) + M_fin(B)` are the chain `0 ⊊ M_fin(I_B) ⊊ T ⊊ R` (the layers
`R_67.L.Lay` used for `P_17_R_67`), and every proper one is prime, so the primes form a chain of
length `2`. -/

namespace R_67.L

open SterS R_67

variable {prm : R_67.Param.{u}}

/-- A nonzero element of `I_B = ker ψ ⊆ B`: the rank-one matrix unit `e₀₀` of Bergman's ring. -/
noncomputable def rk1 (prm : R_67.Param.{u}) : R_70F prm :=
  sterEquiv (F_67 prm) ⟨LinearMap.smulRight (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0)
      (e_70 0), toeplitz_70_of_rowsVanish (R_67.rowsVanish_smulRight _ _)⟩

theorem symbol_rk1 : symbol (F_67 prm) (F_67 prm) (rk1 prm) = 0 :=
  (symbol_eq_zero_iff' _).2 ⟨_, by
    rw [rk1, RingEquiv.symm_apply_apply]; exact R_67.rowsVanish_smulRight _ _⟩

theorem rk1_ne_zero : rk1 prm ≠ 0 := by
  intro h
  rw [rk1, map_eq_zero_iff _ (sterEquiv (F_67 prm)).injective] at h
  have := congrArg (fun x : ↥(R_70sub (F_67 prm)) => (x.val (e_70 0)) 0) h
  simp [e_70, FunLike.evalLinearMap_apply] at this

/-- The layer `M_fin(I_B)` as a two-sided ideal. -/
noncomputable def lay1Ideal (prm : R_67.Param.{u}) : TwoSidedIdeal (R_67 prm) :=
  TwoSidedIdeal.mk' {x | Lay prm 1 x} lay1_zero (fun hx hy => lay1_add hx hy)
    (fun {x} hx => by simpa using lay1_mul_left (-1) hx) (fun {x _} hy => lay1_mul_left x hy)
    (fun {_ y} hx => lay1_mul_right y hx)

/-- The layers `0 ⊊ M_fin(I_B) ⊊ T` as two-sided ideals. -/
noncomputable def layIdeal (prm : R_67.Param.{u}) : Fin 3 → TwoSidedIdeal (R_67 prm) :=
  ![⊥, lay1Ideal prm, TwoSidedIdeal.ker (R_67.symb prm)]

theorem mem_layIdeal (k : Fin 3) (x : R_67 prm) : x ∈ layIdeal prm k ↔ Lay prm k x := by
  fin_cases k
  · exact TwoSidedIdeal.mem_bot _
  · change x ∈ lay1Ideal prm ↔ _
    rw [lay1Ideal, TwoSidedIdeal.mem_mk']; rfl
  · change x ∈ TwoSidedIdeal.ker (R_67.symb prm) ↔ Lay prm 2 x
    rw [TwoSidedIdeal.mem_ker, lay2_iff]

theorem layIdeal_strictMono : StrictMono (layIdeal prm) := by
  have hlt : ∀ i j : Fin 3, layIdeal prm i ≤ layIdeal prm j →
      (∃ x, Lay prm j x ∧ ¬ Lay prm i x) → layIdeal prm i < layIdeal prm j :=
    fun i j hle ⟨x, hj, hi⟩ => lt_of_le_of_ne hle fun h =>
      hi ((mem_layIdeal i x).mp (h ▸ (mem_layIdeal j x).mpr hj))
  have h01 : layIdeal prm 0 < layIdeal prm 1 := hlt 0 1 bot_le
    ⟨mk (rk1 prm) 0 0, lay1_mk symbol_rk1 0 0, mk_ne_zero rk1_ne_zero 0 0⟩
  have h12 : layIdeal prm 1 < layIdeal prm 2 := by
    refine hlt 1 2 (fun x hx => (mem_layIdeal 2 x).mpr ((mem_layIdeal 1 x).mp hx).1)
      ⟨mk 1 0 0, finEntries_muAt _ 0 0, fun h => ?_⟩
    have := h.2 0 0
    simp only [val_mk, entry_muAt, ite_true, map_one] at this
    exact one_ne_zero this
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · exact h01
  · exact h12

end R_67.L

/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000067`: `2`.**  The proper
two-sided ideals are exactly `0 ⊊ M_fin(I_B) ⊊ T` (`SocleDiv.exists_eq_layer`, from the layer data
behind `P_17_R_67`), each prime. -/
@[dart_ring_fact]
theorem R_67_krullDim_eq (prm : R_67.Param.{u}) :
    ringClassicalKrullDim (R_67 prm) = 2 :=
  SocleDiv.ringClassicalKrullDim_eq_of_layers (m := 2) (P := R_67.L.Lay prm) (G := R_67.L.Gen prm)
    (fun _ h => h) trivial R_67.L.hspan_left R_67.L.hmin_left R_67.L.hreach R_67.L.hprime
    (R_67.L.layIdeal prm) R_67.L.mem_layIdeal R_67.L.layIdeal_strictMono
    (fun h => one_ne_zero ((R_67.L.lay2_iff.mp h).symm.trans (map_one _)).symm)

/-- **`DIM_000007` left for `RING_000067`: `3`**, along `0 < M_fin(I_B) < T < R`
(`R_67.L.loewyLengthLeft_eq_three`, `Socle.lean`). -/
@[dart_ring_fact]
theorem R_67_loewyLength_eq (prm : R_67.Param.{u}) : loewyLengthLeft (R_67 prm) = 3 :=
  R_67.L.loewyLengthLeft_eq_three

/-- **`DIM_000007` right for `RING_000067`: `3`.** -/
@[dart_ring_fact]
theorem R_67_loewyLength_op_eq (prm : R_67.Param.{u}) : loewyLengthLeft (R_67 prm)ᵐᵒᵖ = 3 :=
  R_67.L.loewyLengthRight_eq_three

end DartLean
