module

public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Rings.R_185.Subsets
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's recorded dimension `cardinality = ℵ₀`. -/
@[dart_ring_fact]
theorem R_185_card_eq : Cardinal.mk R_185 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_185

/-- **DART's `DIM_000001 = 0` for `RING_000185`** (classical Krull dimension `0`), obtained from
`T_544` (`LOG_000544`: Artinian on the left or right ⟹ classical Krull dimension `0`) and
`P_63_left_R_185`.  `ringKrullDim` is unavailable here — `R_185` is noncommutative — so the statement
uses `ringClassicalKrullDim`, which agrees with `ringKrullDim` on commutative rings. -/
@[dart_ring_fact]
theorem R_185_krullDim_eq : ringClassicalKrullDim R_185 = 0 :=
  T_544 (Or.inl P_63_left_R_185)

/-! ### Composition length, Loewy length, global and uniform dimension -/

namespace R_185

/-- A left ideal cut out by vanishing of some of the coordinates; closure under left
multiplication is the coordinate calculus of `Mul.lean`. -/
noncomputable def coordIdeal (P : R_185 → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ c s, P s → P (c * s)) : Ideal R_185 where
  carrier := {s | P s}
  zero_mem' := h0
  add_mem' := hadd _ _
  smul_mem' := hmul

/-- `L₁ = ℚx`. -/
noncomputable def L1 : Ideal R_185 :=
  coordIdeal (fun s => alphaHom s = 0 ∧ deltaHom s = 0 ∧ cyHom s = 0 ∧ czHom s = 0)
    (by simp) (fun a b ha hb => by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1,
      hb.2.2.2])
    (fun c s hs => by simp [cyHom_mul, czHom_mul, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2])

/-- `L₂ = ℚx ⊕ ℚy`. -/
noncomputable def L2 : Ideal R_185 :=
  coordIdeal (fun s => alphaHom s = 0 ∧ deltaHom s = 0 ∧ czHom s = 0)
    (by simp) (fun a b ha hb => by simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2])
    (fun c s hs => by simp [czHom_mul, hs.1, hs.2.1, hs.2.2])

/-- `L₃ = N = J`. -/
noncomputable def L3 : Ideal R_185 :=
  coordIdeal (fun s => alphaHom s = 0 ∧ deltaHom s = 0)
    (by simp) (fun a b ha hb => by simp [ha.1, ha.2, hb.1, hb.2])
    (fun c s hs => by simp [hs.1, hs.2])

/-- `L₄ = ker δ`. -/
noncomputable def L4 : Ideal R_185 :=
  coordIdeal (fun s => deltaHom s = 0) (by simp) (fun a b ha hb => by simp [ha, hb])
    (fun c s hs => by simp [hs])

@[simp] theorem mem_coordIdeal {P : R_185 → Prop} {h0 hadd hmul} {s : R_185} :
    s ∈ coordIdeal P h0 hadd hmul ↔ P s := Iff.rfl

theorem L3_eq_socle : L3 = Ring.socle R_185 := by
  ext s
  rw [← SetLike.mem_coe (x := s) (p := Ring.socle R_185), R_185_socle_eq]
  rfl

theorem L1_le_L2 : L1 ≤ L2 := fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.2⟩
theorem L2_le_L3 : L2 ≤ L3 := fun _ hs => ⟨hs.1, hs.2.1⟩

theorem x_mem_L1 : x ∈ L1 := by simp [L1]
theorem y_mem_L2 : y ∈ L2 := by simp [L2]
theorem z_mem_L3 : z ∈ L3 := by simp [L3]
theorem y_notMem_L1 : y ∉ L1 := fun h => by simpa using h.2.2.1
theorem z_notMem_L2 : z ∉ L2 := fun h => by simpa using h.2.2

theorem bot_lt_L1 : (⊥ : Ideal R_185) < L1 :=
  bot_lt_iff_ne_bot.mpr fun h => x_ne_zero (by simpa [h] using x_mem_L1)
theorem L1_lt_L2 : L1 < L2 :=
  lt_of_le_of_ne L1_le_L2 fun h => y_notMem_L1 (h ▸ y_mem_L2)
theorem L2_lt_L3 : L2 < L3 :=
  lt_of_le_of_ne L2_le_L3 fun h => z_notMem_L2 (h ▸ z_mem_L3)
theorem L3_lt_L4 : L3 < L4 :=
  lt_of_le_of_ne (fun _ hs => hs.2) fun h => by
    have : e ∈ L4 := by simp [L4]
    rw [← h] at this
    simpa using this.1
theorem L4_lt_top : L4 < ⊤ :=
  lt_top_iff_ne_top.mpr fun h => by
    have : (1 : R_185) ∈ L4 := h ▸ Submodule.mem_top
    simp [L4] at this

theorem chain_strictMono : StrictMono ![(⊥ : Ideal R_185), L1, L2, L3, L4, ⊤] := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · exact bot_lt_L1
  · exact L1_lt_L2
  · exact L2_lt_L3
  · exact L3_lt_L4
  · exact L4_lt_top

/-- Over the `ℚ`-algebra `R_185`, the length of a left ideal is at most its `ℚ`-dimension. -/
theorem length_le_finrank (p : Ideal R_185) :
    Module.length R_185 p ≤ Module.finrank ℚ (p.restrictScalars ℚ) := by
  refine (Submodule.length_le_length_restrictScalars ℚ p).trans (le_of_eq ?_)
  exact Module.length_eq_finrank ℚ _

end R_185

open R_185 in
/-- **`DIM_000002` (left) for `RING_000185`: composition length `5`.** -/
@[dart_ring_fact]
theorem R_185_length_eq : Module.length R_185 R_185 = 5 := by
  refine le_antisymm ?_ ?_
  · rw [← Module.length_top]
    refine (length_le_finrank ⊤).trans ?_
    have h : Module.finrank ℚ ((⊤ : Ideal R_185).restrictScalars ℚ) ≤ 5 := by
      classical
      rw [Submodule.restrictScalars_top, finrank_top, ← finrank_top ℚ R_185, ← span5_eq_top]
      have := finrank_span_finset_le_card (R := ℚ) ({1, e, x, y, z} : Finset R_185)
      simp only [Finset.coe_insert, Finset.coe_singleton] at this
      exact this.trans (Finset.card_le_five)
    exact_mod_cast h
  · have := le_length_of_strictMono (R := R_185) (M := R_185) (n := 5) _ chain_strictMono
    simpa using this

/-- **`DIM_000002` (right) for `RING_000185`: composition length `5`** (`R_185 ≅ R_185ᵐᵒᵖ`). -/
@[dart_ring_fact]
theorem R_185_length_op_eq : Module.length R_185ᵐᵒᵖ R_185ᵐᵒᵖ = 5 := by
  rw [← length_eq_of_ringEquiv R_185.opRingEquiv, R_185_length_eq]

theorem R_185_jacobson_sq_eq_bot : Ring.jacobson R_185 ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  exact R_185.mul_eq_zero_of_N (R_185_mem_jacobson_iff.mp ha) (R_185_mem_jacobson_iff.mp hb)

theorem R_185_jacobson_ne_bot : Ring.jacobson R_185 ≠ ⊥ := by
  intro h
  have : R_185.z ∈ Ring.jacobson R_185 := R_185_mem_jacobson_iff.mpr ⟨by simp, by simp⟩
  rw [h, Ideal.mem_bot] at this
  exact R_185.z_ne_zero this

/-- **`DIM_000007` (left) for `RING_000185`: Loewy length `2`.** -/
@[dart_ring_fact]
theorem R_185_loewyLength_eq : loewyLengthLeft R_185 = 2 := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  exact loewyLengthLeft_eq_two_of_semisimple_quotient R_185_jacobson_sq_eq_bot
    R_185_jacobson_ne_bot

/-- **`DIM_000007` (right) for `RING_000185`: Loewy length `2`.** -/
@[dart_ring_fact]
theorem R_185_loewyLength_op_eq : loewyLengthLeft R_185ᵐᵒᵖ = 2 := by
  rw [← loewyLengthLeft_ringEquiv R_185.opRingEquiv, R_185_loewyLength_eq]

open R_185 in
/-- **`DIM_000004` (left) for `RING_000185`: global dimension `∞`.**  `z` is a loop at the
idempotent `e`: `R z = ℚ z ≅ R ⧸ ker α` is split off `ker α` by the `z`-coordinate. -/
@[dart_ring_fact]
theorem R_185_globalDimension_eq : globalDimension.{0} R_185 = ⊤ := by
  refine globalDimension_eq_top_of_loop_char (alphaHom : R_185 →+* ℚ)
    (fun c => ⟨algebraMap ℚ R_185 c, by simp⟩) (v := z) (by simp) z_ne_zero ?_ ?_
    (czHom.comp (RingHom.ker (alphaHom : R_185 →+* ℚ)).subtype.toAddMonoidHom) ?_ (by simp)
  · intro a ha
    rw [mul_z']
    simp only [AlgHom.coe_toRingHom] at ha
    rw [ha, zero_smul]
  · intro a ha
    rw [z_mul]
    simp only [AlgHom.coe_toRingHom] at ha
    rw [ha, zero_smul]
  · rintro r ⟨s, hs⟩
    have hs' : alphaHom s = 0 := hs
    change czHom (r * s) = alphaHom r * czHom s
    rw [czHom_mul, hs', mul_zero, add_zero]

/-- **`DIM_000004` (right) for `RING_000185`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_185_globalDimension_op_eq : globalDimension.{0} R_185ᵐᵒᵖ = ⊤ := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  have : IsArtinianRing R_185ᵐᵒᵖ := P_63_right_R_185
  rw [← globalDimension_eq_globalDimension_op, R_185_globalDimension_eq]

/-- **`DIM_000005` for `RING_000185`: weak global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_185_weakGlobalDim_eq : weakGlobalDim R_185 = ⊤ := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  rw [← globalDimension_eq_weakGlobalDim, R_185_globalDimension_eq]

open R_185 in
/-- The left socle `N = ℚx ⊕ ℚy ⊕ ℚz` has length `3`. -/
theorem R_185_length_socle : Module.length R_185 (Ring.socle R_185) = 3 := by
  rw [← L3_eq_socle]
  refine le_antisymm ?_ ?_
  · refine (length_le_finrank L3).trans ?_
    have hle : L3.restrictScalars ℚ ≤ Submodule.span ℚ ({x, y, z} : Set R_185) := by
      intro s hs
      rw [decomp_of_mem_N hs.1 hs.2]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have h : Module.finrank ℚ (L3.restrictScalars ℚ) ≤ 3 := by
      classical
      have := finrank_span_finset_le_card (R := ℚ) ({x, y, z} : Finset R_185)
      simp only [Finset.coe_insert, Finset.coe_singleton] at this
      exact (Submodule.finrank_mono hle).trans (this.trans Finset.card_le_three)
    exact_mod_cast h
  · let f : Fin 4 → Submodule R_185 L3 :=
      ![⊥, Submodule.comap L3.subtype L1, Submodule.comap L3.subtype L2, ⊤]
    have hf : StrictMono f := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      fin_cases i
      · refine bot_lt_iff_ne_bot.mpr fun h => ?_
        have hx : (⟨x, L1_le_L2.trans L2_le_L3 x_mem_L1⟩ : L3) ∈ Submodule.comap L3.subtype L1 :=
          x_mem_L1
        change Submodule.comap L3.subtype L1 = ⊥ at h
        rw [h, Submodule.mem_bot] at hx
        exact x_ne_zero (congrArg Subtype.val hx)
      · refine lt_of_le_of_ne (Submodule.comap_mono L1_le_L2) fun h => ?_
        have hy : (⟨y, L2_le_L3 y_mem_L2⟩ : L3) ∈ Submodule.comap L3.subtype L2 := y_mem_L2
        change Submodule.comap L3.subtype L1 = Submodule.comap L3.subtype L2 at h
        rw [← h] at hy
        exact y_notMem_L1 hy
      · refine lt_top_iff_ne_top.mpr fun h => ?_
        have hz : (⟨z, z_mem_L3⟩ : L3) ∈ (⊤ : Submodule R_185 L3) := Submodule.mem_top
        change Submodule.comap L3.subtype L2 = ⊤ at h
        rw [← h] at hz
        exact z_notMem_L2 hz
    have := le_length_of_strictMono (R := R_185) (M := L3) (n := 3) f hf
    simpa using this

/-- **`DIM_000006` (left) for `RING_000185`: uniform dimension `3`.** -/
@[dart_ring_fact]
theorem R_185_udim_eq : udim R_185 R_185 = 3 := by
  have : IsArtinianRing R_185 := P_63_left_R_185
  exact udim_self_eq_of_length_socle R_185_length_socle

/-- **`DIM_000006` (right) for `RING_000185`: uniform dimension `3`.** -/
@[dart_ring_fact]
theorem R_185_udim_op_eq : udim R_185ᵐᵒᵖ R_185ᵐᵒᵖ = 3 := by
  rw [← udim_ringEquiv R_185.opRingEquiv, R_185_udim_eq]

end DartLean
