module

public import DartLean.Slop.Rings.R_222.Def
public import DartLean.Slop.Rings.R_176.Jacobson
public import DartLean.Slop.Endomorphism.EndFinsuppCard
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222`: elementary properties

`R_222 = ℚ·1 + I`, `I` the upper triangular matrices with finitely many nonzero rows.

* `P_38` (directly irreducible): the centre is `ℚ` (`R_222.eq_algebraMap_of_comm`), because a
  central element commutes with every matrix unit `E_{ji}`, `j ≤ i`.
* `P_149` (countable) fails: `R_222` contains every "row 0" map, so it has cardinality `𝔠`.
* `P_100` right (nonzero right socle) fails: there is no minimal right ideal (the argument of
  `R_176_not_isAtom` only uses matrix units, which lie in `R_222`).
* `P_33` (NI): an element is nilpotent iff its diagonal vanishes, so the nilpotents are the kernel
  of the diagonal ring homomorphism.
-/

namespace R_222

/-- A rank-one column map `w ⊗ e_i*` with `w` supported in `{0, …, i}` lies in `R_222`. -/
theorem rankOne_mem {i : ℕ} {w : ℕ →₀ ℚ} (hw : ∀ k, i < k → w k = 0) :
    rankOne i w ∈ R_222Sub :=
  ⟨rankOne_mem_R_176Sub hw, 0, i + 1, fun k hk v => by
    rw [rankOne_apply, Finsupp.smul_apply, hw k (by omega), smul_zero, zero_mul]⟩

/-- The matrix unit `E_{j i}` (`j ≤ i`): column `i` is `e_j`. -/
noncomputable def unit (j i : ℕ) (h : j ≤ i) : R_222 :=
  ⟨rankOne i (Finsupp.single j 1), rankOne_mem fun _ hk => Finsupp.single_eq_of_ne' (by omega)⟩

theorem toEnd_unit (j i : ℕ) (h : j ≤ i) :
    R_222.toEnd (unit j i h) = rankOne i (Finsupp.single j 1) := rfl

theorem toEnd_algebraMap (q : ℚ) : R_222.toEnd (algebraMap ℚ R_222 q) = algebraMap ℚ _ q := rfl

/-- **A central element is a scalar on each basis vector.** -/
theorem toEnd_single_of_comm {z : R_222} (hc : ∀ x : R_222, z * x = x * z) (j : ℕ) :
    R_222.toEnd z (Finsupp.single j 1) = entry (R_222.toEnd z) 0 0 • Finsupp.single j 1 := by
  have hcol : ∀ i j (h : j ≤ i), R_222.toEnd z (Finsupp.single j 1) =
      entry (R_222.toEnd z) i i • Finsupp.single j 1 := by
    intro i j h
    have h1 : R_222.toEnd z (R_222.toEnd (unit j i h) (Finsupp.single i 1)) =
        R_222.toEnd (unit j i h) (R_222.toEnd z (Finsupp.single i 1)) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hc]
    rw [toEnd_unit, rankOne_single_self, rankOne_apply] at h1
    rw [h1, entry_def]
  rw [hcol j j le_rfl]
  have h0 := congrArg (fun v : ℕ →₀ ℚ => v 0) (hcol j 0 (Nat.zero_le j))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0
  rw [entry_def (R_222.toEnd z) 0 0, h0]

/-- **The centre of `R_222` is `ℚ`.** -/
theorem eq_algebraMap_of_comm {z : R_222} (hc : ∀ x : R_222, z * x = x * z) :
    z = algebraMap ℚ R_222 (entry (R_222.toEnd z) 0 0) := by
  refine R_222.toEnd_injective (Finsupp.lhom_ext fun k b => ?_)
  rw [toEnd_algebraMap, Module.algebraMap_end_apply,
    show Finsupp.single k b = b • Finsupp.single k (1 : ℚ) by simp, map_smul,
    toEnd_single_of_comm hc, smul_comm]

/-- The row-0 maps `rowMap g` lie in `R_222`. -/
theorem rowMap_mem (g : ℕ → ℚ) : rowMap g ∈ R_222Sub := by
  refine ⟨fun i j hji => ?_, 0, 1, fun i hi v => ?_⟩
  · rw [entry_def, rowMap_single, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (by omega),
      smul_zero]
  · rw [zero_mul]
    refine apply_eq_zero_of_forall _ v i fun k _ => ?_
    rw [entry_def, rowMap_single, Finsupp.smul_apply, Finsupp.single_eq_of_ne' (by omega),
      smul_zero]

/-- `R_222` has the cardinality of the continuum. -/
theorem mk_eq_continuum : Cardinal.mk R_222 = Cardinal.continuum :=
  mk_eq_continuum_of_rowMap R_222.toEnd R_222.toEnd_injective fun g => ⟨⟨rowMap g, rowMap_mem g⟩, rfl⟩

/-- **`R_222` has no minimal right ideal** (the proof of `R_176_not_isAtom`, which only uses the
matrix units `E_{j₀, j₀+1}` and upper triangularity). -/
theorem not_isAtom (p : Ideal R_222ᵐᵒᵖ) : ¬ IsAtom p := by
  intro hp
  obtain ⟨x, hxp, hx0⟩ : ∃ x : R_222, MulOpposite.op x ∈ p ∧ R_222.toEnd x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hp.1 (eq_bot_iff.mpr fun z hz => (Submodule.mem_bot _).mpr ?_)
    have hz0 : R_222.toEnd z.unop = 0 := hcon z.unop (by simpa using hz)
    have : z.unop = 0 := R_222.toEnd_injective (by rw [hz0, map_zero])
    rw [← MulOpposite.op_unop z, this, MulOpposite.op_zero]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, R_222.toEnd x (Finsupp.single j₀ (1 : ℚ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hx0 (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
    refine apply_eq_zero_of_forall _ v i fun k _ => ?_
    rw [entry_def, hcon k, Finsupp.coe_zero, Pi.zero_apply]
  set E : R_222 := unit j₀ (j₀ + 1) (Nat.le_succ j₀) with hE
  set q : R_222 := x * E with hq
  have hqEnd : R_222.toEnd q = rankOne (j₀ + 1) (R_222.toEnd x (Finsupp.single j₀ (1 : ℚ))) := by
    rw [hq, map_mul, hE, toEnd_unit, mul_rankOne]
  have hq0 : q ≠ 0 := by
    intro h0
    have hz : rankOne (K := ℚ) (j₀ + 1) (R_222.toEnd x (Finsupp.single j₀ (1 : ℚ))) = 0 := by
      rw [← hqEnd, h0, map_zero]
    exact hj₀ (rankOne_eq_zero_iff.mp hz)
  have hqne : (MulOpposite.op q : R_222ᵐᵒᵖ) ≠ 0 := fun h =>
    hq0 (by simpa using congrArg MulOpposite.unop h)
  have hspan_le : Ideal.span {(MulOpposite.op q : R_222ᵐᵒᵖ)} ≤ p := by
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    have hop : (MulOpposite.op q : R_222ᵐᵒᵖ) = MulOpposite.op E * MulOpposite.op x := rfl
    rw [hop]
    exact Ideal.mul_mem_left _ _ hxp
  have hspan_ne : Ideal.span {(MulOpposite.op q : R_222ᵐᵒᵖ)} ≠ ⊥ := fun hbot => hqne (by
    have : (MulOpposite.op q : R_222ᵐᵒᵖ) ∈ (⊥ : Ideal R_222ᵐᵒᵖ) :=
      hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using this)
  have hspan_eq : Ideal.span {(MulOpposite.op q : R_222ᵐᵒᵖ)} = p := by
    rcases lt_or_eq_of_le hspan_le with hlt | heq
    · exact absurd (hp.2 _ hlt) hspan_ne
    · exact heq
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ hxp)
  have hxq : x = q * t.unop := by
    have h1 := congrArg MulOpposite.unop ht
    simpa [smul_eq_mul] using h1.symm
  refine hj₀ ?_
  rw [hxq, map_mul, mul_apply_eq_comp, hqEnd, rankOne_apply,
    show R_222.toEnd t.unop (Finsupp.single j₀ (1 : ℚ)) (j₀ + 1) = 0 from
      R_176Sub.column_apply_eq_zero (R_222Sub_le_R_176Sub (R_222.toEnd_mem t.unop))
        (Nat.lt_succ_self j₀),
    zero_smul]

/-- The diagonal of `R_222`, as a ring homomorphism to `∏_ω ℚ`. -/
noncomputable def diagHom : R_222 →+* (ℕ → ℚ) := R_176.diagHom.comp R_222.toR_176

theorem diagHom_apply (x : R_222) (i : ℕ) : diagHom x i = entry (R_222.toEnd x) i i := rfl

/-- **An element of `R_222` is nilpotent iff its diagonal vanishes.**  If the diagonal vanishes,
the scalar part (the diagonal entry far down) is `0`, so `x` is strictly upper triangular with
rows `≥ n` zero; it maps everything below `n`, and is then nilpotent on that finite flag. -/
theorem isNilpotent_iff (x : R_222) : IsNilpotent x ↔ diagHom x = 0 := by
  refine ⟨fun h => (h.map diagHom).eq_zero, fun h => ?_⟩
  obtain ⟨-, c, n, hn⟩ := R_222.toEnd_mem x
  have hd : ∀ i, entry (R_222.toEnd x) i i = 0 := fun i => by
    rw [← diagHom_apply, h]; rfl
  have hc : c = 0 := by
    have := hn n le_rfl (Finsupp.single n 1)
    rw [← entry_def, hd, Finsupp.single_eq_same, mul_one] at this
    exact this.symm
  have hsu : R_176.StrictUpper (R_222.toEnd x) := by
    intro i k hki
    rcases lt_or_eq_of_le hki with hlt | rfl
    · exact (R_222Sub_le_R_176Sub (R_222.toEnd_mem x)) i k hlt
    · exact hd k
  refine ⟨n + 1, R_222.toEnd_injective (LinearMap.ext fun v => ?_)⟩
  rw [map_pow, map_zero, LinearMap.zero_apply, pow_succ, mul_apply_eq_comp]
  refine R_176.pow_apply_eq_zero hsu n _ fun i hi => ?_
  rw [hn i hi, hc, zero_mul]

end R_222

section

/-- `PROP_000038` for `RING_000222`: the centre is `ℚ`, whose only idempotents are `0`, `1`. -/
@[dart_ring_property]
theorem P_38_R_222 : P_38 R_222 := by
  dsimp [P_38]
  intro e he hc
  set q := entry (R_222.toEnd e) 0 0
  have heq : e = algebraMap ℚ R_222 q := R_222.eq_algebraMap_of_comm hc
  have hq : q * q = q := by
    refine (algebraMap ℚ R_222).injective ?_
    rw [map_mul, ← heq]
    exact he.eq
  have h01 : q = 0 ∨ q = 1 := by
    by_cases h : q = 0
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (by rw [hq, mul_one]))
  rcases h01 with h | h
  · exact Or.inl (by rw [heq, h, map_zero])
  · exact Or.inr (by rw [heq, h, map_one])

/-- `PROP_000149` for `RING_000222`: not countable (it has cardinality `𝔠`). -/
@[dart_ring_property]
theorem not_P_149_R_222 : ¬ P_149 R_222 := by
  dsimp [P_149]
  intro h
  have := Cardinal.mk_le_aleph0 (α := R_222)
  rw [R_222.mk_eq_continuum] at this
  exact absurd this (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- `PROP_000100` for `RING_000222`, **right**: the right socle is zero (no minimal right
ideals). -/
@[dart_ring_property]
theorem not_P_100_right_R_222 : ¬ P_100.right R_222 := by
  intro h
  refine h ?_
  rw [Ring.socle_def]
  exact sSup_eq_bot.mpr fun p hp => absurd (isSimpleModule_iff_isAtom.mp hp) (R_222.not_isAtom p)

/-- `PROP_000033` for `RING_000222`: the nilpotents are the kernel of the diagonal, an ideal. -/
@[dart_ring_property]
theorem P_33_R_222 : P_33 R_222 := by
  dsimp [P_33]
  simp only [R_222.isNilpotent_iff, map_add, map_mul]
  refine ⟨fun a b ha hb => by rw [ha, hb, add_zero], fun a r ha => by rw [ha, mul_zero],
    fun a r ha => by rw [ha, zero_mul]⟩

end

end DartLean
