module

public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Rings.R_41.Def

@[expose] public section

namespace DartLean

/-! # `DIM_000002` (composition length) for `RING_000041`: `5` on both sides

`R_41` is the `32`-element subring `M(a, b, c, d, e)` of `M₄(𝔽₂)`, and

  `M(a', b', c', d', e') · M(a, b, c, d, e)
     = M(a'a, a'b + b'a, a'c + c'e, a'd + d'e, e'e)`

(`R_41.mk_mul_mk`).  So the five "coordinate-truncation" sets

  `0 ⊂ (b) ⊂ (b, c) ⊂ (b, c, d) ⊂ (b, c, d, e) ⊂ R_41`

are left ideals (each condition `a = 0`, `e = 0`, `d = 0`, `c = 0` is preserved by left
multiplication), giving a strictly increasing chain of six left ideals, hence `ℓ ≥ 5`.  The
cardinality bound `2 ^ 5 = 32 = |R_41|` (`length_le_of_card_lt_two_pow`) gives `ℓ ≤ 5`.

The **right**-hand cell is the same value by the same chain: right multiplication sends
`M(0, b, c, d, e)` to `M(0, b a', c e', d e', e e')`, so all four members of the chain are in fact
**two-sided** ideals and `opIdealR` reuses them verbatim inside `R_41ᵐᵒᵖ`; the cardinality bound is
the same.  DART records `5` on both sides.
-/

namespace R_41

/-- `{M(0, b, 0, 0, 0)}`. -/
def L1 : Submodule R_41 R_41 where
  carrier := {x | ∃ b, x = mk 0 b 0 0 0}
  add_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩
    exact ⟨b + b', by rw [mk_add_mk]; simp⟩
  zero_mem' := ⟨0, mk_zero.symm⟩
  smul_mem' := by
    rintro c _ ⟨b, rfl⟩
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk c
    exact ⟨a' * b, by change mk a' b' c' d' e' * mk 0 b 0 0 0 = _; rw [mk_mul_mk]; simp⟩

/-- `{M(0, b, c, 0, 0)}`. -/
def L2 : Submodule R_41 R_41 where
  carrier := {x | ∃ b c, x = mk 0 b c 0 0}
  add_mem' := by
    rintro _ _ ⟨b, c, rfl⟩ ⟨b', c', rfl⟩
    exact ⟨b + b', c + c', by rw [mk_add_mk]; simp⟩
  zero_mem' := ⟨0, 0, mk_zero.symm⟩
  smul_mem' := by
    rintro z _ ⟨b, c, rfl⟩
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
    exact ⟨a' * b, a' * c, by change mk a' b' c' d' e' * mk 0 b c 0 0 = _; rw [mk_mul_mk]; simp⟩

/-- `{M(0, b, c, d, 0)}` — this is the Jacobson radical of `R_41`. -/
def L3 : Submodule R_41 R_41 where
  carrier := {x | ∃ b c d, x = mk 0 b c d 0}
  add_mem' := by
    rintro _ _ ⟨b, c, d, rfl⟩ ⟨b', c', d', rfl⟩
    exact ⟨b + b', c + c', d + d', by rw [mk_add_mk]; simp⟩
  zero_mem' := ⟨0, 0, 0, mk_zero.symm⟩
  smul_mem' := by
    rintro z _ ⟨b, c, d, rfl⟩
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
    exact ⟨a' * b, a' * c, a' * d, by
      change mk a' b' c' d' e' * mk 0 b c d 0 = _; rw [mk_mul_mk]; simp⟩

/-- `{M(0, b, c, d, e)}`. -/
def L4 : Submodule R_41 R_41 where
  carrier := {x | ∃ b c d e, x = mk 0 b c d e}
  add_mem' := by
    rintro _ _ ⟨b, c, d, e, rfl⟩ ⟨b', c', d', e', rfl⟩
    exact ⟨b + b', c + c', d + d', e + e', by rw [mk_add_mk]; simp⟩
  zero_mem' := ⟨0, 0, 0, 0, mk_zero.symm⟩
  smul_mem' := by
    rintro z _ ⟨b, c, d, e, rfl⟩
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
    exact ⟨a' * b, a' * c + c' * e, a' * d + d' * e, e' * e, by
      change mk a' b' c' d' e' * mk 0 b c d e = _; rw [mk_mul_mk]; simp⟩

theorem bot_lt_L1 : (⊥ : Submodule R_41 R_41) < L1 := by
  refine lt_of_le_of_ne bot_le fun hc => ?_
  have hmem : mk 0 1 0 0 0 ∈ L1 := ⟨1, rfl⟩
  rw [← hc] at hmem
  have h0 : mk 0 1 0 0 0 = (0 : R_41) := (Submodule.mem_bot _).mp hmem
  rw [← mk_zero] at h0
  simpa using (mk_injective h0).2.1

theorem L1_lt_L2 : L1 < L2 := by
  refine lt_of_le_of_ne (fun x hx => ?_) fun hc => ?_
  · obtain ⟨b, rfl⟩ := hx
    exact ⟨b, 0, rfl⟩
  · have hmem : mk 0 0 1 0 0 ∈ L2 := ⟨0, 1, rfl⟩
    rw [← hc] at hmem
    obtain ⟨b, hb⟩ := hmem
    simpa using (mk_injective hb).2.2.1

theorem L2_lt_L3 : L2 < L3 := by
  refine lt_of_le_of_ne (fun x hx => ?_) fun hc => ?_
  · obtain ⟨b, c, rfl⟩ := hx
    exact ⟨b, c, 0, rfl⟩
  · have hmem : mk 0 0 0 1 0 ∈ L3 := ⟨0, 0, 1, rfl⟩
    rw [← hc] at hmem
    obtain ⟨b, c, hb⟩ := hmem
    simpa using (mk_injective hb).2.2.2.1

theorem L3_lt_L4 : L3 < L4 := by
  refine lt_of_le_of_ne (fun x hx => ?_) fun hc => ?_
  · obtain ⟨b, c, d, rfl⟩ := hx
    exact ⟨b, c, d, 0, rfl⟩
  · have hmem : mk 0 0 0 0 1 ∈ L4 := ⟨0, 0, 0, 1, rfl⟩
    rw [← hc] at hmem
    obtain ⟨b, c, d, hb⟩ := hmem
    simpa using (mk_injective hb).2.2.2.2

theorem L4_lt_top : L4 < (⊤ : Submodule R_41 R_41) := by
  refine lt_of_le_of_ne le_top fun hc => ?_
  have hmem : mk 1 0 0 0 0 ∈ L4 := by rw [hc]; exact Submodule.mem_top
  obtain ⟨b, c, d, e, hb⟩ := hmem
  simpa using (mk_injective hb).1

theorem chain_strictMono : StrictMono (![(⊥ : Submodule R_41 R_41), L1, L2, L3, L4, ⊤]) := by
  refine Fin.strictMono_iff_lt_succ.mpr ?_
  intro i
  fin_cases i
  · exact bot_lt_L1
  · exact L1_lt_L2
  · exact L2_lt_L3
  · exact L3_lt_L4
  · exact L4_lt_top

/-! ### The same four ideals are two-sided, which gives the right-hand chain -/

theorem L1_mul_right (z : R_41) {x : R_41} (hx : x ∈ L1) : x * z ∈ L1 := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
  exact ⟨b * a', by rw [mk_mul_mk]; simp⟩

theorem L2_mul_right (z : R_41) {x : R_41} (hx : x ∈ L2) : x * z ∈ L2 := by
  obtain ⟨b, c, rfl⟩ := hx
  obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
  exact ⟨b * a', c * e', by rw [mk_mul_mk]; simp⟩

theorem L3_mul_right (z : R_41) {x : R_41} (hx : x ∈ L3) : x * z ∈ L3 := by
  obtain ⟨b, c, d, rfl⟩ := hx
  obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
  exact ⟨b * a', c * e', d * e', by rw [mk_mul_mk]; simp⟩

theorem L4_mul_right (z : R_41) {x : R_41} (hx : x ∈ L4) : x * z ∈ L4 := by
  obtain ⟨b, c, d, e, rfl⟩ := hx
  obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk z
  exact ⟨b * a', c * e', d * e', e * e', by rw [mk_mul_mk]; simp⟩

theorem chain_op_strictMono :
    StrictMono (![(⊥ : Submodule R_41ᵐᵒᵖ R_41ᵐᵒᵖ), opIdealR L1 L1_mul_right,
      opIdealR L2 L2_mul_right, opIdealR L3 L3_mul_right, opIdealR L4 L4_mul_right, ⊤]) := by
  refine Fin.strictMono_iff_lt_succ.mpr ?_
  intro i
  fin_cases i
  · exact bot_lt_opIdealR (h := L1_mul_right) bot_lt_L1
  · exact opIdealR_lt_opIdealR (h := L1_mul_right) (h' := L2_mul_right) L1_lt_L2
  · exact opIdealR_lt_opIdealR (h := L2_mul_right) (h' := L3_mul_right) L2_lt_L3
  · exact opIdealR_lt_opIdealR (h := L3_mul_right) (h' := L4_mul_right) L3_lt_L4
  · exact opIdealR_lt_top (h := L4_mul_right) L4_lt_top

end R_41

end DartLean
