module

public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Rings.R_87.Properties

@[expose] public section

namespace DartLean

open Quaternion MulOpposite

/-! # `PROP_000110` (CS) for `RING_000087`: right CS, not left CS

`T = [[ℂ, ℍ], [0, ℍ]]`.

**Right CS.**  Let `I ≠ 0` be a right ideal.  If `I` contains a nonzero `E₁₂`-multiple, it contains
all of `[[0, ℍ], [0, 0]]` (the right `ℍ`-module `ℍ` is simple).  Then either every element of `I`
has zero `(2,2)` entry, and `I` is essential in the summand `e₁₁T = [[ℂ, ℍ], [0, 0]]` (any nonzero
`[[a, n], [0, 0]]` either lies in `[[0, ℍ], [0, 0]]` or, for `a ≠ 0`, multiplies by `E₁₂` into a
nonzero element of it), or `I ⊇ [[0, ℍ], [0, ℍ]]`, which is essential in `T`.  If `I` contains no
nonzero `E₁₂`-multiple, every element of `I` has zero `(1,1)` entry (otherwise `x E₁₂` would be one),
and `I` is itself a summand with complement `e₁₁T`: for `0 ≠ [[0, n], [0, b]] ∈ I`, `b ≠ 0` and
`[[0, n b⁻¹], [0, 1]] ∈ I`, so `1 ∈ I + e₁₁T`.

**Not left CS.**  `I = T E₁₂ = [[0, ℂ], [0, 0]]` (a simple left ideal).  If `I ≤ D` with
`D ⊕ D' = T` and `1 = y + z`, then `E₁₂ z = 0`, so `E₁₂ y = E₁₂`, i.e. `y₂₂ = 1`, and then
`(jE₁₂) y = jE₁₂ ∈ D`.  But `T (jE₁₂) = [[0, ℂj], [0, 0]]` meets `I` in `0` (`ℂ ∩ ℂj = 0` in `ℍ`),
so `I` is not essential in `D`. -/

namespace R_87

open R_87 R_87

theorem emb_ne_zero {a : ℂ} (ha : a ≠ 0) : R_87emb a ≠ 0 := (map_ne_zero R_87emb).mpr ha

/-- Right multiplication preserves a left ideal of `Rᵐᵒᵖ`. -/
theorem rmul_mem {I : Ideal R_87ᵐᵒᵖ} {x : R_87} (hx : op x ∈ I) (y : R_87) : op (x * y) ∈ I := by
  have := I.mul_mem_left (op y) hx
  rwa [← op_mul] at this

/-- `e₁₁T = [[ℂ, ℍ], [0, 0]]`, as a left ideal of `Tᵐᵒᵖ`. -/
noncomputable def rowOne : Ideal R_87ᵐᵒᵖ where
  carrier := {z | πB z.unop = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, unop_add, map_add] at *
    rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul, map_mul] at *
    rw [hx, zero_mul]

theorem mem_rowOne_iff (a : ℂ) (b n : ℍ[ℝ]) : op (R_87.mk a b n) ∈ rowOne ↔ b = 0 := by
  change πB (R_87.mk a b n) = 0 ↔ _
  rw [πB_mk]

/-- `e₂₂T = [[0, 0], [0, ℍ]]`. -/
noncomputable def rowTwo : Ideal R_87ᵐᵒᵖ := Ideal.span {op (R_87.mk 0 1 0)}

theorem mem_rowTwo {z : R_87ᵐᵒᵖ} (hz : z ∈ rowTwo) : ∃ b, z = op (R_87.mk 0 b 0) := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨a, b, n, ht⟩ := exists_mk t.unop
  refine ⟨b, ?_⟩
  rw [← op_unop t, ht, ← op_mul, mk_mul_mk]
  congr 1
  rw [mk_eq_mk_iff]
  exact ⟨zero_mul _, one_mul _, by rw [map_zero, zero_mul, zero_mul, add_zero]⟩

theorem rowOne_isCompl : IsCompl rowOne rowTwo := by
  constructor
  · rw [Submodule.disjoint_def]
    intro z h1 h2
    obtain ⟨b, rfl⟩ := mem_rowTwo h2
    rw [(mem_rowOne_iff 0 b 0).mp h1, mk_zero, op_zero]
  · rw [codisjoint_iff, Ideal.eq_top_iff_one]
    have h1 : op (R_87.mk 1 0 0) ∈ rowOne := (mem_rowOne_iff _ _ _).mpr rfl
    have h2 : op (R_87.mk 0 1 0) ∈ rowTwo := Ideal.subset_span rfl
    have := Submodule.add_mem_sup h1 h2
    rwa [← op_add, mk_add_mk, add_zero, zero_add, add_zero, mk_one, op_one] at this

theorem mk_ne_zero_iff {a : ℂ} {b n : ℍ[ℝ]} : R_87.mk a b n ≠ 0 ↔ ¬ (a = 0 ∧ b = 0 ∧ n = 0) := by
  rw [Ne, ← mk_zero, mk_eq_mk_iff]

theorem exists_nonzero {K : Ideal R_87ᵐᵒᵖ} (hK : K ≠ ⊥) :
    ∃ a b n, op (R_87.mk a b n) ∈ K ∧ R_87.mk a b n ≠ 0 := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨a, b, n, hx⟩ := exists_mk z.unop
  refine ⟨a, b, n, ?_, ?_⟩
  · rw [← hx, op_unop]; exact hz
  · rw [← hx]; exact fun h => hz0 (by rw [← op_unop z, h, op_zero])

/-- An element with nonzero `(1,1)` entry produces every `E₁₂`-multiple. -/
theorem off_of_a {I : Ideal R_87ᵐᵒᵖ} {a : ℂ} {b n : ℍ[ℝ]} (hx : op (R_87.mk a b n) ∈ I)
    (ha : a ≠ 0) (m : ℍ[ℝ]) : op (R_87.mk 0 0 m) ∈ I := by
  have h := rmul_mem hx (R_87.mk 0 0 ((R_87emb a)⁻¹ * m))
  rwa [mk_mul_mk, mul_zero, mul_zero, mul_zero, add_zero, ← mul_assoc,
    mul_inv_cancel₀ (emb_ne_zero ha), one_mul] at h

/-- A nonzero `E₁₂`-multiple produces every `E₁₂`-multiple. -/
theorem off_of_off {I : Ideal R_87ᵐᵒᵖ} {p : ℍ[ℝ]} (hx : op (R_87.mk 0 0 p) ∈ I)
    (hp : p ≠ 0) (m : ℍ[ℝ]) : op (R_87.mk 0 0 m) ∈ I := by
  have h := rmul_mem hx (R_87.mk 0 (p⁻¹ * m) 0)
  rwa [mk_mul_mk, zero_mul, zero_mul, map_zero, zero_mul, zero_add, ← mul_assoc,
    mul_inv_cancel₀ hp, one_mul] at h

/-- `jE₁₂` and the `ℂ`-line: `(emb a) = (emb c) j` forces `emb a = 0`. -/
theorem emb_eq_emb_mul_qj {a c : ℂ} (h : R_87emb a = R_87emb c * qj) : R_87emb a = 0 := by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  rw [emb_eq, emb_eq, qj, QuaternionAlgebra.mk_mul_mk] at h1 h2
  rw [emb_eq]
  simp at h1 h2
  ext <;> simp [h1, h2]

theorem mem_span_off {x : R_87} {n : ℍ[ℝ]} (h : x ∈ Ideal.span {R_87.mk 0 0 n}) :
    ∃ a : ℂ, x = R_87.mk 0 0 (R_87emb a * n) := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨a, b, n', rfl⟩ := exists_mk t
  refine ⟨a, ?_⟩
  rw [mk_mul_mk, mk_eq_mk_iff]
  exact ⟨mul_zero _, mul_zero _, by rw [mul_zero, add_zero]⟩

end R_87

open R_87 R_87 R_87 in
/-- **`RING_000087` is right CS** (`PROP_000110`). -/
@[dart_ring_property]
theorem P_110_right_R_87 : P_110.right R_87 := by
  intro I hI
  by_cases hoff : ∃ p : ℍ[ℝ], p ≠ 0 ∧ op (R_87.mk 0 0 p) ∈ I
  · obtain ⟨p, hp, hpI⟩ := hoff
    have hall : ∀ m, op (R_87.mk 0 0 m) ∈ I := off_of_off hpI hp
    -- the common essentiality argument: `a ≠ 0` multiplies into `[[0, ℍ], [0, 0]]`
    have hess : ∀ K : Ideal R_87ᵐᵒᵖ, K ≠ ⊥ →
        (∀ b n, op (R_87.mk 0 b n) ∈ K → op (R_87.mk 0 b n) ∈ I) → I ⊓ K ≠ ⊥ := by
      intro K hK hKI
      obtain ⟨a, b, n, hK1, hK0⟩ := exists_nonzero hK
      rw [Ne, ← disjoint_iff, Submodule.disjoint_def]
      intro hdis
      by_cases ha : a = 0
      · subst ha
        exact hK0 (by simpa using hdis _ (hKI b n hK1) hK1)
      · have h1 := rmul_mem hK1 (R_87.mk 0 0 1)
        rw [mk_mul_mk, mul_zero, mul_zero, mul_one, mul_zero, add_zero] at h1
        have h2 := hdis _ (hall _) h1
        rw [op_eq_zero_iff, ← mk_zero, mk_eq_mk_iff] at h2
        exact emb_ne_zero ha h2.2.2
    by_cases hB : ∃ a b n, b ≠ 0 ∧ op (R_87.mk a b n) ∈ I
    · obtain ⟨a, b, n, hb, hx⟩ := hB
      have hdiag : ∀ y, op (R_87.mk 0 y 0) ∈ I := by
        intro y
        have h1 := rmul_mem hx (R_87.mk 0 1 0)
        simp only [mk_mul_mk, mul_zero, mul_one, zero_add] at h1
        have h2 := I.sub_mem h1 (hall n)
        rw [← op_sub, show R_87.mk 0 b n - R_87.mk 0 0 n = R_87.mk 0 b 0 by
          rw [sub_eq_iff_eq_add, mk_add_mk, zero_add, add_zero, zero_add]] at h2
        have h3 := rmul_mem h2 (R_87.mk 0 (b⁻¹ * y) 0)
        rwa [mk_mul_mk, mul_zero, ← mul_assoc, mul_inv_cancel₀ hb, one_mul, map_zero, zero_mul,
          zero_mul, add_zero] at h3
      refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK => hess K hK fun b' n' _ => ?_⟩
      have := I.add_mem (hdiag b') (hall n')
      rwa [← op_add, mk_add_mk, add_zero, zero_add, add_zero] at this
    · push Not at hB
      refine ⟨rowOne, ⟨rowTwo, rowOne_isCompl⟩, fun z hz => ?_,
        fun K hKle hK => hess K hK fun b' n' hm => ?_⟩
      · obtain ⟨a, b, n, hx⟩ := exists_mk z.unop
        have hz' : op (R_87.mk a b n) ∈ I := by rw [← hx, op_unop]; exact hz
        rw [← op_unop z, hx, mem_rowOne_iff]
        by_contra hb
        exact hB a b n hb hz'
      · have hb' : b' = 0 := (mem_rowOne_iff 0 b' n').mp (hKle hm)
        subst hb'
        exact hall n'
  · push Not at hoff
    have hA : ∀ a b n, op (R_87.mk a b n) ∈ I → a = 0 := by
      intro a b n hx
      by_contra ha
      exact hoff 1 one_ne_zero (off_of_a hx ha 1)
    refine ⟨I, ⟨rowOne, ⟨?_, ?_⟩⟩, le_rfl, fun K hKle hK => ?_⟩
    · rw [Submodule.disjoint_def]
      intro z hz1 hz2
      obtain ⟨a, b, n, hx⟩ := exists_mk z.unop
      rw [← op_unop z, hx] at hz1 hz2 ⊢
      have hb := (mem_rowOne_iff a b n).mp hz2
      have ha := hA a b n hz1
      subst hb ha
      by_contra hn
      exact hoff n (fun h => hn (by rw [h, mk_zero, op_zero])) hz1
    · rw [codisjoint_iff, Ideal.eq_top_iff_one]
      obtain ⟨a, b, n, hx, hx0⟩ := exists_nonzero hI
      have ha := hA a b n hx
      subst ha
      have hb : b ≠ 0 := by
        rintro rfl
        exact hoff n (fun h => hx0 (by rw [h, mk_zero])) hx
      have h1 := rmul_mem hx (R_87.mk 0 b⁻¹ 0)
      rw [mk_mul_mk, mul_zero, mul_inv_cancel₀ hb, map_zero, zero_mul, zero_add] at h1
      have h2 : op (R_87.mk 1 0 (-(n * b⁻¹))) ∈ rowOne :=
        (mem_rowOne_iff _ _ _).mpr rfl
      have := Submodule.add_mem_sup h1 h2
      rwa [← op_add, mk_add_mk, zero_add, add_zero, add_neg_cancel, mk_one, op_one] at this
    · exact fun h => hK (le_bot_iff.mp (h ▸ le_inf hKle le_rfl))

open R_87 R_87 R_87 in
/-- **`RING_000087` is not left CS** (`PROP_000110`). -/
@[dart_ring_property]
theorem not_P_110_left_R_87 : ¬ P_110.left R_87 := by
  intro h
  have hne : Ideal.span {R_87.mk 0 0 1} ≠ ⊥ := by
    intro h0
    have : R_87.mk 0 0 1 ∈ Ideal.span {R_87.mk 0 0 1} := Ideal.subset_span rfl
    rw [h0, Submodule.mem_bot, ← mk_zero, mk_eq_mk_iff] at this
    exact one_ne_zero this.2.2
  obtain ⟨D, ⟨D', hDD⟩, hle, hess⟩ := h _ hne
  have hxD : R_87.mk 0 0 1 ∈ D := hle (Ideal.subset_span rfl)
  have h1 : (1 : R_87) ∈ D ⊔ D' := by rw [hDD.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  set x := R_87.mk 0 0 1
  have hxz : x * z = 0 := by
    have hzD : x * z ∈ D := by
      have : x * z = x - x * y := by rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hyz, mul_one]
      rw [this]
      exact D.sub_mem hxD (D.mul_mem_left x hy)
    exact (Submodule.disjoint_def.mp hDD.disjoint) _ hzD (D'.mul_mem_left x hz)
  have hxy : x * y = x := by
    have := congrArg (x * ·) hyz
    simp only [mul_add, hxz, add_zero, mul_one] at this
    exact this
  obtain ⟨a, b, n, rfl⟩ := exists_mk y
  simp only [x, mk_mul_mk, mk_eq_mk_iff, map_zero, zero_mul, zero_add, one_mul] at hxy
  obtain ⟨-, -, hb⟩ := hxy
  subst hb
  have hjD : R_87.mk 0 0 qj ∈ D := by
    have : R_87.mk 0 0 qj * R_87.mk a 1 n = R_87.mk 0 0 qj := by
      rw [mk_mul_mk, mk_eq_mk_iff]
      exact ⟨zero_mul _, zero_mul _, by rw [map_zero, zero_mul, zero_add, mul_one]⟩
    rw [← this]
    exact D.mul_mem_left _ hy
  have hK : Ideal.span {R_87.mk 0 0 qj} ≠ ⊥ := by
    intro h0
    have : R_87.mk 0 0 qj ∈ Ideal.span {R_87.mk 0 0 qj} := Ideal.subset_span rfl
    rw [h0, Submodule.mem_bot, ← mk_zero, mk_eq_mk_iff] at this
    have := congrArg QuaternionAlgebra.imJ this.2.2
    simp [qj] at this
  refine hess (Ideal.span {R_87.mk 0 0 qj})
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hjD)) hK ?_
  refine eq_bot_iff.mpr fun w ⟨hw1, hw2⟩ => ?_
  obtain ⟨c1, rfl⟩ := mem_span_off hw1
  obtain ⟨c2, hc2⟩ := mem_span_off hw2
  rw [mk_eq_mk_iff, mul_one] at hc2
  rw [Submodule.mem_bot, mul_one, emb_eq_emb_mul_qj hc2.2.2, mk_zero]

end DartLean
