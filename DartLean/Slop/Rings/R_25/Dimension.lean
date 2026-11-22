module

public import DartLean.Slop.Rings.R_25.Def
public import DartLean.Slop.Rings.R_25.Subsets
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingTheorems.T_544

@[expose] public section

namespace DartLean

open MonoidAlgebra

@[dart_ring_fact]
theorem R_25_card_eq : Cardinal.mk R_25 = 256 := by
  have heq : Fintype.card R_25 = Fintype.card (QuaternionGroup 2 →₀ ZMod 2) :=
    Fintype.card_congr
      (⟨MonoidAlgebra.coeff, MonoidAlgebra.ofCoeff, fun _ => rfl, fun _ => rfl⟩ :
        R_25 ≃ (QuaternionGroup 2 →₀ ZMod 2))
  have hcard : Fintype.card R_25 = 256 := by
    rw [heq, Fintype.card_finsupp]
    simp [QuaternionGroup.card]
  rw [Cardinal.mk_fintype, hcard]
  norm_num

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000025`: **`0`** on both
sides, which DART deduces by *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring is
Artinian on the left or right"*.  That rule is `T_544`, and the Artinian input is
`P_63_left_R_25` (the ring is finite).

Mathlib's `ringKrullDim` is commutative-only, so this uses `ringClassicalKrullDim` — the
`Order.krullDim` of the poset of prime *two-sided* ideals — which
`ringClassicalKrullDim_eq_ringKrullDim` shows agrees with `ringKrullDim` on commutative rings. -/
@[dart_ring_fact]
theorem R_25_krullDim_eq : ringClassicalKrullDim R_25 = 0 :=
  T_544 (Or.inl P_63_left_R_25)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_25_krullDim_op_eq : ringClassicalKrullDim R_25ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_25_krullDim_eq

theorem R_25_natCard_eq : Nat.card R_25 = 2 ^ 8 := by
  have h := R_25_card_eq
  rw [Cardinal.mk_fintype] at h
  rw [Nat.card_eq_fintype_card]
  have : (Fintype.card R_25 : Cardinal) = ((256 : ℕ) : Cardinal) := by simpa using h
  exact_mod_cast this

theorem R_25_boolean : ∀ r : R_25, r * r - r ∈ Ring.jacobson R_25 := by
  intro r
  rw [← SetLike.mem_coe, R_25_jacobson_eq, Set.mem_ofPred_eq, ← R_25.Aux.aug_apply, map_sub, map_mul]
  exact (by decide : ∀ t : ZMod 2, t * t - t = 0) _

/-- **DART's `DIM_000002` for `RING_000025`**, left: `8` (`|R| = 2^8`, residue field `𝔽₂`). -/
@[dart_ring_fact]
theorem R_25_length_eq : Module.length R_25 R_25 = 8 :=
  length_self_eq_of_boolean R_25_boolean R_25_natCard_eq

/-- **DART's `DIM_000002` for `RING_000025`**, right: `8`. -/
@[dart_ring_fact]
theorem R_25_length_op_eq : Module.length R_25ᵐᵒᵖ R_25ᵐᵒᵖ = 8 :=
  length_op_eq_of_boolean R_25_boolean R_25_natCard_eq

/-! ### Loewy length `5`

`J = ker ε` is generated as a left ideal by `u = 1 + i` and `v = 1 + j` (`1 + gh = g(1 + h) +
(1 + g)` in characteristic `2`, and `i, j` generate `Q₈`), so `Jⁿ` is spanned by the words of
length `n` in `u, v` (`pow_le_span_words`).  Right multiplication by `1 + g` acts on coefficient
vectors by `c ↦ c + c(· g⁻¹)`, so each word's coefficients are a `decide`-able recursion: all `32`
words of length `5` vanish and `uvuv ≠ 0`.  (Jennings: the Loewy length of `𝔽₂[Q₈]` is `5`.) -/

namespace R_25.Aux

/-- The generators `i = a 1` (`true`) and `j = xa 0` (`false`) of `Q₈`. -/
def qgen (b : Bool) : QuaternionGroup 2 := if b then QuaternionGroup.a 1 else QuaternionGroup.xa 0

/-- `1 + i` and `1 + j`. -/
noncomputable def ugen (b : Bool) : A := 1 + single (qgen b) 1

theorem coeff_mul_ugen (x : A) (b : Bool) (g : QuaternionGroup 2) :
    (x * ugen b).coeff g = x.coeff g + x.coeff (g * (qgen b)⁻¹) := by
  rw [ugen, mul_add, mul_one, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, mul_one]

/-- The coefficient vector of a word, computed by the recursion of `coeff_mul_ugen`. -/
def cw : List Bool → QuaternionGroup 2 → ZMod 2
  | [] => fun g => if g = 1 then 1 else 0
  | b :: l => fun g => cw l g + cw l (g * (qgen b)⁻¹)

theorem coeff_genWord (l : List Bool) (g : QuaternionGroup 2) :
    (genWord ugen l).coeff g = cw l g := by
  induction l generalizing g with
  | nil =>
    simp only [genWord, cw, one_def, coeff_single, Finsupp.single_apply]
    by_cases h : g = 1 <;> simp [h, eq_comm]
  | cons b l ih => rw [genWord, coeff_mul_ugen, ih, ih]; rfl

theorem cw_five : ∀ b₁ b₂ b₃ b₄ b₅ : Bool, ∀ g, cw [b₁, b₂, b₃, b₄, b₅] g = 0 := by decide

theorem cw_uvuv : cw [true, false, true, false] 1 ≠ 0 := by decide

theorem aug_ugen (b : Bool) : aug (ugen b) = 0 := by
  rw [ugen, map_add, map_one, aug_single]; decide

theorem ugen_mem_augIdeal (b : Bool) : ugen b ∈ augIdeal := mem_augIdeal.mpr (aug_ugen b)

/-- Right-to-left products of the generators. -/
def qprod : List Bool → QuaternionGroup 2
  | [] => 1
  | b :: l => qgen b * qprod l

theorem single_add_one_mem (l : List Bool) :
    (single (qprod l) 1 + 1 : A) ∈ Ideal.span (Set.range ugen) := by
  induction l with
  | nil => rw [qprod, ← one_def, add_self]; exact zero_mem _
  | cons b l ih =>
    have hb : ugen b ∈ Ideal.span (Set.range ugen) := Ideal.subset_span ⟨b, rfl⟩
    have h : (single (qprod (b :: l)) 1 + 1 : A)
        = single (qgen b) 1 * (single (qprod l) 1 + 1) + ugen b := by
      rw [qprod, ugen, mul_add, mul_one, single_mul_single, one_mul,
        add_comm (1 : A) (single (qgen b) 1), ← add_assoc,
        add_assoc _ (single (qgen b) 1) (single (qgen b) 1), add_self, add_zero]
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ ih) hb

theorem exists_qprod : ∀ g : QuaternionGroup 2, ∃ l ∈ ([[], [true], [true, true],
    [true, true, true], [false], [false, true], [false, true, true], [false, true, true, true]] :
    List (List Bool)), qprod l = g := by decide

theorem augIdeal_le_span : augIdeal ≤ Ideal.span (Set.range ugen) := by
  intro x hx
  have hx0 : aug x = 0 := mem_augIdeal.mp hx
  have hP : ∀ g, (single g 1 + 1 : A) ∈ Ideal.span (Set.range ugen) := fun g => by
    obtain ⟨l, -, rfl⟩ := exists_qprod g
    exact single_add_one_mem l
  have hsum : x = ∑ g, x.coeff g • (single g 1 + 1 : A) := by
    refine ext_coeff fun h => ?_
    rw [coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ i, (x.coeff i • (single i 1 + 1 : A)).coeff h
        = x.coeff i * (if i = h then 1 else 0) + x.coeff i * (1 : A).coeff h := by
      intro i
      rw [coeff_smul, coeff_add, coeff_single, Finsupp.smul_apply, Finsupp.add_apply,
        Finsupp.single_apply, smul_eq_mul, mul_add]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ g, x.coeff g * (if g = h then 1 else 0) = x.coeff h := by simp
    have h2 : ∑ g, x.coeff g * (1 : A).coeff h = aug x * (1 : A).coeff h := by
      rw [← Finset.sum_mul, aug_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [h1, h2, hx0, zero_mul, add_zero]
  rw [hsum]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_of_tower_mem _ _ (hP g)

end R_25.Aux

namespace R_25.Aux

theorem jacobson_le_span : Ring.jacobson A ≤ Ideal.span (Set.range ugen) := by
  rw [jacobson_eq_augIdeal]; exact augIdeal_le_span

theorem jacobson_pow_five : Ring.jacobson A ^ 5 = ⊥ := by
  refine pow_eq_bot_of_words ugen (Ring.jacobson A) jacobson_le_span 5 fun l hl => ?_
  match l, hl with
  | [b₁, b₂, b₃, b₄, b₅], _ =>
    rw [eq_zero_iff]
    intro g
    rw [coeff_genWord]
    exact cw_five b₁ b₂ b₃ b₄ b₅ g

theorem jacobson_pow_four_ne_bot : Ring.jacobson A ^ 4 ≠ ⊥ := by
  intro h
  have hw := genWord_mem_pow ugen (Ring.jacobson A)
    (fun b => by rw [jacobson_eq_augIdeal]; exact ugen_mem_augIdeal b) [true, false, true, false]
  rw [show [true, false, true, false].length = 4 from rfl, h, Ideal.mem_bot] at hw
  apply cw_uvuv
  rw [← coeff_genWord, hw]
  rfl

end R_25.Aux

theorem R_25_jacobson_pow_five : Ring.jacobson R_25 ^ 5 = ⊥ := R_25.Aux.jacobson_pow_five

theorem R_25_jacobson_pow_four_ne_bot : Ring.jacobson R_25 ^ 4 ≠ ⊥ :=
  R_25.Aux.jacobson_pow_four_ne_bot

/-- **`DIM_000007` (left) for `RING_000025`: Loewy length `5`** (`J⁵ = 0 ≠ J⁴`). -/
@[dart_ring_fact]
theorem R_25_loewyLength_eq : loewyLengthLeft R_25 = 5 := by
  have := loewyLengthLeft_eq_succ_of_finite (R := R_25) (n := 4) R_25_jacobson_pow_five
    R_25_jacobson_pow_four_ne_bot
  simpa using this

/-- **`DIM_000007` (right) for `RING_000025`: Loewy length `5`.** -/
@[dart_ring_fact]
theorem R_25_loewyLength_op_eq : loewyLengthLeft R_25ᵐᵒᵖ = 5 := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  have := loewyLengthRight_eq_succ_of_finite (R := R_25) (n := 4) R_25_jacobson_pow_five
    R_25_jacobson_pow_four_ne_bot
  simpa using this

end DartLean
