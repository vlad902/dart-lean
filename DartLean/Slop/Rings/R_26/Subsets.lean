module

public import DartLean.Slop.Rings.R_26.Iso
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_100078
public import DartLean.Slop.RingTheorems.T_100258
public import DartLean.Slop.RingTheorems.T_100406
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.Rings.R_26.Def
public import DartLean.Slop.Rings.R_26.Properties

@[expose] public section

namespace DartLean

/-- The Jacobson radical of `RING_000026 = D(ℤ, F₂[S])` is the square-zero ideal
`{(0, u) : ε u = 0} = {0, a + b}`. -/
theorem R_26_mem_jacobson_iff (x : R_26) : x ∈ Ring.jacobson R_26 ↔
    (x : Unitization ℤ R_26T).fst = 0 ∧ R_26T.eps (x : Unitization ℤ R_26T).snd = 0 := by
  refine ⟨fun hx => ⟨R_26_jacobson_fst_eq_zero hx, R_26_jacobson_eps_eq_zero hx⟩, ?_⟩
  rintro ⟨h1, h2⟩
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hz1 : ((y * x : R_26) : Unitization ℤ R_26T).fst = 0 := by
    rw [Unitization.fst_mul, h1, mul_zero]
  have hz2 : R_26T.eps ((y * x : R_26) : Unitization ℤ R_26T).snd = 0 := by
    rw [Unitization.snd_mul, h1, map_add, map_add, map_zsmul, map_zsmul, h2]
    simp [R_26T.eps_mul, h2]
  have hzz : (y * x) * (y * x) = 0 := R_26_mul_eq_zero_of_fst_eq_zero hz1 hz1 hz2
  refine ⟨⟨1 + y * x, 1 - y * x, ?_, ?_⟩, rfl⟩
  · calc (1 + y * x) * (1 - y * x) = 1 - (y * x) * (y * x) := by noncomm_ring
      _ = 1 := by rw [hzz, sub_zero]
  · calc (1 - y * x) * (1 + y * x) = 1 - (y * x) * (y * x) := by noncomm_ring
      _ = 1 := by rw [hzz, sub_zero]

/-- The prime radical of `R_26`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_26_primeRadical_eq :
    (primeRadical R_26 : Set R_26) =
      {x : R_26 | (x : Unitization ℤ R_26T).fst = 0 ∧
        R_26T.eps (x : Unitization ℤ R_26T).snd = 0} :=
  (T_100448 P_21_R_26).symm.trans (Set.ext fun y => R_26_mem_jacobson_iff (x := y))

/-- The units of `D(ℤ, F₂[S])`: the `ℤ`-coordinate is `±1` and the `F₂[S]`-coordinate has
augmentation `0`.  (`R_26 ↠ ℤ × F₂`, `(n, u) ↦ (n, n + ε u)`, has kernel `J(R_26)`.) -/
theorem R_26_mem_units_iff (x : R_26) :
    x ∈ units R_26 ↔ ((x : Unitization ℤ R_26T).fst = 1 ∨ (x : Unitization ℤ R_26T).fst = -1) ∧
      R_26T.eps (x : Unitization ℤ R_26T).snd = 0 := by
  change IsUnit x ↔ _
  let f : R_26 →+* ℤ × ZMod 2 := R_26.fstHom.prod R_26.psi
  have hf : Function.Surjective f := fun y => by
    refine ⟨(Unitization.inl y.1 + Unitization.inr (MonoidAlgebra.single R_26S.a (y.2 - y.1)) :
      Unitization ℤ R_26T), ?_⟩
    ext
    · simp [f]
    · simp [f, R_26T.eps_single]
  have hker : ∀ y, f y = 0 → y ∈ Ring.jacobson R_26 := fun y hy => by
    simp only [f, RingHom.prod_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      R_26.fstHom_apply, R_26.psi_apply] at hy
    rw [R_26_mem_jacobson_iff]
    refine ⟨hy.1, ?_⟩
    have h2 := hy.2
    rw [hy.1, Int.cast_zero, zero_add] at h2
    exact h2
  rw [isUnit_iff_isUnit_map_of_ker_le_jacobson f hf hker]
  simp only [f, RingHom.prod_apply, Prod.isUnit_iff, Int.isUnit_iff, R_26.fstHom_apply,
    R_26.psi_apply]
  have key : ∀ e : ZMod 2, IsUnit (1 + e) ↔ e = 0 := by decide
  have key' : ∀ e : ZMod 2, IsUnit (-1 + e) ↔ e = 0 := by decide
  constructor
  · rintro ⟨h | h, h2⟩
    · rw [h, Int.cast_one, key] at h2; exact ⟨Or.inl h, h2⟩
    · rw [h, Int.cast_neg, Int.cast_one, key'] at h2; exact ⟨Or.inr h, h2⟩
  · rintro ⟨h | h, h2⟩
    · refine ⟨Or.inl h, ?_⟩; rw [h, Int.cast_one, key]; exact h2
    · refine ⟨Or.inr h, ?_⟩; rw [h, Int.cast_neg, Int.cast_one, key']; exact h2

/-- `units R_26` as a set (`R_26_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_26_units_eq :
    (units R_26 : Set R_26) =
      {x : R_26 | ((x : Unitization ℤ R_26T).fst = 1 ∨ (x : Unitization ℤ R_26T).fst = -1) ∧
        R_26T.eps (x : Unitization ℤ R_26T).snd = 0} :=
  Set.ext fun y => R_26_mem_units_iff (x := y)

namespace R_26

/-- An element of `T = F₂[S]` is determined by its augmentation and its `b`-coefficient. -/
theorem T_eq_zero_iff (u : R_26T) :
    u = 0 ↔ R_26T.eps u = 0 ∧ R_26T.coeffHom R_26S.b u = 0 := by
  refine ⟨fun h => by simp [h], fun ⟨h1, h2⟩ => ?_⟩
  rw [R_26T.eps_apply, h2, add_zero] at h1
  rw [R_26T.eq_single_add_single u]
  rw [R_26T.coeffHom_apply] at h1 h2
  rw [h1, h2, MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero]

/-- The image of `x ∈ R_26` in `R_30 = [[ℤ, F₂], [0, F₂]]`. -/
theorem equiv_eq (x : R_26) : R_26_ringEquiv_R_30 x = R_30.mk (x : Unitization ℤ R_26T).fst
      (((x : Unitization ℤ R_26T).fst : ZMod 2) + R_26T.eps (x : Unitization ℤ R_26T).snd)
      (R_26T.coeffHom R_26S.b (x : Unitization ℤ R_26T).snd) := rfl

/-- The case analysis behind `R_26_mem_idempotents_iff`, in the `R_30` coordinates
`(n, n̄ + e, c)`. -/
theorem idem_key (n : ℤ) (e c : ZMod 2) :
    (n = 0 ∧ (n : ZMod 2) + e = 0 ∧ c = 0) ∨ (n = 1 ∧ (n : ZMod 2) + e = 1 ∧ c = 0) ∨
        (n = 1 ∧ (n : ZMod 2) + e = 0) ∨ (n = 0 ∧ (n : ZMod 2) + e = 1) ↔
      (n = 0 ∨ n = 1) ∧ ((e = 0 ∧ c = 0) ∨ e = 1) := by
  constructor
  · rintro (⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩) <;>
      simp only [Int.cast_zero, Int.cast_one] at h2 <;> revert h2 <;> try revert h3
    all_goals revert e c; decide
  · rintro ⟨rfl | rfl, h⟩ <;> simp only [Int.cast_zero, Int.cast_one] <;> revert h <;>
      revert e c <;> decide

end R_26

open R_26 in
/-- **`SUB_4` for `RING_000026`**: `(n, u)` is idempotent iff `n ∈ {0, 1}` and `u ∈ {0, a, b}`
(`u = 0` or `ε u = 1`); six idempotents in all. -/
theorem R_26_mem_idempotents_iff (x : R_26) :
    x ∈ idempotents R_26 ↔
      ((x : Unitization ℤ R_26T).fst = 0 ∨ (x : Unitization ℤ R_26T).fst = 1) ∧
        ((x : Unitization ℤ R_26T).snd = 0 ∨ R_26T.eps (x : Unitization ℤ R_26T).snd = 1) := by
  have hiff : x ∈ idempotents R_26 ↔ R_26_ringEquiv_R_30 x ∈ idempotents R_30 := by
    change IsIdempotentElem x ↔ IsIdempotentElem (R_26_ringEquiv_R_30 x)
    refine ⟨fun h => h.map R_26_ringEquiv_R_30, fun h => ?_⟩
    simpa using h.map R_26_ringEquiv_R_30.symm
  have hfst : ∀ a b n, TrivSqZeroExt.fst (R_30.mk a b n) = (a, b) := R_30.fst_mk
  have hsnd : ∀ a b n, (TrivSqZeroExt.snd (R_30.mk a b n)).val = 0 ↔ n = 0 := by
    intro a b n; rw [R_30.mk, Triangular.snd_mk]; exact Iff.rfl
  rw [hiff, equiv_eq, R_30_mem_idempotents_iff, hfst, hsnd, T_eq_zero_iff]
  exact idem_key _ _ _

open R_26 in
/-- `idempotents R_26` as a set (`R_26_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_26_idempotents_eq :
    (idempotents R_26 : Set R_26) =
      {x : R_26 | ((x : Unitization ℤ R_26T).fst = 0 ∨ (x : Unitization ℤ R_26T).fst = 1) ∧
        ((x : Unitization ℤ R_26T).snd = 0 ∨ R_26T.eps (x : Unitization ℤ R_26T).snd = 1)} :=
  Set.ext fun y => R_26_mem_idempotents_iff (x := y)

open R_26 in
/-- **`SUB_9` for `RING_000026`**: `(n, u)` is a zero divisor iff `n` is even or `ε u = 1`. -/
theorem R_26_mem_zeroDivisors_iff (x : R_26) :
    x ∈ zeroDivisors R_26 ↔
      ((x : Unitization ℤ R_26T).fst : ZMod 2) = 0 ∨ R_26T.eps (x : Unitization ℤ R_26T).snd = 1 := by
  rw [mem_zeroDivisors_iff_of_ringEquiv R_26_ringEquiv_R_30, R_30_zeroDivisors_eq]
  change (TrivSqZeroExt.fst (R_26_ringEquiv_R_30 x)).1 % 2 = 0 ∨
    (TrivSqZeroExt.fst (R_26_ringEquiv_R_30 x)).2 = 0 ↔ _
  rw [equiv_eq]
  simp only [R_30.fst_mk]
  have hmod : ∀ m : ℤ, m % 2 = 0 ↔ (m : ZMod 2) = 0 := fun m => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]; norm_num
  rw [hmod]
  set n := ((x : Unitization ℤ R_26T).fst : ZMod 2)
  set e := R_26T.eps (x : Unitization ℤ R_26T).snd
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz n with hn | hn <;> rcases hz e with he | he <;> rw [hn, he] <;>
    decide

open R_26 in
/-- `zeroDivisors R_26` as a set (`R_26_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_26_zeroDivisors_eq :
    (zeroDivisors R_26 : Set R_26) =
      {x : R_26 | ((x : Unitization ℤ R_26T).fst : ZMod 2) = 0 ∨ R_26T.eps
        (x : Unitization ℤ R_26T).snd = 1} :=
  Set.ext fun y => R_26_mem_zeroDivisors_iff (x := y)

open R_26 in
/-- **`SUB_8` for `RING_000026`**: the left socle is `{0, a + b} = {(0, u) : ε u = 0}`, the
Jacobson radical (transported from `R_30 ≅ R_26`). -/
theorem R_26_mem_socle_iff (x : R_26) :
    x ∈ Ring.socle R_26 ↔
      (x : Unitization ℤ R_26T).fst = 0 ∧ R_26T.eps (x : Unitization ℤ R_26T).snd = 0 := by
  rw [mem_socle_congr R_26_ringEquiv_R_30.symm, RingEquiv.symm_symm, ← SetLike.mem_coe,
    R_30_socle_set_eq, Set.mem_ofPred_eq, equiv_eq]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨h1, h2, -⟩ := R_30.mk_eq_mk_iff.mp hq
    rw [h1, Int.cast_zero, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, R_30.mk_eq_mk_iff.mpr ⟨h1, by rw [h1, h2]; simp, rfl⟩⟩

open R_26 in
/-- `Ring.socle R_26` as a set (`R_26_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_26_socle_eq :
    (Ring.socle R_26 : Set R_26) =
      {x : R_26 | (x : Unitization ℤ R_26T).fst = 0 ∧ R_26T.eps (x : Unitization ℤ R_26T).snd = 0}
        :=
  Set.ext fun y => R_26_mem_socle_iff (x := y)

open R_26 in
/-- **`SUB_6` for `RING_000026`**: the left singular ideal is also `{0, a + b}`. -/
theorem R_26_mem_singularIdeal_iff (x : R_26) :
    x ∈ singularIdeal R_26 ↔
      (x : Unitization ℤ R_26T).fst = 0 ∧ R_26T.eps (x : Unitization ℤ R_26T).snd = 0 := by
  rw [mem_singularIdeal_congr R_26_ringEquiv_R_30.symm, RingEquiv.symm_symm, ← SetLike.mem_coe,
    R_30_singularIdeal_eq, Set.mem_ofPred_eq, equiv_eq, R_30.fst_mk, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, Int.cast_zero, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1, h2]; simp⟩

open R_26 in
/-- `singularIdeal R_26` as a set (`R_26_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_26_singularIdeal_eq :
    (singularIdeal R_26 : Set R_26) =
      {x : R_26 | (x : Unitization ℤ R_26T).fst = 0 ∧ R_26T.eps (x : Unitization ℤ R_26T).snd = 0}
        :=
  Set.ext fun y => R_26_mem_singularIdeal_iff (x := y)

open R_26 in
/-- **`SUB_7` for `RING_000026`**: the right socle is `{(0, u)} = F₂[S]`, the elements with
vanishing `ℤ`-coordinate. -/
theorem R_26_mem_socle_op_iff (x : R_26ᵐᵒᵖ) :
    x ∈ Ring.socle R_26ᵐᵒᵖ ↔ (x.unop : Unitization ℤ R_26T).fst = 0 := by
  rw [mem_socle_congr (RingEquiv.op R_26_ringEquiv_R_30).symm, RingEquiv.symm_symm,
    ← SetLike.mem_coe, R_30_socle_op_eq, Set.mem_ofPred_eq]
  change (R_26_ringEquiv_R_30 x.unop).fst.1 = 0 ↔ _
  rw [equiv_eq, R_30.fst_mk]

open R_26 in
/-- `Ring.socle R_26ᵐᵒᵖ` as a set (`R_26_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_26_socle_op_eq :
    (Ring.socle R_26ᵐᵒᵖ : Set R_26ᵐᵒᵖ) = {x : R_26ᵐᵒᵖ | (x.unop : Unitization ℤ R_26T).fst = 0} :=
  Set.ext fun y => R_26_mem_socle_op_iff (x := y)

end DartLean
