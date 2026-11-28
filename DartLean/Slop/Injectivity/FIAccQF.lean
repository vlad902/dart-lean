module

public import DartLean.Slop.QuasiFrobenius.FIGoldieQF
public import DartLean.Slop.Injectivity.FISocleFG
public import DartLean.Slop.RingTheorems.T_150
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_212
public import DartLean.Slop.RingTheorems.T_278
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_100450
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.Injectivity.Dieudonne

@[expose] public section

universe u

namespace DartLean

/-! # Right FI-injective rings with ACC on left annihilators: three reductions to QF

Throughout, `R` is right FI-injective (`P_108.right`) with ACC on left annihilators
(`P_89.left`); `J = J(R)`, `T = r(J) = {t | J t = 0}` (the left socle, `R` being semilocal).

* `P_19_of_P_21`: `J` nilpotent ⟹ QF.  Nilpotent `J` makes `R` right perfect (`T_150`, `T_105`),
  so the left socle is essential (`T_551`, `T_552`); it is finitely generated (`FISocleFG.P_99_left`), so
  `R` has finite left uniform dimension (`T_212`, `T_278`) and `FIGoldieQF.P_19_of_P_21` applies.
* `P_19_of_isNilpotent_primeRadical`: the prime radical `B` nilpotent ⟹ QF.  The base gives
  finite right uniform dimension (`T_100628`), so `J · l(B) = 0`
  (`FIGoldieNil.jacobson_mul_eq_zero`), whence `J` is nilpotent.
* `isNilpotent_jacobson_of_socle_mul_pow`: `T J^n = 0` for some `n` ⟹ `J` nilpotent.
  1. `l(J) ⊆ r(J)`: right mininjectivity puts the right socle in the left socle
     (`MinInjHelpers.op_mem_socle`); by induction `l(J^m) ⊆ r(J^m)`.
  2. `T J^n = 0` gives, by induction, `r(J^m) ⊆ l(J^{mn})`.
  3. The `l(J^k)` stabilize (ACC); by 1 and 2 every `r(J^m)` lies in `r(J^M)` for `M` large.
  4. `T` is an essential right ideal: `J = Z_r` (`T_100450_right`), and `r(J) = r(X)` for a finite
     `X ⊆ J` (`FISocleFG.exists_finite_rAnn`).
  5. If `J^M ≠ 0`, take `x` with `J^M x ≠ 0` and `l(x)` maximal.  From `J^{2M} x ≠ 0` pick
     `a, b ∈ J^M` with `a b x ≠ 0`, and `c` with `0 ≠ b x c ∈ T`; then `J^M x c ≠ 0` and
     `l(x c) ⊇ l(x) + R a b` strictly, a contradiction. -/

namespace FIAccQF

open MulOpposite

variable {R : Type u} [Ring R]

/-- The base makes `R` semilocal. -/
theorem P_24_of_base (h108 : P_108.right R) (h89 : P_89.left R) : P_24 R :=
  (T_103.mp (T_100002.mp ⟨FIIZero.p48_of_P_108_right h108 h89, T_118 (Or.inl h89)⟩)).2

/-- **Base ∧ nilpotent Jacobson radical ⟹ QF**, from rules already in the tree. -/
theorem P_19_of_P_21 (h108 : P_108.right R) (h89 : P_89.left R) (h21 : P_21 R) : P_19 R := by
  have h24 := P_24_of_base h108 h89
  have h82 : P_82.right R := T_105_right.mpr ⟨(T_150 h21).2, h24⟩
  have h103 : P_103.left R := T_212.mpr ⟨T_552_mirror (T_551_mirror h82), FISocleFG.P_99_left h108 h89⟩
  exact FIGoldieQF.P_19_of_P_21 h21 h89 h108 (T_278 h103)

/-- **Base ∧ nilpotent prime radical ⟹ QF.** -/
theorem P_19_of_isNilpotent_primeRadical (h108 : P_108.right R) (h89 : P_89.left R)
    (hB : IsNilpotent (primeRadical R).asIdeal) : P_19 R := by
  have h85r : P_85.right R := T_100628 ⟨P_24_of_base h108 h89, h108⟩
  exact P_19_of_P_21 h108 h89 (isNilpotent_of_mul_leftAnnihilator hB fun k hk x hx =>
    FIGoldieNil.jacobson_mul_eq_zero h89 h108 h85r hB hk hx)

/-! ### `T J^n = 0` ⟹ `J` nilpotent -/

/-- **`l(J) ⊆ r(J)`**: `x J = 0 ⟹ J x = 0`. -/
theorem mul_eq_zero_of_mul_jacobson (h108 : P_108.right R) (h89 : P_89.left R) {x : R}
    (hx : ∀ j ∈ Ring.jacobson R, x * j = 0) {j : R} (hj : j ∈ Ring.jacobson R) : j * x = 0 := by
  have h24 := P_24_of_base h108 h89
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr (P_24.symmetric h24)
  have hmi : MinInjKasch.MinInjective Rᵐᵒᵖ :=
    MinInjKasch.minInjective_of_P_95 (T_160 (R := Rᵐᵒᵖ) h108)
  have h1 : op x ∈ Ring.socle Rᵐᵒᵖ := Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr hx
  have h2 := (Dieudonne.op_mem_socle_op_iff_mem_socleRight (R := Rᵐᵒᵖ)).mp
    (MinInjHelpers.op_mem_socle hmi h1)
  have h3 := h2 (op j) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  exact op_injective (by simpa using h3)

/-- **`r(J)` is an essential right ideal**: every `a ≠ 0` has `a c ≠ 0` with `J (a c) = 0`. -/
theorem exists_mul_ne_zero_jacobson_mul (h108 : P_108.right R) (h89 : P_89.left R) {a : R}
    (ha : a ≠ 0) : ∃ c : R, a * c ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, j * (a * c) = 0 := by
  classical
  have hsing : ∀ x ∈ Ring.jacobson R, ∀ y : R, y ≠ 0 → ∃ r : R, y * r ≠ 0 ∧ x * (y * r) = 0 := by
    intro x hx y hy
    have hx' : op x ∈ singularIdeal Rᵐᵒᵖ := by
      have := T_100450_right (T_160 (R := Rᵐᵒᵖ) h108)
      have hmem : x ∈ (Ring.jacobson R : Set R) := hx
      rw [this] at hmem
      exact hmem
    rw [mem_singularIdeal] at hx'
    have hK : (Ideal.span {op y} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact fun h => hy (op_injective h)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx' _ hK)
    obtain ⟨hzl, hzK⟩ := Submodule.mem_inf.mp hz
    obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.mp hzK
    refine ⟨unop r', fun h => hz0 ?_, ?_⟩
    · rw [← op_unop r', ← op_mul, h, op_zero]
    · have h1 : r' * op y * op x = 0 := mem_leftAnnihilator_singleton.mp hzl
      rw [← op_unop r', ← op_mul, ← op_mul] at h1
      exact op_injective (h1.trans op_zero.symm)
  obtain ⟨X, hXJ, hX⟩ := FISocleFG.exists_finite_rAnn h89 (Ring.jacobson R : Set R)
  have key : ∀ Y : Finset R, (↑Y : Set R) ⊆ (Ring.jacobson R : Set R) →
      ∃ c : R, a * c ≠ 0 ∧ ∀ x ∈ Y, x * (a * c) = 0 := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by rwa [mul_one], by simp⟩
    | insert x Y _ ih =>
      intro hY
      obtain ⟨c, hc, hcY⟩ := ih fun y hy => hY (Finset.mem_insert_of_mem hy)
      obtain ⟨r, hr, hxr⟩ := hsing x (hY (Finset.mem_insert_self x Y)) (a * c) hc
      refine ⟨c * r, by rwa [← mul_assoc], fun y hy => ?_⟩
      rw [← mul_assoc a c r]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxr
      · rw [← mul_assoc, hcY y hy, zero_mul]
  obtain ⟨c, hc, hcX⟩ := key X hXJ
  exact ⟨c, hc, fun j hj => hX j hj (a * c) hcX⟩

/-- **`l(J^m) ⊆ r(J^m)`.** -/
theorem rAnn_pow_of_lAnn_pow (h108 : P_108.right R) (h89 : P_89.left R) :
    ∀ (m : ℕ) (x : R), (∀ y ∈ Ring.jacobson R ^ m, x * y = 0) →
      ∀ y ∈ Ring.jacobson R ^ m, y * x = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx y _
    have := hx 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
    rw [mul_one] at this
    rw [this, mul_zero]
  | succ m ih =>
    intro x hx y hy
    rw [Submodule.pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun b hb j hj => ?_) (fun u v hu hv => ?_)
    · have hA : ∀ a ∈ Ring.jacobson R ^ m, j * (x * a) = 0 := fun a ha =>
        mul_eq_zero_of_mul_jacobson h108 h89 (fun j' hj' => by
          rw [mul_assoc]
          exact hx _ (by rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul ha hj')) hj
      have := ih (j * x) (fun a ha => by rw [mul_assoc]; exact hA a ha) b hb
      rw [mul_assoc]
      exact this
    · rw [add_mul, hu, hv, add_zero]

/-- **`T J^n = 0 ⟹ r(J^m) ⊆ l(J^{mn})`.** -/
theorem lAnn_pow_of_rAnn_pow {n : ℕ} (hn : n ≠ 0)
    (hT : ∀ t : R, (∀ j ∈ Ring.jacobson R, j * t = 0) → ∀ y ∈ Ring.jacobson R ^ n, t * y = 0) :
    ∀ (m : ℕ) (x : R), (∀ y ∈ Ring.jacobson R ^ m, y * x = 0) →
      ∀ y ∈ Ring.jacobson R ^ (m * n), x * y = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx y _
    have := hx 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
    rw [one_mul] at this
    rw [this, zero_mul]
  | succ m ih =>
    intro x hx y hy
    have hj : ∀ j ∈ Ring.jacobson R, ∀ c ∈ Ring.jacobson R ^ (m * n), j * x * c = 0 :=
      fun j hj => ih (j * x) fun b hb => by
        rw [← mul_assoc]
        exact hx _ (by rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul hb hj)
    rw [add_mul, one_mul, Submodule.pow_add _ hn] at hy
    refine Submodule.mul_induction_on hy (fun c hc d hd => ?_) (fun u v hu hv => ?_)
    · rw [← mul_assoc]
      exact hT (x * c) (fun j hj' => by rw [← mul_assoc]; exact hj j hj' c hc) d hd
    · rw [mul_add, hu, hv, add_zero]

/-- **`T J^n = 0 ⟹ J` nilpotent** (base hypotheses). -/
theorem isNilpotent_jacobson_of_socle_mul_pow (h108 : P_108.right R) (h89 : P_89.left R) {n : ℕ}
    (hT : ∀ t : R, (∀ j ∈ Ring.jacobson R, j * t = 0) → ∀ y ∈ Ring.jacobson R ^ n, t * y = 0) :
    P_21 R := by
  classical
  have hT' : ∀ t : R, (∀ j ∈ Ring.jacobson R, j * t = 0) →
      ∀ y ∈ Ring.jacobson R ^ (n + 1), t * y = 0 := fun t ht y hy =>
    hT t ht y (Ideal.pow_le_pow_right (Nat.le_succ n) hy)
  set J := Ring.jacobson R with hJ
  have := wellFoundedGT_leftAnnihilatorPoset h89
  -- the left annihilators `l(J^k)` stabilize
  let a : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun k => ⟨leftAnnihilator ((J ^ k : Ideal R) : Set R), _, rfl⟩, fun k l hkl x hx y hy =>
      hx y (Ideal.pow_le_pow_right hkl hy)⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition a
  set M := N + 1 with hM
  have hlM : ∀ k : ℕ, ∀ x : R, (∀ y ∈ J ^ k, x * y = 0) → ∀ y ∈ J ^ M, x * y = 0 := by
    intro k x hx
    have hxk : x ∈ leftAnnihilator ((J ^ k : Ideal R) : Set R) := hx
    have hxM : x ∈ leftAnnihilator ((J ^ M : Ideal R) : Set R) := by
      rcases le_total k M with hk | hk
      · exact (a.monotone hk) hxk
      · have h1 : a N = a k := hN k (by omega)
        have h2 : a N = a M := hN M (by omega)
        have : (a k : Ideal R) = a M := by rw [← h1, h2]
        change x ∈ (a M : Ideal R)
        rw [← this]
        exact hxk
    exact hxM
  -- every `r(J^m)` lies in `r(J^M)`
  have hrM : ∀ m : ℕ, ∀ x : R, (∀ y ∈ J ^ m, y * x = 0) → ∀ y ∈ J ^ M, y * x = 0 :=
    fun m x hx => rAnn_pow_of_lAnn_pow h108 h89 M x
      (hlM (m * (n + 1)) x (lAnn_pow_of_rAnn_pow (Nat.succ_ne_zero n) hT' m x hx))
  have hMJ : J ^ M ≤ J := Ideal.pow_le_self (by omega)
  refine ⟨M, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  by_contra hw0
  -- maximal `l(x)` among the `x` with `J^M x ≠ 0`
  let S : Set (LeftAnnihilatorPoset R) :=
    {L | ∃ x : R, (L : Ideal R) = leftAnnihilator {x} ∧ ∃ y ∈ J ^ M, y * x ≠ 0}
  have hS : S.Nonempty := ⟨⟨leftAnnihilator {1}, _, rfl⟩, 1, rfl, w, hw, by rwa [mul_one]⟩
  obtain ⟨L, ⟨x, hLx, y, hy, hyx⟩, hmax⟩ := (wellFounded_gt (α := LeftAnnihilatorPoset R)).has_min S hS
  -- `J^{2M} x ≠ 0`
  have h2 : ¬ ∀ z ∈ J ^ (M + M), z * x = 0 := fun h =>
    hyx (hrM (M + M) x h y hy)
  have hab : ∃ a ∈ J ^ M, ∃ b ∈ J ^ M, a * b * x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h2
    intro z hz
    rw [Submodule.pow_add _ (by omega : M ≠ 0)] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => hcon a ha b hb) (fun u v hu hv => ?_)
    rw [add_mul, hu, hv, add_zero]
  obtain ⟨a', ha', b, hb, habx⟩ := hab
  have hbx : b * x ≠ 0 := fun h => habx (by rw [mul_assoc, h, mul_zero])
  obtain ⟨c, hc, hcT⟩ := exists_mul_ne_zero_jacobson_mul h108 h89 hbx
  refine hmax ⟨leftAnnihilator {x * c}, _, rfl⟩ ⟨x * c, rfl, b, hb, by rwa [← mul_assoc]⟩ ?_
  refine lt_of_le_of_ne (fun z hz => ?_) fun h => ?_
  · have hz' : z ∈ leftAnnihilator {x} := hLx ▸ hz
    rw [mem_leftAnnihilator_singleton] at hz' ⊢
    rw [← mul_assoc, hz', zero_mul]
  · have hmem : a' * b ∈ leftAnnihilator {x * c} := by
      rw [mem_leftAnnihilator_singleton, mul_assoc, ← mul_assoc b, hcT a' (hMJ ha')]
    have : a' * b ∈ (L : Ideal R) := (congrArg Subtype.val h).symm ▸ hmem
    rw [hLx, mem_leftAnnihilator_singleton] at this
    exact habx this

/-- **Base ∧ `T J^n = 0` ⟹ QF.** -/
theorem P_19_of_socle_mul_pow (h108 : P_108.right R) (h89 : P_89.left R) {n : ℕ}
    (hT : ∀ t : R, (∀ j ∈ Ring.jacobson R, j * t = 0) → ∀ y ∈ Ring.jacobson R ^ n, t * y = 0) :
    P_19 R :=
  P_19_of_P_21 h108 h89 (isNilpotent_jacobson_of_socle_mul_pow h108 h89 hT)

end FIAccQF

end DartLean
