module

public import DartLean.Slop.PIRPrimaryOre.Twist
public import DartLean.Slop.ChainConditions.PIRFudOreHelpers
public import DartLean.Slop.PIRPrimaryOre.Basic

@[expose] public section

/-! # A primary left PIR with square-zero radical and finite right uniform dimension is right Ore

Steps 2–4 of left PIR ∧ finite right uniform dimension ⟹ right Ore (A. V. Jategaonkar, *Left
Principal Ideal Rings*, LNM 123 (1970), II.5.1).  Throughout, `R` is a left principal ideal ring,
`P` a nonzero two-sided ideal with `P² = 0` and `R̄ = R ⧸ P` prime, and `R_R` has finite uniform
dimension.  Write `P = R w`.

* `mem_of_forall_mul_eq_zero`: `r(P) ⊆ P` (`mem_of_forall_mul_eq_zero_of_ne_bot`).  Hence
  `r(w) = r(P) ⊆ P`, so `x̄ ↦ w x` embeds `R̄_R` into `R_R` and `R̄` has finite right uniform
  dimension (`P_85_right_quotient`).
* Prime-ring facts (`R̄` is a prime left PIR with finite right uniform dimension, hence a two-sided
  Goldie ring): one-sided regular elements are regular (`mem_nonZeroDivisors_of_left`,
  `mem_nonZeroDivisors_of_right`), `R̄` is right Ore (`PIRFudOre.P_94_right_of_semiprime`), and
  **comaximal Ore relations** (`exists_comaximal`): for `a` and regular `s` there are `a t = s b`
  with `t` regular and `u b + v t = 1`.  (Take any relation `a t₀ = s b₀`, write
  `R̄ b₀ + R̄ t₀ = R̄ c`, and cancel the regular `c`.)
* **5.1** (`le_span_and_mul_eq_zero` in `Twist.lean`, `exists_eq_mul_of_mem`): if `d̄` is regular
  in `R̄` then `P ⊆ R d`, `ℓ(d) = 0`, and `P = P d`.
* `mk_mem_nonZeroDivisors`: `s ∈ C(R) ⟹ s̄ ∈ C(R̄)` (`x s ∈ P ⟹ P x s = 0 ⟹ P x = 0 ⟹ x ∈ P`).
* `exists_mul_eq`: left multiplication by `s ∈ C(R)` is **onto `P`**.  `s R` is an essential right
  ideal, so for `p ∈ P` the right ideal `{x̄ | p x ∈ s R}` of `R̄` is essential and contains a
  regular `d̄`; then `p d = s z` with `z ∈ P = P d`, `z = q d`, and `ℓ(d) = 0` gives `p = s q`.
* `P_94_right_of_sq_eq_bot`: lift a comaximal relation `ā t̄ = s̄ b̄` to `R`, correct the error
  `a t - s b ∈ P` by `s q`, and check `t ∈ C(R)`: if `t z = 0` then `z ∈ P`, `s b z = 0`, so
  `b z = 0`, and `z = (u b + v t) z = 0`.
-/

namespace DartLean.PIRPrimaryOre

universe u

open Ideal MulOpposite

/-! ### Prime left PIRs with finite right uniform dimension -/

section Prime

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B]

variable (hprimeB : ∀ x y : B, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0)
include hprimeB

theorem isLeftNonsingular_of_prime : IsLeftNonsingular B :=
  Goldie.isLeftNonsingular_of_semiprime (Goldie.semiprime_of_prime hprimeB) inferInstance

/-- In a prime left PIR, an element with zero left annihilator is regular. -/
theorem mem_nonZeroDivisors_of_left {c : B} (hc : ∀ x, x * c = 0 → x = 0) :
    c ∈ nonZeroDivisors B :=
  Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hasFiniteUniformDimension_of_isNoetherian
    (isLeftNonsingular_of_prime hprimeB) hc

/-- A prime left PIR is right nonsingular. -/
theorem isLeftNonsingular_op : IsLeftNonsingular Bᵐᵒᵖ :=
  Goldie.isLeftNonsingular_of_semiprime
    ((P_11.symmetric_iff B).mp (Goldie.semiprime_of_prime hprimeB))
    (PIRFudOre.wellFoundedGT_rightAnnihilator hasFiniteUniformDimension_of_isNoetherian
      (isLeftNonsingular_of_prime hprimeB))

variable (h85B : P_85.right B)
include h85B

/-- In a prime left PIR with finite right uniform dimension, an element with zero right
annihilator is regular. -/
theorem mem_nonZeroDivisors_of_right {c : B} (hc : ∀ x, c * x = 0 → x = 0) :
    c ∈ nonZeroDivisors B := by
  have := Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot (R := Bᵐᵒᵖ) h85B
    (isLeftNonsingular_op hprimeB) (a := op c) fun x hx =>
      unop_injective (hc _ (by simpa using congrArg unop hx))
  simpa using DartLean.unop_mem_nonZeroDivisors this

/-- **Comaximal right Ore relations** in a prime left PIR with finite right uniform dimension:
for `a` and regular `s` there are `t` regular and `b` with `a t = s b` and `B b + B t = B`. -/
theorem exists_comaximal (a s : B) (hs : s ∈ nonZeroDivisors B) :
    ∃ t b u v : B, t ∈ nonZeroDivisors B ∧ a * t = s * b ∧ u * b + v * t = 1 := by
  obtain ⟨t₀, ht₀, b₀, hab₀⟩ := exists_of_P_94_right
    (PIRFudOre.P_94_right_of_semiprime (Goldie.semiprime_of_prime hprimeB) h85B) a s hs
  obtain ⟨c, hc⟩ : ∃ c, span {b₀} ⊔ span {t₀} = span {c} :=
    (IsPrincipalIdealRing.principal (span {b₀} ⊔ span {t₀})).principal
  obtain ⟨b₁, hb₁⟩ := mem_span_singleton'.mp
    (hc ▸ Submodule.mem_sup_left (mem_span_singleton_self b₀) : b₀ ∈ span {c})
  obtain ⟨t₁, ht₁⟩ := mem_span_singleton'.mp
    (hc ▸ Submodule.mem_sup_right (mem_span_singleton_self t₀) : t₀ ∈ span {c})
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ :=
    Submodule.mem_sup.mp (hc ▸ mem_span_singleton_self c : c ∈ span {b₀} ⊔ span {t₀})
  obtain ⟨u, rfl⟩ := mem_span_singleton'.mp hy₁
  obtain ⟨v, rfl⟩ := mem_span_singleton'.mp hy₂
  have hcreg : c ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_of_right hprimeB h85B fun z hz =>
      (mem_nonZeroDivisors_iff.mp ht₀).1 z (by rw [← ht₁, mul_assoc, hz, mul_zero])
  have huv : u * b₁ + v * t₁ = 1 := by
    have h0 : (u * b₁ + v * t₁ - 1) * c = 0 := by
      rw [sub_mul, add_mul, mul_assoc, mul_assoc, hb₁, ht₁, hy, one_mul, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hcreg).2 _ h0)
  have hrel : a * t₁ = s * b₁ := by
    have h0 : (a * t₁ - s * b₁) * c = 0 := by
      rw [sub_mul, mul_assoc, mul_assoc, ht₁, hb₁, hab₀, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hcreg).2 _ h0)
  refine ⟨t₁, b₁, u, v, mem_nonZeroDivisors_of_right hprimeB h85B fun z hz => ?_, hrel, huv⟩
  have hbz : b₁ * z = 0 := (mem_nonZeroDivisors_iff.mp hs).1 _
    (by rw [← mul_assoc, ← hrel, mul_assoc, hz, mul_zero])
  calc z = (u * b₁ + v * t₁) * z := by rw [huv, one_mul]
    _ = 0 := by rw [add_mul, mul_assoc, mul_assoc, hbz, hz, mul_zero, mul_zero, add_zero]

end Prime

/-! ### The square-zero case -/

section SquareZero

variable {R : Type u} [Ring R] [IsPrincipalIdealRing R] (P : Ideal R) [P.IsTwoSided]

omit [IsPrincipalIdealRing R] [P.IsTwoSided] in
theorem mul_eq_zero_of_sq_eq_bot (hP2 : P ^ 2 = ⊥) {x y : R} (hx : x ∈ P) (hy : y ∈ P) :
    x * y = 0 := by
  have : x * y ∈ P ^ 2 := by
    rw [Submodule.pow_succ, Submodule.pow_one]
    exact Submodule.mul_mem_mul hx hy
  rwa [hP2, Submodule.mem_bot] at this

variable (hprime : ∀ x y : R, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P)
include hprime

omit [IsPrincipalIdealRing R] in
/-- `R ⧸ P` is a prime ring. -/
theorem prime_quotient :
    ∀ x y : R ⧸ P, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [Ideal.Quotient.eq_zero_iff_mem]
  exact hprime x y fun r ↦ Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa only [map_mul] using h (Ideal.Quotient.mk P r))

variable (hP2 : P ^ 2 = ⊥) (hP0 : P ≠ ⊥)
include hP2 hP0

/-- **`r(P) ⊆ P`** when `P² = 0 ≠ P`. -/
theorem mem_of_forall_mul_eq_zero {x : R} (hx : ∀ p ∈ P, p * x = 0) : x ∈ P :=
  mem_of_forall_mul_eq_zero_of_ne_bot P hprime hP2 P hP0 hx

/-- With `P = R w`: `w x = 0 ⟹ x ∈ P`. -/
theorem mem_of_mul_eq_zero {w : R} (hw : P = span {w}) {x : R} (hx : w * x = 0) : x ∈ P :=
  mem_of_forall_mul_eq_zero P hprime hP2 hP0 fun p hp => by
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp (hw ▸ hp)
    rw [mul_assoc, hx, mul_zero]

/-- **`R ⧸ P` has finite right uniform dimension**: `x̄ ↦ w x` embeds it into `R_R`. -/
theorem P_85_right_quotient (h85 : P_85.right R) : P_85.right (R ⧸ P) := by
  obtain ⟨w, hw⟩ : ∃ w, P = span {w} := (IsPrincipalIdealRing.principal P).principal
  have hwP : w ∈ P := hw ▸ mem_span_singleton_self w
  refine hasFiniteUniformDimension_of_embedding (M := Rᵐᵒᵖ)
    (RingHom.op (Ideal.Quotient.mk P)) (LinearMap.mulRight Rᵐᵒᵖ (op w)) (fun a => ?_)
    (fun b => ?_) h85
  · simp only [LinearMap.mulRight_apply, RingHom.op_apply_apply, op_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      exact mem_of_mul_eq_zero P hprime hP2 hP0 hw (by simpa using congrArg unop h)
    · intro h
      apply unop_injective
      simpa using mul_eq_zero_of_sq_eq_bot P hP2 hwP h
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective b.unop
    exact ⟨op x, by simp [hx]⟩

/-- **`s ∈ C(R) ⟹ s̄ ∈ C(R̄)`.** -/
theorem mk_mem_nonZeroDivisors {s : R} (hs : s ∈ nonZeroDivisors R) :
    Ideal.Quotient.mk P s ∈ nonZeroDivisors (R ⧸ P) := by
  have : IsPrincipalIdealRing (R ⧸ P) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  refine mem_nonZeroDivisors_of_left (prime_quotient P hprime) fun y hy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine mem_of_forall_mul_eq_zero P hprime hP2 hP0 fun p hp => ?_
  refine (mem_nonZeroDivisors_iff.mp hs).2 _ ?_
  rw [mul_assoc]
  exact mul_eq_zero_of_sq_eq_bot P hP2 hp hy

omit hprime hP0 in
/-- `P = P d` when `d̄` is regular in `R ⧸ P`. -/
theorem exists_eq_mul_of_mem {d : R} (hd : Ideal.Quotient.mk P d ∈ nonZeroDivisors (R ⧸ P))
    {p : R} (hp : p ∈ P) : ∃ q ∈ P, p = q * d := by
  obtain ⟨q, rfl⟩ := mem_span_singleton'.mp ((le_span_and_mul_eq_zero P hP2 hd).1 hp)
  refine ⟨q, ?_, rfl⟩
  have : Ideal.Quotient.mk P q * Ideal.Quotient.mk P d = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hd).2 _ this)

variable (h85 : P_85.right R)
include h85

/-- **Left multiplication by a regular `s` maps `P` onto `P`.** -/
theorem exists_mul_eq {s : R} (hs : s ∈ nonZeroDivisors R) {p : R} (hp : p ∈ P) :
    ∃ q ∈ P, s * q = p := by
  have : IsPrincipalIdealRing (R ⧸ P) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  have hprimeB := prime_quotient P hprime
  have h85B := P_85_right_quotient P hprime hP2 hP0 h85
  have hπs := mk_mem_nonZeroDivisors P hprime hP2 hP0 hs
  have hsurj : Function.Surjective (RingHom.op (Ideal.Quotient.mk P)) := fun b => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective b.unop
    exact ⟨op x, by simp [hx]⟩
  set π := Ideal.Quotient.mk P with hπ
  -- `s R` is an essential right ideal
  have hsR : IsEssential (LinearMap.range (LinearMap.mulRight Rᵐᵒᵖ (op s))) :=
    Goldie.isEssential_range_mulRight h85 fun x hx => unop_injective
      ((mem_nonZeroDivisors_iff.mp hs).1 _ (by simpa using congrArg unop hx))
  set J : Ideal Rᵐᵒᵖ := Submodule.comap (LinearMap.mulRight Rᵐᵒᵖ (op p))
    (LinearMap.range (LinearMap.mulRight Rᵐᵒᵖ (op s))) with hJ
  have hzero : ∀ x : Rᵐᵒᵖ, unop x ∈ P → x * op p = 0 := fun x hx =>
    unop_injective (by simpa using mul_eq_zero_of_sq_eq_bot P hP2 hp hx)
  have hI : IsEssential (J.map (RingHom.op π)) := by
    intro L hL hcon
    obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨x, rfl⟩ := hsurj y
    by_cases hxp : x * op p = 0
    · have hxJ : x ∈ J := by
        rw [hJ, Submodule.mem_comap, LinearMap.mulRight_apply, hxp]
        exact Submodule.zero_mem _
      have hmem : RingHom.op π x ∈ J.map (RingHom.op π) ⊓ L :=
        ⟨Ideal.mem_map_of_mem _ hxJ, hyL⟩
      rw [hcon, Submodule.mem_bot] at hmem
      exact hy0 hmem
    · have hspan : (span {x * op p} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
        rwa [Ne, span_singleton_eq_bot]
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hsR _ hspan)
      obtain ⟨hzr, hzs⟩ := Submodule.mem_inf.mp hz
      obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hzs
      have hcxJ : c * x ∈ J := by
        rw [hJ, Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc]
        exact hzr
      have hmem : RingHom.op π (c * x) ∈ J.map (RingHom.op π) ⊓ L :=
        ⟨Ideal.mem_map_of_mem _ hcxJ, by rw [map_mul]; exact Ideal.mul_mem_left L _ hyL⟩
      rw [hcon, Submodule.mem_bot] at hmem
      apply hz0
      rw [← mul_assoc]
      refine hzero _ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using congrArg unop hmem
  have hsemiOp : ∀ a : (R ⧸ P)ᵐᵒᵖ, (∀ r, a * r * a = 0) → a = 0 :=
    (P_11.symmetric_iff (R ⧸ P)).mp (Goldie.semiprime_of_prime hprimeB)
  obtain ⟨y, hyI, hyreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemiOp
    (isLeftNonsingular_op hprimeB) h85B hI
  obtain ⟨x, hxJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hyI
  have hd : π (unop x) ∈ nonZeroDivisors (R ⧸ P) := by
    simpa using DartLean.unop_mem_nonZeroDivisors hyreg
  rw [hJ, Submodule.mem_comap] at hxJ
  obtain ⟨z', hz'⟩ := hxJ
  have e1 : s * unop z' = p * unop x := by
    simpa using congrArg unop hz'
  have hz : unop z' ∈ P := by
    have : π s * π (unop z') = 0 := by
      rw [← map_mul, e1, Ideal.Quotient.eq_zero_iff_mem]
      exact P.mul_mem_right _ hp
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hπs).1 _ this)
  obtain ⟨q, hq, hqd⟩ := exists_eq_mul_of_mem P hP2 hd hz
  refine ⟨q, hq, ?_⟩
  have h0 : (s * q - p) * unop x = 0 := by rw [sub_mul, mul_assoc, ← hqd, e1, sub_self]
  exact sub_eq_zero.mp ((le_span_and_mul_eq_zero P hP2 hd).2 _ h0)

/-- **A primary left PIR with `P² = 0 ≠ P` and finite right uniform dimension is right Ore**
(with the comaximal relation obtained by cancelling a left gcd). -/
theorem P_94_right_of_sq_eq_bot : P_94.right R := by
  have : IsPrincipalIdealRing (R ⧸ P) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  refine P_94_right_of_forall_exists fun a s hs => ?_
  set π := Ideal.Quotient.mk P with hπ
  have hπs := mk_mem_nonZeroDivisors P hprime hP2 hP0 hs
  obtain ⟨t', b', u', v', ht', hrel, huv⟩ := exists_comaximal (prime_quotient P hprime)
    (P_85_right_quotient P hprime hP2 hP0 h85) (π a) (π s) hπs
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  have hrelP : a * t - s * b ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hrel, sub_self]
  have heP : u * b + v * t - 1 ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_mul, map_mul, map_one, huv,
      sub_self]
  obtain ⟨q, hq, hsq⟩ := exists_mul_eq P hprime hP2 hP0 h85 hs hrelP
  refine ⟨t, mem_nonZeroDivisors_iff.mpr ⟨fun z hz => ?_,
    (le_span_and_mul_eq_zero P hP2 ht').2⟩, b + q, ?_⟩
  · have hzP : z ∈ P := by
      have : π t * π z = 0 := by rw [← map_mul, hz, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp ht').1 _ this)
    have hqz : q * z = 0 := mul_eq_zero_of_sq_eq_bot P hP2 hq hzP
    have hbz : b * z = 0 := by
      refine (mem_nonZeroDivisors_iff.mp hs).1 _ ?_
      have e : s * (b * z) = a * (t * z) - s * (q * z) := by
        rw [← mul_assoc s q, hsq]
        noncomm_ring
      rw [e, hz, hqz, mul_zero, mul_zero, sub_zero]
    have hez : (u * b + v * t - 1) * z = 0 := mul_eq_zero_of_sq_eq_bot P hP2 heP hzP
    calc z = (u * b + v * t) * z - (u * b + v * t - 1) * z := by noncomm_ring
      _ = 0 := by rw [hez, add_mul, mul_assoc, mul_assoc, hbz, hz, mul_zero, mul_zero,
          add_zero, sub_zero]
  · rw [mul_add, hsq]
    abel

end SquareZero

end DartLean.PIRPrimaryOre
