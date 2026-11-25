module

public import DartLean.Slop.PIRPrimaryOre.SquareZero
public import DartLean.Slop.PIRPrimaryOre.RankTrick
public import DartLean.Slop.Injectivity.PIRSimpleInjective

@[expose] public section

/-! # Step 5 of `T_101137`: a primary left PIR with `P² ≠ 0` and finite right uniform dimension
is left Artinian

Let `B` be a left PIR, `P = B w` a nilpotent two-sided ideal with `A = B ⧸ P` prime, `P² ≠ 0`, and
`B_B` of finite uniform dimension.  Let `k ≥ 2` with `P^{k+1} = 0 ≠ P^k`, so `P^j = B w^j`.  Since
`P` is two-sided, `w r = r' w` for some `r'` (the *twist*).  `A` is a prime left Noetherian ring;
`π : B → A` is the quotient map.

* **Basics.**  `π c` regular ⟹ `P ⊆ B c` (`le_span_and_mul_eq_zero`), hence `w = b w c`
  (`exists_mul_mul_eq`).  `w^k x = 0 ⟹ x ∈ P` (`mem_of_forall_mul_eq_zero_of_ne_bot` applied to
  `P^k`), so `x̄ ↦ w^k x` embeds `A_A` in `B_B` and `A` has finite right uniform dimension
  (`P_85_right_quotient_of_pow`).
* **Step 1** (`mem_of_mul_eq_zero_of_sq_ne_bot`): `ℓ(w) ⊆ P`.  Apply the rank trick
  (`eq_bot_of_rankTrick`) to `X = π(ℓ(w))` and `τ(π r) = π r'`, which is a ring endomorphism
  modulo `X`; an element `π z` of `X` that is regular would give `P ⊆ B z`, so `w² = 0`.
* **Step 2** (`exists_rho`): hence `ρ(π r) = π r'` is a ring endomorphism of `A`; it is injective
  (`w^k r = w^{k-1} r' w`) and sends regular elements to units (`w = b r' w` for `π r` regular, and
  `A` is Dedekind finite).  Iterating, `w^j r = r⁽ʲ⁾ w^j` with `π r⁽ʲ⁾ = ρ^j (π r)`
  (`exists_pow_mul_eq`).
* **Step 3** (`mem_of_pow_mul_mul_eq_zero`): `w^{k-1} y w = 0 ⟹ y ∈ P`.  Rank trick with
  `X = π{y | w^{k-1} y w = 0}` and `τ = ρ`: a regular `π y` there would make
  `w^{k-1} y w = y⁽ᵏ⁻¹⁾ w^k` vanish with `ρ^{k-1}(π y)` a unit, forcing `w^k = 0`.
* **Step 4** (`isUnit_of_mem_nonZeroDivisors`): every regular `c = π c₀` of `A` is a unit.  The
  right ideal `V = w^{k-1} B w` of `B` has finite uniform dimension, and left multiplication by
  `d` (`w^{k-1} c₀ = d w^{k-1}`) is injective on it (Step 3), so its image is essential in `V`
  (`exists_smul_ne_zero_eq_of_injOn`).  Transported through `π y ↦ w^{k-1} y w` this says that
  `{z | ρ z ∈ c A}` is an essential right ideal of `A`, so it contains a regular `δ` (right
  Goldie); then `ρ δ = c a` is a unit and `c` is invertible.
* **Step 5**: `A` is semisimple (`Goldie.isSemisimpleRing_of_forall_isUnit`), so `B` is semiprimary
  and left Noetherian, hence left Artinian
  (`PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient`).
-/

namespace DartLean.PIRPrimaryOre

universe u

open _root_.Ideal MulOpposite

section Deep

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B] (W : Ideal B) [W.IsTwoSided]

omit [IsPrincipalIdealRing B] [W.IsTwoSided] in
theorem eq_zero_of_mem_pow {k n : ℕ} (hk : W ^ (k + 1) = ⊥) (hn : k + 1 ≤ n) {x : B}
    (hx : x ∈ W ^ n) : x = 0 := by
  have := Ideal.pow_le_pow_right hn hx
  rwa [hk, Submodule.mem_bot] at this

omit [IsPrincipalIdealRing B] [W.IsTwoSided] in
theorem mul_mem_pow {i j : ℕ} (hj : j ≠ 0) {x y : B} (hx : x ∈ W ^ i) (hy : y ∈ W ^ j) :
    x * y ∈ W ^ (i + j) := by
  rw [Submodule.pow_add _ hj]
  exact Submodule.mul_mem_mul hx hy

omit [IsPrincipalIdealRing B] in
theorem pow_mem_pow_of_eq_span {w : B} (hw : W = span {w}) (j : ℕ) : w ^ j ∈ W ^ j := by
  rw [PIRGradedPrime.pow_eq_span hw]
  exact mem_span_singleton_self _

omit [IsPrincipalIdealRing B] in
/-- The twist by `w^j`: `w^j r = s w^j`. -/
theorem exists_pow_mul_eq_mul {w : B} (hw : W = span {w}) (j : ℕ) (r : B) :
    ∃ s, w ^ j * r = s * w ^ j :=
  PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided (P := W ^ j) (PIRGradedPrime.pow_eq_span hw j) r

omit [IsPrincipalIdealRing B] in
/-- `w^{k-1} y z = 0` for `y, z ∈ P` when `P^{k+1} = 0`. -/
theorem pow_mul_mul_eq_zero {w : B} (hw : W = span {w}) {k : ℕ} (hk : W ^ (k + 1) = ⊥)
    (hk1 : 1 ≤ k) {y z : B} (hy : y ∈ W) (hz : z ∈ W) : w ^ (k - 1) * y * z = 0 := by
  have hy1 : y ∈ W ^ 1 := by rwa [Submodule.pow_one]
  have hz1 : z ∈ W ^ 1 := by rwa [Submodule.pow_one]
  have h := mul_mem_pow W one_ne_zero
    (mul_mem_pow W one_ne_zero (pow_mem_pow_of_eq_span W hw (k - 1)) hy1) hz1
  exact eq_zero_of_mem_pow W hk (by omega) h

omit [IsPrincipalIdealRing B] in
/-- `w^k y = 0` for `y ∈ P` when `P^{k+1} = 0`. -/
theorem pow_mul_eq_zero {w : B} (hw : W = span {w}) {k : ℕ} (hk : W ^ (k + 1) = ⊥) {y : B}
    (hy : y ∈ W) : w ^ k * y = 0 :=
  eq_zero_of_mem_pow W hk le_rfl
    (mul_mem_pow W one_ne_zero (pow_mem_pow_of_eq_span W hw k)
      (by rwa [Submodule.pow_one] : y ∈ W ^ 1))

/-- **F2**: if `π c` is regular then `w = b w c`. -/
theorem exists_mul_mul_eq {w : B} (hw : W = span {w}) {t : ℕ} (ht : W ^ t = ⊥) {c : B}
    (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W)) : ∃ b, b * w * c = w := by
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  obtain ⟨a, ha⟩ := mem_span_singleton'.mp ((le_span_and_mul_eq_zero W ht hc).1 hwW)
  have haW : a ∈ W := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine (mem_nonZeroDivisors_iff.mp hc).2 _ ?_
    rw [← map_mul, ha]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hwW
  obtain ⟨b, hb⟩ := mem_span_singleton'.mp (hw ▸ haW)
  exact ⟨b, by rw [hb, ha]⟩

variable (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
include hprime

/-- **F3**: `w^k x = 0 ⟹ x ∈ P` when `w^k ≠ 0` and `P` is nilpotent. -/
theorem mem_of_pow_mul_eq_zero {w : B} (hw : W = span {w}) {t : ℕ} (ht : W ^ t = ⊥) {k : ℕ}
    (hwk : w ^ k ≠ 0) {x : B} (hx : w ^ k * x = 0) : x ∈ W := by
  have hWk : W ^ k ≠ ⊥ := by
    rw [PIRGradedPrime.pow_eq_span hw, Ne, span_singleton_eq_bot]
    exact hwk
  refine mem_of_forall_mul_eq_zero_of_ne_bot W hprime ht (W ^ k) hWk fun p hp => ?_
  rw [PIRGradedPrime.pow_eq_span hw] at hp
  obtain ⟨s, rfl⟩ := mem_span_singleton'.mp hp
  rw [mul_assoc, hx, mul_zero]

/-- **F4**: `A = B ⧸ P` has finite right uniform dimension (`x̄ ↦ w^k x` embeds it in `B_B`). -/
theorem P_85_right_quotient_of_pow {w : B} (hw : W = span {w}) {k : ℕ} (hk : W ^ (k + 1) = ⊥)
    (hwk : w ^ k ≠ 0) (h85 : P_85.right B) : P_85.right (B ⧸ W) := by
  refine hasFiniteUniformDimension_of_embedding (M := Bᵐᵒᵖ)
    (RingHom.op (Ideal.Quotient.mk W)) (LinearMap.mulRight Bᵐᵒᵖ (op (w ^ k))) (fun a => ?_)
    (fun b => ?_) h85
  · simp only [LinearMap.mulRight_apply, RingHom.op_apply_apply, op_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      exact mem_of_pow_mul_eq_zero W hprime hw hk hwk (by simpa using congrArg unop h)
    · intro h
      apply unop_injective
      simpa using pow_mul_eq_zero W hw hk h
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective b.unop
    exact ⟨op x, by simp [hx]⟩

/-- **Step 1, general form: `ℓ(w) ⊆ P`** as soon as no `z` with `z w = 0` is regular modulo `P`.
Rank trick for `X = π(ℓ(w))` and the twist taken modulo `X`. -/
theorem mem_of_mul_eq_zero_of_forall_notMem {w : B} (hw : W = span {w}) {k : ℕ}
    (hk : W ^ (k + 1) = ⊥)
    (hnoreg : ∀ z, z * w = 0 → Ideal.Quotient.mk W z ∉ nonZeroDivisors (B ⧸ W)) {z : B}
    (hz : z * w = 0) : z ∈ W := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  set π := Ideal.Quotient.mk W with hπ
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  have hwπ : π w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hwW
  choose σ hσ using PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided hw
  let L : Ideal B := LinearMap.ker (LinearMap.mulRight B w)
  have hL : ∀ z, z ∈ L ↔ z * w = 0 := fun z => by simp [L]
  set X : Ideal (B ⧸ W) := L.map π with hXdef
  have hXmem : ∀ z, z * w = 0 → π z ∈ X := fun z hz => Ideal.mem_map_of_mem _ ((hL z).mpr hz)
  have hXmem' : ∀ x ∈ X, ∃ z, z * w = 0 ∧ π z = x := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hx
    exact ⟨z, (hL z).mp hz, rfl⟩
  let lift : B ⧸ W → B := Function.surjInv Ideal.Quotient.mk_surjective
  have hlift : ∀ a, π (lift a) = a := Function.surjInv_eq _
  let τ : B ⧸ W → B ⧸ W := fun a => π (σ (lift a))
  -- `τ` is the twist modulo `X`, whatever the choices
  have hτ : ∀ r r', w * r = r' * w → τ (π r) - π r' ∈ X := by
    intro r r' hr
    set r₀ := lift (π r)
    have h0 : r₀ - r ∈ W := Ideal.Quotient.eq.mp (hlift _)
    obtain ⟨s, hs⟩ := mem_span_singleton'.mp (hw ▸ h0)
    have e : τ (π r) - π r' = π (σ r₀ - r' - σ s * w) := by
      change π (σ r₀) - π r' = _
      simp only [map_sub, map_mul, hwπ, mul_zero, sub_zero]
    rw [e]
    refine hXmem _ ?_
    calc (σ r₀ - r' - σ s * w) * w = w * r₀ - w * r - σ s * w * w := by
          rw [sub_mul, sub_mul, ← hσ r₀, ← hr]
      _ = w * (r₀ - r) - w * s * w := by rw [mul_sub, hσ s]
      _ = 0 := by rw [← hs, mul_assoc, sub_self]
  have hXτ : ∀ x ∈ X, ∀ a, x * τ a ∈ X := by
    intro x hx a
    obtain ⟨z, hz, rfl⟩ := hXmem' x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 := X.mul_mem_left (π z) (hτ r (σ r) (hσ r))
    have h2 : π z * π (σ r) ∈ X := by
      rw [← map_mul]
      refine hXmem _ ?_
      rw [mul_assoc, ← hσ r, ← mul_assoc, hz, zero_mul]
    have := X.add_mem h1 h2
    rwa [mul_sub, sub_add_cancel] at this
  have hX0 : X = ⊥ := by
    refine eq_bot_of_rankTrick hprimeA X ?_ τ ?_ ?_ ?_ hXτ ?_
    · intro x hx hreg
      obtain ⟨z, hz, rfl⟩ := hXmem' x hx
      exact hnoreg z hz hreg
    · have := hτ 1 1 (by rw [mul_one, one_mul])
      rwa [map_one] at this
    · intro a b
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      have := X.sub_mem (X.sub_mem (hτ (r + s) (σ r + σ s) (by rw [mul_add, add_mul, hσ, hσ]))
        (hτ r _ (hσ r))) (hτ s _ (hσ s))
      rw [← map_add]
      convert this using 1
      rw [map_add π (σ r) (σ s)]
      abel
    · intro a b
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hA := hτ (r * s) (σ r * σ s) (by rw [← mul_assoc, hσ r, mul_assoc, hσ s, ← mul_assoc])
      have := X.sub_mem hA (X.add_mem (hXτ _ (hτ r _ (hσ r)) (π s))
        (X.mul_mem_left (π (σ r)) (hτ s _ (hσ s))))
      rw [← map_mul]
      convert this using 1
      rw [map_mul π (σ r) (σ s)]
      noncomm_ring
    · intro c hc
      obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨b, hb⟩ := exists_mul_mul_eq W hw hk hc
      have h0 : (1 - b * σ c₀) * w = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hσ c₀, ← mul_assoc, hb, sub_self]
      refine ⟨π b, ?_⟩
      have := X.sub_mem (hXmem _ h0) (X.mul_mem_left (π b) (hτ c₀ _ (hσ c₀)))
      convert this using 1
      rw [map_sub, map_one, map_mul]
      noncomm_ring
  have : π z ∈ X := hXmem z hz
  rw [hX0, Submodule.mem_bot] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-- **Step 1: `ℓ(w) ⊆ P`** when `w² ≠ 0`: an element `z` with `z w = 0` that is regular modulo `P`
would give `P ⊆ B z`, so `w² = 0`. -/
theorem mem_of_mul_eq_zero_of_sq_ne_bot {w : B} (hw : W = span {w}) {k : ℕ}
    (hk : W ^ (k + 1) = ⊥) (hw2 : w * w ≠ 0) {z : B} (hz : z * w = 0) : z ∈ W := by
  refine mem_of_mul_eq_zero_of_forall_notMem W hprime hw hk (fun z hz hreg => ?_) hz
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  obtain ⟨a, ha⟩ := mem_span_singleton'.mp ((le_span_and_mul_eq_zero W hk hreg).1 hwW)
  exact hw2 (by rw [show w * w = a * (z * w) by rw [← mul_assoc, ha], hz, mul_zero])

/-- **Step 2: the twist `ρ(π r) = π r'` is an injective ring endomorphism of `A` sending regular
elements to units**, once `ℓ(w) ⊆ P`. -/
theorem exists_rho {w : B} (hw : W = span {w}) {k : ℕ} (hk : W ^ (k + 1) = ⊥) (hwk : w ^ k ≠ 0)
    (hk1 : 1 ≤ k) (hℓ : ∀ z, z * w = 0 → z ∈ W) :
    ∃ ρ : B ⧸ W →+* B ⧸ W,
      (∀ r r', w * r = r' * w → ρ (Ideal.Quotient.mk W r) = Ideal.Quotient.mk W r') ∧
      Function.Injective ρ ∧ ∀ c ∈ nonZeroDivisors (B ⧸ W), IsUnit (ρ c) := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  set π := Ideal.Quotient.mk W with hπ
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  choose σ hσ using PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided hw
  have huniq : ∀ r r', w * r = r' * w → π (σ r) = π r' := fun r r' hr => by
    rw [Ideal.Quotient.eq]
    refine hℓ _ ?_
    rw [sub_mul, ← hσ, hr, sub_self]
  let ρ₀ : B →+* B ⧸ W :=
    { toFun := fun r => π (σ r)
      map_one' := by rw [huniq 1 1 (by rw [mul_one, one_mul]), map_one]
      map_mul' := fun r s => by
        rw [huniq (r * s) (σ r * σ s) (by rw [← mul_assoc, hσ r, mul_assoc, hσ s, ← mul_assoc]),
          map_mul]
      map_zero' := by rw [huniq 0 0 (by rw [mul_zero, zero_mul]), map_zero]
      map_add' := fun r s => by
        rw [huniq (r + s) (σ r + σ s) (by rw [mul_add, add_mul, hσ, hσ]), map_add] }
  have hρ₀W : ∀ r ∈ W, ρ₀ r = 0 := fun r hr => by
    obtain ⟨s, rfl⟩ := mem_span_singleton'.mp (hw ▸ hr)
    change π (σ (s * w)) = 0
    rw [huniq (s * w) (σ s * w) (by rw [← mul_assoc, hσ s]), map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hwW, mul_zero]
  let ρ : B ⧸ W →+* B ⧸ W := Ideal.Quotient.lift W ρ₀ hρ₀W
  have hρ : ∀ r r', w * r = r' * w → ρ (π r) = π r' := fun r r' hr => by
    rw [Ideal.Quotient.lift_mk]
    exact huniq r r' hr
  refine ⟨ρ, hρ, (injective_iff_map_eq_zero ρ).mpr fun a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hρ r (σ r) (hσ r), Ideal.Quotient.eq_zero_iff_mem] at ha
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (mem_of_pow_mul_eq_zero W hprime hw hk hwk ?_)
    rw [← pow_sub_one_mul (by omega : k ≠ 0), mul_assoc, hσ r, ← mul_assoc]
    exact pow_mul_mul_eq_zero W hw hk hk1 ha hwW
  · obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨b, hb⟩ := exists_mul_mul_eq W hw hk hc
    have h1 : π b * ρ (π c₀) = 1 := by
      rw [hρ c₀ (σ c₀) (hσ c₀), ← map_mul, ← map_one π, Ideal.Quotient.eq]
      refine (neg_mem_iff (G := B)).mp ?_
      rw [neg_sub]
      refine hℓ _ ?_
      rw [sub_mul, one_mul, mul_assoc, ← hσ c₀, ← mul_assoc, hb, sub_self]
    exact ⟨⟨_, _, IsDedekindFiniteMonoid.mul_eq_one_symm h1, h1⟩, rfl⟩

omit [IsPrincipalIdealRing B] hprime in
/-- **Iterated twist**: `w^j r = s w^j` with `π s = ρ^j (π r)`. -/
theorem exists_pow_mul_eq {w : B} (hw : W = span {w}) (ρ : B ⧸ W →+* B ⧸ W)
    (hρ : ∀ r r', w * r = r' * w → ρ (Ideal.Quotient.mk W r) = Ideal.Quotient.mk W r') :
    ∀ (j : ℕ) (r : B), ∃ s, w ^ j * r = s * w ^ j ∧
      Ideal.Quotient.mk W s = ρ^[j] (Ideal.Quotient.mk W r) := by
  intro j
  induction j with
  | zero => exact fun r => ⟨r, by simp⟩
  | succ j ih =>
    intro r
    obtain ⟨r', hr'⟩ := PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided hw r
    obtain ⟨s, hs, hπs⟩ := ih r'
    refine ⟨s, ?_, ?_⟩
    · rw [pow_succ, mul_assoc, hr', ← mul_assoc, hs, mul_assoc, ← pow_succ]
    · rw [Function.iterate_succ_apply, hρ r r' hr', hπs]

/-- **Step 3: `w^{k-1} y w = 0 ⟹ y ∈ P`.**  Rank trick for `X = π{y | w^{k-1} y w = 0}` and
`τ = ρ`. -/
theorem mem_of_pow_mul_mul_eq_zero {w : B} (hw : W = span {w}) {k : ℕ} (hk : W ^ (k + 1) = ⊥)
    (hwk : w ^ k ≠ 0) (hk2 : 2 ≤ k) (ρ : B ⧸ W →+* B ⧸ W)
    (hρ : ∀ r r', w * r = r' * w → ρ (Ideal.Quotient.mk W r) = Ideal.Quotient.mk W r')
    (hρunit : ∀ c ∈ nonZeroDivisors (B ⧸ W), IsUnit (ρ c)) {y : B}
    (hy : w ^ (k - 1) * y * w = 0) : y ∈ W := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  set π := Ideal.Quotient.mk W with hπ
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  let Y : Ideal B :=
    { carrier := {y | w ^ (k - 1) * y * w = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_add, add_mul, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
        obtain ⟨s, hs⟩ := exists_pow_mul_eq_mul W hw (k - 1) r
        rw [← mul_assoc, hs, mul_assoc, mul_assoc, ← mul_assoc _ a, ha, mul_zero] }
  have hY : ∀ y, y ∈ Y ↔ w ^ (k - 1) * y * w = 0 := fun _ => Iff.rfl
  set X : Ideal (B ⧸ W) := Y.map π with hXdef
  have hXmem' : ∀ x ∈ X, ∃ y, w ^ (k - 1) * y * w = 0 ∧ π y = x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hx
    exact ⟨y, (hY y).mp hy, rfl⟩
  have hunitIt : ∀ (n : ℕ) (a : B ⧸ W), IsUnit a → IsUnit (ρ^[n] a) := by
    intro n
    induction n with
    | zero => exact fun a ha => ha
    | succ n ih =>
      intro a ha
      rw [Function.iterate_succ_apply']
      exact (ih a ha).map ρ
  have hX0 : X = ⊥ := by
    refine eq_bot_of_rankTrick hprimeA X ?_ ρ (by simp) (fun a b => by simp)
      (fun a b => by simp) ?_ ?_
    · intro x hx hreg
      obtain ⟨y, hy, rfl⟩ := hXmem' x hx
      obtain ⟨s, hs, hπs⟩ := exists_pow_mul_eq W hw ρ hρ (k - 1) y
      have hsu : IsUnit (π s) := by
        rw [hπs, show k - 1 = (k - 2) + 1 by omega, Function.iterate_succ_apply]
        exact hunitIt _ _ (hρunit _ hreg)
      obtain ⟨v, hv⟩ := hsu.exists_left_inv
      obtain ⟨v₀, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hp : v₀ * s - 1 ∈ W := by
        rw [← Ideal.Quotient.eq, map_mul, map_one, hv]
      have hsk : s * w ^ k = 0 := by
        rw [← pow_sub_one_mul (by omega : k ≠ 0), ← mul_assoc, ← hs, hy]
      apply hwk
      have h0 : (v₀ * s - 1) * w ^ k = 0 :=
        eq_zero_of_mem_pow W hk (by omega)
          (mul_mem_pow W (by omega) (by rwa [Submodule.pow_one] : v₀ * s - 1 ∈ W ^ 1)
            (pow_mem_pow_of_eq_span W hw k))
      rw [sub_mul, mul_assoc, hsk, mul_zero, one_mul, zero_sub, neg_eq_zero] at h0
      exact h0
    · intro x hx a
      obtain ⟨y, hy, rfl⟩ := hXmem' x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨r', hr'⟩ := PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided hw r
      rw [hρ r r' hr', ← map_mul]
      refine Ideal.mem_map_of_mem _ ((hY _).mpr ?_)
      calc w ^ (k - 1) * (y * r') * w = w ^ (k - 1) * y * (r' * w) := by simp only [mul_assoc]
        _ = w ^ (k - 1) * y * w * r := by rw [← hr']; simp only [mul_assoc]
        _ = 0 := by rw [hy, zero_mul]
    · intro c hc
      obtain ⟨u, hu⟩ := hρunit c hc
      refine ⟨↑u⁻¹, ?_⟩
      rw [← hu, Units.inv_mul, sub_self]
      exact X.zero_mem
  have : π y ∈ X := Ideal.mem_map_of_mem _ ((hY y).mpr hy)
  rw [hX0, Submodule.mem_bot] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-- **Step 4: every regular element of `A = B ⧸ P` is a unit.** -/
theorem isUnit_of_mem_nonZeroDivisors {w : B} (hw : W = span {w}) {k : ℕ}
    (hk : W ^ (k + 1) = ⊥) (hwk : w ^ k ≠ 0) (hk1 : 1 ≤ k) (h85 : P_85.right B)
    (ρ : B ⧸ W →+* B ⧸ W)
    (hρ : ∀ r r', w * r = r' * w → ρ (Ideal.Quotient.mk W r) = Ideal.Quotient.mk W r')
    (hρinj : Function.Injective ρ) (hρunit : ∀ c ∈ nonZeroDivisors (B ⧸ W), IsUnit (ρ c))
    (hS3 : ∀ y, w ^ (k - 1) * y * w = 0 → y ∈ W)
    {c : B ⧸ W} (hc : c ∈ nonZeroDivisors (B ⧸ W)) : IsUnit c := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  have h85A := P_85_right_quotient_of_pow W hprime hw hk hwk h85
  set π := Ideal.Quotient.mk W with hπ
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨d, hd⟩ := exists_pow_mul_eq_mul W hw (k - 1) c₀
  -- the right ideal `V = w^{k-1} B w` of `B`
  let V : Submodule Bᵐᵒᵖ Bᵐᵒᵖ :=
    { carrier := {x | ∃ y, unop x = w ^ (k - 1) * y * w}
      add_mem' := by
        rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
        exact ⟨y + y', by rw [unop_add, hy, hy', mul_add, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r x ⟨y, hy⟩
        obtain ⟨r', hr'⟩ := PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided hw (unop r)
        refine ⟨y * r', ?_⟩
        rw [smul_eq_mul, unop_mul, hy, mul_assoc, hr']
        simp only [mul_assoc] }
  have hV : ∀ x, x ∈ V ↔ ∃ y, unop x = w ^ (k - 1) * y * w := fun _ => Iff.rfl
  set g := LinearMap.mulRight Bᵐᵒᵖ (op d) with hg
  have hgu : ∀ x, unop (g x) = d * unop x := fun x => by simp [hg]
  have hdy : ∀ y, d * (w ^ (k - 1) * y * w) = w ^ (k - 1) * (c₀ * y) * w := fun y => by
    rw [← mul_assoc, ← mul_assoc, ← hd]
    simp only [mul_assoc]
  have hgV : ∀ x ∈ V, g x ∈ V := by
    rintro x ⟨y, hy⟩
    exact ⟨c₀ * y, by rw [hgu, hy, hdy]⟩
  have hginj : ∀ x ∈ V, g x = 0 → x = 0 := by
    rintro x ⟨y, hy⟩ hx
    have h1 : w ^ (k - 1) * (c₀ * y) * w = 0 := by
      rw [← hdy, ← hy, ← hgu, hx, unop_zero]
    have h2 : π c₀ * π y = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hS3 _ h1)
    have hyW : y ∈ W :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hc).1 _ h2)
    apply unop_injective
    rw [hy, unop_zero]
    exact pow_mul_mul_eq_zero W hw hk hk1 hyW hwW
  -- the right ideal `Z = {z | ρ z ∈ c A}` of `A`
  let Z : Submodule (B ⧸ W)ᵐᵒᵖ (B ⧸ W)ᵐᵒᵖ :=
    { carrier := {x | ∃ a, ρ (unop x) = π c₀ * a}
      add_mem' := by
        rintro x x' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [unop_add, map_add, ha, ha', mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r x ⟨a, ha⟩
        exact ⟨a * ρ (unop r), by rw [smul_eq_mul, unop_mul, map_mul, ha, mul_assoc]⟩ }
  have hZess : IsEssential Z := by
    intro J hJ hcon
    obtain ⟨j₀, hj₀J, hj₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective (ρ (unop j₀))
    have hx₀V : op (w ^ (k - 1) * y₀ * w) ∈ V := ⟨y₀, rfl⟩
    have hx₀ : op (w ^ (k - 1) * y₀ * w) ≠ 0 := by
      intro h
      have hy₀W := hS3 y₀ (by simpa using congrArg unop h)
      rw [← Ideal.Quotient.eq_zero_iff_mem, hy₀] at hy₀W
      have ha0 : unop j₀ = 0 := (injective_iff_map_eq_zero ρ).mp hρinj _ hy₀W
      exact hj₀ (unop_injective (by rw [ha0, unop_zero]))
    obtain ⟨r, hr0, v, ⟨y, hy⟩, hgv⟩ := exists_smul_ne_zero_eq_of_injOn h85 V g hgV hginj hx₀V hx₀
    obtain ⟨r', hr'⟩ := PIRGradedPrime.exists_mul_eq_mul_of_isTwoSided hw (unop r)
    have hrx : unop (r • op (w ^ (k - 1) * y₀ * w)) = w ^ (k - 1) * (y₀ * r') * w := by
      rw [smul_eq_mul, unop_mul, unop_op, mul_assoc, hr']
      simp only [mul_assoc]
    have hgv' : w ^ (k - 1) * (c₀ * y) * w = w ^ (k - 1) * (y₀ * r') * w := by
      rw [← hdy, ← hy, ← hgu, hgv, hrx]
    have hdiff : c₀ * y - y₀ * r' ∈ W := hS3 _ (by
      rw [mul_sub, sub_mul, hgv', sub_self])
    have hρz : ρ (unop j₀ * π (unop r)) = π c₀ * π y := by
      rw [map_mul, hρ (unop r) r' hr', ← hy₀, ← map_mul, ← map_mul, Ideal.Quotient.eq]
      rw [← neg_mem_iff, neg_sub]
      exact hdiff
    have hzJ : op (π (unop r)) • j₀ ∈ J := J.smul_mem _ hj₀J
    have hzZ : op (π (unop r)) • j₀ ∈ Z := ⟨π y, by
      rw [smul_eq_mul, unop_mul, unop_op]
      exact hρz⟩
    have hmem : op (π (unop r)) • j₀ ∈ Z ⊓ J := ⟨hzZ, hzJ⟩
    rw [hcon, Submodule.mem_bot, smul_eq_mul] at hmem
    apply hr0
    apply unop_injective
    rw [hrx, unop_zero]
    have h0 : unop j₀ * π (unop r) = 0 := by
      have := congrArg unop hmem
      rwa [unop_mul, unop_op, unop_zero] at this
    have h1 : π (y₀ * r') = 0 := by
      rw [map_mul, hy₀, ← hρ (unop r) r' hr', ← map_mul, h0, map_zero]
    exact pow_mul_mul_eq_zero W hw hk hk1 (Ideal.Quotient.eq_zero_iff_mem.mp h1) hwW
  have hsemiOp : ∀ a : (B ⧸ W)ᵐᵒᵖ, (∀ r, a * r * a = 0) → a = 0 :=
    (P_11.symmetric_iff (B ⧸ W)).mp (Goldie.semiprime_of_prime hprimeA)
  obtain ⟨δ, ⟨a, ha⟩, hδ⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemiOp
    (isLeftNonsingular_op hprimeA) h85A hZess
  obtain ⟨u, hu⟩ := hρunit _ (DartLean.unop_mem_nonZeroDivisors hδ)
  have h1 : π c₀ * (a * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, ← ha, ← hu, Units.mul_inv]
  exact ⟨⟨_, _, h1, IsDedekindFiniteMonoid.mul_eq_one_symm h1⟩, rfl⟩

end Deep

/-- **Step 5 of `T_101137`**: a left PIR `B` with a nilpotent two-sided ideal `W` such that
`B ⧸ W` is prime, `W² ≠ 0`, and `B_B` of finite uniform dimension is left Artinian.

Steps 1–4 above make every regular element of `B ⧸ W` a unit, so `B ⧸ W` is semisimple
(Goldie), and `B` is semiprimary and left Noetherian. -/
theorem isArtinianRing_of_sq_ne_bot {B : Type u} [Ring B] [IsPrincipalIdealRing B]
    (W : Ideal B) [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    (h85 : P_85.right B) (hW2 : W ^ 2 ≠ ⊥) : IsArtinianRing B := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, W = span {w} := (IsPrincipalIdealRing.principal W).principal
  have hpw : ∀ j, W ^ j = span {w ^ j} := PIRGradedPrime.pow_eq_span hw
  have hex : ∃ n, w ^ n = 0 := ⟨t, span_singleton_eq_bot.mp (hpw t ▸ ht)⟩
  have hm : w ^ Nat.find hex = 0 := Nat.find_spec hex
  have hm3 : 3 ≤ Nat.find hex := by
    by_contra h
    apply hW2
    rw [hpw, span_singleton_eq_bot, ← Nat.sub_add_cancel (by omega : Nat.find hex ≤ 2), pow_add,
      hm, mul_zero]
  set k := Nat.find hex - 1 with hkdef
  have hk : W ^ (k + 1) = ⊥ := by
    rw [hpw, hkdef, Nat.sub_add_cancel (by omega), hm, span_singleton_eq_bot]
  have hwk : w ^ k ≠ 0 := Nat.find_min hex (by omega)
  have hk2 : 2 ≤ k := by omega
  have hw2 : w * w ≠ 0 := by
    intro h
    apply hW2
    rw [hpw, pow_two, h, span_singleton_eq_bot]
  have hℓ : ∀ z, z * w = 0 → z ∈ W := fun z hz =>
    mem_of_mul_eq_zero_of_sq_ne_bot W hprime hw hk hw2 hz
  obtain ⟨ρ, hρ, hρinj, hρunit⟩ := exists_rho W hprime hw hk hwk (by omega) hℓ
  have hS3 : ∀ y, w ^ (k - 1) * y * w = 0 → y ∈ W := fun y hy =>
    mem_of_pow_mul_mul_eq_zero W hprime hw hk hwk hk2 ρ hρ hρunit hy
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  have hss : IsSemisimpleRing (B ⧸ W) :=
    Goldie.isSemisimpleRing_of_forall_isUnit (Goldie.semiprime_of_prime hprimeA)
      (isLeftNonsingular_of_prime hprimeA) hasFiniteUniformDimension_of_isNoetherian
      fun c hc => isUnit_of_mem_nonZeroDivisors W hprime hw hk hwk (by omega) h85 ρ hρ hρinj
        hρunit hS3 hc
  exact PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W hk hss

end DartLean.PIRPrimaryOre
