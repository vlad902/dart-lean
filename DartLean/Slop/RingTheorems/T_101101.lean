module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup


@[expose] public section

universe u

namespace DartLean

/-! # `T_101101` — right FI-injective ∧ semiprimitive ∧ π-regular ⟹ von Neumann regular

Everything below is the left-handed form (this repo's `P_108` is *left* FI-injectivity); the
right-handed DaRT row is its transport to `Rᵐᵒᵖ`.  Let `R` be left FI-injective with `J(R) = 0`.

1. *`R` is left nonsingular.*  Left FI ⟹ left P-injective (`T_160`), and for a left P-injective
   ring `Z(_R R) = J(R)` (Nicholson–Yousif, *Quasi-Frobenius Rings*, Thm 5.14, mirrored:
   `singularIdeal_eq_jacobson_of_pInjective`).  So an element whose left annihilator contains an
   essential left ideal is `0`.
2. *Square-zero elements are regular.*  Let `z² = 0`.  Take a complement `K` of `Rz`; FI on
   `Rz ⊕ K` (identity on `Rz`, `0` on `K`) gives `c` with `zc = z`, `Kc = 0`.  Then `c² − c` and
   `cz` kill the essential `Rz ⊕ K`, so `c² = c` and `cz = 0`.  Put `g = 1 − c`, `u = 1 − z`
   (`u⁻¹ = 1 + z`).  Take a complement `Y₀` of `l(z)` and `Y = Y₀ g`; then `Y c = 0`,
   `Y ∩ l(z) = 0` and `l(z) + Y ⊇ l(z) + Y₀` is essential.  `X = R g u` meets `Y` trivially
   (`y = r g u ⟹ y + yz = rg ⟹ (·c): yz = 0`).  FI on `X ⊕ Y` (identity on `X`, `0` on `Y`) gives
   `p`; with `q = u p u⁻¹` one has `y q = y` and `y u⁻¹ q = 0` for `y ∈ Y`, so `yz = −yzqz`.  With
   `s = −q`, `z − zsz` kills the essential `l(z) + Y`, so `z = zsz`.
3. *Nilpotent elements are regular*, by induction on the index `m`: with `w = z^{m−1}` (`w² = 0`),
   `w = wtw`, `f = tw`, the element `z' = z − z(t z^{m−2})z = z(1 − f)` has `z'^{m−1} = 0`, and
   Goodearl, *Von Neumann Regular Rings* (1979), Lemma 1.5 (`x − xyx` regular ⟹ `x` regular)
   lifts regularity from `z'` to `z`.
4. *π-regular ⟹ regular.*  If `aⁿ x aⁿ = aⁿ` then `a − a(xaⁿ⁻¹)a = a(1 − xaⁿ)` has `n`-th power
   `aⁿ − aⁿxaⁿ = 0`, so it is regular, and so is `a` (Goodearl Lemma 1.5 again).

No published source is known; the proof is this project's (Goodearl's
Lemma 1.5 and Nicholson–Yousif Thm 5.14 are standard ingredients).  Byproduct (`isRegular_of_isNilpotent`):
in a semiprimitive left FI-injective ring every nilpotent element is regular.
-/

namespace FIPiRegular

variable {R : Type u} [Ring R]

/-- **Goodearl, *Von Neumann Regular Rings*, Lemma 1.5**: if `x − xyx` is regular, so is `x`. -/
theorem exists_regular_of_sub {x y w : R}
    (hw : x - x * y * x = (x - x * y * x) * w * (x - x * y * x)) :
    ∃ v : R, x = x * v * x := by
  refine ⟨y + (1 - y * x) * w * (1 - x * y), ?_⟩
  have h1 : x * (1 - y * x) = x - x * y * x := by noncomm_ring
  have h2 : (1 - x * y) * x = x - x * y * x := by noncomm_ring
  have : x * (y + (1 - y * x) * w * (1 - x * y)) * x =
      x * y * x + x * (1 - y * x) * w * ((1 - x * y) * x) := by noncomm_ring
  rw [this, h1, h2, ← hw]
  abel

/-- In a left nonsingular ring, an element killed on the left by an essential left ideal is `0`. -/
theorem eq_zero_of_isEssential (hns : IsLeftNonsingular R) {I : Ideal R} (hI : IsEssential I)
    {y : R} (hy : ∀ x ∈ I, x * y = 0) : y = 0 :=
  hns y (hI.mono fun x hx => mem_leftAnnihilator_singleton.mpr (hy x hx))

/-- A semiprimitive left FI-injective ring is left nonsingular. -/
theorem isLeftNonsingular (hfi : P_108.left R) (hJ : Ring.jacobson R = ⊥) :
    IsLeftNonsingular R := fun x hx => by
  have : x ∈ Ring.jacobson R :=
    mem_jacobson_of_isEssential_leftAnnihilator_pInjective (T_160 hfi) hx
  rwa [hJ, Ideal.mem_bot] at this

/-- **Square-zero elements are regular** in a left nonsingular left FI-injective ring. -/
theorem exists_regular_of_mul_self_eq_zero (hfi : P_108.left R) (hns : IsLeftNonsingular R)
    {z : R} (hz : z * z = 0) : ∃ s : R, z = z * s * z := by
  -- The idempotent `c`: `zc = z`, `cz = 0`.
  obtain ⟨K, hdK, hessK⟩ := exists_disjoint_sup_essential (Ideal.span ({z} : Set R))
  obtain ⟨c, hKc, hzc⟩ := FIInjective.exists_mul_of_disjoint hfi hdK.symm
    (Submodule.fg_span_singleton z)
  have hzc' : z * c = z := hzc z (Ideal.mem_span_singleton_self z)
  have hcc : c * c = c := by
    have := eq_zero_of_isEssential hns hessK (y := c * c - c) fun x hx => by
      obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
      rw [mul_sub, add_mul, add_mul, ← mul_assoc, ← mul_assoc, hzc l hl, hzc l hl, hKc k hk,
        zero_mul]
      abel
    exact sub_eq_zero.mp this
  have hcz : c * z = 0 := eq_zero_of_isEssential hns hessK fun x hx => by
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    rw [add_mul, ← mul_assoc, ← mul_assoc, hzc _ hl, hKc k hk, zero_mul, mul_assoc, hz,
      mul_zero, add_zero]
  -- The complement `Y = Y₀ g` of `l(z)` inside `R g`.
  set g : R := 1 - c with hg
  have hgc : g * c = 0 := by rw [hg, sub_mul, one_mul, hcc, sub_self]
  have hgg : g * g = g := by rw [hg, mul_sub, mul_one, ← hg, hgc, sub_zero]
  obtain ⟨Y₀, hdY, hessY⟩ := exists_disjoint_sup_essential (leftAnnihilator ({z} : Set R))
  set Y : Ideal R := Y₀.map (LinearMap.mulRight R g) with hY
  have hmemY : ∀ y ∈ Y, ∃ y₀ ∈ Y₀, y = y₀ * g := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨y₀, hy₀, rfl⟩
  have hYc : ∀ y ∈ Y, y * c = 0 := by
    intro y hy
    obtain ⟨y₀, -, rfl⟩ := hmemY y hy
    rw [mul_assoc, hgc, mul_zero]
  have hYg : ∀ y ∈ Y, y * g = y := by
    intro y hy
    obtain ⟨y₀, -, rfl⟩ := hmemY y hy
    rw [mul_assoc, hgg]
  have hdY' : Disjoint (leftAnnihilator ({z} : Set R)) Y := by
    rw [Submodule.disjoint_def]
    intro y hyz hyY
    obtain ⟨y₀, hy₀, rfl⟩ := hmemY y hyY
    have h1 : y₀ * g * z = 0 := mem_leftAnnihilator_singleton.mp hyz
    have h2 : y₀ * z = 0 := by
      have : y₀ * z = y₀ * g * z + y₀ * (c * z) := by rw [hg]; noncomm_ring
      rw [this, h1, hcz, mul_zero, add_zero]
    have : y₀ = 0 := Submodule.disjoint_def.mp hdY y₀ (mem_leftAnnihilator_singleton.mpr h2) hy₀
    rw [this, zero_mul]
  have hessY' : IsEssential (leftAnnihilator ({z} : Set R) ⊔ Y) := by
    refine hessY.mono (sup_le le_sup_left fun y₀ hy₀ => ?_)
    have hdec : y₀ = y₀ * c + y₀ * g := by rw [hg]; noncomm_ring
    rw [hdec]
    refine Submodule.add_mem_sup ?_ (Submodule.mem_map_of_mem hy₀)
    exact mem_leftAnnihilator_singleton.mpr (by rw [mul_assoc, hcz, mul_zero])
  -- `X = R g u` is disjoint from `Y`.
  set X : Ideal R := Ideal.span {g * (1 - z)} with hX
  have hXY : Disjoint Y X := by
    rw [Submodule.disjoint_def]
    intro y hyY hyX
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hyX
    have h1 : y + y * z = r * g := by
      rw [← hr]
      have : r * (g * (1 - z)) + r * (g * (1 - z)) * z = r * g - r * g * (z * z) := by
        noncomm_ring
      rw [this, hz, mul_zero, sub_zero]
    have h2 : y * z = 0 := by
      have := congrArg (· * c) h1
      simp only [add_mul, mul_assoc, hzc', hgc, mul_zero] at this
      rwa [hYc y hyY, zero_add] at this
    exact Submodule.disjoint_def.mp hdY' y (mem_leftAnnihilator_singleton.mpr h2) hyY
  obtain ⟨p, hYp, hXp⟩ := FIInjective.exists_mul_of_disjoint hfi hXY
    (Submodule.fg_span_singleton _)
  have hgup : g * (1 - z) * p = g * (1 - z) := hXp _ (Ideal.mem_span_singleton_self _)
  set q : R := (1 - z) * p * (1 + z) with hq
  have hgq : g * q = g := by
    have : g * q = g * (1 - z) * p * (1 + z) := by rw [hq]; noncomm_ring
    rw [this, hgup]
    have : g * (1 - z) * (1 + z) = g - g * (z * z) := by noncomm_ring
    rw [this, hz, mul_zero, sub_zero]
  refine ⟨-q, ?_⟩
  have key := eq_zero_of_isEssential hns hessY' (y := z - z * -q * z) fun x hx => by
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    have ha' : a * z = 0 := mem_leftAnnihilator_singleton.mp ha
    have hyq : y * q = y := by rw [← hYg y hy, mul_assoc, hgq]
    have hy0 : y * (1 + z) * q = 0 := by
      have : y * (1 + z) * q = y * (1 - z * z) * p * (1 + z) := by rw [hq]; noncomm_ring
      rw [this, hz, sub_zero, mul_one, hYp y hy, zero_mul]
    have hy1 : y * z * q = -y := by
      have : y * (1 + z) * q = y * q + y * z * q := by noncomm_ring
      rw [this, hyq] at hy0
      exact eq_neg_of_add_eq_zero_right hy0
    have : (a + y) * (z - z * -q * z) = a * z + a * z * q * z + (y * z + y * z * q * z) := by
      noncomm_ring
    rw [this, ha', hy1]
    noncomm_ring
  exact (sub_eq_zero.mp key)

/-- **Nilpotent elements are regular** in a left nonsingular left FI-injective ring (induction
on the nilpotency index). -/
theorem exists_regular_of_pow_eq_zero (hfi : P_108.left R) (hns : IsLeftNonsingular R) :
    ∀ (m : ℕ) (z : R), z ^ m = 0 → ∃ s : R, z = z * s * z := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro z hzm
    match m, ih, hzm with
    | 0, _, hzm =>
      refine ⟨0, ?_⟩
      rw [pow_zero] at hzm
      rw [← mul_one z, hzm]
      simp
    | 1, _, hzm => exact ⟨0, by rw [pow_one] at hzm; simp [hzm]⟩
    | k + 2, ih, hzm =>
      set w := z ^ (k + 1) with hw
      have hww : w * w = 0 := by
        rw [hw, ← pow_add]
        exact pow_eq_zero_of_le (by omega) hzm
      obtain ⟨t, ht⟩ := exists_regular_of_mul_self_eq_zero hfi hns hww
      have hfz : t * w * z = 0 := by rw [hw, mul_assoc, ← pow_succ, hzm, mul_zero]
      -- `z' = z(1 − tw)`, and `z'^(j+1) = z^(j+1)(1 − tw)`.
      have hpow : ∀ j : ℕ, (z * (1 - t * w)) ^ (j + 1) = z ^ (j + 1) * (1 - t * w) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ, ihj, pow_succ z (j + 1)]
          have : (1 - t * w) * (z * (1 - t * w)) = z * (1 - t * w) - t * w * z * (1 - t * w) := by
            noncomm_ring
          rw [mul_assoc, this, hfz, zero_mul, sub_zero, ← mul_assoc]
      have hz' : (z * (1 - t * w)) ^ (k + 1) = 0 := by
        rw [hpow k, ← hw, mul_sub, mul_one, ← mul_assoc, ← ht, sub_self]
      obtain ⟨v, hv⟩ := ih (k + 1) (by omega) _ hz'
      have hzk : z - z * (t * z ^ k) * z = z * (1 - t * w) := by
        rw [hw, pow_succ]
        noncomm_ring
      exact exists_regular_of_sub (y := t * z ^ k) (w := v) (by rw [hzk]; exact hv)

/-- Byproduct: in a semiprimitive left FI-injective ring every nilpotent element is regular. -/
theorem isRegular_of_isNilpotent (hfi : P_108.left R) (hJ : Ring.jacobson R = ⊥) {z : R}
    (hz : IsNilpotent z) : ∃ s : R, z = z * s * z := by
  obtain ⟨m, hm⟩ := hz
  exact exists_regular_of_pow_eq_zero hfi (isLeftNonsingular hfi hJ) m z hm

/-- **π-regular reduction**: if every nilpotent element is regular, a π-regular ring is
von Neumann regular. -/
theorem isVonNeumannRegular_of_forall_isNilpotent (hpi : P_46 R)
    (hnil : ∀ z : R, IsNilpotent z → ∃ s : R, z = z * s * z) : IsVonNeumannRegular R := by
  intro a
  obtain ⟨x, n, hn, hx⟩ := hpi a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set f : R := x * a ^ (k + 1) with hf
  have hfa : f * a * (1 - f) = 0 := by
    have : f * a * (1 - f) = x * a * (a ^ (k + 1) - a ^ (k + 1) * x * a ^ (k + 1)) := by
      rw [hf, mul_assoc x, ← (Commute.self_pow a (k + 1)).eq]
      noncomm_ring
    rw [this, hx, sub_self, mul_zero]
  have hpow : ∀ j : ℕ, (a * (1 - f)) ^ (j + 1) = a ^ (j + 1) * (1 - f) := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [pow_succ, ihj, pow_succ a (j + 1)]
      have : (1 - f) * (a * (1 - f)) = a * (1 - f) - f * a * (1 - f) := by noncomm_ring
      rw [mul_assoc, this, hfa, sub_zero, ← mul_assoc]
  have hnz : IsNilpotent (a * (1 - f)) := by
    refine ⟨k + 1, ?_⟩
    rw [hpow k, mul_sub, mul_one, hf, ← mul_assoc, hx, sub_self]
  obtain ⟨v, hv⟩ := hnil _ hnz
  have hz : a - a * (x * a ^ k) * a = a * (1 - f) := by
    rw [hf, pow_succ]
    noncomm_ring
  obtain ⟨y, hy⟩ := exists_regular_of_sub (x := a) (y := x * a ^ k) (w := v)
    (by rw [hz]; exact hv)
  exact ⟨y, hy⟩

/-- Left-handed form of **T_101101**. -/
theorem isVonNeumannRegular (hfi : P_108.left R) (hJ : Ring.jacobson R = ⊥) (hpi : P_46 R) :
    IsVonNeumannRegular R :=
  isVonNeumannRegular_of_forall_isNilpotent hpi fun _ hz => isRegular_of_isNilpotent hfi hJ hz

end FIPiRegular

variable {R : Type u} [Ring R]

/-- Left-handed form of **`T_101101`**: `PROP_000108 (left) ∧ PROP_000006 ∧ PROP_000046 ⟹
PROP_000014`. -/
theorem T_101101_left : P_108.left R ∧ P_6 R ∧ P_46 R → P_14 R :=
  fun ⟨hfi, hJ, hpi⟩ => FIPiRegular.isVonNeumannRegular hfi hJ hpi

/-- **`T_101101`**: `PROP_000108 (right) ∧ PROP_000006 ∧ PROP_000046 ⟹ PROP_000014`. -/
@[dart_ring_theorem]
theorem T_101101 : P_108.right R ∧ P_6 R ∧ P_46 R → P_14 R :=
  fun ⟨hfi, hJ, hpi⟩ =>
    P_14.well_defined (RingEquiv.opOp R).symm
      (P_14.symmetric (T_101101_left ⟨hfi, P_6.symmetric hJ, P_46.symmetric hpi⟩))

end DartLean
