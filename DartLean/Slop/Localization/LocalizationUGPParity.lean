module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # A local ring with a non-UGP localization

`R₀ = ℚ[x, u, v] ⧸ (x u)` (two planes `u = 0`, `x = 0` glued along the line `x = u = 0`),
`R = (R₀)_{(x,u,v)}` — **local**, hence UGP — and `T = R[1/s]`, `s = x² − v² + u`.

* `T x = T x(x − v)`: `x s = x(x − v)(x + v)` because `x u = 0`.
* No unit `U` of `T` has `x = U x(x − v)`.  On the first component (`u = 0`, localized along the
  line) cancelling `x` gives `U (x − v) = 1`, so `U` restricts to `−1/v` on the line: `v`-adic
  order `−1`, **odd**.  On the second component (`x = 0`, inverting `u − v²` and everything off the
  origin) a unit is `(h/g)(u − v²)ʲ` with `h(0,0), g(0,0) ≠ 0` (`u − v²` is prime), which
  restricts to the line with **even** order `2j`.  Both restrictions are the same map
  `T → ℚ(v)`.

This is the witness for `not_MP_9_P_157`, formalized with the parity comparison done through `natTrailingDegree`.
-/

noncomputable section

namespace DartLean

namespace LocUGPParity

open Polynomial

/-! ### A commutative local ring is UGP -/

theorem P_157_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A] : P_157.left A := by
  intro a b hab
  have ha : a ∈ {x : A | ∃ r : A, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : A | ∃ r : A, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  by_cases hcu : IsUnit c
  · exact ⟨c, hcu, hc⟩
  · -- `c ∈ 𝔪`, so `1 - d c` is a unit and `(1 - d c) b = 0`.
    have h1 : IsUnit (1 - d * c) := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (d * c) with h | h
      · exact absurd (isUnit_of_mul_isUnit_right h) hcu
      · exact h
    have hb0 : b = 0 := by
      have : (1 - d * c) * b = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hc, ← hd, sub_self]
      exact (h1.mul_right_eq_zero).mp this
    exact ⟨1, isUnit_one, by rw [hc, hb0, mul_zero, mul_zero]⟩

/-! ### The rings -/

/-- `ℚ[x, u, v]`, with `x = X 0`, `u = X 1`, `v = X 2`. -/
abbrev P3 : Type := MvPolynomial (Fin 3) ℚ

/-- `R₀ = ℚ[x, u, v] ⧸ (x u)`: two planes glued along the line `x = u = 0`. -/
abbrev R₀ : Type := P3 ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : P3)}

/-- Evaluation at the origin. -/
def e0 : R₀ →+* ℚ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval 0) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp)

/-- The origin `𝔪 = (x, u, v)`. -/
def 𝔪 : Ideal R₀ := RingHom.ker e0

instance : 𝔪.IsPrime := RingHom.ker_isPrime e0

/-- `R = R₀_𝔪`, a local ring, hence UGP. -/
def R : Type := Localization.AtPrime 𝔪

instance : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime 𝔪))
instance : Algebra R₀ R := inferInstanceAs (Algebra R₀ (Localization.AtPrime 𝔪))
instance : IsLocalization.AtPrime R 𝔪 := inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime 𝔪) 𝔪)
instance : IsLocalRing R := inferInstanceAs (IsLocalRing (Localization.AtPrime 𝔪))

theorem P_157_left_R : P_157.left R := by
  have h := P_157_of_isLocalRing (A := R)
  exact h

/-- Generators of `R₀`. -/
def xb : R₀ := Ideal.Quotient.mk _ (MvPolynomial.X 0)
def ub : R₀ := Ideal.Quotient.mk _ (MvPolynomial.X 1)
def vb : R₀ := Ideal.Quotient.mk _ (MvPolynomial.X 2)

theorem xb_mul_ub : xb * ub = 0 := by
  rw [xb, ub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- `s₀ = x² − v² + u`. -/
def s₀ : R₀ := xb ^ 2 - vb ^ 2 + ub

/-- `s = s₀ / 1 ∈ R`. -/
def s : R := algebraMap R₀ R s₀

/-- `T = R[1/s]`. -/
abbrev T : Type := Localization.Away s

/-- `ι : R₀ → T`. -/
def ι : R₀ →+* T := (algebraMap R T).comp (algebraMap R₀ R)

theorem ι_s₀_isUnit : IsUnit (ι s₀) := IsLocalization.Away.algebraMap_isUnit s

/-! ### The two components and the common line -/

/-- `ℚ[v][X]`; the outer variable is `x` (first component) or `u` (second component). -/
abbrev Q : Type := Polynomial (Polynomial ℚ)

/-- The inner variable `v`. -/
abbrev V : Q := C X

/-- `u = x = 0`, `v = 0`: evaluation at the origin of `Q`. -/
def eval00 : Q →+* ℚ := (evalRingHom 0).comp (evalRingHom 0)

/-- Restriction to the first component `u = 0`: `x ↦ X`, `u ↦ 0`, `v ↦ V`. -/
def φ1 : R₀ →+* Q :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (C.comp C) ![X, 0, V]) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp)

/-- Restriction to the second component `x = 0`: `x ↦ 0`, `u ↦ X`, `v ↦ V`. -/
def φ2 : R₀ →+* Q :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (C.comp C) ![0, X, V]) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp)

theorem R₀_ext {B : Type*} [CommRing B] {f g : R₀ →+* B} (hC : ∀ q : ℚ, f (Ideal.Quotient.mk _ (MvPolynomial.C q)) =
    g (Ideal.Quotient.mk _ (MvPolynomial.C q)))
    (hX : ∀ i, f (Ideal.Quotient.mk _ (MvPolynomial.X i)) = g (Ideal.Quotient.mk _ (MvPolynomial.X i))) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hC
  · exact hX

theorem eval00_φ1 : eval00.comp φ1 = e0 := R₀_ext (fun q => by simp [eval00, φ1, e0])
  (fun i => by fin_cases i <;> simp [eval00, φ1, e0])

theorem eval00_φ2 : eval00.comp φ2 = e0 := R₀_ext (fun q => by simp [eval00, φ2, e0])
  (fun i => by fin_cases i <;> simp [eval00, φ2, e0])

theorem ne_mem_𝔪 {y : R₀} (hy : y ∈ 𝔪.primeCompl) : e0 y ≠ 0 := hy

/-- The line `x = 0` in the first component. -/
def 𝔭 : Ideal Q := Ideal.span {X}

instance : 𝔭.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

theorem mem_𝔭 {f : Q} : f ∈ 𝔭 ↔ eval 0 f = 0 := by
  rw [𝔭, Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]

/-- The first component, localized along the line. -/
def B1 : Type := Localization.AtPrime 𝔭

instance : CommRing B1 := inferInstanceAs (CommRing (Localization.AtPrime 𝔭))
instance : Algebra Q B1 := inferInstanceAs (Algebra Q (Localization.AtPrime 𝔭))
instance : IsLocalization.AtPrime B1 𝔭 := inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime 𝔭) 𝔭)
instance : IsDomain B1 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors B1 (Ideal.primeCompl_le_nonZeroDivisors 𝔭)

theorem φ1_notMem {y : R₀} (hy : e0 y ≠ 0) : φ1 y ∈ 𝔭.primeCompl := by
  intro h
  apply hy
  have := congrArg (fun f => f y) eval00_φ1
  simp only [eval00, RingHom.comp_apply, coe_evalRingHom] at this
  rw [← this, mem_𝔭.mp h, eval_zero]

/-- `R → B1`. -/
def pi1R : R →+* B1 :=
  IsLocalization.lift (M := 𝔪.primeCompl) (g := (algebraMap Q B1).comp φ1)
    (fun y => IsLocalization.map_units B1 (⟨φ1 y, φ1_notMem y.property⟩ : 𝔭.primeCompl))

theorem φ1_s₀ : φ1 s₀ = X ^ 2 - V ^ 2 := by
  simp [φ1, s₀, xb, ub, vb]

theorem pi1R_s_isUnit : IsUnit (pi1R s) := by
  rw [s, pi1R, IsLocalization.lift_eq, RingHom.comp_apply, φ1_s₀]
  refine IsLocalization.map_units B1 (⟨X ^ 2 - V ^ 2, fun h => ?_⟩ : 𝔭.primeCompl)
  rw [SetLike.mem_coe, mem_𝔭] at h
  simp [V] at h

/-- `T → B1`. -/
def pi1 : T →+* B1 := IsLocalization.Away.lift s pi1R_s_isUnit

/-- `u − v²`. -/
def p : Q := X - V ^ 2

/-- Denominators of the second component: `g · pᵏ` with `g(0, 0) ≠ 0`. -/
def M2 : Submonoid Q where
  carrier := {m | ∃ (g : Q) (k : ℕ), eval00 g ≠ 0 ∧ m = g * p ^ k}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨g, k, hg, rfl⟩ ⟨g', k', hg', rfl⟩
    exact ⟨g * g', k + k', by rw [map_mul]; exact mul_ne_zero hg hg', by ring⟩

/-- The second component, with `u − v²` and everything off the origin inverted. -/
def A2 : Type := Localization M2

instance : CommRing A2 := inferInstanceAs (CommRing (Localization M2))
instance : Algebra Q A2 := inferInstanceAs (Algebra Q (Localization M2))
instance : IsLocalization M2 A2 := inferInstanceAs (IsLocalization M2 (Localization M2))

/-- `R → A2`. -/
def pi2R : R →+* A2 :=
  IsLocalization.lift (M := 𝔪.primeCompl) (g := (algebraMap Q A2).comp φ2)
    (fun y => IsLocalization.map_units A2 (⟨φ2 y, φ2 y, 0, by
      rw [← RingHom.comp_apply, eval00_φ2]; exact y.property, by simp⟩ : M2))

theorem φ2_s₀ : φ2 s₀ = p := by
  simp [φ2, s₀, xb, ub, vb, p]
  ring

theorem pi2R_s_isUnit : IsUnit (pi2R s) := by
  rw [s, pi2R, IsLocalization.lift_eq, RingHom.comp_apply, φ2_s₀]
  exact IsLocalization.map_units A2 (⟨p, 1, 1, by simp, by simp⟩ : M2)

/-- `T → A2`. -/
def pi2 : T →+* A2 := IsLocalization.Away.lift s pi2R_s_isUnit

/-- `ℚ(v)`, the function field of the common line. -/
abbrev L : Type := FractionRing (Polynomial ℚ)

/-- Restriction to the line: `Q → ℚ[v] → ℚ(v)` (outer variable `↦ 0`). -/
def r0 : Q →+* L := (algebraMap (Polynomial ℚ) L).comp (evalRingHom 0)

theorem r0_ne_zero {f : Q} (hf : eval 0 f ≠ 0) : r0 f ≠ 0 := by
  rw [r0, RingHom.comp_apply, coe_evalRingHom]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf

/-- `B1 → ℚ(v)`. -/
def res1 : B1 →+* L :=
  IsLocalization.lift (M := 𝔭.primeCompl) (g := r0)
    (fun y => isUnit_iff_ne_zero.mpr (r0_ne_zero fun h => y.property (mem_𝔭.mpr h)))

theorem eval_p : eval 0 p = -(Polynomial.X ^ 2) := by simp [p, V]

/-- `A2 → ℚ(v)`. -/
def res2 : A2 →+* L :=
  IsLocalization.lift (M := M2) (g := r0) (by
    rintro ⟨_, g, k, hg, rfl⟩
    refine isUnit_iff_ne_zero.mpr (r0_ne_zero ?_)
    rw [eval_mul, eval_pow, eval_p]
    refine mul_ne_zero (fun h => hg ?_) (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)))
    simp only [eval00, RingHom.comp_apply, coe_evalRingHom]
    rw [h, eval_zero])

/-! ### The two components agree on the line -/

theorem r0_φ1_eq_r0_φ2 : r0.comp φ1 = r0.comp φ2 := R₀_ext (fun q => by simp [r0, φ1, φ2])
  (fun i => by fin_cases i <;> simp [r0, φ1, φ2, V])

theorem pi1_ι (z : R₀) : pi1 (ι z) = algebraMap Q B1 (φ1 z) := by
  rw [ι, RingHom.comp_apply, pi1, IsLocalization.Away.lift_eq, pi1R, IsLocalization.lift_eq,
    RingHom.comp_apply]

theorem pi2_ι (z : R₀) : pi2 (ι z) = algebraMap Q A2 (φ2 z) := by
  rw [ι, RingHom.comp_apply, pi2, IsLocalization.Away.lift_eq, pi2R, IsLocalization.lift_eq,
    RingHom.comp_apply]

theorem res1_alg (q : Q) : res1 (algebraMap Q B1 q) = r0 q := IsLocalization.lift_eq _ _

theorem res2_alg (q : Q) : res2 (algebraMap Q A2 q) = r0 q := IsLocalization.lift_eq _ _

/-- Both restrictions `T → ℚ(v)` to the line `x = u = 0` agree. -/
theorem res_agree : res1.comp pi1 = res2.comp pi2 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply IsLocalization.ringHom_ext 𝔪.primeCompl
  refine RingHom.ext fun z => ?_
  have h := congrArg (fun F => F z) r0_φ1_eq_r0_φ2
  simp only [RingHom.comp_apply] at h ⊢
  have e1 := pi1_ι z
  have e2 := pi2_ι z
  simp only [ι, RingHom.comp_apply] at e1 e2
  rw [e1, e2, res1_alg, res2_alg, h]

/-! ### Units of the second component: `(local unit) · (u − v²)ʲ` -/

theorem p_eq : p = X - C (Polynomial.X ^ 2) := by rw [p, V, C_pow]

theorem p_prime : Prime p := p_eq ▸ prime_X_sub_C _

/-- If `f f' = G pᴷ` with `G(0, 0) ≠ 0`, then `f = h pʲ` with `h(0, 0) ≠ 0`. -/
theorem factor {K : ℕ} : ∀ {f f' G : Q}, eval00 G ≠ 0 → f * f' = G * p ^ K →
    ∃ (h : Q) (j : ℕ), eval00 h ≠ 0 ∧ f = h * p ^ j := by
  induction K with
  | zero =>
    intro f f' G hG hff
    refine ⟨f, 0, fun h0 => hG ?_, by simp⟩
    rw [pow_zero, mul_one] at hff
    rw [← hff, map_mul, h0, zero_mul]
  | succ K ih =>
    intro f f' G hG hff
    have hp0 : p ≠ 0 := p_prime.ne_zero
    have hdvd : p ∣ f * f' := ⟨G * p ^ K, by rw [hff]; ring⟩
    rcases p_prime.dvd_or_dvd hdvd with ⟨f1, rfl⟩ | ⟨f1, rfl⟩
    · have : f1 * f' = G * p ^ K := by
        apply mul_left_cancel₀ hp0
        linear_combination hff
      obtain ⟨h, j, hh, rfl⟩ := ih hG this
      exact ⟨h, j + 1, hh, by ring⟩
    · have : f * f1 = G * p ^ K := by
        apply mul_left_cancel₀ hp0
        linear_combination hff
      exact ih hG this

theorem M2_le : M2 ≤ nonZeroDivisors Q := by
  rintro _ ⟨g, k, hg, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (fun h => hg (by rw [h, map_zero]))
    (pow_ne_zero _ p_prime.ne_zero))

theorem unit_A2 {Y : A2} (hY : IsUnit Y) : ∃ (h g : Q) (j k : ℕ), eval00 h ≠ 0 ∧ eval00 g ≠ 0 ∧
    r0 (g * p ^ k) * res2 Y = r0 (h * p ^ j) := by
  obtain ⟨⟨f, m⟩, rfl⟩ := IsLocalization.mk'_surjective M2 Y
  obtain ⟨Z, hZ⟩ := hY.exists_right_inv
  obtain ⟨⟨f', m'⟩, rfl⟩ := IsLocalization.mk'_surjective M2 Z
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul] at hZ
  have hff : f * f' = (m * m' : M2) := IsLocalization.injective A2 M2_le hZ
  obtain ⟨G, K, hG, hGK⟩ := (m * m').property
  obtain ⟨h, j, hh, rfl⟩ := factor hG (hff.trans hGK)
  obtain ⟨g, k, hg, hm⟩ := m.property
  refine ⟨h, g, j, k, hh, hg, ?_⟩
  dsimp only
  rw [← hm]
  exact ((IsLocalization.lift_mk'_spec _ _ _ _).mp rfl).symm

theorem ntd_pow {q : Polynomial ℚ} (hq : q ≠ 0) (n : ℕ) :
    (q ^ n).natTrailingDegree = n * q.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, natTrailingDegree_mul (pow_ne_zero _ hq) hq, ih]; ring

/-! ### `T` is not UGP -/

theorem xb_s₀ : xb * s₀ = xb * (xb - vb) * (xb + vb) := by
  rw [s₀]; linear_combination xb_mul_ub

theorem φ1_xb : φ1 xb = X := by simp [φ1, xb]
theorem φ1_vb : φ1 vb = V := by simp [φ1, vb]

theorem r0_X : r0 X = 0 := by simp [r0]

/-- **`T = R[1/s]` is not UGP**: `T x = T x(x − v)`, but `x ≠ U x(x − v)` for every unit `U`
(parity of the `v`-adic order of `U` restricted to the line `x = u = 0`). -/
theorem not_P_157_left_T : ¬ P_157.left T := by
  intro hT
  obtain ⟨w, hw⟩ := ι_s₀_isUnit.exists_left_inv
  have key : ι xb * ι s₀ = ι xb * (ι xb - ι vb) * (ι xb + ι vb) := by
    rw [← map_mul, xb_s₀]; simp only [map_mul, map_sub, map_add]
  have hsets : {z : T | ∃ r : T, z = r * ι xb} =
      {z : T | ∃ r : T, z = r * (ι xb * (ι xb - ι vb))} := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * (w * (ι xb + ι vb)), by linear_combination (-(r * ι xb)) * hw + (r * w) * key⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * (ι xb - ι vb), by ring⟩
  obtain ⟨U, hU, hUab⟩ := hT _ _ hsets
  -- First component: `U (x − v) = 1` after cancelling `x` in the domain `B1`.
  have hX : algebraMap Q B1 X ≠ 0 := fun h => X_ne_zero
    (IsLocalization.injective B1 (Ideal.primeCompl_le_nonZeroDivisors 𝔭) (h.trans (map_zero _).symm))
  have e1 : pi1 U * (algebraMap Q B1 X - algebraMap Q B1 V) = 1 := by
    have h := congrArg pi1 hUab
    rw [map_mul, map_mul, map_sub, pi1_ι, pi1_ι, φ1_xb, φ1_vb] at h
    apply mul_left_cancel₀ hX
    linear_combination -h
  have e1' : res1 (pi1 U) * -(r0 V) = 1 := by
    have h := congrArg res1 e1
    rwa [map_mul, map_sub, res1_alg, res1_alg, r0_X, zero_sub, map_one] at h
  -- Second component: `U = (unit) · pʲ`.
  obtain ⟨h, g, j, k, hh, hg, e2⟩ := unit_A2 (hU.map pi2)
  have hag : res1 (pi1 U) = res2 (pi2 U) := congrArg (fun F => F U) res_agree
  have e3 : r0 (g * p ^ k) = r0 (h * p ^ j * -V) := by
    rw [map_mul r0 (h * p ^ j), ← e2, map_neg, ← hag]
    linear_combination (-(r0 (g * p ^ k))) * e1'
  have e4 : eval 0 (g * p ^ k) = eval 0 (h * p ^ j * -V) :=
    IsFractionRing.injective (Polynomial ℚ) L e3
  simp only [eval_mul, eval_pow, eval_neg, eval_p, V, eval_C] at e4
  -- Compare `v`-adic orders: `2k = 2j + 1`.
  have hg0 : eval 0 g ≠ 0 := fun h0 => hg (by simp [eval00, h0])
  have hh0 : eval 0 h ≠ 0 := fun h0 => hh (by simp [eval00, h0])
  have hgt : (eval 0 g).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [coeff_zero_eq_eval_zero]; simpa [eval00] using hg))
  have hht : (eval 0 h).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [coeff_zero_eq_eval_zero]; simpa [eval00] using hh))
  have hX2 : (-(Polynomial.X ^ 2 : Polynomial ℚ)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)
  have hX2t : (-(Polynomial.X ^ 2 : Polynomial ℚ)).natTrailingDegree = 2 := by
    rw [natTrailingDegree_neg, natTrailingDegree_X_pow]
  have := congrArg natTrailingDegree e4
  rw [natTrailingDegree_mul hg0 (pow_ne_zero _ hX2), natTrailingDegree_mul
    (mul_ne_zero hh0 (pow_ne_zero _ hX2)) (neg_ne_zero.mpr X_ne_zero),
    natTrailingDegree_mul hh0 (pow_ne_zero _ hX2), ntd_pow hX2, ntd_pow hX2, hgt, hht, hX2t,
    natTrailingDegree_neg, natTrailingDegree_X] at this
  omega

instance : Nontrivial T := pi1.domain_nontrivial

theorem localizationOf : LocalizationOf T R := ⟨Submonoid.powers s, ⟨RingEquiv.refl _⟩⟩

end LocUGPParity

end DartLean
