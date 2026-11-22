module

public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Solution spaces of differential operators

Let `k` be a field with a derivation `d`, and `T = k[y; d]` (`DiffPoly d`, `y a = a y + d a`).
`T` acts on `k` by `y ↦ d` and `a ↦ (a * ·)` (`DiffPoly.ev`); write `V(x) = {f : x · f = 0}`.

* `DiffPoly.consts d`: the constants `{a : d a = 0}`, a subfield. The action is linear over it
  (`ev_const_mul`), so every `V(x)` is a vector space over the constants.
* `DiffPoly.ev_eq_sum`: `x · f = Σ_{i ≤ N} xᵢ dⁱ(f)` when `deg x ≤ N`.
* `DiffPoly.exists_ev_eq_iff`: **every finitely generated subspace of `k` over the constants is a
  solution space** `V(x)`. Induction on a spanning set, with no Wronskian: if `V(x) = S` and
  `g = x · v ≠ 0`, then `V((y − g′/g) x) = S + C v`, since the kernel of `z ↦ z′ − (g′/g) z` is
  `C g` (`sub_mul_eq_zero_iff`).
* With `τ′ = 1`, the evaluation `ε : C[X] → k`, `P ↦ P(τ)`, satisfies `d (ε P) = ε P′`
  (`d_aevalTau`); it is injective (`aevalTau_injective`, so `τ` is transcendental over the
  constants), and `yⁿ` kills `ε P` for `deg P < n` while `yⁿ · τⁿ = n!`. -/

namespace DartLean

namespace DiffPoly

universe u

variable {k : Type u} [Field k] (d : RingDerivation k)

/-! ### The action of `k[y; d]` on `k` -/

/-- Left multiplication `k →+* End(k)`. -/
noncomputable def mulLeftHom : k →+* AddMonoid.End k where
  toFun a := AddMonoid.End.mulLeft a
  map_one' := by ext f; exact one_mul f
  map_mul' a b := by ext f; exact mul_assoc a b f
  map_zero' := by ext f; exact zero_mul f
  map_add' a b := by ext f; exact add_mul a b f

@[simp] theorem mulLeftHom_apply (a f : k) : mulLeftHom a f = a * f := rfl

/-- `d` as an element of `End(k)`. -/
def dEnd : AddMonoid.End k := d.toAddMonoidHom

theorem ev_rel (a : k) : dEnd d * mulLeftHom a =
    mulLeftHom a * dEnd d + mulLeftHom (d a) := by
  ext f
  change d (a * f) = a * d f + d a * f
  rw [d.leibniz]; ring

/-- The action of `k[y; d]` on `k`: `y ↦ d`, `a ↦ (a * ·)`. -/
noncomputable def ev : DiffPoly d →+* AddMonoid.End k :=
  lift mulLeftHom (dEnd d) (ev_rel d)

@[simp] theorem ev_C (a f : k) : ev d (C d a) f = a * f := by
  rw [ev, lift_C]; rfl

@[simp] theorem ev_X (f : k) : ev d (X d) f = d f := by
  rw [ev, lift_X]; rfl

theorem ev_mul (x y : DiffPoly d) (f : k) : ev d (x * y) f = ev d x (ev d y f) := by
  rw [map_mul]; rfl

theorem ev_add (x y : DiffPoly d) (f : k) : ev d (x + y) f = ev d x f + ev d y f := by
  rw [map_add]; rfl

theorem ev_sub (x y : DiffPoly d) (f : k) : ev d (x - y) f = ev d x f - ev d y f := by
  rw [map_sub]; rfl

@[simp] theorem ev_one (f : k) : ev d 1 f = f := by
  rw [map_one]; rfl

@[simp] theorem ev_zero (f : k) : ev d 0 f = 0 := by
  rw [map_zero]; rfl

theorem induction_monomial {P : DiffPoly d → Prop} (x : DiffPoly d) (h0 : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q)) (hm : ∀ n a, P (monomial d n a)) : P x :=
  Finsupp.induction_linear (motive := P) x h0 hadd hm

@[simp] theorem ev_X_pow (n : ℕ) (f : k) : ev d (X d ^ n) f = (⇑d)^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ev_mul, ev_X, ih, Function.iterate_succ_apply]

/-! ### The constants -/

theorem map_neg' (a : k) : d (-a) = -d a := d.toAddMonoidHom.map_neg a

/-- The constants of `(k, d)`. -/
def consts : Subfield k where
  carrier := {a | d a = 0}
  zero_mem' := d.map_zero
  one_mem' := d.map_one
  add_mem' {a b} ha hb := by simp_all
  mul_mem' {a b} ha hb := by simp_all [d.leibniz]
  neg_mem' {a} ha := by simp_all [map_neg']
  inv_mem' a ha := by
    change d a = 0 at ha
    change d a⁻¹ = 0
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    have h := d.leibniz a a⁻¹
    rw [mul_inv_cancel₀ h0, d.map_one, ha, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h0

theorem mem_consts {a : k} : a ∈ consts d ↔ d a = 0 := Iff.rfl

theorem d_const_mul {c : k} (hc : d c = 0) (f : k) : d (c * f) = c * d f := by
  rw [d.leibniz, hc, zero_mul, zero_add]

theorem iterate_const_mul {c : k} (hc : d c = 0) (n : ℕ) (f : k) :
    (⇑d)^[n] (c * f) = c * (⇑d)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      d_const_mul d hc, ih]

/-- The action is linear over the constants. -/
theorem ev_const_mul (x : DiffPoly d) {c : k} (hc : d c = 0) (f : k) :
    ev d x (c * f) = c * ev d x f := by
  induction x using induction_monomial with
  | h0 => simp
  | hadd p q hp hq => rw [ev_add, ev_add, hp, hq, mul_add]
  | hm n a =>
    rw [monomial_eq, ev_mul, ev_mul, ev_C, ev_C, ev_X_pow, ev_X_pow, iterate_const_mul d hc]
    ring

/-! ### The sum formula -/

theorem ev_eq_finsuppSum (x : DiffPoly d) (f : k) :
    ev d x f = (show ℕ →₀ k from x).sum fun i a => a * (⇑d)^[i] f := by
  induction x using induction_monomial with
  | h0 => simp; rfl
  | hadd p q hp hq =>
    rw [ev_add, hp, hq]
    exact (Finsupp.sum_add_index' (h := fun i a => a * (⇑d)^[i] f) (by simp)
      (by intros; ring)).symm
  | hm n a =>
    rw [show ev d (monomial d n a) f = a * (⇑d)^[n] f by rw [monomial_eq, ev_mul, ev_C, ev_X_pow]]
    exact (Finsupp.sum_single_index (h := fun i a => a * (⇑d)^[i] f) (by simp)).symm

/-- `x · f = Σ_{i ≤ N} xᵢ dⁱ(f)` for `deg x ≤ N`. -/
theorem ev_eq_sum {x : DiffPoly d} {N : ℕ} (hx : DegLe d x N) (f : k) :
    ev d x f = ∑ i ∈ Finset.range (N + 1), coeff d x i * (⇑d)^[i] f := by
  classical
  rw [ev_eq_finsuppSum]
  refine Finsupp.sum_of_support_subset _ (fun i hi => ?_) _ (by simp)
  rw [Finset.mem_range]
  by_contra h
  exact (Finsupp.mem_support_iff.mp hi) (degLe_iff.mp hx i (by omega))

/-! ### Kernel of a first-order operator -/

theorem d_inv (g : k) : d g⁻¹ = -(d g * g⁻¹ ^ 2) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have h := d.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, d.map_one] at h
  have : g * d g⁻¹ = -(d g * g⁻¹) := by linear_combination -h
  calc d g⁻¹ = g⁻¹ * (g * d g⁻¹) := by field_simp
    _ = _ := by rw [this]; ring

/-- For `g ≠ 0`, the kernel of `z ↦ z′ − (g′/g) z` is `C g`. -/
theorem sub_mul_eq_zero_iff {g : k} (hg : g ≠ 0) (z : k) :
    d z - d g / g * z = 0 ↔ ∃ c : k, d c = 0 ∧ z = c * g := by
  constructor
  · intro h
    refine ⟨z * g⁻¹, ?_, by field_simp⟩
    rw [d.leibniz, d_inv]
    have hz : d z = d g / g * z := sub_eq_zero.mp h
    rw [hz]; field_simp; ring
  · rintro ⟨c, hc, rfl⟩
    rw [d.leibniz, hc]; field_simp; ring

/-! ### Finitely generated subspaces are solution spaces -/

theorem ev_mem_iff_of_eq {x : DiffPoly d} {S : Submodule (consts d) k}
    (hx : ∀ f, ev d x f = 0 ↔ f ∈ S) {v : k} (hv : ev d x v ≠ 0) (f : k) :
    ev d ((X d - C d (d (ev d x v) / ev d x v)) * x) f = 0 ↔
      f ∈ (consts d ∙ v) ⊔ S := by
  set g := ev d x v
  rw [ev_mul, ev_sub, ev_X, ev_C, sub_mul_eq_zero_iff d hv,
    Submodule.mem_sup]
  constructor
  · rintro ⟨c, hc, he⟩
    have hS : f - c * v ∈ S := by
      rw [← hx, map_sub (ev d x), ev_const_mul d x hc, he, sub_self]
    exact ⟨(⟨c, (mem_consts d).mpr hc⟩ : consts d) • v,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
      f - c * v, hS, by rw [Algebra.smul_def]; change c * v + (f - c * v) = f; ring⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c, c.property, ?_⟩
    rw [map_add (ev d x), (hx z).mpr hz, add_zero, Algebra.smul_def]
    exact ev_const_mul d x c.property v

/-- **Every finitely generated subspace of `k` over the constants is a solution space.** -/
theorem exists_ev_eq_iff (S : Submodule (consts d) k) (hS : S.FG) :
    ∃ x : DiffPoly d, ∀ f, ev d x f = 0 ↔ f ∈ S := by
  classical
  obtain ⟨s, rfl⟩ := hS
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun f => by simp⟩
  | insert v s _ ih =>
    obtain ⟨x, hx⟩ := ih
    rw [Finset.coe_insert, Submodule.span_insert]
    by_cases hv : ev d x v = 0
    · have : v ∈ Submodule.span (consts d) (s : Set k) := (hx v).mp hv
      rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr this)]
      exact ⟨x, hx⟩
    · exact ⟨_, ev_mem_iff_of_eq d hx hv⟩

/-! ### Polynomials in an antiderivative of `1` -/

/-- `d` as a Mathlib derivation over the constants. -/
noncomputable def toDerivation : Derivation (consts d) k k where
  toFun := d
  map_add' := d.map_add
  map_smul' c f := by
    simp only [Algebra.smul_def, RingHom.id_apply]
    exact d_const_mul d c.property f
  map_one_eq_zero' := d.map_one
  leibniz' a b := by
    change d (a * b) = a * d b + b * d a
    rw [d.leibniz]; ring

variable {d} {τ : k} (hτ : d τ = 1)
include hτ

open Polynomial

theorem d_aevalTau (P : (consts d)[X]) : d (aeval τ P) = aeval τ (derivative P) := by
  have h1 : toDerivation d (aeval τ P) = d (aeval τ P) := rfl
  have h2 : toDerivation d τ = d τ := rfl
  rw [← h1, (toDerivation d).map_aeval, h2, hτ, smul_eq_mul, mul_one]

theorem iterate_d_aevalTau (n : ℕ) (P : (consts d)[X]) :
    (⇑d)^[n] (aeval τ P) = aeval τ ((⇑derivative)^[n] P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, d_aevalTau hτ, ih]

theorem ev_X_pow_aevalTau_eq_zero {n : ℕ} {P : (consts d)[X]} (hP : P ∈ degreeLT (consts d) n) :
    ev d (X d ^ n) (aeval τ P) = 0 := by
  rw [ev_X_pow, iterate_d_aevalTau hτ]
  rcases eq_or_ne P 0 with rfl | h0
  · simp
  rw [mem_degreeLT, degree_eq_natDegree h0, Nat.cast_lt] at hP
  rw [iterate_derivative_eq_zero hP, map_zero]

theorem ev_X_pow_aevalTau_X_pow (n : ℕ) :
    ev d (X d ^ n) (aeval τ (Polynomial.X ^ n : (consts d)[X])) = (n.factorial : k) := by
  rw [ev_X_pow, iterate_d_aevalTau hτ, iterate_derivative_X_pow_eq_smul, Nat.sub_self, pow_zero,
    Nat.descFactorial_self]
  simp only [map_smul, map_one]
  rw [Algebra.smul_def, mul_one, map_natCast]

variable [CharZero k]

theorem aevalTau_injective : Function.Injective (aeval τ : (consts d)[X] → k) := by
  rw [injective_iff_map_eq_zero]
  suffices ∀ n, ∀ P : (consts d)[X], P.natDegree ≤ n → aeval τ P = 0 → P = 0 from
    fun P => this _ P le_rfl
  intro n
  induction n with
  | zero =>
    intro P hP h0
    rw [eq_C_of_natDegree_le_zero hP, aeval_C] at h0
    rw [eq_C_of_natDegree_le_zero hP]
    rw [show P.coeff 0 = 0 from Subtype.ext h0, map_zero]
  | succ n ih =>
    intro P hP h0
    have hd : derivative P = 0 := ih _ (by
      have := natDegree_derivative_le P; omega) (by rw [← d_aevalTau hτ, h0, d.map_zero])
    have h0' := derivative_eq_zero.mp hd
    exact ih P (by omega) h0

end DiffPoly

end DartLean
