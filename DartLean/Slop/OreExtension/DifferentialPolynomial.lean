module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u v

namespace DartLean

/-! # Differential polynomial rings `k[x; d]`

For a ring `k` (**not** assumed commutative) and a derivation `d : k → k`, the *differential
polynomial ring* `k[x; d]` is the free left `k`-module on `1, x, x², …` with the multiplication
forced by

  `x * a = a * x + d a`  for `a ∈ k`.

This is the `σ = id` case of the Ore extension `k[x; σ, d]`.  Mathlib has
`SkewPolynomial R = SkewMonoidAlgebra R (Multiplicative ℕ)`, which is the *other* degenerate case
`d = 0`, i.e. the twist-only extension `k[x; σ]`; the construction with a derivation is carried out here directly.

## Construction

Writing out the product of two polynomials in the `x`-basis introduces binomial coefficients
(`xⁿ a = Σᵢ (n choose i) dⁿ⁻ⁱ(a) xⁱ`), and proving associativity of that formula directly is
painful.  Instead the multiplication is *defined* as an action, so that associativity becomes a
statement about composition of operators, which is associative for free:

* `lmul a` is left multiplication by `a : k` on `ℕ →₀ k` (i.e. `a • ·`);
* `shift` sends `single n a` to `single (n+1) a`;
* `coeffDeriv d` applies `d` to every coefficient;
* `Xop d = shift + coeffDeriv d` is "left multiplication by `x`" — indeed
  `x * (b xⁿ) = (x b) xⁿ = (b x + d b) xⁿ = b xⁿ⁺¹ + (d b) xⁿ`;
* `act d : (ℕ →₀ k) →+ AddMonoid.End (ℕ →₀ k)` sends `f` to "left multiplication by `f`",
  namely `Σ_n lmul (f n) * (Xop d) ^ n`, and the product is `f * g := act d f g`.

The single computation that carries the whole file is `Xop_mul_lmul`:

  `Xop d * lmul a = lmul a * Xop d + lmul (d a)`,

which is the Leibniz rule.  From it one gets `act_lmul` and `act_Xop`, hence
`act (f * g) = act f * act g` (`act_act`), hence associativity.

## Generality

Only the derivation case is built, because that is what DaRT's `RING_000028` asks for.  The
argument does generalize: for a twist `σ` one replaces `shift` by `single n a ↦ single (n+1) (σ a)`
and the key lemma becomes `Xop * lmul a = lmul (σ a) * Xop + lmul (d a)` (with `d` a
`σ`-derivation), after which `act_lmul`/`act_Xop`/`act_act` go through verbatim.  Nothing below
uses `σ = id` other than through `Xop_mul_lmul`.
-/

/-! ## Derivations of a possibly noncommutative ring -/

/-- A **derivation** of a ring `k`, not assumed commutative: an additive map satisfying the
Leibniz rule `d (a * b) = d a * b + a * d b`.

Mathlib's `Derivation R A M` requires `A` to be a commutative (semi)ring, so it cannot be used
for the coefficient rings of `RING_000028`, which are simple but rarely commutative. -/
structure RingDerivation (k : Type u) [Ring k] where
  /-- The underlying function. -/
  toFun : k → k
  /-- A derivation is additive. -/
  map_add' : ∀ a b : k, toFun (a + b) = toFun a + toFun b
  /-- The Leibniz rule. -/
  leibniz' : ∀ a b : k, toFun (a * b) = toFun a * b + a * toFun b

namespace RingDerivation

variable {k : Type u} [Ring k]

instance instFunLike : FunLike (RingDerivation k) k k where
  coe := RingDerivation.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : k → k) (h₁ h₂) : ⇑(RingDerivation.mk f h₁ h₂) = f := rfl

@[ext] theorem ext {d₁ d₂ : RingDerivation k} (h : ∀ a, d₁ a = d₂ a) : d₁ = d₂ :=
  DFunLike.ext _ _ h

@[simp] theorem map_add (d : RingDerivation k) (a b : k) : d (a + b) = d a + d b := d.map_add' a b

theorem leibniz (d : RingDerivation k) (a b : k) : d (a * b) = d a * b + a * d b := d.leibniz' a b

@[simp] theorem map_zero (d : RingDerivation k) : d 0 = 0 := by
  have h : d 0 + d 0 = d 0 := by
    have h0 := (d.map_add' 0 0).symm
    rwa [add_zero] at h0
  exact add_eq_left.mp h

@[simp] theorem map_one (d : RingDerivation k) : d 1 = 0 := by
  have h : d 1 + d 1 = d 1 := by
    have h1 := (d.leibniz 1 1).symm
    rwa [mul_one, one_mul, mul_one] at h1
  exact add_eq_left.mp h

/-- A derivation as an additive monoid homomorphism. -/
def toAddMonoidHom (d : RingDerivation k) : k →+ k := AddMonoidHom.mk' d d.map_add'

@[simp] theorem coe_toAddMonoidHom (d : RingDerivation k) : ⇑d.toAddMonoidHom = ⇑d := rfl

/-- `d` is an **inner** derivation if it is `a ↦ c * a - a * c` for a fixed `c`. -/
def IsInner (d : RingDerivation k) : Prop := ∃ c : k, ∀ a, d a = c * a - a * c

/-- The inner derivation attached to `c : k`. -/
def inner (c : k) : RingDerivation k where
  toFun a := c * a - a * c
  map_add' a b := by noncomm_ring
  leibniz' a b := by noncomm_ring

theorem isInner_inner (c : k) : (inner c).IsInner := ⟨c, fun _ => rfl⟩

/-- Over a commutative ring every inner derivation vanishes. -/
theorem IsInner.eq_zero {k : Type u} [CommRing k] {d : RingDerivation k} (h : d.IsInner) (a : k) :
    d a = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_comm, sub_self]

/-- Over a commutative ring, a derivation that is nonzero somewhere is not inner. -/
theorem not_isInner_of_apply_ne_zero {k : Type u} [CommRing k] {d : RingDerivation k} {a : k}
    (h : d a ≠ 0) : ¬ d.IsInner := fun hi => h (hi.eq_zero a)

/-- Transport a derivation along a ring isomorphism. -/
def congr {k : Type u} {k' : Type v} [Ring k] [Ring k'] (e : k ≃+* k') (d : RingDerivation k) :
    RingDerivation k' where
  toFun a := e (d (e.symm a))
  map_add' a b := by simp
  leibniz' a b := by
    rw [map_mul, d.leibniz, _root_.map_add, _root_.map_mul, _root_.map_mul,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

@[simp] theorem congr_apply {k : Type u} {k' : Type v} [Ring k] [Ring k'] (e : k ≃+* k')
    (d : RingDerivation k) (a : k') : d.congr e a = e (d (e.symm a)) := rfl

/-- A Mathlib `Derivation` of a commutative ring into itself, as a `RingDerivation`. -/
def ofDerivation {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : RingDerivation A where
  toFun := D
  map_add' := _root_.map_add D
  leibniz' a b := by
    rw [D.leibniz]
    simp [smul_eq_mul, mul_comm, add_comm]

@[simp] theorem ofDerivation_apply {R : Type v} {A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (a : A) : ofDerivation D a = D a := rfl

end RingDerivation

/-! ## The operators making up the multiplication -/

namespace DiffPoly

variable {k : Type u} [Ring k]

theorem end_mul_apply (f g : AddMonoid.End (ℕ →₀ k)) (p : ℕ →₀ k) : (f * g) p = f (g p) := rfl

theorem end_add_apply (f g : AddMonoid.End (ℕ →₀ k)) (p : ℕ →₀ k) : (f + g) p = f p + g p := rfl

/-- Left multiplication by `a : k` on `ℕ →₀ k`. -/
noncomputable def lmul (a : k) : AddMonoid.End (ℕ →₀ k) := Module.toAddMonoidEnd k (ℕ →₀ k) a

theorem lmul_apply (a : k) (p : ℕ →₀ k) : lmul a p = a • p := rfl

@[simp] theorem lmul_single (a : k) (n : ℕ) (b : k) :
    lmul a (Finsupp.single n b) = Finsupp.single n (a * b) := by
  rw [lmul_apply, Finsupp.smul_single, smul_eq_mul]

theorem lmul_mul (a b : k) : lmul (a * b) = lmul a * lmul b :=
  map_mul (Module.toAddMonoidEnd k (ℕ →₀ k)) a b

@[simp] theorem lmul_one : lmul (1 : k) = 1 := map_one (Module.toAddMonoidEnd k (ℕ →₀ k))

theorem lmul_add (a b : k) : lmul (a + b) = lmul a + lmul b :=
  map_add (Module.toAddMonoidEnd k (ℕ →₀ k)) a b

/-- The shift `single n a ↦ single (n+1) a`, i.e. multiplication by `x` in the twist-free part. -/
noncomputable def shift : AddMonoid.End (ℕ →₀ k) := Finsupp.mapDomain.addMonoidHom Nat.succ

@[simp] theorem shift_single (n : ℕ) (a : k) :
    (shift : AddMonoid.End (ℕ →₀ k)) (Finsupp.single n a) = Finsupp.single (n + 1) a :=
  Finsupp.mapDomain_single

/-- Apply the derivation to every coefficient. -/
noncomputable def coeffDeriv (d : RingDerivation k) : AddMonoid.End (ℕ →₀ k) :=
  Finsupp.mapRange.addMonoidHom d.toAddMonoidHom

@[simp] theorem coeffDeriv_single (d : RingDerivation k) (n : ℕ) (a : k) :
    coeffDeriv d (Finsupp.single n a) = Finsupp.single n (d a) :=
  Finsupp.mapRange_single (hf := d.toAddMonoidHom.map_zero)

/-- Left multiplication by `x`: `x * (b xⁿ) = b xⁿ⁺¹ + (d b) xⁿ`. -/
noncomputable def Xop (d : RingDerivation k) : AddMonoid.End (ℕ →₀ k) := shift + coeffDeriv d

@[simp] theorem Xop_single (d : RingDerivation k) (n : ℕ) (a : k) :
    Xop d (Finsupp.single n a) = Finsupp.single (n + 1) a + Finsupp.single n (d a) := by
  rw [Xop, end_add_apply, shift_single, coeffDeriv_single]

/-- **The Leibniz rule, as an operator identity.**  This is the only place the defining relation
`x * a = a * x + d a` enters. -/
theorem Xop_mul_lmul (d : RingDerivation k) (a : k) :
    Xop d * lmul a = lmul a * Xop d + lmul (d a) := by
  refine Finsupp.addHom_ext fun n b => ?_
  change (Xop d * lmul a) (Finsupp.single n b) = (lmul a * Xop d + lmul (d a)) (Finsupp.single n b)
  rw [end_mul_apply, lmul_single, Xop_single, end_add_apply, end_mul_apply, Xop_single,
    map_add, lmul_single, lmul_single, lmul_single, d.leibniz, Finsupp.single_add]
  abel

/-! ## Left multiplication by a polynomial -/

variable (d : RingDerivation k)

/-- `act d f` is "left multiplication by the polynomial `f`", `Σₙ lmul (f n) * (Xop d) ^ n`. -/
noncomputable def act : (ℕ →₀ k) →+ AddMonoid.End (ℕ →₀ k) :=
  Finsupp.liftAddHom fun n =>
    (AddMonoidHom.mulRight (Xop d ^ n)).comp (Module.toAddMonoidEnd k (ℕ →₀ k)).toAddMonoidHom

@[simp] theorem act_single (n : ℕ) (a : k) : act d (Finsupp.single n a) = lmul a * Xop d ^ n := by
  rw [act, Finsupp.liftAddHom_apply, Finsupp.sum_single_index] <;> simp [lmul]

theorem act_lmul (a : k) (p : ℕ →₀ k) : act d (lmul a p) = lmul a * act d p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, mul_add]
  | single n b => rw [lmul_single, act_single, act_single, ← mul_assoc, ← lmul_mul]

theorem act_Xop (p : ℕ →₀ k) : act d (Xop d p) = Xop d * act d p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, mul_add]
  | single n b =>
      rw [Xop_single, map_add, act_single, act_single, act_single]
      rw [show Xop d * (lmul b * Xop d ^ n) = Xop d * lmul b * Xop d ^ n from
        (mul_assoc _ _ _).symm, Xop_mul_lmul, add_mul, mul_assoc, ← pow_succ']

theorem act_Xop_pow (m : ℕ) (p : ℕ →₀ k) : act d ((Xop d ^ m) p) = Xop d ^ m * act d p := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', end_mul_apply, act_Xop, ih, ← mul_assoc, ← pow_succ']

/-- **`act` is multiplicative**: left multiplication by `f * g` is left multiplication by `f`
composed with left multiplication by `g`.  This is where associativity comes from. -/
theorem act_act (f g : ℕ →₀ k) : act d (act d f g) = act d f * act d g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
      rw [map_add, end_add_apply, map_add, h₁, h₂, add_mul]
  | single n a =>
      rw [act_single, end_mul_apply, act_lmul, act_Xop_pow]
      exact (mul_assoc _ _ _).symm

theorem Xop_pow_single_one (m n : ℕ) :
    (Xop d ^ m) (Finsupp.single n (1 : k)) = Finsupp.single (n + m) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', end_mul_apply, ih, Xop_single, RingDerivation.map_one,
        Finsupp.single_zero, add_zero, Nat.add_assoc]

/-! ### The ring axioms, stated for `act` -/

theorem act_mul_assoc (f g h : ℕ →₀ k) : act d (act d f g) h = act d f (act d g h) := by
  rw [act_act, end_mul_apply]

theorem act_one : act d (Finsupp.single 0 (1 : k)) = 1 := by
  rw [act_single, pow_zero, lmul_one, mul_one]

theorem act_one_mul (f : ℕ →₀ k) : act d (Finsupp.single 0 1) f = f := by
  rw [act_one]; rfl

theorem act_mul_one (f : ℕ →₀ k) : act d f (Finsupp.single 0 1) = f := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add f₁ f₂ h₁ h₂ => rw [map_add, end_add_apply, h₁, h₂]
  | single n a =>
      rw [act_single, end_mul_apply, Xop_pow_single_one, zero_add, lmul_single, mul_one]

theorem act_zero_mul (f : ℕ →₀ k) : act d 0 f = 0 := by rw [map_zero]; rfl

theorem act_mul_zero (f : ℕ →₀ k) : act d f 0 = 0 := map_zero (act d f)

theorem act_left_distrib (f g h : ℕ →₀ k) : act d f (g + h) = act d f g + act d f h :=
  map_add (act d f) g h

theorem act_right_distrib (f g h : ℕ →₀ k) : act d (f + g) h = act d f h + act d g h := by
  rw [map_add]; rfl

/-! ### Products of monomials that the ring structure is described by -/

theorem act_single_zero_single_zero (a b : k) :
    act d (Finsupp.single 0 a) (Finsupp.single 0 b) = Finsupp.single 0 (a * b) := by
  rw [act_single, pow_zero, mul_one, lmul_single]

theorem act_single_zero_single (a : k) (n : ℕ) :
    act d (Finsupp.single 0 a) (Finsupp.single n 1) = Finsupp.single n a := by
  rw [act_single, pow_zero, mul_one, lmul_single, mul_one]

theorem act_single_one_single_zero (a : k) :
    act d (Finsupp.single 1 1) (Finsupp.single 0 a)
      = Finsupp.single 1 a + Finsupp.single 0 (d a) := by
  rw [act_single, lmul_one, one_mul, pow_one, Xop_single]

theorem act_single_single_one (n : ℕ) :
    act d (Finsupp.single n (1 : k)) (Finsupp.single 1 1) = Finsupp.single (n + 1) 1 := by
  rw [act_single, end_mul_apply, Xop_pow_single_one, lmul_single, mul_one, add_comm]

end DiffPoly

/-! ## The ring `k[x; d]` -/

/-- The **differential polynomial ring** `k[x; d]`: the free left `k`-module `ℕ →₀ k` on the
powers of `x`, with multiplication determined by `x * a = a * x + d a`. -/
def DiffPoly {k : Type u} [Ring k] (_d : RingDerivation k) : Type u := ℕ →₀ k

namespace DiffPoly

variable {k : Type u} [Ring k] (d : RingDerivation k)

noncomputable instance instAddCommGroup : AddCommGroup (DiffPoly d) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ k))

noncomputable instance instInhabited : Inhabited (DiffPoly d) := ⟨(0 : ℕ →₀ k)⟩

/-- The monomial `a * xⁿ`. -/
noncomputable def monomial (n : ℕ) (a : k) : DiffPoly d := Finsupp.single n a

/-- The `n`-th coefficient of `f`, so that `f = Σₙ (coeff f n) * xⁿ`. -/
def coeff (f : DiffPoly d) (n : ℕ) : k := (show ℕ →₀ k from f) n

@[simp] theorem coeff_monomial (n m : ℕ) (a : k) :
    coeff d (monomial d n a) m = if n = m then a else 0 := by
  classical
  rw [coeff, monomial, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem monomial_injective (n : ℕ) : Function.Injective (monomial d n) :=
  Finsupp.single_injective n

noncomputable instance instRing : Ring (DiffPoly d) :=
  { (inferInstance : AddCommGroup (DiffPoly d)) with
    mul := fun f g => act d f g
    one := (Finsupp.single 0 1 : ℕ →₀ k)
    mul_assoc := act_mul_assoc d
    one_mul := act_one_mul d
    mul_one := act_mul_one d
    left_distrib := act_left_distrib d
    right_distrib := act_right_distrib d
    zero_mul := act_zero_mul d
    mul_zero := act_mul_zero d }

theorem mul_def (f g : DiffPoly d) : f * g = act d f g := rfl

theorem one_def : (1 : DiffPoly d) = monomial d 0 1 := rfl

instance instNontrivial [Nontrivial k] : Nontrivial (DiffPoly d) :=
  ⟨⟨1, 0, by
    change (Finsupp.single 0 (1 : k)) ≠ 0
    simp⟩⟩

/-- The coefficient ring sits inside `k[x; d]` as the constants. -/
noncomputable def C : k →+* DiffPoly d where
  toFun a := monomial d 0 a
  map_one' := rfl
  map_zero' := Finsupp.single_zero 0
  map_add' a b := Finsupp.single_add 0 a b
  map_mul' a b := (act_single_zero_single_zero d a b).symm

@[simp] theorem C_apply (a : k) : C d a = monomial d 0 a := rfl

theorem C_injective : Function.Injective (C d) := monomial_injective d 0

/-- The variable `x`. -/
noncomputable def X : DiffPoly d := monomial d 1 1

/-- **The defining relation of `k[x; d]`**: `x * a = a * x + d a`. -/
theorem X_mul_C (a : k) : X d * C d a = C d a * X d + C d (d a) := by
  change act d (Finsupp.single 1 1) (Finsupp.single 0 a)
      = act d (Finsupp.single 0 a) (Finsupp.single 1 1) + Finsupp.single 0 (d a)
  rw [act_single_one_single_zero, act_single_zero_single]
  rfl

@[simp] theorem X_pow (n : ℕ) : X d ^ n = monomial d n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, ih]
      change act d (Finsupp.single n (1 : k)) (Finsupp.single 1 1) = Finsupp.single (n + 1) 1
      exact act_single_single_one d n

/-- Every monomial is `a * xⁿ`: the powers of `x` are a left `k`-basis. -/
theorem monomial_eq (n : ℕ) (a : k) : monomial d n a = C d a * X d ^ n := by
  rw [X_pow]
  change Finsupp.single n a = act d (Finsupp.single 0 a) (Finsupp.single n 1)
  exact (act_single_zero_single d a n).symm

end DiffPoly

end DartLean
