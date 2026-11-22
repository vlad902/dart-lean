module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import DartLean.Attributes
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # DART `RING_000186`: the base ring for `R_187`

DART's description: let `B = ℚ[a, b, c]` and `I = (a² - a + bc) ⊲ B`.  The ring is the subring
of the fraction field `ℚ(a, b, c)` consisting of the fractions `n / d` with `n ∈ B` and
`d ∈ 1 + I`.

`1 + I` is multiplicatively closed for *any* ideal `I` of a commutative ring — `(1 + i)(1 + j) =
1 + (i + j + ij)` — so it is a `Submonoid`, and "fractions with numerator in `B` and denominator
in `1 + I`" is by definition the localization `(1 + I)⁻¹B`.  That is how `R_186` is defined here
(`Localization R_186.Core.S`); the identification with a *subring* of `ℚ(a,b,c)` is automatic because
`1 + I` consists of nonzerodivisors, so the localization map is injective and the localization is
a domain (`R_186.instIsDomain` below).

The whole point of the ring (see `R_187 = M₂(R_186)`) is that `a² - a + bc = 0` is exactly the
condition making `!![a, b; c, 1 - a]` idempotent, and `a² - a + bc` lands in the Jacobson radical
of this localization. -/

namespace R_186.Core

/-- `ℚ[a, b, c]`, with `a = X 0`, `b = X 1`, `c = X 2`. -/
abbrev Base := MvPolynomial (Fin 3) ℚ

/-- `f = a² - a + bc ∈ ℚ[a, b, c]`. -/
noncomputable def f : Base := X 0 ^ 2 - X 0 + X 1 * X 2

/-- `I = (a² - a + bc) ⊲ ℚ[a, b, c]`. -/
noncomputable def I : Ideal Base := Ideal.span {f}

/-- The augmentation `ℚ[a, b, c] → ℚ`, `a, b, c ↦ 0`.  It kills `f`, hence kills `I`; this is the
only fact needed to see that `0 ∉ 1 + I`. -/
noncomputable def ev : Base →+* ℚ := MvPolynomial.eval (fun _ => 0)

theorem ev_f : ev f = 0 := by simp [ev, f]

theorem I_le_ker : I ≤ RingHom.ker ev := by
  rw [I, Ideal.span_le, Set.singleton_subset_iff]
  simpa [RingHom.mem_ker] using ev_f

/-- The multiplicative set `1 + I = {x | x - 1 ∈ I}`. -/
noncomputable def S : Submonoid Base where
  carrier := {x | x - 1 ∈ I}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have h : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
    rw [h]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ hy) hx) hy

theorem mem_S_iff {x : Base} : x ∈ S ↔ x - 1 ∈ I := Iff.rfl

/-- Every element of `1 + I` maps to `1` under the augmentation; in particular `0 ∉ 1 + I`. -/
theorem ev_eq_one_of_mem_S {x : Base} (hx : x ∈ S) : ev x = 1 := by
  have : ev (x - 1) = 0 := I_le_ker (mem_S_iff.mp hx)
  rw [map_sub, map_one, sub_eq_zero] at this
  exact this

theorem S_le_nonZeroDivisors : S ≤ nonZeroDivisors Base := by
  intro x hx
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  simpa using (ev_eq_one_of_mem_S hx).symm

end R_186.Core

/-- DART `RING_000186`: `(1 + I)⁻¹ℚ[a, b, c]` with `I = (a² - a + bc)`. -/
@[implicit_reducible]
def R_186 := Localization R_186.Core.S

noncomputable instance : CommRing R_186 := inferInstanceAs (CommRing (Localization R_186.Core.S))

noncomputable instance : Algebra R_186.Core.Base R_186 :=
  inferInstanceAs (Algebra R_186.Core.Base (Localization R_186.Core.S))

instance : IsLocalization R_186.Core.S R_186 :=
  inferInstanceAs (IsLocalization R_186.Core.S (Localization R_186.Core.S))

noncomputable instance : IsDomain R_186 :=
  IsLocalization.isDomain_localization R_186.Core.S_le_nonZeroDivisors

instance : Nontrivial R_186 := inferInstance

/-- `R_186` is Noetherian: `ℚ[a,b,c]` is (Hilbert basis) and localization preserves it. -/
instance : IsNoetherianRing R_186 :=
  IsLocalization.isNoetherianRing R_186.Core.S _ (by
    exact inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 3) ℚ)))

/-- `R_186` is a UFD: `ℚ[a,b,c]` is, and a localization of a UFD is a UFD
(`UniqueFactorizationMonoid.of_isLocalization`). -/
instance : UniqueFactorizationMonoid R_186 :=
  inferInstanceAs (UniqueFactorizationMonoid (Localization R_186.Core.S))

instance : Countable R_186.Core.Base :=
  Countable.of_equiv _ (AddMonoidAlgebra.coeffEquiv (R := ℚ) (M := Fin 3 →₀ ℕ)).symm

instance : Countable R_186 := by
  refine Function.Surjective.countable
    (f := fun p : R_186.Core.Base × R_186.Core.S => (Localization.mk p.1 p.2 : Localization R_186.Core.S)) ?_
  intro x
  induction x using Localization.induction_on with
  | H p => exact ⟨(p.1, p.2), rfl⟩

/-! ### Subsets DART records for `RING_000186`

DART lists nilpotents `{0}`, idempotents `{0, 1}`, zero divisors `{0}`, and left/right singular
ideal and socle `{0}`.  The first three are exactly the domain facts below; the singular ideal and
socle are handled at the end of this file with `DartLean/Slop/Annihilators/Singular.lean` and
`DartLean/Slop/Socle/SocleReduced.lean`, on the left only (`R_186` is commutative, so DART's left and
right entries coincide — this repo's left-handed convention). -/

/-! ### `f` lies in the Jacobson radical

`I·R_186 ⊆ J(R_186)`: for `x ∈ I` and any `y = n/d ∈ R_186` we have `x*y + 1 = (x*n + d)/d`, and
`x*n + d - 1 = x*n + (d - 1) ∈ I`, so the numerator is again in `1 + I` and hence a unit.  This is
what makes `R_186` non-semiprimitive (`P_6`), and it is the source of the whole example. -/

/-- The image of `f = a² - a + bc` in `R_186`. -/
noncomputable def f_186 : R_186 := algebraMap R_186.Core.Base R_186 R_186.Core.f

theorem f_186_ne_zero : f_186 ≠ 0 := by
  rw [f_186, Ne, IsLocalization.map_eq_zero_iff R_186.Core.S]
  rintro ⟨m, hm⟩
  have hm0 : (m : R_186.Core.Base) ≠ 0 := fun h => by
    simpa [h] using (R_186.Core.ev_eq_one_of_mem_S m.property).symm
  -- `f ≠ 0` : evaluate at `a = 1, b = 1, c = 1`, giving `1 - 1 + 1 = 1 ≠ 0`.
  have hf0 : R_186.Core.f ≠ 0 := by
    intro h
    have : MvPolynomial.eval (fun _ => (1 : ℚ)) R_186.Core.f = 1 := by simp [R_186.Core.f]
    rw [h] at this
    simp at this
  exact mul_ne_zero hm0 hf0 hm

/-- Every element of `I·R_186` is in the Jacobson radical: `x*y + 1` is always a unit. -/
theorem isUnit_mul_add_one (x : R_186.Core.Base) (hx : x ∈ R_186.Core.I) (y : R_186) :
    IsUnit (algebraMap R_186.Core.Base R_186 x * y + 1) := by
  obtain ⟨⟨n, d⟩, hy⟩ := IsLocalization.surj (M := R_186.Core.S) y
  -- `y * d = n`, so `(x*y + 1) * d = x*n + d`.
  have hden : (algebraMap R_186.Core.Base R_186 x * y + 1) * algebraMap R_186.Core.Base R_186 (d : R_186.Core.Base)
      = algebraMap R_186.Core.Base R_186 (x * n + d) := by
    rw [map_add, map_mul, add_mul, one_mul, mul_assoc, hy]
  have hmem : x * n + (d : R_186.Core.Base) ∈ R_186.Core.S := by
    rw [R_186.Core.mem_S_iff]
    have : x * n + (d : R_186.Core.Base) - 1 = x * n + ((d : R_186.Core.Base) - 1) := by ring
    rw [this]
    exact R_186.Core.I.add_mem (R_186.Core.I.mul_mem_right _ hx) (R_186.Core.mem_S_iff.mp d.property)
  have hu1 : IsUnit (algebraMap R_186.Core.Base R_186 (x * n + d)) :=
    IsLocalization.map_units R_186 ⟨_, hmem⟩
  have hu2 : IsUnit (algebraMap R_186.Core.Base R_186 (d : R_186.Core.Base)) :=
    IsLocalization.map_units R_186 d
  rw [← hden] at hu1
  exact (isUnit_of_mul_isUnit_left hu1)

/-- `f` is not a unit of `R_186`: it lies in the Jacobson radical, and `f·(-f⁻¹) + 1 = 0` would
have to be a unit by `isUnit_mul_add_one`. -/
theorem f_186_not_isUnit : ¬ IsUnit f_186 := by
  rintro ⟨u, hu⟩
  have h := isUnit_mul_add_one R_186.Core.f (Ideal.mem_span_singleton_self R_186.Core.f)
    (-(↑u⁻¹ : R_186))
  rw [show algebraMap R_186.Core.Base R_186 R_186.Core.f = f_186 from rfl, ← hu] at h
  rw [show (u : R_186) * -(↑u⁻¹ : R_186) + 1 = 0 by
    rw [mul_neg, u.mul_inv, neg_add_cancel]] at h
  exact zero_ne_one (isUnit_zero_iff.mp h)

/-- `R_186` is not a field: `f` is a nonzero non-unit. -/
theorem R_186_not_isField : ¬ IsField R_186 := by
  rintro ⟨-, -, h⟩
  obtain ⟨b, hb⟩ := h f_186_ne_zero
  exact f_186_not_isUnit (IsUnit.of_mul_eq_one _ hb)

attribute [dart_ring] R_186

end DartLean
