module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

/-! # The seed `M`-field `k(X)`

* `fractionRingAction` — a monoid acting on a domain `A` by *injective* ring endomorphisms acts on
  `FractionRing A` by ring endomorphisms, compatibly with `algebraMap`.
* `mvPolynomialRenameAction` — a monoid acting on a set `X` acts on `MvPolynomial X k` by
  `rename`; injective maps of `X` give injective endomorphisms.
* `Seed k X = k(X) = FractionRing (MvPolynomial X k)` with the induced action, and
  `Seed.faithfulSMul`: a faithful action on `X` gives a faithful action on `k(X)`.

Nothing here uses any axiom on the monoid beyond injectivity of its action on `X`.
-/

namespace DartLean

namespace SkewMonoidField

section FractionRing

variable (M : Type*) [Monoid M] (A : Type*) [CommRing A] [IsDomain A] [MulSemiringAction M A]

/-- The ring endomorphism of `FractionRing A` induced by an injective endomorphism `m` of `A`. -/
noncomputable def fractionRingEndo (h : ∀ m : M, Function.Injective (m • · : A → A)) (m : M) :
    FractionRing A →+* FractionRing A :=
  IsFractionRing.lift (A := A) (g := (algebraMap A (FractionRing A)).comp
    (MulSemiringAction.toRingHom M A m))
    ((IsFractionRing.injective A (FractionRing A)).comp (h m))

theorem fractionRingEndo_algebraMap (h : ∀ m : M, Function.Injective (m • · : A → A)) (m : M)
    (a : A) : fractionRingEndo M A h m (algebraMap A _ a) = algebraMap A _ (m • a) := by
  simp [fractionRingEndo]

/-- A monoid acting on a domain by injective ring endomorphisms acts on its fraction field. -/
@[instance_reducible]
noncomputable def fractionRingAction (h : ∀ m : M, Function.Injective (m • · : A → A)) :
    MulSemiringAction M (FractionRing A) where
  smul m x := fractionRingEndo M A h m x
  one_smul x := by
    change fractionRingEndo M A h 1 x = x
    have : fractionRingEndo M A h 1 = RingHom.id _ :=
      IsFractionRing.ringHom_ext (A := A) fun a => by simp [fractionRingEndo_algebraMap]
    rw [this, RingHom.id_apply]
  mul_smul m n x := by
    change fractionRingEndo M A h (m * n) x =
      fractionRingEndo M A h m (fractionRingEndo M A h n x)
    have : fractionRingEndo M A h (m * n) =
        (fractionRingEndo M A h m).comp (fractionRingEndo M A h n) :=
      IsFractionRing.ringHom_ext (A := A) fun a => by
        simp [fractionRingEndo_algebraMap, mul_smul]
    rw [this, RingHom.comp_apply]
  smul_zero m := map_zero (fractionRingEndo M A h m)
  smul_add m := map_add (fractionRingEndo M A h m)
  smul_one m := map_one (fractionRingEndo M A h m)
  smul_mul m := map_mul (fractionRingEndo M A h m)

theorem fractionRingAction_smul_algebraMap (h : ∀ m : M, Function.Injective (m • · : A → A))
    (m : M) (a : A) :
    (letI := fractionRingAction M A h; m • algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (m • a) :=
  fractionRingEndo_algebraMap M A h m a

end FractionRing

section Rename

variable (M : Type*) [Monoid M] (X : Type*) [MulAction M X] (k : Type*) [CommRing k]

/-- A monoid acting on `X` acts on `MvPolynomial X k` by renaming the variables. -/
@[instance_reducible]
noncomputable def mvPolynomialRenameAction : MulSemiringAction M (MvPolynomial X k) where
  smul m p := MvPolynomial.rename (fun x : X => m • x) p
  one_smul p := by
    change MvPolynomial.rename (fun x : X => (1 : M) • x) p = p
    simp only [one_smul]
    exact congrArg (· p) (congrArg DFunLike.coe (MvPolynomial.rename_id (R := k) (σ := X)))
  mul_smul m n p := by
    change MvPolynomial.rename (fun x : X => (m * n) • x) p =
      MvPolynomial.rename (fun x : X => m • x) (MvPolynomial.rename (fun x : X => n • x) p)
    rw [MvPolynomial.rename_rename]
    simp only [Function.comp_def, mul_smul]
  smul_zero m := map_zero _
  smul_add m := map_add _
  smul_one m := map_one _
  smul_mul m := map_mul _

theorem mvPolynomialRenameAction_smul (m : M) (p : MvPolynomial X k) :
    (letI := mvPolynomialRenameAction M X k; m • p) =
      MvPolynomial.rename (fun x : X => m • x) p := rfl

theorem mvPolynomialRenameAction_injective [IsLeftCancelSMul M X] (m : M) :
    letI := mvPolynomialRenameAction M X k
    Function.Injective (m • · : MvPolynomial X k → MvPolynomial X k) :=
  MvPolynomial.rename_injective _ (IsLeftCancelSMul.left_cancel m)

end Rename

/-- The seed field `k(X) = FractionRing (MvPolynomial X k)`. -/
def Seed (k : Type*) [CommRing k] (X : Type*) : Type _ := FractionRing (MvPolynomial X k)

namespace Seed

variable (k : Type*) [Field k] (X : Type*)

noncomputable instance : Field (Seed k X) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial X k) (Seed k X) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial X k) (Seed k X) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

/-- The variable `x ∈ X` as an element of `k(X)`. -/
noncomputable def var (x : X) : Seed k X := algebraMap (MvPolynomial X k) (Seed k X) (.X x)

theorem var_injective : Function.Injective (var k X) := fun _ _ h =>
  MvPolynomial.X_injective (R := k)
    (IsFractionRing.injective (MvPolynomial X k) (Seed k X) h)

variable (M : Type*) [Monoid M] [MulAction M X] [IsLeftCancelSMul M X]

/-- `M` acts on `k(X)` by substitution `x ↦ m • x`. -/
noncomputable instance instMulSemiringAction : MulSemiringAction M (Seed k X) :=
  letI := mvPolynomialRenameAction M X k
  fractionRingAction M (MvPolynomial X k) (mvPolynomialRenameAction_injective M X k)

theorem smul_algebraMap (m : M) (p : MvPolynomial X k) :
    m • algebraMap (MvPolynomial X k) (Seed k X) p =
      algebraMap (MvPolynomial X k) (Seed k X) (MvPolynomial.rename (fun x : X => m • x) p) :=
  letI := mvPolynomialRenameAction M X k
  fractionRingAction_smul_algebraMap M (MvPolynomial X k)
    (mvPolynomialRenameAction_injective M X k) m p

theorem smul_var (m : M) (x : X) : m • var k X x = var k X (m • x) := by
  simp [var, smul_algebraMap]

variable {M} in
/-- **The action of `M` on `k(X)` is faithful** when the action on `X` is. -/
theorem faithfulSMul [FaithfulSMul M X] : FaithfulSMul M (Seed k X) where
  eq_of_smul_eq_smul {m m'} h := FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x =>
    var_injective k X (by rw [← smul_var, ← smul_var, h])

instance [FaithfulSMul M X] : FaithfulSMul M (Seed k X) := faithfulSMul k X

end Seed

end SkewMonoidField

end DartLean
