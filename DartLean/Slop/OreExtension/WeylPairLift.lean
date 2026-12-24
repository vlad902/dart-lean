module

public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv

@[expose] public section

/-! # The universal property and Fourier map of a Weyl pair -/

namespace DartLean

open Polynomial

namespace WeylPair

variable (B : Type*) [Ring B]

/-- Ordinary differentiation in a central polynomial variable. -/
noncomputable def dy : RingDerivation B[X] where
  toFun := Polynomial.derivative
  map_add' _ _ := derivative_add
  leibniz' _ _ := derivative_mul

abbrev A1 := DiffPoly (dy B)

noncomputable def ι : B →+* A1 B := (DiffPoly.C (dy B)).comp C

noncomputable def y : A1 B := DiffPoly.C (dy B) X

theorem dy_apply (p : B[X]) : dy B p = derivative p := rfl

theorem ι_mul_y (b : B) : Commute (ι B b) (y B) := by
  change DiffPoly.C (dy B) (C b) * DiffPoly.C (dy B) X = DiffPoly.C (dy B) X * DiffPoly.C (dy B) (C b)
  rw [← map_mul, ← map_mul, commute_X]

variable {B S : Type*} [Ring B] [Ring S]

/-- A Weyl pair commuting with a coefficient homomorphism gives a homomorphism
from the Weyl extension with a central polynomial variable. -/
noncomputable def pairLift (f : B →+* S) (x d : S)
    (hx : ∀ b, Commute (f b) x) (hd : ∀ b, Commute d (f b))
    (h : d * x = x * d + 1) : A1 B →+* S :=
  DiffPoly.lift (d := dy B) (eval₂RingHom' f x hx) d (by
    let F := eval₂RingHom' f x hx
    have hX : F X = x := eval₂_X _ _
    have hC (a : B) : F (C a) = f a := eval₂_C _ _
    change ∀ p : B[X], d * F p = F p * d + F (derivative p)
    have hp (n : ℕ) : d * F (X ^ n) = F (X ^ n) * d + F (derivative (X ^ n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, derivative_mul, derivative_X, map_mul, map_add, map_mul, map_mul,
          map_one, mul_one, hX, ← mul_assoc, ih, add_mul, mul_assoc (F (X ^ n)) d x, h]
        rw [mul_add, mul_one, ← mul_assoc]
        abel
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [derivative_add, map_add, map_add, mul_add, add_mul, ha, hb]
      abel
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, map_mul, map_mul, hC,
        ← mul_assoc, (hd a).eq, mul_assoc, hp, mul_add, mul_assoc])

@[simp] theorem pairLift_const (f : B →+* S) (x d : S) (hx) (hd) (h) (b : B) :
    pairLift f x d hx hd h (ι B b) = f b := by
  rw [pairLift]
  change DiffPoly.lift _ _ _ (DiffPoly.C _ (C b)) = _
  rw [DiffPoly.lift_C]
  exact eval₂_C _ _

@[simp] theorem pairLift_y (f : B →+* S) (x d : S) (hx) (hd) (h) :
    pairLift f x d hx hd h (y B) = x := by
  rw [pairLift, y, DiffPoly.lift_C]
  exact eval₂_X _ _

@[simp] theorem pairLift_d (f : B →+* S) (x d : S) (hx) (hd) (h) :
    pairLift f x d hx hd h (DiffPoly.X (dy B)) = d := by
  rw [pairLift, DiffPoly.lift_X]

theorem pairHom_ext {f g : A1 B →+* S}
    (hi : ∀ b, f (ι B b) = g (ι B b)) (hy : f (y B) = g (y B))
    (hd : f (DiffPoly.X (dy B)) = g (DiffPoly.X (dy B))) : f = g := by
  apply DiffPoly.ringHom_ext _ hd
  intro p
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change f (ι B b * y B ^ n) = g (ι B b * y B ^ n)
    rw [map_mul, map_mul, map_pow, map_pow, hi, hy]

variable (B : Type*) [Ring B]

theorem d_mul_y : DiffPoly.X (dy B) * y B = y B * DiffPoly.X (dy B) + 1 := by
  rw [y, DiffPoly.X_mul_C]
  rw [dy_apply, derivative_X, map_one]

theorem d_commutes_const (b : B) : Commute (DiffPoly.X (dy B)) (ι B b) := by
  change DiffPoly.X _ * DiffPoly.C _ (C b) = _
  rw [DiffPoly.X_mul_C]
  change _ = DiffPoly.C (dy B) (C b) * DiffPoly.X (dy B)
  rw [dy_apply, derivative_C, map_zero, add_zero]

/-- The central scalar action on a Weyl extension, inherited from its coefficient ring. -/
@[instance_reducible]
noncomputable def scalarAlgebra (K : Type*) [CommSemiring K] [Algebra K B] : Algebra K (A1 B) :=
  ((ι B).comp (algebraMap K B)).toAlgebra' (by
    intro c b
    change ι B (algebraMap K B c) * b = b * ι B (algebraMap K B c)
    have hX := d_commutes_const B (algebraMap K B c)
    induction b using DiffPoly.induction_on' with
    | h0 => rw [zero_mul, mul_zero]
    | hadd f g hf hg => rw [add_mul, mul_add, hf, hg]
    | hmon n a =>
      symm
      rw [mul_assoc, (hX.pow_left n).eq, ← mul_assoc]
      change (DiffPoly.C (dy B) a * DiffPoly.C (dy B) (C (algebraMap K B c))) * _ =
        (DiffPoly.C (dy B) (C (algebraMap K B c))) * _
      rw [← map_mul, ← mul_assoc, ← map_mul]
      congr 2
      exact (Algebra.commutes c a).symm)

noncomputable def fourierHom : A1 B →+* A1 B :=
  pairLift (ι B) (DiffPoly.X (dy B)) (-y B) (fun b => (d_commutes_const B b).symm)
    (fun b => (ι_mul_y B b).symm.neg_left)
    (by rw [neg_mul, mul_neg, d_mul_y]; abel)

/-- The Fourier automorphism sends the variable to the derivative and the derivative
to the negative of the variable. -/
noncomputable def fourier : A1 B ≃+* A1 B := by
  let d := DiffPoly.X (dy B)
  let f := fourierHom B
  let g := pairLift (ι B) (-d) (y B) (fun b => (d_commutes_const B b).symm.neg_right)
    (fun b => (ι_mul_y B b).symm)
    (by change y B * -d = -d * y B + 1; rw [neg_mul, mul_neg, d_mul_y]; abel)
  have hfC (b : B) : f (ι B b) = ι B b := pairLift_const _ _ _ _ _ _ _
  have hgC (b : B) : g (ι B b) = ι B b := pairLift_const _ _ _ _ _ _ _
  have hfy : f (y B) = d := pairLift_y _ _ _ _ _ _
  have hgy : g (y B) = -d := pairLift_y _ _ _ _ _ _
  have hfd : f d = -y B := pairLift_d _ _ _ _ _ _
  have hgd : g d = y B := pairLift_d _ _ _ _ _ _
  exact RingEquiv.ofRingHom f g
    (pairHom_ext (fun b => by change f (g (ι B b)) = ι B b; rw [hgC, hfC])
      (by change f (g (y B)) = y B; rw [hgy, map_neg, hfd, neg_neg])
      (by change f (g d) = d; rw [hgd, hfy]))
    (pairHom_ext (fun b => by change g (f (ι B b)) = ι B b; rw [hfC, hgC])
      (by change g (f (y B)) = y B; rw [hfy, hgd])
      (by change g (f d) = d; rw [hfd, map_neg, hgy, neg_neg]))

@[simp] theorem fourier_y : fourier B (y B) = DiffPoly.X (dy B) :=
  by change fourierHom B (y B) = _; unfold fourierHom; rw [pairLift_y]

@[simp] theorem fourier_d : fourier B (DiffPoly.X (dy B)) = -y B :=
  by change fourierHom B (DiffPoly.X (dy B)) = _; unfold fourierHom; rw [pairLift_d]

@[simp] theorem fourier_const (b : B) : fourier B (ι B b) = ι B b :=
  by change fourierHom B (ι B b) = _; unfold fourierHom; rw [pairLift_const]

end WeylPair

end DartLean
