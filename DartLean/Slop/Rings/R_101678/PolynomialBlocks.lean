module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Residue-field tests for polynomial matrix blocks -/

namespace DartLean.R_101678

noncomputable section

open Polynomial MulOpposite
open scoped Matrix

/-- Linear maps out of the residue algebra, with polynomial scalars acting on the source. -/
abbrev Spectator (p : ℚ[X]) (B : Type*) [Ring B] [Algebra ℚ B] :=
  AdjoinRoot p →ₗ[ℚ] B

namespace Spectator

variable {p : ℚ[X]} {B : Type*} [Ring B] [Algebra ℚ B]

instance : AddCommGroup (Spectator p B) :=
  inferInstanceAs (AddCommGroup (AdjoinRoot p →ₗ[ℚ] B))

instance : Module B (Spectator p B) :=
  inferInstanceAs (Module B (AdjoinRoot p →ₗ[ℚ] B))

theorem ext {f g : Spectator p B} (h : ∀ x, f x = g x) : f = g :=
  LinearMap.ext h

def pre (a : AdjoinRoot p) (f : Spectator p B) : Spectator p B where
  toFun x := f (a * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' c x := by rw [RingHom.id_apply, mul_smul_comm, map_smul]

instance : Module ℚ[X]ᵐᵒᵖ (Spectator p B) where
  smul q f := pre (AdjoinRoot.mk p q.unop) f
  one_smul f := ext fun x ↦ by change f (AdjoinRoot.mk p 1 * x) = _; rw [map_one, one_mul]
  mul_smul a b f := ext fun x ↦ by
    change f (AdjoinRoot.mk p (b.unop * a.unop) * x) =
      f (AdjoinRoot.mk p b.unop * (AdjoinRoot.mk p a.unop * x))
    rw [(AdjoinRoot.mk p).map_mul, mul_assoc]
  smul_zero a := ext fun x ↦ by rfl
  smul_add a f g := ext fun x ↦ by rfl
  add_smul a b f := ext fun x ↦ by
    change f (AdjoinRoot.mk p (a.unop + b.unop) * x) = _
    rw [map_add, add_mul, map_add]
    rfl
  zero_smul f := ext fun x ↦ by
    change f (AdjoinRoot.mk p 0 * x) = 0
    rw [map_zero, zero_mul, map_zero]

@[simp] theorem smul_apply (q : ℚ[X]) (f : Spectator p B) (x : AdjoinRoot p) :
    (op q • f) x = f (AdjoinRoot.mk p q * x) := rfl

instance : SMulCommClass B ℚ[X]ᵐᵒᵖ (Spectator p B) where
  smul_comm b q f := ext fun x ↦ by rfl

theorem x_injective [Fact (Irreducible p)] (hp : p.Monic) (hne : p ≠ X) :
    Function.Injective (fun f : Spectator p B ↦ op (X : ℚ[X]) • f) := by
  have hx : AdjoinRoot.mk p X ≠ 0 := by
    intro h
    have hd := AdjoinRoot.mk_eq_zero.mp h
    have ha := (Fact.out : Irreducible p).associated_of_dvd
      (irreducible_X (R := ℚ)) hd
    exact hne (by simpa only [hp.normalize_eq_self, monic_X.normalize_eq_self] using (normalize_eq_normalize_iff_associated.mpr ha))
  intro f g h
  apply ext
  intro x
  have hh := congrArg (fun a : Spectator p B ↦ a ((AdjoinRoot.mk p X)⁻¹ * x)) h
  change f (AdjoinRoot.mk p X * ((AdjoinRoot.mk p X)⁻¹ * x)) =
    g (AdjoinRoot.mk p X * ((AdjoinRoot.mk p X)⁻¹ * x)) at hh
  rwa [← mul_assoc, mul_inv_cancel₀ hx, one_mul] at hh

end Spectator


section Rows

variable {ι M : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module ℚ[X]ᵐᵒᵖ M]

/-- Right multiplication of a row by a polynomial matrix. -/
def polyRowMul (T : Matrix ι ι ℚ[X]) (v : ι → M) : ι → M :=
  fun j ↦ ∑ i, op (T i j) • v i

omit [DecidableEq ι] in
theorem polyRowMul_mul (T U : Matrix ι ι ℚ[X]) (v : ι → M) :
    polyRowMul U (polyRowMul T v) = polyRowMul (T * U) v := by
  have hop (f : ι → ℚ[X]) : op (∑ k, f k) = ∑ k, op (f k) :=
    map_sum (MulOpposite.opAddEquiv : ℚ[X] ≃+ ℚ[X]ᵐᵒᵖ) f Finset.univ
  funext j
  simp only [polyRowMul, Matrix.mul_apply, hop, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_smul, ← op_mul]

theorem polyRowMul_det_one (T : Matrix ι ι ℚ[X]) (v : ι → M) :
    polyRowMul (T.det • (1 : Matrix ι ι ℚ[X])) v = fun i ↦ op T.det • v i := by
  funext j
  classical
  simp [polyRowMul, Matrix.one_apply, apply_ite, ite_smul]

/-- Applying the adjugate before the matrix acts by its determinant. -/
theorem polyRowMul_adjugate (T : Matrix ι ι ℚ[X]) (v : ι → M) :
    polyRowMul T (polyRowMul T.adjugate v) = fun i ↦ op T.det • v i := by
  rw [polyRowMul_mul, Matrix.adjugate_mul, polyRowMul_det_one]

/-- Clear right multiplication by a matrix using a power of X. -/
theorem polyRowMul_clear (T : Matrix ι ι ℚ[X]) {c : ℚ} {m : ℕ}
    (hc : c ≠ 0) (hdet : T.det = C c * X ^ m) (v : ι → M) :
    ∃ u : ι → M, polyRowMul T u = fun i ↦ op ((X : ℚ[X]) ^ m) • v i := by
  refine ⟨polyRowMul T.adjugate (fun i ↦ op (C c⁻¹) • v i), ?_⟩
  rw [polyRowMul_adjugate]
  funext i
  rw [← mul_smul, ← op_mul, hdet, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
    map_one, one_mul]

theorem polyRowMul_injective (T : Matrix ι ι ℚ[X]) {c : ℚ} {m : ℕ}
    (hc : c ≠ 0) (hdet : T.det = C c * X ^ m)
    (hx : Function.Injective (fun x : M ↦ op (X : ℚ[X]) • x)) :
    Function.Injective (polyRowMul T : (ι → M) → ι → M) := by
  have hpow (n : ℕ) : Function.Injective (fun x : M ↦ op ((X : ℚ[X]) ^ n) • x) := by
    induction n with
    | zero =>
      intro a b h
      simpa only [pow_zero, op_one, one_smul] using h
    | succ n ih =>
      simpa only [pow_succ, op_mul, mul_smul, Function.comp_def] using hx.comp ih
  have hconst : Function.Injective (fun x : M ↦ op (C c) • x) := by
    obtain ⟨u, hu⟩ := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).op
    simpa only [Units.smul_def, hu] using (MulAction.injective u :
      Function.Injective (fun x : M ↦ u • x))
  intro v w h
  have H := congrArg (polyRowMul T.adjugate) h
  rw [polyRowMul_mul, polyRowMul_mul, Matrix.mul_adjugate, polyRowMul_det_one,
    polyRowMul_det_one, hdet] at H
  exact funext fun j ↦ (hpow m).comp hconst (by
    simpa only [Function.comp_def, op_mul, mul_smul] using congrFun H j)

end Rows

/-- Injectivity on the spectator over (p) rules out (p) as a determinant factor. -/
theorem not_dvd_det_of_spectator {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Ring B] [Nontrivial B] [Algebra ℚ B] {p : ℚ[X]} [Fact (Irreducible p)]
    (T : Matrix ι ι ℚ[X])
    (h : Function.Injective (polyRowMul T : (ι → Spectator p B) → ι → Spectator p B)) :
    ¬ p ∣ T.det := by
  classical
  let K := AdjoinRoot p
  let f := AdjoinRoot.mk p
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  let embed (v : ι → K) : ι → Spectator p B := fun i ↦
    Algebra.linearMap ℚ B ∘ₗ l ∘ₗ LinearMap.mul ℚ K (v i)
  have heval (v : ι → K) (i : ι) (x : K) :
      embed v i x = algebraMap ℚ B (l (v i * x)) := rfl
  have hinj : Function.Injective embed := by
    intro v w hw
    funext i
    by_contra hne
    have H := congrArg (fun a : ι → Spectator p B ↦ a i ((v i - w i)⁻¹)) hw
    simp only [heval] at H
    have hl' := (algebraMap ℚ B).injective H
    apply zero_ne_one (α := ℚ)
    calc
      0 = l (v i * (v i - w i)⁻¹) - l (w i * (v i - w i)⁻¹) := by rw [hl', sub_self]
      _ = 1 := by rw [← map_sub, ← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), hl]
  have hintertwine (v : ι → K) : polyRowMul T (embed v) = embed (v ᵥ* f.mapMatrix T) := by
    funext j
    apply Spectator.ext
    intro x
    simp only [polyRowMul, LinearMap.sum_apply, Spectator.smul_apply, heval, Matrix.vecMul_apply,
      dotProduct, ← map_sum, Finset.sum_mul, mul_assoc]
    rfl
  have hfield : Function.Injective (fun v : ι → K ↦ v ᵥ* f.mapMatrix T) := by
    intro v w hvw
    apply hinj
    apply h
    rw [hintertwine, hintertwine]
    exact congrArg embed hvw
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.vecMul_injective_iff_isUnit.mp hfield)).ne_zero
  intro hd
  apply hdet
  rw [← f.map_det]
  exact AdjoinRoot.mk_eq_zero.mpr hd


private theorem polynomial_eq_C_mul_X_pow (q : ℚ[X])
    (h : ∀ p : ℚ[X], p.Monic → Irreducible p → p ≠ X → ¬ p ∣ q) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ m : ℕ, q = C c * X ^ m := by
  classical
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    have hp : Irreducible (X + C (1 : ℚ)) := irreducible_of_degree_eq_one (degree_X_add_C 1)
    have hne : X + C (1 : ℚ) ≠ X := by
      intro he
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) he
      simp at hc
    exact (h _ (monic_X_add_C 1) hp hne (dvd_zero _)).elim
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact ⟨c, hc.ne_zero, 0, by simp⟩
  | mul a i _ hi ih =>
    have hd : normalize i ∣ i * a :=
      (normalize_associated i).dvd.trans (dvd_mul_right i a)
    have hnorm : normalize i = X := by
      by_contra hne
      exact h _ (monic_normalize hi.ne_zero) (irreducible_normalize_iff.mpr hi) hne hd
    have hassoc : Associated (X : ℚ[X]) i := hnorm ▸ normalize_associated i
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨d, hd, hdu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    obtain ⟨c, hc, m, hm⟩ :=
      ih fun p hp hpi hne hpd ↦ h p hp hpi hne (hpd.trans (dvd_mul_left a i))
    refine ⟨d * c, mul_ne_zero hd.ne_zero hc, m + 1, ?_⟩
    rw [← hu, ← hdu, hm, map_mul, pow_succ]
    ring

/-- The only determinants surviving every residue-field test away from X
are the nonzero scalar multiples of powers of X. -/
theorem det_eq_C_mul_X_pow_of_spectators {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Ring B] [Nontrivial B] [Algebra ℚ B] (T : Matrix ι ι ℚ[X])
    (h : ∀ (p : ℚ[X]), p.Monic → Irreducible p → p ≠ X →
      Function.Injective (polyRowMul T : (ι → Spectator p B) → ι → Spectator p B)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ m : ℕ, T.det = C c * X ^ m := by
  apply polynomial_eq_C_mul_X_pow
  intro p hm hi hne
  let : Fact (Irreducible p) := ⟨hi⟩
  exact not_dvd_det_of_spectator T (h p hm hi hne)

end
end DartLean.R_101678
