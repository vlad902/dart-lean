module

public import DartLean.Slop.Rings.R_124.Monomial
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

namespace DartLean

open AddMonoidAlgebra

/-! # The closed-quadrant overring `T = F₂[ℚ≥0²]` of `RING_000124`

`R = F₂[Γ] ⊆ T = F₂[ℚ≥0²]` (`R_124.Core.iota`), and:

* `T` is integral over `F₂[x, y]` (`R_124.Core.alpha_isIntegral`, `x ↦ X^{(1,0)}`, `y ↦ X^{(0,1)}`):
  `X^{(a,b)}` has a power `x^{Na} y^{Nb}`; hence `T` is a Jacobson ring.
* `u T ⊆ R` for `u = X^{(1,1)}` (`R_124.Core.rho`, `iota_rho`): multiplication by `u` lands in `R`.
-/

/-- The closed quadrant `ℚ≥0² ⊆ ℚ × ℚ`. -/
def QuadMonoid : AddSubmonoid (ℚ × ℚ) where
  carrier := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' := fun hp hq => ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩

namespace R_124.Core

/-- `T = F₂[ℚ≥0²]`. -/
abbrev T124 := AddMonoidAlgebra (ZMod 2) QuadMonoid

/-- The inclusion `Γ ⊆ ℚ≥0²`. -/
def inclHom : CohnMonoid →+ QuadMonoid where
  toFun s := ⟨s, fst_nonneg s, snd_nonneg s⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inclHom_injective : Function.Injective inclHom := fun _ _ h =>
  Subtype.ext (congrArg (fun x : QuadMonoid => (x : ℚ × ℚ)) h)

/-- `ι : R ↪ T`. -/
noncomputable def iota : R_124 →+* T124 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) inclHom

theorem iota_injective : Function.Injective iota :=
  AddMonoidAlgebra.mapDomain_injective inclHom_injective

theorem iota_mono (s : CohnMonoid) : iota (mono s) = single (inclHom s) 1 :=
  AddMonoidAlgebra.mapDomain_single


/-- The shift `s ↦ s + (1,1)`, `ℚ≥0² → Γ`. -/
def shift (s : QuadMonoid) : CohnMonoid :=
  ⟨(s : ℚ × ℚ) + (1, 1), Or.inr ⟨by simp; linarith [s.property.1], by simp; linarith [s.property.2]⟩⟩

/-- `ρ t = u t`, viewed in `R`. -/
noncomputable def rho (t : T124) : R_124 := AddMonoidAlgebra.mapDomain shift t

theorem rho_add (s t : T124) : rho (s + t) = rho s + rho t :=
  AddMonoidAlgebra.mapDomain_add _ _ _

theorem rho_zero : rho 0 = 0 := AddMonoidAlgebra.mapDomain_zero _

theorem iota_rho (t : T124) : iota (rho t) = iota u124 * t := by
  induction t using AddMonoidAlgebra.induction_linear with
  | zero => rw [rho_zero, map_zero, mul_zero]
  | add x y hx hy => rw [rho_add, map_add, hx, hy, mul_add]
  | single m r =>
    have e1 : rho (single m r) =
        (single (shift m) r : AddMonoidAlgebra (ZMod 2) CohnMonoid) :=
      AddMonoidAlgebra.mapDomain_single
    rw [u124, iota_mono, e1, show iota (single (shift m) r) = single (inclHom (shift m)) r from
      AddMonoidAlgebra.mapDomain_single, single_mul_single, one_mul]
    congr 1
    apply Subtype.ext
    simp [inclHom, shift, pt, add_comm]

theorem rho_mul_u (s t : T124) : rho (s * t) * u124 = rho s * rho t := by
  apply iota_injective
  rw [map_mul, map_mul, iota_rho, iota_rho, iota_rho]
  ring

theorem rho_iota (r : R_124) : rho (iota r) = r * u124 := by
  apply iota_injective
  rw [iota_rho, map_mul, mul_comm]

/-! ### `T` is integral over `F₂[x, y]` -/

/-- `x ↦ X^{(1,0)}`, `y ↦ X^{(0,1)}`. -/
def unitPt (i : Fin 2) : QuadMonoid :=
  ⟨if i = 0 then (1, 0) else (0, 1), by fin_cases i <;> simp [QuadMonoid]⟩

/-- `α : F₂[x, y] → T`. -/
noncomputable def alpha : MvPolynomial (Fin 2) (ZMod 2) →+* T124 :=
  MvPolynomial.eval₂Hom (algebraMap (ZMod 2) T124) fun i => single (unitPt i) 1

theorem single_isIntegral (m : QuadMonoid) : alpha.IsIntegralElem (single m (1 : ZMod 2)) := by
  let : Algebra (MvPolynomial (Fin 2) (ZMod 2)) T124 := alpha.toAlgebra
  set a := (m : ℚ × ℚ).1
  set b := (m : ℚ × ℚ).2
  have ha : 0 ≤ a := m.property.1
  have hb : 0 ≤ b := m.property.2
  set N := a.den * b.den with hN
  have hNpos : 0 < N := Nat.mul_pos a.den_pos b.den_pos
  set na := a.num.toNat * b.den
  set nb := b.num.toNat * a.den
  have hna : ((na : ℕ) : ℚ) = N * a := by
    have h1 : ((a.num.toNat : ℕ) : ℚ) = a.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)
    simp only [na, hN, Nat.cast_mul, h1]
    rw [← Rat.mul_den_eq_num a]
    ring
  have hnb : ((nb : ℕ) : ℚ) = N * b := by
    have h1 : ((b.num.toNat : ℕ) : ℚ) = b.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hb)
    simp only [nb, hN, Nat.cast_mul, h1]
    rw [← Rat.mul_den_eq_num b]
    ring
  have hpow : (single m (1 : ZMod 2) : T124) ^ N =
      alpha (MvPolynomial.X 0 ^ na * MvPolynomial.X 1 ^ nb) := by
    rw [map_mul, map_pow, map_pow]
    simp only [alpha, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rw [single_pow, single_pow, single_pow, single_mul_single, one_pow, one_pow, one_pow,
      one_mul]
    congr 1
    apply Subtype.ext
    ext
    · simp [unitPt, hna, a]
    · simp [unitPt, hnb, b]
  have : IsIntegral (MvPolynomial (Fin 2) (ZMod 2)) ((single m (1 : ZMod 2) : T124) ^ N) := by
    rw [hpow]
    exact isIntegral_algebraMap
  exact IsIntegral.of_pow hNpos this

theorem alpha_isIntegral : alpha.IsIntegral := by
  let : Algebra (MvPolynomial (Fin 2) (ZMod 2)) T124 := alpha.toAlgebra
  intro t
  change IsIntegral (MvPolynomial (Fin 2) (ZMod 2)) t
  induction t using AddMonoidAlgebra.induction_linear with
  | zero => exact isIntegral_zero
  | add x y hx hy => exact hx.add hy
  | single m r =>
    have h1 : IsIntegral (MvPolynomial (Fin 2) (ZMod 2)) (single m (1 : ZMod 2) : T124) :=
      single_isIntegral m
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · rw [single_zero]
      exact isIntegral_zero
    · exact h1

/-- **`T = F₂[ℚ≥0²]` is a Jacobson ring.** -/
theorem isJacobsonRing_T124 : IsJacobsonRing T124 :=
  isJacobsonRing_of_isIntegral' alpha alpha_isIntegral

end R_124.Core

end DartLean
