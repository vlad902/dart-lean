module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_25.Def
public import DartLean.Slop.Rings.R_216.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! # `RINGRELATION_000228`: `RING_000216` is the center of `RING_000025`

`Q₈` has five conjugacy classes `{1}, {z}, {±i}, {±j}, {±k}` (`z = -1` central), so the center
of `𝔽₂[Q₈]` is the five-dimensional span of the class sums `1, z, i + zi, j + zj, k + zk`.  With
`τ = 1 + z` (central, `τ² = 0`, `R_25.Aux.τ`) the last four are `g h = h τ = h + h z` for
`h = 1, i, j, k`, and `g h · g h' = h h' τ² = 0`.  So `1, W, X, Y, Z ↦ 1, 1 + z, i + zi, j + zj,
k + zk` is a ring hom `𝔽₂[W, X, Y, Z]/(W, X, Y, Z)² → Z(𝔽₂[Q₈])`, injective by comparing
coefficients and onto because a central element is constant on conjugacy classes, so the center
has at most `2⁵ = 32 = |R_216|` elements.

DaRT's note ("identify `1, W, X, Y, Z` with `1, i+(-i), j+(-j), k+(-k)`") lists only four
elements for five symbols; the missing generator is `W ↦ 1 + (-1)`.

In `QuaternionGroup 2`, `i = a 1`, `j = xa 0`, `k = xa 1`, `z = a 2`. -/

open MvPolynomial MonoidAlgebra
open scoped Pointwise

namespace DartLean

namespace RR_228

open R_25.Aux

/-- The coset representatives `1, i, j, k`. -/
def rep : Fin 4 → QuaternionGroup 2 := ![1, .a 1, .xa 0, .xa 1]

/-- The central elements `h τ = h + h z` for `h = 1, i, j, k` (images of `W, X, Y, Z`). -/
noncomputable def g (i : Fin 4) : A := single (rep i) 1 * τ

theorem single_z_mul_τ : (single z 1 : A) * τ = τ := by
  rw [τ, mul_add, mul_one, single_mul_single, z_mul_z, mul_one, add_comm]
  rfl

/-- Every `h τ` is central: `m h` and `h m` differ by a power of `z`, which `τ` absorbs. -/
theorem single_mul_τ_mem_center (h : QuaternionGroup 2) :
    (single h 1 : A) * τ ∈ Subring.center A := by
  rw [Subring.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of m =>
      rw [of_apply]
      have e1 : single m 1 * (single h 1 * τ) = single (m * h) (1 : ZMod 2) * τ := by
        rw [← mul_assoc, single_mul_single, mul_one]
      have e2 : single h 1 * τ * single m 1 = single (h * m) (1 : ZMod 2) * τ := by
        rw [mul_assoc, (τ_commute _).eq, ← mul_assoc, single_mul_single, mul_one]
      rw [e1, e2]
      rcases mul_comm_cases h m with hc | hc
      · rw [hc]
      · rw [hc, show single (h * m * z) (1 : ZMod 2) = single (h * m) 1 * single z 1 by
          rw [single_mul_single, mul_one], mul_assoc, single_z_mul_τ]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

theorem g_mem_center (i : Fin 4) : g i ∈ Subring.center A := single_mul_τ_mem_center _

theorem g_mul_g (i j : Fin 4) : g i * g j = 0 :=
  calc g i * g j = single (rep i) 1 * (τ * single (rep j) 1) * τ := by simp only [g, mul_assoc]
    _ = single (rep i) 1 * single (rep j) 1 * (τ * τ) := by
        rw [(τ_commute _).eq]; simp only [mul_assoc]
    _ = 0 := by rw [τ_mul_τ, mul_zero]

/-- `𝔽₂ → Z(𝔽₂[Q₈])`. -/
noncomputable def scal : ZMod 2 →+* Subring.center A :=
  (algebraMap (ZMod 2) A).codRestrict (Subring.center A) fun r ↦ by
    rw [Subring.mem_center_iff]
    intro y
    exact (Algebra.commutes r y).symm

/-- `𝔽₂[W, X, Y, Z] → Z(𝔽₂[Q₈])`. -/
noncomputable def φ : MvPolynomial (Fin 4) (ZMod 2) →+* Subring.center A :=
  eval₂Hom scal fun i ↦ ⟨g i, g_mem_center i⟩

theorem φ_sq_eq_zero {f : MvPolynomial (Fin 4) (ZMod 2)}
    (hf : f ∈ MvPolynomialSqZero.irr (Fin 4) (ZMod 2) ^ 2) : φ f = 0 := by
  rw [pow_two, Ideal.span_mul_span] at hf
  have hle : Ideal.span (Set.range (X : Fin 4 → MvPolynomial (Fin 4) (ZMod 2)) *
      Set.range (X : Fin 4 → MvPolynomial (Fin 4) (ZMod 2))) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul]
    apply Subtype.ext
    simp [φ, g_mul_g]
  exact hle hf

/-- `R_216 → Z(𝔽₂[Q₈])`. -/
noncomputable def ψ : R_216 →+* Subring.center A :=
  Ideal.Quotient.lift _ φ fun _ hf ↦ φ_sq_eq_zero hf

theorem g_eq (i : Fin 4) : g i = single (rep i) 1 + single (rep i * z) 1 := by
  rw [g, τ, mul_add, mul_one, single_mul_single, mul_one]

theorem coe_φ_nf (a : ZMod 2) (b : Fin 4 → ZMod 2) :
    (φ (MvPolynomialSqZero.nf a b) : A) =
      single 1 a + ∑ i, (single (rep i) (b i) + single (rep i * z) (b i)) := by
  simp only [MvPolynomialSqZero.nf, map_add, map_sum, map_mul, φ, coe_eval₂Hom, eval₂_C,
    eval₂_X, Subring.coe_add]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scal, RingHom.codRestrict_apply, coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, g_eq, mul_add, single_mul_single, one_mul,
    mul_one]

theorem ψ_injective : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, b, h⟩ := MvPolynomialSqZero.mk_eq_mk_nf f
  rw [h] at hx ⊢
  have hx' : (φ (MvPolynomialSqZero.nf a b) : A) = 0 := congrArg Subtype.val hx
  rw [coe_φ_nf] at hx'
  have hc : ∀ u, (single 1 a + ∑ i, (single (rep i) (b i) + single (rep i * z) (b i)) : A).coeff u
      = 0 := fun u ↦ by rw [hx']; rfl
  have h1 := hc 1
  have h2 := hc z
  have h3 := hc (.a 1)
  have h4 := hc (.xa 0)
  have h5 := hc (.xa 1)
  simp (config := { decide := true }) only [Fin.sum_univ_four, coeff_add, coeff_single, Finsupp.single_apply,
    rep, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    QuaternionGroup.a_mul_a, one_mul, Finsupp.coe_add,
    Pi.add_apply, ite_true, ite_false, add_zero, zero_add] at h1 h2 h3 h4 h5
  have ha : a = 0 := by rw [h2, add_zero] at h1; exact h1
  have hb : b = 0 := by funext i; fin_cases i <;> assumption
  subst ha hb
  simp [MvPolynomialSqZero.nf]

/-! ### The center has at most `32` elements -/

instance : Finite A :=
  Finite.of_injective (fun x : A ↦ (x.coeff : QuaternionGroup 2 → ZMod 2))
    fun _ _ h ↦ ext_coeff fun g ↦ congrFun h g

/-- A central element is constant on conjugacy classes. -/
theorem coeff_conj {x : A} (hx : x ∈ Subring.center A) (m h : QuaternionGroup 2) :
    x.coeff (m * h * m⁻¹) = x.coeff h := by
  have hc := Subring.mem_center_iff.mp hx (single m 1)
  have := congrArg (fun y : A ↦ y.coeff (m * h)) hc
  simp only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
    inv_mul_cancel_left] at this
  exact this.symm

/-- The coefficients of a central element at the class representatives `1, z, i, j, k`. -/
def κ (x : Subring.center A) : Fin 5 → ZMod 2 :=
  ![(x : A).coeff 1, (x : A).coeff z, (x : A).coeff (.a 1), (x : A).coeff (.xa 0),
    (x : A).coeff (.xa 1)]

theorem κ_injective : Function.Injective κ := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [κ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at h0 h1 h2 h3 h4
  have e3 : QuaternionGroup.a (3 : ZMod 4) =
      (QuaternionGroup.xa 0 * QuaternionGroup.a 1 * (QuaternionGroup.xa 0)⁻¹ :
        QuaternionGroup 2) := by decide
  have e6 : QuaternionGroup.xa (2 : ZMod 4) =
      (QuaternionGroup.a 1 * QuaternionGroup.xa 0 * (QuaternionGroup.a 1)⁻¹ :
        QuaternionGroup 2) := by decide
  have e7 : QuaternionGroup.xa (3 : ZMod 4) =
      (QuaternionGroup.a 1 * QuaternionGroup.xa 1 * (QuaternionGroup.a 1)⁻¹ :
        QuaternionGroup 2) := by decide
  apply Subtype.ext
  refine ext_coeff fun g ↦ ?_
  rcases g with i | i <;> fin_cases i
  · exact h0
  · exact h2
  · exact h1
  · change (x : A).coeff (QuaternionGroup.a 3) = (y : A).coeff (QuaternionGroup.a 3)
    rw [e3, coeff_conj x.property, coeff_conj y.property]; exact h2
  · exact h3
  · exact h4
  · change (x : A).coeff (QuaternionGroup.xa 2) = (y : A).coeff (QuaternionGroup.xa 2)
    rw [e6, coeff_conj x.property, coeff_conj y.property]; exact h3
  · change (x : A).coeff (QuaternionGroup.xa 3) = (y : A).coeff (QuaternionGroup.xa 3)
    rw [e7, coeff_conj x.property, coeff_conj y.property]; exact h4

theorem ψ_bijective : Function.Bijective ψ := by
  refine ψ_injective.bijective_of_nat_card_le ?_
  rw [R_216.natCard_eq]
  calc Nat.card (Subring.center A) ≤ Nat.card (Fin 5 → ZMod 2) :=
        Nat.card_le_card_of_injective κ κ_injective
    _ = 32 := by rw [Nat.card_eq_fintype_card]; simp

end RR_228

/-- `RINGRELATION_000228`: `RING_000216` (`𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²`) `CENTER_OF`
`RING_000025` (`𝔽₂[Q₈]`), via `1, W, X, Y, Z ↦ 1, 1 + (-1), i + (-i), j + (-j), k + (-k)`
(the class sums of `Q₈`, with `1 + (-1)` the extra generator DaRT's note omits). -/
@[dart_ring_rel]
theorem RR_228 : CenterOf R_216 R_25 := ⟨RingEquiv.ofBijective RR_228.ψ RR_228.ψ_bijective⟩

end DartLean
