module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_218.Def
public import DartLean.Slop.Rings.R_216.Basic
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraFun
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! # `RINGRELATION_000230`: `RING_000216` is the center of `RING_000218`

`D₄` has five conjugacy classes `{1}, {r²}, {r, r³}, {t, r²t}, {rt, r³t}` (`z = r²` central), so
the center of `𝔽₂[D₄]` is the five-dimensional span of the class sums
`1, 1 + r², r + r³, t + r²t, rt + r³t`.  With `τ = 1 + r²` (central, `τ² = 0`,
`GroupAlgebraF2.τ R_218.Aux.data`) the last four are `g h = h τ` for `h = 1, r, t, rt`, and
`g h · g h' = h h' τ² = 0`.  So DaRT's `1, W, X, Y, Z ↦ 1, 1 + r², r + r³, t + r²t, rt + r³t`
is a ring hom `𝔽₂[W, X, Y, Z]/(W, X, Y, Z)² → Z(𝔽₂[D₄])`, injective by comparing coefficients
and onto because a central element is constant on conjugacy classes, so the center has at most
`2⁵ = 32 = |R_216|` elements.  The argument is that of `RR_228` (`𝔽₂[Q₈]`).

In Mathlib's `DihedralGroup 4`, `r = r 1`, `t = sr 0`, `rt = sr 3`, `r²t = sr 2`, `r³t = sr 1`. -/

open MvPolynomial MonoidAlgebra DihedralGroup
open scoped Pointwise

namespace DartLean

namespace RR_230

open R_218.Aux GroupAlgebraF2

/-- `τ = 1 + r²`. -/
local notation "τ'" => GroupAlgebraF2.τ R_218.Aux.data

/-- The coset representatives `1, r, t, rt`. -/
def rep : Fin 4 → DihedralGroup 4 := ![1, r 1, sr 0, sr 3]

/-- The other element of each class: `r², r³, r²t, r³t`. -/
def rep' : Fin 4 → DihedralGroup 4 := ![r 2, r 3, sr 2, sr 1]

theorem rep_mul_z : ∀ i, rep i * z = rep' i := by decide

/-- The central elements `h τ = h + h r²` for `h = 1, r, t, rt` (images of `W, X, Y, Z`). -/
noncomputable def g (i : Fin 4) : A := single (rep i) 1 * τ'

theorem τ_eq : (τ' : A) = 1 + single z 1 := rfl

theorem single_z_mul_τ : (single z 1 : A) * τ' = τ' := by
  rw [τ_eq, mul_add, mul_one, single_mul_single, show z * z = 1 by decide, mul_one, add_comm]
  rfl

/-- Every `h τ` is central: `m h` and `h m` differ by a power of `z`, which `τ` absorbs. -/
theorem single_mul_τ_mem_center (h : DihedralGroup 4) :
    (single h 1 : A) * τ' ∈ Subring.center A := by
  rw [Subring.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of m =>
      rw [of_apply]
      have e1 : single m 1 * (single h 1 * τ') = single (m * h) (1 : ZMod 2) * τ' := by
        rw [← mul_assoc, single_mul_single, mul_one]
      have e2 : single h 1 * τ' * single m 1 = single (h * m) (1 : ZMod 2) * τ' := by
        rw [mul_assoc, (τ_commute data _).eq, ← mul_assoc, single_mul_single, mul_one]
      rw [e1, e2]
      rcases data.mul_comm_cases h m with hc | hc
      · rw [hc]
      · rw [hc, show single (h * m * data.z) (1 : ZMod 2) = single (h * m) 1 * single z 1 by
          rw [single_mul_single, mul_one]; rfl, mul_assoc, single_z_mul_τ]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

theorem g_mem_center (i : Fin 4) : g i ∈ Subring.center A := single_mul_τ_mem_center _

theorem g_mul_g (i j : Fin 4) : g i * g j = 0 :=
  calc g i * g j = single (rep i) 1 * (τ' * single (rep j) 1) * τ' := by simp only [g, mul_assoc]
    _ = single (rep i) 1 * single (rep j) 1 * (τ' * τ') := by
        rw [(τ_commute data _).eq]; simp only [mul_assoc]
    _ = 0 := by rw [τ_mul_τ, mul_zero]

/-- `𝔽₂ → Z(𝔽₂[D₄])`. -/
noncomputable def scal : ZMod 2 →+* Subring.center A :=
  (algebraMap (ZMod 2) A).codRestrict (Subring.center A) fun r ↦ by
    rw [Subring.mem_center_iff]
    intro y
    exact (Algebra.commutes r y).symm

/-- `𝔽₂[W, X, Y, Z] → Z(𝔽₂[D₄])`. -/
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

/-- `R_216 → Z(𝔽₂[D₄])`. -/
noncomputable def ψ : R_216 →+* Subring.center A :=
  Ideal.Quotient.lift _ φ fun _ hf ↦ φ_sq_eq_zero hf

theorem g_eq (i : Fin 4) : g i = single (rep i) 1 + single (rep' i) 1 := by
  rw [g, τ_eq, mul_add, mul_one, single_mul_single, mul_one, rep_mul_z]

theorem coe_φ_nf (a : ZMod 2) (b : Fin 4 → ZMod 2) :
    (φ (MvPolynomialSqZero.nf a b) : A) =
      single 1 a + ∑ i, (single (rep i) (b i) + single (rep' i) (b i)) := by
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
  have hc : ∀ u, (single 1 a + ∑ i, (single (rep i) (b i) + single (rep' i) (b i)) : A).coeff u
      = 0 := fun u ↦ by rw [hx']; rfl
  have h1 := hc 1
  have h3 := hc (r 1)
  have h4 := hc (sr 0)
  have h5 := hc (sr 3)
  have h2 := hc (r 2)
  simp (config := { decide := true }) only [Fin.sum_univ_four, coeff_add, coeff_single,
    Finsupp.single_apply, rep, rep', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Finsupp.coe_add,
    Pi.add_apply, ite_true, ite_false, add_zero, zero_add] at h1 h2 h3 h4 h5
  have ha : a = 0 := by rw [h2, add_zero] at h1; exact h1
  have hb : b = 0 := by funext i; fin_cases i <;> assumption
  subst ha hb
  simp [MvPolynomialSqZero.nf]

/-! ### The center has at most `32` elements -/

instance : Finite A :=
  Finite.of_injective (fun x : A ↦ (x.coeff : DihedralGroup 4 → ZMod 2))
    fun _ _ h ↦ GroupAlgebraFun.ext_coeff fun g ↦ congrFun h g

/-- A central element is constant on conjugacy classes. -/
theorem coeff_conj {x : A} (hx : x ∈ Subring.center A) (m h : DihedralGroup 4) :
    x.coeff (m * h * m⁻¹) = x.coeff h := by
  have hc := Subring.mem_center_iff.mp hx (single m 1)
  have := congrArg (fun y : A ↦ y.coeff (m * h)) hc
  simp only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
    inv_mul_cancel_left] at this
  exact this.symm

/-- The coefficients of a central element at the class representatives `1, r², r, t, rt`. -/
def κ (x : Subring.center A) : Fin 5 → ZMod 2 :=
  ![(x : A).coeff 1, (x : A).coeff (r 2), (x : A).coeff (r 1), (x : A).coeff (sr 0),
    (x : A).coeff (sr 3)]

theorem κ_injective : Function.Injective κ := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [κ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] at h0 h1 h2 h3 h4
  have e3 : (r 3 : DihedralGroup 4) = sr 0 * r 1 * (sr 0)⁻¹ := by decide
  have e6 : (sr 2 : DihedralGroup 4) = r 1 * sr 0 * (r 1)⁻¹ := by decide
  have e7 : (sr 1 : DihedralGroup 4) = r 1 * sr 3 * (r 1)⁻¹ := by decide
  apply Subtype.ext
  refine GroupAlgebraFun.ext_coeff fun g ↦ ?_
  rcases g with i | i <;> fin_cases i
  · exact h0
  · exact h2
  · exact h1
  · change (x : A).coeff (r 3) = (y : A).coeff (r 3)
    rw [e3, coeff_conj x.property, coeff_conj y.property]; exact h2
  · exact h3
  · change (x : A).coeff (sr 1) = (y : A).coeff (sr 1)
    rw [e7, coeff_conj x.property, coeff_conj y.property]; exact h4
  · change (x : A).coeff (sr 2) = (y : A).coeff (sr 2)
    rw [e6, coeff_conj x.property, coeff_conj y.property]; exact h3
  · exact h4

theorem ψ_bijective : Function.Bijective ψ := by
  refine ψ_injective.bijective_of_nat_card_le ?_
  rw [R_216.natCard_eq]
  calc Nat.card (Subring.center A) ≤ Nat.card (Fin 5 → ZMod 2) :=
        Nat.card_le_card_of_injective κ κ_injective
    _ = 32 := by rw [Nat.card_eq_fintype_card]; simp

end RR_230

/-- `RINGRELATION_000230`: `RING_000216` (`𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²`) `CENTER_OF`
`RING_000218` (`𝔽₂[D₄]`), via DaRT's `1, W, X, Y, Z ↦ 1, 1 + r², r + r³, t + r²t, rt + r³t`
(the class sums of `D₄`). -/
@[dart_ring_rel]
theorem RR_230 : CenterOf R_216 R_218 := ⟨RingEquiv.ofBijective RR_230.ψ RR_230.ψ_bijective⟩

end DartLean
