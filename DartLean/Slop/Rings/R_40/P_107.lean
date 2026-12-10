module

public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Rings.R_54.NotBaer
public import DartLean.Slop.Rings.R_54.Properties
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_81.Meta
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000040 = M₂(R_54)` is not simple-injective (`PROP_000107`, both sides)

## Not CS, hence not continuous

`R_54 = T(D, V)` with `D = ℤ_(2)`, `V = ℤ(2^∞)`.  Since `D` is not complete, `End_D(V) = ℤ_[2]`
is strictly bigger than `D`; `R_54.β ∈ ℤ_[2]` is not even "`D`-rational" (`R_54/NotBaer.lean`), and
the map `f : 0 ⊕ V → R_54`, `(0, v) ↦ (0, β v)` does not extend to `R_54` (`R_54.not_baer`).

Its graph gives a left ideal of `M₂(R_54)`,
`L = {A | A i 0 = inr sᵢ, A i 1 = inr (β sᵢ)}`,
which is **not essential in any direct summand** (condition `C1` fails): if `L ≤ M₂(R_54) e` with
`e` idempotent, then `A e = A` for the matrices `A = [[inr v, inr (β v)], [0, 0]] ∈ L`, and the
choice of `β` forces the first coordinate of `e` to be the identity matrix; so `e = 1 + N` with
`N² = 0`, `e` is a unit, and the summand is everything.  But `L` meets the nonzero left ideal
`M₂(R_54) E₂₂` trivially, so it is not essential in `M₂(R_54)`.

This is a direct instance of Utumi, *On continuous rings and self injective rings*, Trans. AMS 118
(1965), 158–173, Cor. 8.4 (`M₂(R)` continuous ⇒ `R` self-injective).  Since `R_54` is commutative,
`M₂(R_54)` is isomorphic to its opposite (transposition), so the cell holds on both sides.  Only
the `PROP_000107` cells are tagged: with Kasch (`RR_242`, `MP_2_P_81`) the closure derives not dual,
not continuous, not CS and not F-injective from them.

## Kasch, but neither dual nor simple-injective

`R_54` is Kasch (`P_81_left_R_54`), and Kasch passes to matrix rings (`MP_2_P_81`).  A left
simple-injective left Kasch ring is left dual (Nicholson–Yousif, *Quasi-Frobenius Rings*,
Lemma 6.13), while `M₂(R_54)` is not left dual (it would then be dual on both sides by
transposition, hence continuous by `T_200`, but it is not even CS).  So `M₂(R_54)` is not left
simple-injective, although `R_54` is (`P_107_left_R_54`). -/

namespace FIInjective

/-- **Nicholson & Yousif, *Quasi-Frobenius Rings*, Lemma 6.13 (1)⇒(3)**, mirrored to the left: a
left simple-injective (`P_107`), left Kasch (`P_81`) ring is a left dual ring. -/
theorem isLeftDualRing_of_p107_of_p81.{u} {R : Type u} [Ring R] (hfi : P_107.{u}.left R)
    (hk : P_81.left R) : IsLeftDualRing R :=
  isLeftDualRing_of_simple_extends hfi hk

end FIInjective

namespace R_54

/-- `M₂(R_54)` over the underlying `TrivSqZeroExt` type (definitionally `R_40`). -/
abbrev M2 := Matrix (Fin 2) (Fin 2) (TrivSqZeroExt R_69 Zpinf)

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_54` (definitionally `R_54`). -/
local notation "TZ2" => TrivSqZeroExt R_69 Zpinf

/-! ### Elementwise arithmetic in `R_54` -/

theorem mul_eq_zero_of_fst {x y : TZ2} (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [hx, hy]
  · simp [hx, hy]

theorem eq_inr_of_fst {x : TZ2} (h : x.fst = 0) : x = inr x.snd :=
  TrivSqZeroExt.ext (by simp [h]) (by simp)

/-! ### The left ideal `L` of `M₂(R_54)` -/

/-- The graph of `(0, v) ↦ (0, β v)`, as a left ideal of `M₂(R_54)`: every row has the shape
`(inr s, inr (β s))`. -/
noncomputable def L : Ideal M2 where
  carrier := {A | ∀ i, (A i 0).fst = 0 ∧ A i 1 = inr (β • (A i 0).snd)}
  zero_mem' i := by simp
  add_mem' {A B} hA hB i := by
    refine ⟨by simp [(hA i).1, (hB i).1], ?_⟩
    simp only [Matrix.add_apply, snd_add, smul_add, inr_add, (hA i).2, (hB i).2]
  smul_mem' B A hA i := by
    have h0 : ∀ k, A k 0 = inr (A k 0).snd := fun k ↦ eq_inr_of_fst (hA k).1
    simp only [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0 0, h0 1, (hA 0).2, (hA 1).2]
    simp only [mul_inr', fst_inr, true_and, ← inr_add, snd_inr, smul_add,
      smul_β_comm]

theorem mem_L_row (v : Zpinf) : (!![inr v, inr (β • v); 0, 0] : M2) ∈ L := by
  intro i
  fin_cases i <;> simp

/-- `L` meets `M₂(R_54) E₂₂` (matrices with zero first column) trivially. -/
theorem L_inf_span_E22 :
    L ⊓ Ideal.span {(!![0, 0; 0, 1] : M2)} = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨hL, hK⟩ := Submodule.mem_inf.mp hA
  obtain ⟨B, rfl⟩ := Ideal.mem_span_singleton'.mp hK
  have hcol : ∀ i, (B * !![0, 0; 0, 1] : M2) i 0 = 0 := by
    intro i; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Submodule.mem_bot]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases j
  · exact hcol i
  · change (B * !![0, 0; 0, 1] : M2) i 1 = 0
    rw [(hL i).2, hcol i]
    simp

/-- **`M₂(R_54)` is not a CS ring** (condition `C1` fails for `L`). -/
theorem not_isCSRing_M2 : ¬ IsCSRing M2 := by
  intro hcs
  obtain ⟨D, ⟨D', hDD'⟩, hLD, hess⟩ := hcs L
  obtain ⟨e, heD, hid⟩ := T_200.exists_idem_of_isCompl hDD'
  -- `A e = A` for the test matrices `A = [[inr v, inr (β v)], [0, 0]]`.
  have htest : ∀ v : Zpinf,
      (e 0 0).fst • v + (e 1 0).fst • (β • v) = v ∧
      (e 0 1).fst • v + (e 1 1).fst • (β • v) = β • v := by
    intro v
    have h := hid _ (hLD (mem_L_row v))
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      inr_mul', ← inr_add] at h00 h01
    exact ⟨inr_injective h00, inr_injective h01⟩
  have hA := indep (a := (e 0 0).fst - 1) (c := (e 1 0).fst) fun v ↦ by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, (htest v).1, sub_self]
  have hB := indep (a := (e 0 1).fst) (c := (e 1 1).fst - 1) fun v ↦ by
    rw [sub_smul, one_smul, ← add_sub_assoc, (htest v).2, sub_self]
  -- So `e = 1 + N` with `N` having first coordinates zero, hence `N * N = 0`.
  set N : M2 := e - 1 with hN
  have hNfst : ∀ i j, (N i j).fst = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.sub_apply, sub_eq_zero.mp hA.1, hA.2, hB.1, sub_eq_zero.mp hB.2]
  have hNN : N * N = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.mul_apply, mul_eq_zero_of_fst (hNfst _ _) (hNfst _ _)]
  have hone : (1 - N) * e = 1 := by
    have he : e = 1 + N := by rw [hN]; abel
    rw [he, sub_mul, one_mul, mul_add, mul_one, hNN, add_zero, add_sub_cancel_right]
  have h1D : (1 : M2) ∈ D := by
    rw [← hone]; exact D.smul_mem (1 - N) heD
  have hDtop : D = ⊤ := (Ideal.eq_top_iff_one D).mpr h1D
  refine hess (Ideal.span {(!![0, 0; 0, 1] : M2)}) (hDtop ▸ le_top) ?_ L_inf_span_E22
  rw [Ne, Ideal.span_singleton_eq_bot]
  intro h
  have := congrFun (congrFun h 1) 1
  simp at this

theorem not_P_92_M2 : ¬ P_92.left M2 := fun h ↦ not_isCSRing_M2 h.1

/-- `M₂(R_54)` (lifted to any universe) is not left dual. -/
theorem not_P_91_left_matrix_ulift.{u} :
    ¬ P_91.left (Matrix (Fin 2) (Fin 2) (ULift.{u} R_54)) := fun hl => by
  let M' := Matrix (Fin 2) (Fin 2) (ULift.{u} R_54)
  have hr : (P_91 : RingProperty).right M' :=
    (P_91 : RingProperty).well_defined (Matrix.transposeRingEquiv (Fin 2) (ULift.{u} R_54)) hl
  have h92 : (P_92 : RingProperty).left M' := (T_200 ⟨hl, hr⟩).1
  let e : M' ≃+* ULift.{u} M2 :=
    (ULift.ringEquiv (R := R_54)).mapMatrix.trans ULift.ringEquiv.symm
  exact not_P_92_M2 (P_92.ulift_iff.mp ((P_92 : RingProperty).well_defined e h92))

/-- `M₂(R_54)` (lifted to any universe) is left Kasch. -/
theorem P_81_left_matrix_ulift.{u} : P_81.left (Matrix (Fin 2) (Fin 2) (ULift.{u} R_54)) :=
  MP_2_P_81 (R := ULift.{u} R_54) 2 two_pos (P_81.ulift_iff.mpr P_81_left_R_54)

/-- `M₂(R_54)` is not left simple-injective. -/
theorem not_P_107_left_matrix_ulift.{u} :
    ¬ P_107.left (Matrix (Fin 2) (Fin 2) (ULift.{u} R_54)) := fun h =>
  not_P_91_left_matrix_ulift (isLeftDualRing_iff.mpr
    (FIInjective.isLeftDualRing_of_p107_of_p81 h P_81_left_matrix_ulift))

end R_54

/-- Transposition: `R_40 ≃+* R_40ᵐᵒᵖ` (`R_54` is commutative). -/
noncomputable def R_40.transposeEquiv : R_40 ≃+* R_40ᵐᵒᵖ :=
  Matrix.transposeRingEquiv (Fin 2) R_54

/-- `M₂(ULift R_54) ≃+* R_40`. -/
noncomputable def R_40.uliftEquiv : Matrix (Fin 2) (Fin 2) (ULift.{0} R_54) ≃+* R_40 :=
  (ULift.ringEquiv (R := R_54)).mapMatrix

/-- `PROP_000107` (simple-injective) fails on the left for `RING_000040`. -/
@[dart_ring_property]
theorem not_P_107_left_R_40 : ¬ P_107.left R_40 := fun h ↦
  R_54.not_P_107_left_matrix_ulift.{0}
    ((P_107 : RingProperty).well_defined R_40.uliftEquiv.symm h)

/-- `PROP_000107` (simple-injective) fails on the right for `RING_000040` (transposition); this is
DaRT's stored cell. -/
@[dart_ring_property]
theorem not_P_107_right_R_40 : ¬ P_107.right R_40 := fun h ↦
  not_P_107_left_R_40 ((P_107 : RingProperty).well_defined R_40.transposeEquiv.symm h)

end DartLean
