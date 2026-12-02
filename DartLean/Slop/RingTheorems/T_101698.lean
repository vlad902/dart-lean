module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_101195
public import Mathlib.RingTheory.Polynomial.Opposites

@[expose] public section

namespace DartLean

/-! # Principally injective quasi-duo rings with regular top are McCoy

A maximal right ideal contains the coefficients of the right factor. In the regular
reduced quotient modulo the Jacobson radical, principal right ideals have central
idempotent generators. Their complements give a common annihilator modulo the radical
that is nonzero modulo the maximal ideal. Principal injectivity identifies the radical
with the left singular ideal, so a finite intersection of essential annihilators gives
a common annihilator in the ring.

The radical step uses Nicholson and Yousif, *Principally injective rings*, Theorem 2.1.
No published source for the full implication is known.
-/

open Polynomial MulOpposite

variable {R : Type*} [Ring R]

private theorem exists_mul_mem_jacobson (hqd : P_96.left R) (h31 : P_31 R)
    {M : Ideal Rᵐᵒᵖ} (hM : M.IsMaximal) (F : Finset R)
    (hF : ∀ b ∈ F, op b ∈ M) :
    ∃ a : R, op a ∉ M ∧ ∀ b ∈ F, a * b ∈ Ring.jacobson R := by
  classical
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hred : IsReduced (R ⧸ Ring.jacobson R) :=
    YuQD.isReduced_quotient_jacobson_of_P_96_left hqd
  induction F using Finset.induction_on with
  | empty => exact ⟨1, fun h => hM.ne_top (M.eq_top_of_isUnit_mem h isUnit_one), by simp⟩
  | @insert b F hb ih =>
    obtain ⟨a, ha, haF⟩ := ih (fun c hc => hF c (Finset.mem_insert_of_mem hc))
    obtain ⟨q, hq⟩ := h31 (π b)
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective q
    let d := b * v
    have hdb : π d * π b = π b := by rw [show π d = π b * π v from map_mul _ _ _]; exact hq.symm
    have hd : π d * π d = π d := by
      calc
        π d * π d = π d * (π b * π v) := by rw [map_mul π b v]
        _ = π d * π b * π v := (mul_assoc _ _ _).symm
        _ = π d := by rw [hdb, map_mul π b v]
    have hdM : op d ∈ M := M.mul_mem_left (op v) (hF b (Finset.mem_insert_self _ _))
    refine ⟨(1 - d) * a, ?_, ?_⟩
    · intro h
      have h' : op (d * a) ∈ M := M.mul_mem_left (op a) hdM
      have hsum : (1 - d) * a + d * a = a := by noncomm_ring
      exact ha (by simpa only [← op_add, hsum] using M.add_mem h h')
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [show (1 - d) * a * c = a * c - d * a * c by noncomm_ring]
        rw [map_sub, map_mul, map_mul, map_mul,
          SquareFreeMcCoy.mul_comm_of_idempotent hd (π a), mul_assoc, hdb, sub_self]
      · rw [mul_assoc]
        exact (Ring.jacobson R).mul_mem_left _ (haF c hc)

private theorem exists_common_left_annihilator (h95 : P_95.left R) (F : Finset R)
    {a : R} (ha : a ∉ Ring.jacobson R) (hF : ∀ b ∈ F, a * b ∈ Ring.jacobson R) :
    ∃ x : R, x * a ≠ 0 ∧ ∀ b ∈ F, (x * a) * b = 0 := by
  classical
  let A (G : Finset R) : Ideal R := leftAnnihilator ((fun b => a * b) '' (G : Set R))
  have hess (G : Finset R) (hG : G ⊆ F) : IsEssential (A G) := by
    induction G using Finset.induction_on with
    | empty =>
      have heq : A ∅ = ⊤ := by ext x; simp [A, mem_leftAnnihilator]
      rw [heq]
      exact isEssential_top
    | @insert b G hb ih =>
      have heq : A (insert b G) = leftAnnihilator {a * b} ⊓ A G := by
        ext x
        simp [A, mem_leftAnnihilator]
      rw [heq]
      exact essential_inf (isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective h95
        (hF b (hG (Finset.mem_insert_self _ _))))
        (ih (fun c hc => hG (Finset.mem_insert_of_mem hc)))
  by_contra hn
  push Not at hn
  apply ha (mem_jacobson_of_isEssential_leftAnnihilator_pInjective h95
    ((hess F (fun _ hx => hx)).mono ?_))
  intro x hx
  apply mem_leftAnnihilator_singleton.mpr
  by_contra hx0
  obtain ⟨b, hb, hxb⟩ := hn x hx0
  apply hxb
  rw [mul_assoc]
  exact mem_leftAnnihilator.mp hx _ ⟨b, hb, rfl⟩

/-- Left principal injectivity, left quasi-duo and top regularity imply left McCoy. -/
@[dart_ring_theorem]
theorem T_101698 : P_95.left R ∧ P_96.left R ∧ P_31 R → P_156.left R := by
  classical
  rintro ⟨h95, h96, h31⟩ f g hf _ hfg
  have hqd := AbelianTopFPF.P_96_right_of_P_31_of_P_96_left h31 h96
  let G := opRingEquiv R (op g)
  let H := opRingEquiv R (op f)
  have hH : H ≠ 0 := by
    rw [show H = opRingEquiv R (op f) from rfl, Ne, map_eq_zero_iff _ (opRingEquiv R).injective]
    simpa using hf
  have hGH : G * H = 0 := by
    change opRingEquiv R (op g) * opRingEquiv R (op f) = 0
    rw [← map_mul, ← op_mul, hfg, op_zero, map_zero]
  obtain ⟨M, hM, hMg⟩ := SquareFreeMcCoy.exists_isMaximal_coeff_mem_of_smul hqd G H.coeff
    (n₀ := H.natDegree) (leadingCoeff_ne_zero.mpr hH)
    (N := H.natDegree) (fun _ => coeff_eq_zero_of_natDegree_lt)
    (fun n => by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap, smul_eq_mul, ← coeff_mul, hGH, coeff_zero])
  obtain ⟨a, ha, haG⟩ := exists_mul_mem_jacobson h96 h31 hM (g.support.image g.coeff)
    (fun b hb => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
      simpa [G] using hMg i)
  have hJ : ∀ b ∈ g.support.image g.coeff, a * b ∈ Ring.jacobson R := haG
  obtain ⟨x, hx, hrg⟩ := exists_common_left_annihilator h95 _ (by
    intro h
    exact ha (Ring.jacobson_le_of_isMaximal M
      ((TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mpr h))) hJ
  refine ⟨x * a, hx, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_zero]
  by_cases hi : i ∈ g.support
  · exact hrg _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · rw [notMem_support_iff.mp hi, mul_zero]

/-- Right principal injectivity, right quasi-duo and top regularity imply right McCoy. -/
theorem T_101698_mirror : P_95.right R ∧ P_96.right R ∧ P_31 R → P_156.right R :=
  fun ⟨h95, h96, h31⟩ => T_101698 (R := Rᵐᵒᵖ) ⟨h95, h96, P_31.symmetric h31⟩

end DartLean
