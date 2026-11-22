module

public import DartLean.Slop.Rings.R_100234.NilPolyConstruction
public import DartLean.Slop.Radicals.KrempaJacobson
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.RingProperties.P_22.Def
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.LinearAlgebra.Matrix.Reindex

public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

/-!
# A ring with nil Jacobson radical whose polynomial ring has non-nil Jacobson radical

Put `R = ℚ⟨x, y, z⟩ ⧸ I` (`NilPolyConstruction`) and `N = Ā/I`, the kernel of the augmentation
`ε : R → ℚ`.  Every square matrix over `N` is nilpotent (`nilMatrix_Nb`), `J(R) ⊆ N`, and
`(x + yX + zY)` is not nilpotent in `N[X, Y]`.

Puczyłowski–Smoktunowicz (Israel J. Math. **124** (2001) 317–325) pass to a second algebra `T` to
get one variable.  We instead split into two cases:

* if every square matrix over `N[Y]` is nilpotent, the witness is `R[Y]`: `J(R[Y]) ⊆ N[Y]` is nil,
  while `J(R[Y][X]) ⊇ N[Y][X]` (Krempa, `Krempa.mem_jacobson`) contains `x + zY + yX`, which is
  not nilpotent;
* otherwise some `M ∈ M_d(N[Y])` is not nilpotent, and the witness is `M_d(R)`:
  `J(M_d(R)) = M_d(J(R))` is nil, while `J(M_d(R)[X]) ⊇ M_d(N)[X]` (Krempa again, `M_e(M_d(N))`
  being nil) contains a preimage of `M`, which is not nilpotent.

Either way: `exists_P_22_not_P_22_polynomial`.
-/

namespace DartLean

namespace R_100234

open Polynomial FA

/-- `R = ℚ⟨x, y, z⟩ ⧸ I`. -/
abbrev Rq := Iq.ringCon.Quotient

noncomputable instance (priority := high) : Semiring Rq := Ring.toSemiring

/-- The quotient map. -/
noncomputable abbrev πq : Aq →+* Rq := Iq.ringCon.mk'

theorem πq_surjective : Function.Surjective πq := Iq.ringCon.mk'_surjective

theorem πq_eq_zero {x : Aq} : πq x = 0 ↔ x ∈ Iq := by
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']

/-- The augmentation `R → ℚ`. -/
noncomputable def εq : Rq →+* ℚ :=
  Iq.ringCon.lift (eps : Aq →ₐ[ℚ] ℚ).toRingHom fun a b h => by
    have hab := (TwoSidedIdeal.rel_iff Iq a b).mp h
    have := Iq_coeff_one hab
    change eps a = eps b
    rw [eps_apply, eps_apply]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at this
    exact this

theorem εq_πq (a : Aq) : εq (πq a) = eps a := rfl

theorem εq_surjective : Function.Surjective εq := fun q =>
  ⟨πq (algebraMap ℚ Aq q), by rw [εq_πq]; exact eps.commutes q⟩

/-- `N = ker ε`. -/
noncomputable def Nb : TwoSidedIdeal Rq := TwoSidedIdeal.ker εq

theorem lift_Nb {r : Rq} (hr : r ∈ Nb) : ∃ a : Aq, a.coeff 1 = 0 ∧ πq a = r := by
  obtain ⟨a, rfl⟩ := πq_surjective r
  refine ⟨a, ?_, rfl⟩
  rw [← eps_apply, ← εq_πq]
  exact (TwoSidedIdeal.mem_ker _).mp hr

/-- **Every square matrix over `N` is nilpotent.** -/
theorem nilMatrix_Nb (d : ℕ) (M : Matrix (Fin d) (Fin d) Rq) (h : ∀ a b, M a b ∈ Nb) :
    IsNilpotent M := by
  choose g hg0 hg using fun a b => lift_Nb (h a b)
  obtain ⟨N, hN⟩ := Iq_nilMatrix d (Matrix.of g) hg0
  have hM : M = πq.mapMatrix (Matrix.of g) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (hg a b).symm
  refine ⟨N, ?_⟩
  rw [hM, ← map_pow]
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
  exact πq_eq_zero.mpr (hN a b)

theorem nilMatrix_Nb' {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Rq)
    (h : ∀ a b, M a b ∈ Nb) : IsNilpotent M := by
  set e := Fintype.equivFin ι
  have := nilMatrix_Nb _ (Matrix.reindexRingEquiv Rq e M) fun a b => h _ _
  simpa using this.map (Matrix.reindexRingEquiv Rq e).symm

/-- **`J(R) ⊆ N`.** -/
theorem jacobson_le_Nb {x : Rq} (hx : x ∈ Ring.jacobson Rq) : x ∈ Nb := by
  rw [Nb, TwoSidedIdeal.mem_ker]
  by_contra hc
  obtain ⟨y, hy⟩ := εq_surjective (-(εq x)⁻¹)
  have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y).map εq
  rw [map_add, map_one, map_mul, hy, neg_mul, inv_mul_cancel₀ hc, add_neg_cancel] at hu
  exact not_isUnit_zero hu

/-! ### Case 1: the witness `R[Y]` -/

/-- `N[Y]`, as the kernel of `R[Y] → ℚ[Y]`. -/
noncomputable def N1 : TwoSidedIdeal Rq[X] := TwoSidedIdeal.ker (mapRingHom εq)

theorem mem_N1 {p : Rq[X]} : p ∈ N1 ↔ ∀ k, p.coeff k ∈ Nb := by
  rw [N1, TwoSidedIdeal.mem_ker, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  simp [Nb, TwoSidedIdeal.mem_ker, Polynomial.coeff_map]

theorem jacobson_poly_rat {f : ℚ[X]} (hf : f ∈ Ring.jacobson ℚ[X]) : f = 0 := by
  by_contra hne
  have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf X
  have h0 := natDegree_eq_zero_of_isUnit hu
  have hdeg : (1 + X * f).natDegree = f.natDegree + 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_X_mul hne]
    · rw [natDegree_X_mul hne]; simp
  omega

theorem jacobson_poly_le_N1 {p : Rq[X]} (hp : p ∈ Ring.jacobson Rq[X]) : p ∈ N1 := by
  rw [N1, TwoSidedIdeal.mem_ker]
  apply jacobson_poly_rat
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro z
  obtain ⟨y, rfl⟩ := Polynomial.map_surjective εq εq_surjective z
  have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hp y).map (mapRingHom εq)
  simpa using this

theorem isNilpotent_of_fin_one {S : Type*} [Ring S] (x : S)
    (h : IsNilpotent (Matrix.of fun _ _ : Fin 1 => x)) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ k, (Matrix.of fun _ _ : Fin 1 => x) ^ k = Matrix.of fun _ _ => x ^ k := by
    intro k
    induction k with
    | zero => ext a b; fin_cases a; fin_cases b; simp
    | succ k ih => rw [pow_succ, ih]; ext a b; simp [Matrix.mul_apply, pow_succ]
  refine ⟨n, ?_⟩
  have := congrFun (congrFun (key n ▸ hn) 0) 0
  simpa using this

/-- The coefficients of `x + yX + zY`, read in `R[Y]`, lie in `N[Y]`. -/
theorem Xi_coeff_mem_N1 (k : ℕ) : ((Xi ℚ).map (mapRingHom πq)).coeff k ∈ N1 := by
  rw [mem_N1]
  intro b
  rw [Polynomial.coeff_map, coe_mapRingHom, Polynomial.coeff_map, Nb, TwoSidedIdeal.mem_ker, εq_πq, eps_apply]
  have := coeff_Xi_pow (K := ℚ) 1 k b
  rw [pow_one] at this
  rw [this]
  have hW := isHomog_W (K := ℚ) (n := trip 1 k b) (m := 1) (by simp [tot, trip]; ring)
  by_contra hc
  have := hW 1 (Finsupp.mem_support_iff.mpr hc)
  simp at this

theorem Xi_map_not_nilpotent : ¬ IsNilpotent ((Xi ℚ).map (mapRingHom πq)) := by
  rintro ⟨n, hn⟩
  obtain ⟨N, hnN, a, b, hab⟩ := Xi_pow_not_mem n
  apply hab
  rw [← πq_eq_zero]
  have hN : ((Xi ℚ).map (mapRingHom πq)) ^ N = 0 := by
    rw [← Nat.sub_add_cancel hnN, pow_add, hn, mul_zero]
  rw [← Polynomial.map_pow] at hN
  have := congrArg (fun p => (p.coeff a).coeff b) hN
  simp only [Polynomial.coeff_map, coe_mapRingHom, Polynomial.coeff_zero] at this
  exact this

theorem case1 (hc : ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) Rq[X]), (∀ a b, M a b ∈ N1) →
    IsNilpotent M) : P_22.left Rq[X] ∧ ¬ P_22.left (Polynomial (Polynomial Rq)) := by
  refine ⟨fun p hp => isNilpotent_of_fin_one p (hc 1 _ fun _ _ => jacobson_poly_le_N1 hp),
    fun h => Xi_map_not_nilpotent (h _ ?_)⟩
  exact Krempa.mem_jacobson N1 hc Xi_coeff_mem_N1

/-! ### Case 2: the witness `M_d(R)` -/

section Case2

variable (d : ℕ)

/-- `M_d(N)`, as the kernel of `M_d(R) → M_d(ℚ)`. -/
noncomputable def N2 : TwoSidedIdeal (Matrix (Fin d) (Fin d) Rq) :=
  TwoSidedIdeal.ker (εq.mapMatrix : Matrix (Fin d) (Fin d) Rq →+* Matrix (Fin d) (Fin d) ℚ)

theorem mem_N2 {Q : Matrix (Fin d) (Fin d) Rq} : Q ∈ N2 d ↔ ∀ a b, Q a b ∈ Nb := by
  rw [N2, TwoSidedIdeal.mem_ker]
  constructor
  · intro h a b
    have := congrFun (congrFun h a) b
    simpa [Nb, TwoSidedIdeal.mem_ker] using this
  · intro h
    ext a b
    have := h a b
    simpa [Nb, TwoSidedIdeal.mem_ker] using this

theorem nilMatrix_N2 (e : ℕ) (Q : Matrix (Fin e) (Fin e) (Matrix (Fin d) (Fin d) Rq))
    (hQ : ∀ a b, Q a b ∈ N2 d) : IsNilpotent Q := by
  have := nilMatrix_Nb' (Matrix.compRingEquiv (Fin e) (Fin d) Rq Q) fun ab ab' =>
    (mem_N2 d).mp (hQ ab.1 ab'.1) ab.2 ab'.2
  simpa using this.map (Matrix.compRingEquiv (Fin e) (Fin d) Rq).symm

/-- `M_d(R)[X] → M_d(R[X])`, `X ↦ X · 1`. -/
noncomputable def θ : (Matrix (Fin d) (Fin d) Rq)[X] →+* Matrix (Fin d) (Fin d) Rq[X] :=
  eval₂RingHom' (C : Rq →+* Rq[X]).mapMatrix (Matrix.scalar (Fin d) X) fun _ =>
    (Matrix.scalar_commute (n := Fin d) (X : Rq[X]) (fun r => commute_X r) _).symm

theorem θ_C_mul_X_pow (A : Matrix (Fin d) (Fin d) Rq) (k : ℕ) (a b : Fin d) :
    θ d (Polynomial.C A * X ^ k) a b = Polynomial.C (A a b) * X ^ k := by
  simp only [θ, map_mul, map_pow, eval₂RingHom'_apply, eval₂_C, eval₂_X]
  rw [← map_pow, Matrix.scalar_apply, Matrix.mul_diagonal]
  simp

theorem exists_θ_preimage (M : Matrix (Fin d) (Fin d) Rq[X]) :
    ∃ Ψ : (Matrix (Fin d) (Fin d) Rq)[X], θ d Ψ = M ∧ ∀ k, Ψ.coeff k = M.map (·.coeff k) := by
  classical
  set D := (Finset.univ : Finset (Fin d × Fin d)).sup fun ab => (M ab.1 ab.2).natDegree
  refine ⟨∑ k ∈ Finset.range (D + 1), Polynomial.C (M.map (·.coeff k)) * X ^ k, ?_, ?_⟩
  · ext a b : 1
    rw [map_sum, Matrix.sum_apply]
    simp only [θ_C_mul_X_pow, Matrix.map_apply]
    have hdeg : (M a b).natDegree < D + 1 := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun ab : Fin d × Fin d => (M ab.1 ab.2).natDegree)
        (Finset.mem_univ (a, b)))
    conv_rhs => rw [(M a b).as_sum_range' (D + 1) hdeg]
    exact Finset.sum_congr rfl fun k _ => C_mul_X_pow_eq_monomial
  · intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · ext a b
      simp only [Matrix.zero_apply, Matrix.map_apply]
      refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      have := Finset.le_sup (f := fun ab : Fin d × Fin d => (M ab.1 ab.2).natDegree)
        (Finset.mem_univ (a, b))
      simp only [Finset.mem_range] at hk
      simp only at this
      omega

theorem case2 (M : Matrix (Fin d) (Fin d) Rq[X]) (hM : ∀ a b, M a b ∈ N1)
    (hMn : ¬ IsNilpotent M) :
    P_22.left (Matrix (Fin d) (Fin d) Rq) ∧ ¬ P_22.left (Matrix (Fin d) (Fin d) Rq)[X] := by
  constructor
  · intro Q hQ
    rw [ring_jacobson_matrix, Ideal.mem_matrix] at hQ
    exact nilMatrix_Nb d Q fun a b => jacobson_le_Nb (hQ a b)
  · intro h
    obtain ⟨Ψ, hΨ, hcoeff⟩ := exists_θ_preimage d M
    refine hMn (hΨ ▸ (h Ψ ?_).map (θ d))
    refine Krempa.mem_jacobson (N2 d) (nilMatrix_N2 d) fun k => ?_
    rw [hcoeff, mem_N2]
    intro a b
    exact mem_N1.mp (hM a b) k

end Case2

/-- **A ring with nil Jacobson radical whose polynomial ring has a non-nil Jacobson radical.** -/
theorem exists_P_22_not_P_22_polynomial :
    ∃ (S : Type) (_ : Ring S), P_22.left S ∧ ¬ P_22.left S[X] := by
  by_cases hc : ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) Rq[X]), (∀ a b, M a b ∈ N1) →
      IsNilpotent M
  · exact ⟨Rq[X], inferInstance, case1 hc⟩
  · push Not at hc
    obtain ⟨d, M, hM, hMn⟩ := hc
    exact ⟨Matrix (Fin d) (Fin d) Rq, inferInstance, case2 d M hM hMn⟩

end R_100234

end DartLean
