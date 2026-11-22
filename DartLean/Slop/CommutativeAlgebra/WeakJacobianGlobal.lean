module

public import DartLean.Slop.CommutativeAlgebra.WeakJacobianCondition

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

attribute [local instance 2000] Ring.toIntAlgebra

/-! # Matsumura, *Commutative Algebra*, Theorem 102: the weak Jacobian condition from global
derivations

* `hasWeakJacobianCondition_of_derivations_global` — **Matsumura Th. 102** (via Th. 100): a
  Noetherian ring `R` containing a field `k` of characteristic zero such that every residue field
  `R ⧸ 𝔪` at a maximal ideal is finite over `k` and every `dim R_𝔪 ≤ n`, with derivations
  `∂₁, …, ∂_n` of `R` killing `k` and elements `x₁, …, x_n` with `∂ᵢ xⱼ = δᵢⱼ`, satisfies `(WJ)`.
  For a prime `P ⊆ 𝔪` the local Th. 100 (`exists_jacobian_data_of_derivations`) applied to `R_𝔪`
  (with the derivations extended, Stacks 07PE) gives Jacobian data `fᵢ ∈ P R_𝔪`,
  `∑ₗ w_{jl} ∂ₗ`; clearing denominators `fᵢ = f'ᵢ / sᵢ`, `w_{jl} = a_{jl} / t_j`, the global
  Jacobian matrix `(∑ₗ a_{jl} ∂ₗ) f'ᵢ` is `sᵢ tⱼ` times the local one modulo `P R_𝔪`.
* `hasWeakJacobianCondition_of_derivations_of_ringKrullDim_le` — the same with `dim R ≤ n`.
* `P_136_of_derivations` — with Th. 101: if moreover `R` is regular, `R` is excellent.
-/

section Th102

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {n : ℕ}

/-- **Matsumura, *Commutative Algebra*, Theorem 102** (in the generality of Th. 100, residue fields
finite over `k`): let `R` be a Noetherian ring containing a field `k` of characteristic zero such
that for every maximal ideal `𝔪` the residue field `R ⧸ 𝔪` is finite over `k` and
`dim R_𝔪 ≤ n`, and let `∂₁, …, ∂_n` be derivations of `R` killing `k`, with elements
`x₁, …, x_n` such that `∂ᵢ xⱼ = δᵢⱼ`.  Then `R` satisfies the weak Jacobian condition `(WJ)`. -/
theorem hasWeakJacobianCondition_of_derivations_global [IsNoetherianRing R]
    (hres : ∀ m : Ideal R, m.IsMaximal → Module.Finite k (R ⧸ m))
    (hdim : ∀ (m : Ideal R) [m.IsMaximal], ringKrullDim (Localization.AtPrime m) ≤ n)
    (δ : Fin n → Derivation ℤ R R) (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) :
    HasWeakJacobianCondition R := by
  classical
  intro P hP
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
  set Rm := Localization.AtPrime m
  set ι := algebraMap R Rm with hι
  -- the derivations extended to `R_𝔪`
  let δm : Fin n → Derivation ℤ Rm Rm := fun i ↦ derivLocalization (δ i) m.primeCompl Rm
  have hδm : ∀ i a, δm i (ι a) = ι (δ i a) := fun i a ↦ derivLocalization_algebraMap _ _ _ a
  have hδmk : ∀ i c, δm i (algebraMap k Rm c) = 0 := fun i c ↦ by
    rw [IsScalarTower.algebraMap_apply k R Rm, hδm, hδk, map_zero]
  have hδmx : ∀ i j, δm i (ι (x j)) = if i = j then 1 else 0 := fun i j ↦ by
    rw [hδm, hδx]; split_ifs <;> simp
  have hresm : Module.Finite k (ResidueField Rm) := by
    have := hres m hm
    exact Module.Finite.of_surjective
      (IsScalarTower.toAlgHom k (R ⧸ m) m.ResidueField).toLinearMap
      (Ideal.bijective_algebraMap_quotient_residueField m).2
  -- the prime `P R_𝔪`
  have hdisj : Disjoint (m.primeCompl : Set R) P :=
    Set.disjoint_left.2 fun a ha haP ↦ ha (hPm haP)
  set Q := P.map ι with hQdef
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ Rm P hP hdisj
  have hQh : Q.height = P.height := IsLocalization.height_map_of_disjoint m.primeCompl P hdisj
  obtain ⟨r, f, w, hf, hdet, hr⟩ :=
    exists_jacobian_data_of_derivations δm hresm (hdim m) hδmk (fun j ↦ ι (x j)) hδmx Q
  -- clearing denominators
  choose fp hfp using fun i ↦ (IsLocalization.mem_map_algebraMap_iff m.primeCompl Rm).1 (hf i)
  choose t ht using fun b ↦ IsLocalization.exist_integer_multiples m.primeCompl Finset.univ (w b)
  choose a ha using fun b l ↦ ht b l (Finset.mem_univ l)
  set f' : Fin r → R := fun i ↦ ((fp i).1 : R) with hf'
  set s : Fin r → R := fun i ↦ ((fp i).2 : R) with hs
  have hfs : ∀ i, f i * ι (s i) = ι (f' i) := hfp
  have hwa : ∀ b l, ι (a b l) = ι (t b) * w b l := fun b l ↦ by
    rw [ha, Algebra.smul_def]
  refine ⟨r, f', fun j ↦ ∑ l, a j l • δ l, fun i ↦ (fp i).1.property, ?_, hQh ▸ hr⟩
  set π := Ideal.Quotient.mk Q
  set E : Matrix (Fin r) (Fin r) Rm := Matrix.of fun i j ↦ (∑ l, w j l • δm l) (f i) with hE
  have hπf : ∀ i, π (f i) = 0 := fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hf i)
  have hentry : ∀ i j, π (ι ((∑ l, a j l • δ l) (f' i))) =
      π (ι (s i)) * (π (ι (t j)) * π (E i j)) := by
    intro i j
    have h1 : ι ((∑ l, a j l • δ l) (f' i)) = ι (s i) * (ι (t j) * E i j) +
        f i * (ι (t j) * ∑ l, w j l * δm l (ι (s i))) := by
      rw [sum_smul_derivation_apply, hE, Matrix.of_apply, sum_smul_derivation_apply, map_sum]
      simp only [map_mul, ← hδm, ← hfs, Derivation.leibniz, smul_eq_mul, hwa, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [h1, map_add, map_mul π (f i), hπf, zero_mul, add_zero, map_mul, map_mul]
  have hunit : ∀ z : m.primeCompl, π (ι z) ≠ 0 := fun z h ↦ by
    have hu : IsUnit (π (ι z)) := (IsLocalization.map_units Rm z).map π
    rw [h] at hu
    have := Ideal.Quotient.nontrivial_iff.2 hQ.ne_top
    exact not_isUnit_zero hu
  have : IsDomain (Rm ⧸ Q) := Ideal.Quotient.isDomain Q
  intro hmem
  have h0 : π (ι (Matrix.of fun i j ↦ (∑ l, a j l • δ l) (f' i)).det) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hmem)
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  have hmat : (π.comp ι).mapMatrix (Matrix.of fun i j ↦ (∑ l, a j l • δ l) (f' i)) =
      Matrix.of fun i j ↦ π (ι (s i)) *
        (Matrix.of fun i j ↦ π (ι (t j)) * π.mapMatrix E i j) i j := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply]
    exact hentry i j
  rw [hmat, Matrix.det_mul_column, Matrix.det_mul_row, ← RingHom.map_det] at h0
  have hdetE : π E.det ≠ 0 := fun h ↦ hdet (Ideal.Quotient.eq_zero_iff_mem.1 h)
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ hunit (fp i).2)
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦ hunit (t j)) hdetE) h0

/-- **Matsumura, *Commutative Algebra*, Theorem 102** with the dimension bound `dim R ≤ n`. -/
theorem hasWeakJacobianCondition_of_derivations_of_ringKrullDim_le [IsNoetherianRing R]
    (hres : ∀ m : Ideal R, m.IsMaximal → Module.Finite k (R ⧸ m)) (hdim : ringKrullDim R ≤ n)
    (δ : Fin n → Derivation ℤ R R) (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) :
    HasWeakJacobianCondition R :=
  hasWeakJacobianCondition_of_derivations_global hres
    (fun m hm ↦ by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
      exact (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top).trans hdim)
    δ hδk x hδx

/-- **Matsumura, *Commutative Algebra*, Theorems 101 and 102**: a regular ring `R` containing a
field `k` of characteristic zero, all of whose residue fields at maximal ideals are finite over
`k` and whose localizations at maximal ideals have dimension `≤ n`, with derivations
`∂₁, …, ∂_n` killing `k` and elements `x₁, …, x_n` with `∂ᵢ xⱼ = δᵢⱼ`, is excellent. -/
theorem P_136_of_derivations [IsRegularRing R]
    (hres : ∀ m : Ideal R, m.IsMaximal → Module.Finite k (R ⧸ m))
    (hdim : ∀ (m : Ideal R) [m.IsMaximal], ringKrullDim (Localization.AtPrime m) ≤ n)
    (δ : Fin n → Derivation ℤ R R) (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) : P_136 R :=
  letI : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  P_136_of_hasWeakJacobianCondition R
    (hasWeakJacobianCondition_of_derivations_global hres hdim δ hδk x hδx)

/-- `P_136_of_derivations` with the dimension bound `dim R ≤ n`. -/
theorem P_136_of_derivations_of_ringKrullDim_le [IsRegularRing R]
    (hres : ∀ m : Ideal R, m.IsMaximal → Module.Finite k (R ⧸ m)) (hdim : ringKrullDim R ≤ n)
    (δ : Fin n → Derivation ℤ R R) (hδk : ∀ i c, δ i (algebraMap k R c) = 0) (x : Fin n → R)
    (hδx : ∀ i j, δ i (x j) = if i = j then 1 else 0) : P_136 R :=
  letI : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  P_136_of_hasWeakJacobianCondition R
    (hasWeakJacobianCondition_of_derivations_of_ringKrullDim_le hres hdim δ hδk x hδx)

end Th102

end DartLean
