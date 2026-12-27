module

public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Rings.R_186.P_26
public import DartLean.Slop.Rings.R_187.Def
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_187.Core

/-! ### `A = ℚ[a,b,c]/(a² - a + bc)` as the quadratic extension `K[X]/(g)`, `K = ℚ[b,c]` -/

/-- `K = ℚ[b, c]`, with `b = X 0`, `c = X 1`. -/
abbrev K := MvPolynomial (Fin 2) ℚ

/-- `A = ℚ[a,b,c] ⧸ (a² - a + bc)` presented as `K[X] ⧸ (g)` with `g = X² - X + C (bc)`
monic quadratic (`R_186.Core.g`, `R_186.Core.g_monic`). -/
abbrev Aq := Polynomial K ⧸ (Ideal.span {R_186.Core.g} : Ideal (Polynomial K))

/-- `ι : K → Aq`, the structure map; `ι (X 0) = b̄`, `ι (X 1) = c̄`. -/
noncomputable abbrev ι : K →+* Aq := (Ideal.Quotient.mk _).comp Polynomial.C

/-- `α ∈ Aq`, the image of `a`. -/
noncomputable abbrev α : Aq := Ideal.Quotient.mk _ Polynomial.X

theorem alpha_rel : α ^ 2 - α + ι (X 0) * ι (X 1) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {R_186.Core.g}))
      (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (X 0 * X 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  simpa only [map_add, map_sub, map_pow, RingHom.comp_apply, map_mul] using h

/-! #### Coordinates over `K` -/

theorem exists_coords (x : Aq) : ∃ p q : K, x = ι p + ι q * α := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  set Q := P %ₘ R_186.Core.g with hQdef
  refine ⟨Q.coeff 0, Q.coeff 1, ?_⟩
  have hmod : (Ideal.Quotient.mk (Ideal.span {R_186.Core.g})) P
      = (Ideal.Quotient.mk (Ideal.span {R_186.Core.g})) Q := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hQdef]
    exact ⟨P /ₘ R_186.Core.g, by rw [Polynomial.modByMonic_eq_sub_mul_div P R_186.Core.g]; ring⟩
  have hg1 : R_186.Core.g ≠ 1 := by
    intro h
    have h2 := R_186.Core.g_natDegree
    rw [h] at h2
    simp at h2
  have hdeg : Q.natDegree ≤ 1 := by
    have h2 := Polynomial.natDegree_modByMonic_lt P R_186.Core.g_monic hg1
    rw [R_186.Core.g_natDegree, ← hQdef] at h2
    omega
  rw [hmod]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [map_add, map_mul, RingHom.comp_apply]
  ring

theorem coords_eq_zero {p q : K} (h : ι p + ι q * α = 0) : p = 0 ∧ q = 0 := by
  have h' : (Ideal.Quotient.mk (Ideal.span {R_186.Core.g}))
      (Polynomial.C p + Polynomial.C q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, RingHom.comp_apply] using h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h'
  have hz : Polynomial.C p + Polynomial.C q * Polynomial.X = 0 := by
    by_contra hne
    refine R_186.Core.g_monic.not_dvd_of_natDegree_lt hne ?_ h'
    rw [R_186.Core.g_natDegree]
    have hle : (Polynomial.C p + Polynomial.C q * Polynomial.X).natDegree ≤ 1 := by
      compute_degree
    omega
  refine ⟨?_, ?_⟩
  · have h2 := congrArg (fun r => r.coeff 0) hz
    simpa using h2
  · have h2 := congrArg (fun r => r.coeff 1) hz
    simpa using h2

theorem coords_inj {p q p' q' : K} (h : ι p + ι q * α = ι p' + ι q' * α) :
    p = p' ∧ q = q' := by
  have h0 : ι (p - p') + ι (q - q') * α = 0 := by
    rw [map_sub, map_sub]
    linear_combination h
  obtain ⟨h1, h2⟩ := coords_eq_zero h0
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

theorem coords_mul (p q p' q' : K) :
    (ι p + ι q * α) * (ι p' + ι q' * α)
      = ι (p * p' - X 0 * X 1 * (q * q')) + ι (p * q' + q * p' + q * q') * α := by
  have h := alpha_rel
  simp only [map_add, map_sub, map_mul]
  linear_combination (ι q * ι q') * h

/-! #### The norm form of the quadratic extension -/

/-- The norm form: `N(p + qα) = p² + pq + bc·q²`, for `α` a root of `X² - X + bc`
(so `α + ᾱ = 1` and `α·ᾱ = bc`). -/
noncomputable def nrm (p q : K) : K := p ^ 2 + p * q + X 0 * X 1 * q ^ 2

theorem nrm_mul (p q p' q' : K) :
    nrm (p * p' - X 0 * X 1 * (q * q')) (p * q' + q * p' + q * q') = nrm p q * nrm p' q' := by
  simp only [nrm]
  ring

/-- `(p + qα)·((p + q) - qα) = N(p, q)`: the norm is a "denominator" for `p + qα`. -/
theorem mul_conj (p q : K) :
    (ι p + ι q * α) * (ι (p + q) + ι (-q) * α) = ι (nrm p q) := by
  rw [coords_mul]
  have e1 : p * (p + q) - X 0 * X 1 * (q * -q) = nrm p q := by simp only [nrm]; ring
  have e2 : p * -q + q * (p + q) + q * -q = 0 := by ring
  rw [e1, e2, map_zero]
  ring

theorem isUnit_of_isUnit_nrm {p q : K} (h : IsUnit (nrm p q)) : IsUnit (ι p + ι q * α) := by
  obtain ⟨u, hu⟩ := h.map ι
  have key : (ι p + ι q * α) * ((ι (p + q) + ι (-q) * α) * (↑u⁻¹ : Aq)) = 1 := by
    rw [show (ι p + ι q * α) * ((ι (p + q) + ι (-q) * α) * (↑u⁻¹ : Aq))
        = ((ι p + ι q * α) * (ι (p + q) + ι (-q) * α)) * (↑u⁻¹ : Aq) from by ring,
      mul_conj, ← hu, Units.mul_inv]
  have key' : ((ι (p + q) + ι (-q) * α) * (↑u⁻¹ : Aq)) * (ι p + ι q * α) = 1 := by
    rw [← key]; ring
  exact ⟨⟨_, _, key, key'⟩, rfl⟩

/-- Divisibility in `Aq` implies divisibility of the norms in `K`. -/
theorem nrm_dvd_nrm_of_dvd {p q p' q' : K} (h : (ι p + ι q * α) ∣ (ι p' + ι q' * α)) :
    nrm p q ∣ nrm p' q' := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨p₁, q₁, rfl⟩ := exists_coords z
  rw [coords_mul] at hz
  obtain ⟨e1, e2⟩ := coords_inj hz
  exact ⟨nrm p₁ q₁, by rw [e1, e2, nrm_mul]⟩

/-- Convenient form: `π ∣ y` and a coordinate presentation of `y` give a norm divisibility. -/
theorem nrm_dvd_nrm_of_dvd' {p q : K} {y : Aq} (p' q' : K) (h : (ι p + ι q * α) ∣ y)
    (hy : y = ι p' + ι q' * α) : nrm p q ∣ nrm p' q' :=
  nrm_dvd_nrm_of_dvd (hy ▸ h)

theorem nrm_zero_one : nrm 0 1 = X 0 * X 1 := by simp [nrm]

theorem nrm_X_zero (i : Fin 2) : nrm (X i) 0 = (X i : K) ^ 2 := by simp [nrm]

theorem nrm_one_zero : nrm 1 0 = 1 := by simp [nrm]

theorem alpha_eq_coords : α = ι (0 : K) + ι (1 : K) * α := by
  rw [map_zero, map_one]; ring

theorem one_eq_coords : (1 : Aq) = ι (1 : K) + ι (0 : K) * α := by
  rw [map_zero, map_one]; ring

theorem iX_eq_coords (i : Fin 2) : ι (X i) = ι (X i) + ι (0 : K) * α := by
  rw [map_zero]; ring

/-! #### Degrees in `K = ℚ[b, c]`

The obstruction: a common divisor of `ā` and `b̄` in `A` has norm dividing both `bc` and `b²`,
and the norm form `p² + pq + bc·q²` cannot look like `λ·b`. -/

theorem degreeOf_bc (i : Fin 2) : degreeOf i (X 0 * X 1 : K) = 1 := by
  classical
  rw [degreeOf_mul_eq (X_ne_zero 0) (X_ne_zero 1)]
  fin_cases i <;> simp [degreeOf_X]

theorem bc_ne_zero : (X 0 * X 1 : K) ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)

/-- **The key degree computation.**  If the norm form `p² + pq + bc·q²` does not involve one of
the two variables at all, then `q = 0`: in that variable the three summands have degrees `2m`,
`m + n` and `2n + 1`, and by parity the larger of `2m`, `2n + 1` is attained by exactly one
summand, so it cannot cancel. -/
theorem nrm_q_eq_zero {i : Fin 2} {p q : K} (h : degreeOf i (nrm p q) = 0) : q = 0 := by
  by_contra hq
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq
  have h3 : degreeOf i (X 0 * X 1 * q ^ 2 : K) = 1 + 2 * degreeOf i q := by
    rw [degreeOf_mul_eq bc_ne_zero hq2, degreeOf_bc, degreeOf_pow_eq _ _ _ hq]
  by_cases hp : p = 0
  · rw [show nrm p q = X 0 * X 1 * q ^ 2 from by rw [hp, nrm]; ring, h3] at h
    omega
  · have hp2 : degreeOf i (p ^ 2) = 2 * degreeOf i p := degreeOf_pow_eq _ _ _ hp
    have hpq : degreeOf i (p * q) = degreeOf i p + degreeOf i q := degreeOf_mul_eq hp hq
    rcases le_or_gt (degreeOf i p) (degreeOf i q) with hmn | hmn
    · have hlt : degreeOf i (p ^ 2 + p * q) < degreeOf i (X 0 * X 1 * q ^ 2 : K) :=
        lt_of_le_of_lt (degreeOf_add_le _ _ _)
          (by rw [h3, hp2, hpq]; exact Nat.max_lt.mpr ⟨by omega, by omega⟩)
      rw [show nrm p q = X 0 * X 1 * q ^ 2 + (p ^ 2 + p * q) from by rw [nrm]; ring,
        degreeOf_add_eq_of_degreeOf_lt hlt, h3] at h
      omega
    · have hlt : degreeOf i (p * q + X 0 * X 1 * q ^ 2) < degreeOf i (p ^ 2) :=
        lt_of_le_of_lt (degreeOf_add_le _ _ _)
          (by rw [h3, hp2, hpq]; exact Nat.max_lt.mpr ⟨by omega, by omega⟩)
      rw [show nrm p q = p ^ 2 + (p * q + X 0 * X 1 * q ^ 2) from by rw [nrm]; ring,
        degreeOf_add_eq_of_degreeOf_lt hlt, hp2] at h
      omega

theorem isUnit_of_degreeOf_eq_zero {p : K} (hp : p ≠ 0) (h : ∀ i, degreeOf i p = 0) :
    IsUnit p := by
  have htd : p.totalDegree = 0 :=
    (totalDegree_eq_zero_iff _ p).mpr fun m hm x =>
      Nat.le_zero.mp (h x ▸ le_degreeOf_of_mem_support x hm)
  have hC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htd
  rw [hC]
  refine IsUnit.map C (isUnit_iff_ne_zero.mpr ?_)
  intro h0
  rw [h0, map_zero] at hC
  exact hp hC

/-- **The norm of a common divisor is a unit.**  If `N = p² + pq + bc·q²` divides both `bc` and
`X i ^ 2` then `N` is a nonzero constant. -/
theorem isUnit_nrm {i : Fin 2} {p q : K} (h1 : nrm p q ∣ X 0 * X 1)
    (h2 : nrm p q ∣ (X i : K) ^ 2) : IsUnit (nrm p q) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨M', hM'⟩ := h1
  have hN0 : nrm p q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hM'
    exact bc_ne_zero hM'
  have hM'0 : M' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM'
    exact bc_ne_zero hM'
  -- `N` does not involve the variable `j ≠ i`
  obtain ⟨M, hM⟩ := h2
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM
    exact pow_ne_zero 2 (X_ne_zero i) hM
  have hdj : degreeOf j (nrm p q) = 0 := by
    have hz : degreeOf j ((X i : K) ^ 2) = 0 := degreeOf_X_pow_of_ne 2 hj
    rw [hM, degreeOf_mul_eq hN0 hM0] at hz
    omega
  -- hence `q = 0` and `N = p²`, and `p² ∣ bc` forces `p` to be constant
  have hq : q = 0 := nrm_q_eq_zero hdj
  subst hq
  have hnp : nrm p 0 = p ^ 2 := by simp only [nrm]; ring
  rw [hnp] at hN0 hM' ⊢
  have hp0 : p ≠ 0 := fun h => hN0 (by rw [h]; ring)
  refine IsUnit.pow 2 (isUnit_of_degreeOf_eq_zero hp0 fun k => ?_)
  have hk : degreeOf k (X 0 * X 1 : K) = 1 := degreeOf_bc k
  rw [hM', degreeOf_mul_eq (pow_ne_zero 2 hp0) hM'0, degreeOf_pow_eq _ _ _ hp0] at hk
  omega

/-! #### `ā` and `b̄` (and `ā` and `c̄`) have no common nonunit divisor in `A` -/

theorem isUnit_of_dvd_alpha_of_dvd_X (i : Fin 2) {π : Aq} (h1 : π ∣ α) (h2 : π ∣ ι (X i)) :
    IsUnit π := by
  obtain ⟨p, q, rfl⟩ := exists_coords π
  have d1 : nrm p q ∣ X 0 * X 1 := by
    simpa only [nrm_zero_one] using nrm_dvd_nrm_of_dvd' 0 1 h1 alpha_eq_coords
  have d2 : nrm p q ∣ (X i : K) ^ 2 := by
    simpa only [nrm_X_zero] using nrm_dvd_nrm_of_dvd' (X i) 0 h2 (iX_eq_coords i)
  exact isUnit_of_isUnit_nrm (isUnit_nrm d1 d2)

theorem alpha_ne_zero : α ≠ 0 := by
  intro h
  have h0 : ι (0 : K) + ι (1 : K) * α = 0 := by rw [← alpha_eq_coords, h]
  exact one_ne_zero (coords_eq_zero h0).2

theorem not_isUnit_bc : ¬ IsUnit (X 0 * X 1 : K) := by
  intro h
  obtain ⟨u, hu⟩ := h
  have hd : degreeOf 0 (X 0 * X 1 : K) = 1 := degreeOf_bc 0
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have hu0' : (↑u⁻¹ : K) ≠ 0 := u⁻¹.ne_zero
  have h1 := degreeOf_mul_eq (n := (0 : Fin 2)) hu0 hu0'
  rw [Units.mul_inv, degreeOf_one] at h1
  rw [← hu] at hd
  omega

theorem not_isUnit_alpha : ¬ IsUnit α := by
  intro h
  have hd : (ι (0 : K) + ι (1 : K) * α) ∣ (1 : Aq) := by
    rw [← alpha_eq_coords]
    exact h.dvd
  have h2 : nrm 0 1 ∣ nrm 1 0 := nrm_dvd_nrm_of_dvd' 1 0 hd one_eq_coords
  rw [nrm_zero_one, nrm_one_zero] at h2
  exact not_isUnit_bc (isUnit_of_dvd_one h2)

/-! ### `Aq` as `R_186 ⧸ J(R_186)` -/

theorem span_g_eq_map :
    (Ideal.span {R_186.Core.g} : Ideal (Polynomial K)) = R_186.Core.I.map
      ((MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv : R_186.Core.Base →+* Polynomial K) := by
  rw [R_186.Core.I, Ideal.map_span, Set.image_singleton]
  congr 2
  exact R_186.Core.finSuccEquiv_f.symm

/-- `R_186 ↠ Aq`, the reduction modulo `J(R_186)` composed with `R_186 ⧸ J ≅ A ≅ Aq`. -/
noncomputable def toAq : R_186 →+* Aq :=
  (Ideal.quotientEquiv R_186.Core.I (Ideal.span {R_186.Core.g})
    (MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv span_g_eq_map).toRingHom.comp R_186.Core.toA

theorem toAq_surjective : Function.Surjective toAq := by
  intro y
  obtain ⟨z, rfl⟩ := (Ideal.quotientEquiv R_186.Core.I (Ideal.span {R_186.Core.g})
    (MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv span_g_eq_map).surjective y
  obtain ⟨x, rfl⟩ := R_186.Core.toA_surjective z
  exact ⟨x, rfl⟩

theorem ker_toAq : RingHom.ker toAq = Ring.jacobson R_186 := by
  rw [DartLean.R_186_jacobson_eq]
  ext x
  simp only [RingHom.mem_ker, toAq, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toRingHom_eq_coe]
  exact RingEquiv.map_eq_zero_iff (f := R_186.Core.I.quotientEquiv (Ideal.span {R_186.Core.g})
    (MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv span_g_eq_map)

/-- Units lift modulo the Jacobson radical. -/
theorem isUnit_of_isUnit_toAq {x : R_186} (h : IsUnit (toAq x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨y', rfl⟩ := toAq_surjective y
  have hmem : x * y' - 1 ∈ Ring.jacobson R_186 := by
    rw [← ker_toAq, RingHom.mem_ker, map_sub, map_mul, map_one, hy, sub_self]
  rw [Ring.mem_jacobson_iff] at hmem
  have h1 := hmem 1
  rw [mul_one, sub_add_cancel] at h1
  exact isUnit_of_mul_isUnit_left h1

/-! ### The non-lifting idempotent of `M₂(R_186)` -/

/-- `X̄ = !![ā, b̄; c̄, 1 - ā] ∈ M₂(A)`, DDN's idempotent that does not lift. -/
noncomputable def Xbar : Matrix (Fin 2) (Fin 2) Aq := !![α, ι (X 0); ι (X 1), 1 - α]

theorem Xbar_idem : IsIdempotentElem Xbar := by
  have h := alpha_rel
  have e00 : α * α + ι (X 0) * ι (X 1) = α := by linear_combination h
  have e01 : α * ι (X 0) + ι (X 0) * (1 - α) = ι (X 0) := by ring
  have e10 : ι (X 1) * α + (1 - α) * ι (X 1) = ι (X 1) := by ring
  have e11 : ι (X 1) * ι (X 0) + (1 - α) * (1 - α) = 1 - α := by linear_combination h
  rw [IsIdempotentElem, Xbar, Matrix.mul_fin_two, e00, e01, e10, e11]

/-- The entrywise reduction `M₂(R_186) → M₂(Aq)`. -/
noncomputable def Θ : Matrix (Fin 2) (Fin 2) R_186 →+* Matrix (Fin 2) (Fin 2) Aq :=
  toAq.mapMatrix

theorem Θ_apply (E : Matrix (Fin 2) (Fin 2) R_186) (i j : Fin 2) :
    (Θ E) i j = toAq (E i j) := rfl

theorem Θ_surjective : Function.Surjective Θ := by
  intro N
  refine ⟨Matrix.of fun i j => Function.surjInv toAq_surjective (N i j), ?_⟩
  ext i j
  simpa [Θ_apply] using Function.surjInv_eq toAq_surjective (N i j)

/-- `ker Θ = M₂(J(R_186)) = J(M₂(R_186)) = J(R_187)` (`ring_jacobson_matrix`). -/
theorem Θ_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) R_186) :
    Θ M = 0 ↔ M ∈ Ring.jacobson R_187 := by
  have hj : Ring.jacobson R_187 = Ring.jacobson (Matrix (Fin 2) (Fin 2) R_186) := rfl
  rw [hj, ring_jacobson_matrix, Ideal.mem_matrix]
  constructor
  · intro h i j
    rw [← ker_toAq, RingHom.mem_ker, ← Θ_apply, h]
    rfl
  · intro h
    ext i j
    rw [Θ_apply]
    have hij := h i j
    rw [← ker_toAq, RingHom.mem_ker] at hij
    simpa using hij

end R_187.Core

/-- **`RING_000187 = M₂(R_186)` is not lift/rad** (`PROP_000026`), while its base ring `R_186`
**is** (`P_26_R_186`): this pair is Diesl–Dittmer–Nielsen's answer to the question of whether
"idempotents lift modulo the Jacobson radical" is a Morita invariant (*Idempotent lifting and ring
extensions*, J. Algebra Appl. **15** (2016) 1650112, Theorem 2.1 = `CITE_000632`).

With `S = R_186`, `A = S ⧸ J(S) = ℚ[a,b,c]/(a² - a + bc)` and `J(M₂(S)) = M₂(J(S))`
(`ring_jacobson_matrix`), the matrix `X̄ = !![ā, b̄; c̄, 1 - ā]` is an idempotent of
`M₂(S) ⧸ J(M₂(S)) ≅ M₂(A)` — precisely because `ā² + b̄c̄ = ā` in `A`.  Suppose it lifted to an
idempotent `E = !![u, v; w, x]` of `M₂(S)`.  The `(0,0)` entry of `E² = E` gives
`v·w = u·(1 - u)` in the commutative UFD `S`, and `u` is a nonzero nonunit (it reduces to `ā`,
which is neither `0` nor a unit), so some prime `p ∈ S` divides `u`, hence divides `v·w`, hence
divides `v` or `w`.  Either way the image `p̄` is a common divisor in `A` of `ā` and one of `b̄`,
`c̄`.  Writing `A = ℚ[b,c][α]/(α² - α + bc)` and using the norm `N(p + qα) = p² + pq + bc·q²`,
such a common divisor has `N ∣ bc` together with `N ∣ b²` (resp. `N ∣ c²`); the second forces `N`
to be free of one variable, which by a degree count forces `q = 0` and `N = p²`, and then
`p² ∣ bc` forces `p` to be constant.  So `p̄` is a unit of `A`, hence `p` is a unit of `S` (units
lift modulo `J(S)`) — contradicting primality of `p`. -/
@[dart_ring_property]
theorem not_P_26_R_187 : ¬ P_26 R_187 := by
  intro hP
  dsimp [P_26] at hP
  -- `X̄` is an idempotent of `M₂(S) ⧸ J(M₂(S))`: pick any preimage `F` of `X̄` under `Θ`
  obtain ⟨F, hF⟩ := R_187.Core.Θ_surjective R_187.Core.Xbar
  have hidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R_187) F) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]
    refine (R_187.Core.Θ_eq_zero_iff _).mp ?_
    rw [map_sub, map_mul, hF]
    exact sub_eq_zero.mpr R_187.Core.Xbar_idem
  obtain ⟨E, hEidem, hEq⟩ := hP _ hidem
  -- the entries of the lift reduce to `ā`, `b̄`, `c̄`
  have hΘ : R_187.Core.Θ E = R_187.Core.Xbar := by
    rw [Ideal.Quotient.eq] at hEq
    have h0 := (R_187.Core.Θ_eq_zero_iff _).mpr hEq
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, hF]
  have h00 : R_187.Core.toAq (E 0 0) = R_187.Core.α := by
    have h := congrFun (congrFun hΘ 0) 0
    simpa [R_187.Core.Θ_apply, R_187.Core.Xbar] using h
  have h01 : R_187.Core.toAq (E 0 1) = R_187.Core.ι (X 0) := by
    have h := congrFun (congrFun hΘ 0) 1
    simpa [R_187.Core.Θ_apply, R_187.Core.Xbar] using h
  have h10 : R_187.Core.toAq (E 1 0) = R_187.Core.ι (X 1) := by
    have h := congrFun (congrFun hΘ 1) 0
    simpa [R_187.Core.Θ_apply, R_187.Core.Xbar] using h
  -- the `(0,0)` entry of `E² = E`
  have hmul : E 0 0 * E 0 0 + E 0 1 * E 1 0 = E 0 0 := by
    have h : (E * E) 0 0 = E 0 0 := congrFun (congrFun hEidem 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have hvw : E 0 1 * E 1 0 = E 0 0 * (1 - E 0 0) := by linear_combination hmul
  -- `u = E 0 0` is a nonzero nonunit of the UFD `R_186`
  have hu0 : E 0 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h00
    exact R_187.Core.alpha_ne_zero h00.symm
  have hunit : ¬ IsUnit (E 0 0) := fun h =>
    R_187.Core.not_isUnit_alpha (h00 ▸ h.map R_187.Core.toAq)
  obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hu0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  have hpvw : p ∣ E 0 1 * E 1 0 := hvw ▸ hpdvd.mul_right _
  have hpa : R_187.Core.toAq p ∣ R_187.Core.α := h00 ▸ map_dvd R_187.Core.toAq hpdvd
  rcases hp.2.2 _ _ hpvw with hv | hw
  · exact hpirr.not_isUnit (R_187.Core.isUnit_of_isUnit_toAq
      (R_187.Core.isUnit_of_dvd_alpha_of_dvd_X 0 hpa (h01 ▸ map_dvd R_187.Core.toAq hv)))
  · exact hpirr.not_isUnit (R_187.Core.isUnit_of_isUnit_toAq
      (R_187.Core.isUnit_of_dvd_alpha_of_dvd_X 1 hpa (h10 ▸ map_dvd R_187.Core.toAq hw)))

end DartLean
