module

public import DartLean.Slop.Rings.R_86.P_144
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

namespace DartLean

open MvPolynomial Matrix

/-! # Rational specializations of `RING_000086`

Every element of `R_86 = ℚ⟨E_{pq}, tE_{pq}⟩ ⊆ M₂(K)` is the image of a unique matrix over
`L = ℚ[t, x_{ij}][1/det X]` (`R_86.Comp.R_86sub_le_Q`, `R_86.Comp.iota_mapMatrix_injective`), so
`R_86` comes with a ring hom `lift86 : R_86 →+* M₂(L)`.  Composing with any ring hom out of `L`
specializes `R_86`.  Here: at a rational point `x₀ ∈ GL₄(ℚ)`, `t ↦ t₀`
(`spec86 : R_86 →+* M₂(ℚ)`), sending `E_{pq}` to the blocks of `x₀⁻¹ [[I,0],[0,0]] x₀`. -/

/-! # `R_86` has a nonzero non-unit

`R_86` is a domain that is not a division ring, witnessed by a nonzero non-unit.  Every generator
`E_{pq}` of `R = ℚ⟨E_{pq}, t E_{pq}⟩ ⊆ M₂(K)`, `K = ℚ(t, x_{ij})`, is invertible in the *ambient* `M₂(K)`, so
the usual "non-unit upstairs" route is unavailable; the witness has to be an element of positive
`t`-degree, e.g. `t·E_{pq}`, and its non-invertibility is the `t`-degree filtration on `R`.

## The `t`-degree filtration, cheaply

Rather than build a `t`-adic valuation on `K = Frac ℚ[t, x_{ij}]`, we **separate the `t`-degree
into a fresh variable**.  Let `K[u]` be the polynomial ring over `K` in one new indeterminate `u`
and `K(u)` its fraction field, and let

`Ψ : K → K(u)`

be the field embedding with `Ψ(t) = t·u` and `Ψ(x_{ij}) = x_{ij}`.  It is well defined because the
substitution `t ↦ t u`, `x ↦ x` on `ℚ[t, x_{ij}]` is injective — setting `u = 1` recovers the
identity (`evalOne_comp_sigmaP_86`) — so `IsFractionRing.lift` applies.

`Ψ` agrees with the constant embedding `ρ : K → K(u)` on every `x_{ij}`, hence on the generic
matrix `X`, hence on `X⁻¹`, hence on `E = X⁻¹ [[I,0],[0,0]] X` and on each block `E_{pq}`
(`map_Psi_E_86_blocks`).  Therefore `Ψ` sends

* `E_{pq}` to a matrix of **constants** `ρ(E_{pq})`, and
* `t·E_{pq}` to `u · ρ(t E_{pq})`,

so the whole of `R` lands in `M₂(K[u]) ⊆ M₂(K(u))` (`map_Psi_mem_range`, an
`Algebra.adjoin_induction`).  Setting `u = 0` is then a ring homomorphism `M₂(K[u]) → M₂(K)`
killing `t·E_{pq}` but not `1`, so `t·E_{pq}` is not a unit of `R`.
-/

namespace R_86

/-! ### The auxiliary variable `u` -/

/-- `K[u]`, polynomials in a fresh indeterminate over `K = ℚ(t, x_{ij})`. -/
abbrev PU_86 : Type := Polynomial K_86

/-- `K(u)`. -/
abbrev FU_86 : Type := FractionRing PU_86

/-- The constants `K ↪ K(u)`. -/
noncomputable def rho_86 : K_86 →+* FU_86 :=
  (algebraMap PU_86 FU_86).comp (Polynomial.C : K_86 →+* PU_86)

/-- The substitution `t ↦ t·u`, `x_{ij} ↦ x_{ij}` on `ℚ[t, x_{ij}]`. -/
noncomputable def sigmaP_86 : Poly_86 →+* PU_86 :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C : K_86 →+* PU_86).comp
      ((algebraMap Poly_86 K_86).comp (MvPolynomial.C : ℚ →+* Poly_86)))
    fun v => match v with
      | none => Polynomial.C t_86 * Polynomial.X
      | some ij => Polynomial.C (algebraMap Poly_86 K_86 (X (some ij)))

@[simp] theorem sigmaP_86_X_none : sigmaP_86 (X none) = Polynomial.C t_86 * Polynomial.X := by
  simp [sigmaP_86]

@[simp] theorem sigmaP_86_X_some (ij : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :
    sigmaP_86 (X (some ij)) = Polynomial.C (algebraMap Poly_86 K_86 (X (some ij))) := by
  simp [sigmaP_86]

/-- Setting `u = 1` undoes the substitution. -/
theorem evalOne_comp_sigmaP_86 :
    (Polynomial.evalRingHom (1 : K_86)).comp sigmaP_86 = algebraMap Poly_86 K_86 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have h : (algebraMap Poly_86 K_86) (MvPolynomial.C r) = (r : K_86) :=
      eq_ratCast ((algebraMap Poly_86 K_86).comp (MvPolynomial.C : ℚ →+* Poly_86)) r
    simp [sigmaP_86, h]
  · rintro (_ | ij)
    · simp [t_86]
    · simp

theorem sigmaP_86_injective : Function.Injective sigmaP_86 := by
  intro a b hab
  have h : (algebraMap Poly_86 K_86) a = (algebraMap Poly_86 K_86) b := by
    rw [← evalOne_comp_sigmaP_86]
    simp only [RingHom.coe_comp, Function.comp_apply, hab]
  exact IsFractionRing.injective Poly_86 K_86 h

/-- The substitution, landing in the field `K(u)`. -/
noncomputable def psiP_86 : Poly_86 →+* FU_86 := (algebraMap PU_86 FU_86).comp sigmaP_86

theorem psiP_86_injective : Function.Injective psiP_86 :=
  (IsFractionRing.injective PU_86 FU_86).comp sigmaP_86_injective

/-- **`Ψ : K → K(u)`**, the field embedding with `Ψ(t) = t·u`, `Ψ(x_{ij}) = x_{ij}`. -/
noncomputable def Psi_86 : K_86 →+* FU_86 := IsFractionRing.lift psiP_86_injective

@[simp] theorem Psi_86_algebraMap (p : Poly_86) :
    Psi_86 (algebraMap Poly_86 K_86 p) = psiP_86 p :=
  IsFractionRing.lift_algebraMap _ _

theorem Psi_86_t : Psi_86 t_86 = algebraMap PU_86 FU_86 (Polynomial.C t_86 * Polynomial.X) := by
  simp [t_86, psiP_86]

theorem Psi_86_x (ij : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :
    Psi_86 (algebraMap Poly_86 K_86 (X (some ij))) =
      rho_86 (algebraMap Poly_86 K_86 (X (some ij))) := by
  simp [psiP_86, rho_86]

/-! ### `M₂(K[u])` inside `M₂(K(u))` -/

/-- `M₂(K[u]) ↪ M₂(K(u))`. -/
noncomputable def iota_86 :
    Matrix (Fin 2) (Fin 2) PU_86 →+* Matrix (Fin 2) (Fin 2) FU_86 :=
  (algebraMap PU_86 FU_86).mapMatrix

theorem iota_86_apply (M : Matrix (Fin 2) (Fin 2) PU_86) :
    iota_86 M = M.map (algebraMap PU_86 FU_86) := rfl

theorem iota_86_injective : Function.Injective iota_86 :=
  Matrix.map_injective (IsFractionRing.injective PU_86 FU_86)

/-- Evaluation at `u = 0`. -/
noncomputable def eps_86 : Matrix (Fin 2) (Fin 2) PU_86 →+* Matrix (Fin 2) (Fin 2) K_86 :=
  (Polynomial.evalRingHom (0 : K_86)).mapMatrix

theorem eps_86_apply (M : Matrix (Fin 2) (Fin 2) PU_86) :
    eps_86 M = M.map (Polynomial.evalRingHom (0 : K_86)) := rfl

/-- A matrix of constants is in the image of `M₂(K[u])`. -/
theorem map_rho_eq_iota (M : Matrix (Fin 2) (Fin 2) K_86) :
    M.map rho_86 = iota_86 (M.map (Polynomial.C : K_86 →+* PU_86)) := by
  ext i j
  simp [iota_86_apply, rho_86]

theorem mem_range_of_map_Psi_eq_map_rho {M : Matrix (Fin 2) (Fin 2) K_86}
    (h : M.map Psi_86 = M.map rho_86) : M.map Psi_86 ∈ iota_86.range :=
  ⟨M.map (Polynomial.C : K_86 →+* PU_86), by rw [h, map_rho_eq_iota]⟩

/-! ### `Ψ` fixes the blocks of `E` -/

theorem map_Psi_X_86 : X_86.map Psi_86 = X_86.map rho_86 := by
  ext i j
  exact Psi_86_x (i, j)

theorem map_Psi_P0_86 : P0_86.map Psi_86 = P0_86.map rho_86 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [P0_86, Matrix.one_apply, Matrix.fromBlocks, apply_ite (f := Psi_86),
      apply_ite (f := rho_86)]

theorem map_Psi_E_86 : E_86.map Psi_86 = E_86.map rho_86 := by
  have hinv : ∀ (f : K_86 →+* FU_86), (X_86⁻¹).map f = (X_86.map f)⁻¹ := by
    intro f
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ X_86_isUnit_det,
      Matrix.map_one f (map_zero f) (map_one f)]
  have hE : ∀ (f : K_86 →+* FU_86),
      E_86.map f = (X_86.map f)⁻¹ * (P0_86.map f) * (X_86.map f) := by
    intro f
    rw [E_86, Matrix.map_mul, Matrix.map_mul, hinv]
  rw [hE Psi_86, hE rho_86, map_Psi_X_86, map_Psi_P0_86]

theorem map_Psi_E_86_blocks (p q : Fin 2) :
    (E_86_blocks p q).map Psi_86 = (E_86_blocks p q).map rho_86 := by
  have h := map_Psi_E_86
  fin_cases p <;> fin_cases q <;> ext i j <;>
    first
      | exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
      | exact congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
      | exact congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
      | exact congrFun (congrFun h (Sum.inr i)) (Sum.inr j)

/-- The image of a `t`-scaled block: `Ψ(t·M) = u · ρ(t·M)`, visibly in `M₂(K[u])`, and visibly
killed by `u ↦ 0`. -/
noncomputable def tBlock_86 (p q : Fin 2) : Matrix (Fin 2) (Fin 2) PU_86 :=
  (Polynomial.C t_86 * Polynomial.X) • ((E_86_blocks p q).map (Polynomial.C : K_86 →+* PU_86))

theorem map_Psi_t_smul (p q : Fin 2) :
    (t_86 • E_86_blocks p q).map Psi_86 = iota_86 (tBlock_86 p q) := by
  have h := map_Psi_E_86_blocks p q
  ext i j
  have hij : Psi_86 (E_86_blocks p q i j) = rho_86 (E_86_blocks p q i j) :=
    congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Psi_86_t, hij,
    tBlock_86, iota_86_apply, rho_86, RingHom.coe_comp, Function.comp_apply, map_mul]

theorem eps_86_tBlock (p q : Fin 2) : eps_86 (tBlock_86 p q) = 0 := by
  ext i j
  simp [eps_86_apply, tBlock_86]

/-! ### Everything in `R_86` lands in `M₂(K[u])` -/

theorem map_Psi_mem_range {a : Matrix (Fin 2) (Fin 2) K_86} (ha : a ∈ R_86sub) :
    a.map Psi_86 ∈ iota_86.range := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with h | h
      · obtain ⟨pq, rfl⟩ := h
        exact mem_range_of_map_Psi_eq_map_rho (map_Psi_E_86_blocks _ _)
      · obtain ⟨pq, rfl⟩ := h
        exact ⟨tBlock_86 pq.1 pq.2, (map_Psi_t_smul pq.1 pq.2).symm⟩
  | algebraMap r =>
      refine mem_range_of_map_Psi_eq_map_rho ?_
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, hij,
          eq_ratCast (algebraMap ℚ K_86) r]
  | add x y _ _ ihx ihy =>
      rw [Matrix.map_add Psi_86 (map_add Psi_86)]
      exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
      rw [Matrix.map_mul (f := Psi_86)]
      exact mul_mem ihx ihy

/-! ### The nonzero non-unit -/

theorem t_smul_E_mem (p q : Fin 2) : t_86 • E_86_blocks p q ∈ R_86sub :=
  Algebra.subset_adjoin (Or.inr ⟨(p, q), rfl⟩)

theorem t_86_ne_zero : t_86 ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap Poly_86 K_86) :=
    IsFractionRing.injective Poly_86 K_86
  refine MvPolynomial.X_ne_zero (R := ℚ) none (hinj ?_)
  rw [map_zero]
  exact h

/-- Some block of `E` is nonzero: otherwise `E = 0`, and then `[[I,0],[0,0]] = X E X⁻¹ = 0`. -/
theorem exists_E_86_blocks_ne_zero : ∃ p q : Fin 2, E_86_blocks p q ≠ 0 := by
  by_contra hcon
  have hz : ∀ p q : Fin 2, E_86_blocks p q = 0 := fun p q => by
    by_contra h
    exact hcon ⟨p, q, h⟩
  have hE : E_86 = 0 := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · exact congrFun (congrFun (hz 0 0) a) b
    · exact congrFun (congrFun (hz 0 1) a) b
    · exact congrFun (congrFun (hz 1 0) a) b
    · exact congrFun (congrFun (hz 1 1) a) b
  have hXE : X_86 * E_86 = P0_86 * X_86 := by
    rw [E_86, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ X_86_isUnit_det,
      Matrix.one_mul]
  rw [hE, Matrix.mul_zero] at hXE
  have hP0 : P0_86 = 0 := by
    have h := congrArg (fun M => M * X_86⁻¹) hXE
    simp only [Matrix.zero_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ X_86_isUnit_det, Matrix.mul_one] at h
    exact h.symm
  have h1 := congrFun (congrFun hP0 (Sum.inl 0)) (Sum.inl 0)
  simp [P0_86] at h1

/-- **`t·E_{pq}` is not a unit of `R_86`**: its image in `M₂(K[u])` is divisible by `u`, so
`u ↦ 0` kills it while fixing `1`. -/
theorem not_isUnit_t_smul_E (p q : Fin 2) :
    ¬ IsUnit (⟨t_86 • E_86_blocks p q, t_smul_E_mem p q⟩ : R_86sub) := by
  intro hu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hval : (t_86 • E_86_blocks p q) * (w : Matrix (Fin 2) (Fin 2) K_86) = 1 := by
    have h := congrArg (fun x : R_86sub => (x : Matrix (Fin 2) (Fin 2) K_86)) hw
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    exact h
  obtain ⟨bw, hbw⟩ := map_Psi_mem_range w.property
  have hmap : iota_86 (tBlock_86 p q * bw) = iota_86 1 := by
    rw [map_mul, hbw, ← map_Psi_t_smul, ← Matrix.map_mul, hval,
      Matrix.map_one Psi_86 (map_zero Psi_86) (map_one Psi_86), map_one]
  have hb : tBlock_86 p q * bw = 1 := iota_86_injective hmap
  have h0 : (0 : Matrix (Fin 2) (Fin 2) K_86) = 1 := by
    have := congrArg eps_86 hb
    rwa [map_mul, eps_86_tBlock, zero_mul, map_one] at this
  exact zero_ne_one h0

end R_86

namespace R_86

open R_86.Comp

/-- The generator `E_{pq}` as an element of `R_86`. -/
noncomputable def eE (p q : Fin 2) : R_86 :=
  (⟨E_86_blocks p q, Algebra.subset_adjoin (Or.inl ⟨(p, q), rfl⟩)⟩ : ↥R_86sub)

/-- The generator `t E_{pq}` as an element of `R_86`. -/
noncomputable def tE (p q : Fin 2) : R_86 :=
  (⟨t_86 • E_86_blocks p q, R_86.t_smul_E_mem p q⟩ : ↥R_86sub)

/-- The rational scalars of `R_86`. -/
noncomputable def ratR (r : ℚ) : R_86 := (algebraMap ℚ ↥R_86sub r : ↥R_86sub)

/-- The underlying matrix of an element of `R_86`. -/
noncomputable def val86 : R_86 →+* Matrix (Fin 2) (Fin 2) K_86 :=
  (R_86sub.val : ↥R_86sub →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K_86).toRingHom

theorem val86_injective : Function.Injective val86 := fun _ _ h => Subtype.val_injective h

@[simp] theorem val86_eE (p q : Fin 2) : val86 (eE p q) = E_86_blocks p q := rfl

@[simp] theorem val86_tE (p q : Fin 2) : val86 (tE p q) = t_86 • E_86_blocks p q := rfl

@[simp] theorem val86_ratR (r : ℚ) :
    val86 (ratR r) = algebraMap ℚ (Matrix (Fin 2) (Fin 2) K_86) r := rfl

theorem ratR_add (a b : ℚ) : ratR (a + b) = ratR a + ratR b := val86_injective (by
  rw [map_add]; simp [map_add])

theorem ratR_mul (a b : ℚ) : ratR (a * b) = ratR a * ratR b := val86_injective (by
  rw [map_mul]; simp [map_mul])

theorem ratR_one : ratR 1 = 1 := val86_injective (by rw [map_one]; simp)

theorem ratR_zero : ratR 0 = 0 := val86_injective (by rw [map_zero]; simp)

theorem ratR_injective : Function.Injective ratR := fun _ _ h =>
  R_86_algebraMap_rat_injective h

/-- `ℚ` is central in `R_86`. -/
theorem ratR_comm (r : ℚ) (x : R_86) : ratR r * x = x * ratR r := val86_injective (by
  rw [map_mul, map_mul, val86_ratR, Algebra.commutes])

/-- Induction over the generators of `R_86`. -/
theorem induction86 {P : R_86 → Prop} (gen : ∀ p q, P (eE p q)) (tgen : ∀ p q, P (tE p q))
    (alg : ∀ r : ℚ, P (ratR r)) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P y → P (x * y)) (r : R_86) : P r := by
  obtain ⟨a, ha⟩ := (show ↥R_86sub from r)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with ⟨⟨p, q⟩, rfl⟩ | ⟨⟨p, q⟩, rfl⟩
      · exact gen p q
      · exact tgen p q
  | algebraMap r => exact alg r
  | add x y hx hy ihx ihy => exact add _ _ ihx ihy
  | mul x y hx hy ihx ihy => exact mul _ _ ihx ihy

/-! ### The lift to `M₂(L)` -/

theorem exists_lift (r : R_86) : ∃ B : Matrix (Fin 2) (Fin 2) L_86, iota.mapMatrix B = val86 r := by
  obtain ⟨B, -, hB⟩ := R_86sub_le_Q (show ↥R_86sub from r).property
  exact ⟨B, hB⟩

/-- `R_86 →+* M₂(L)`: the unique preimage under `iota`. -/
noncomputable def lift86 : R_86 →+* Matrix (Fin 2) (Fin 2) L_86 where
  toFun r := (exists_lift r).choose
  map_one' := iota_mapMatrix_injective (by rw [(exists_lift 1).choose_spec, map_one, map_one])
  map_mul' x y := iota_mapMatrix_injective (by
    rw [(exists_lift _).choose_spec, map_mul, map_mul, (exists_lift x).choose_spec,
      (exists_lift y).choose_spec])
  map_zero' := iota_mapMatrix_injective (by
    rw [(exists_lift 0).choose_spec, map_zero, map_zero])
  map_add' x y := iota_mapMatrix_injective (by
    rw [(exists_lift _).choose_spec, map_add, map_add, (exists_lift x).choose_spec,
      (exists_lift y).choose_spec])

theorem lift86_spec (r : R_86) : iota.mapMatrix (lift86 r) = val86 r :=
  (exists_lift r).choose_spec

theorem lift86_eE (p q : Fin 2) : lift86 (eE p q) = ELb p q :=
  iota_mapMatrix_injective (by rw [lift86_spec, val86_eE]; exact (ELb_map_iota p q).symm)

theorem lift86_tE (p q : Fin 2) : lift86 (tE p q) = tL • ELb p q :=
  iota_mapMatrix_injective (by
    rw [lift86_spec, val86_tE]
    change _ = (tL • ELb p q).map iota
    rw [map_smul_hom, ELb_map_iota, iota_tL])

theorem lift86_ratR (r : ℚ) : lift86 (ratR r) = algebraMap ℚ _ r := by
  have h : ratR r = algebraMap ℚ ↥R_86sub r := rfl
  rw [h]
  exact RingHom.map_rat_algebraMap (R := ↥R_86sub) _ r

/-! ### Blocks of a `4 × 4` matrix -/

/-- The `(p, q)` block of a `4 × 4` matrix indexed by `Fin 2 ⊕ Fin 2`. -/
def blk {α : Type*} (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) α) :
    Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) α
  | 0, 0 => M.toBlocks₁₁
  | 0, 1 => M.toBlocks₁₂
  | 1, 0 => M.toBlocks₂₁
  | 1, 1 => M.toBlocks₂₂

theorem blk_map {α β : Type*} (f : α → β) (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) α)
    (p q : Fin 2) : (blk M p q).map f = blk (M.map f) p q := by
  fin_cases p <;> fin_cases q <;> rfl

theorem ELb_eq_blk (p q : Fin 2) : ELb p q = blk EL p q := by
  fin_cases p <;> fin_cases q <;> rfl

theorem E_86_blocks_eq_blk (p q : Fin 2) : E_86_blocks p q = blk E_86 p q := by
  fin_cases p <;> fin_cases q <;> rfl

/-! ### Specialization at a rational point -/

section Spec

variable (x0 y0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (hxy : x0 * y0 = 1) (t0 : ℚ)

/-- The point `t ↦ t₀`, `x_{ij} ↦ (x₀)_{ij}`. -/
def specPt : Var_86 → ℚ
  | none => t0
  | some (i, j) => x0 i j

/-- Evaluation at the point, on polynomials. -/
noncomputable def specP : Poly_86 →+* ℚ := MvPolynomial.eval (specPt x0 t0)

include hxy in
theorem isUnit_specP_det : IsUnit (specP x0 t0 XP_86.det) := by
  have h : XP_86.map (specP x0 t0) = x0 := by ext i j; simp [XP_86, specP, specPt]
  rw [RingHom.map_det, show (specP x0 t0).mapMatrix XP_86 = XP_86.map (specP x0 t0) from rfl, h]
  exact IsUnit.of_mul_eq_one y0.det (by rw [← Matrix.det_mul, hxy, Matrix.det_one])

/-- Evaluation at the point, on `L`. -/
noncomputable def specL : L_86 →+* ℚ :=
  IsLocalization.Away.lift XP_86.det (isUnit_specP_det x0 y0 hxy t0)

@[simp] theorem specL_algebraMap (p : Poly_86) :
    specL x0 y0 hxy t0 (algebraMap Poly_86 L_86 p) = specP x0 t0 p :=
  IsLocalization.Away.lift_eq _ _ p

theorem XL_map_specL : XL.map (specL x0 y0 hxy t0) = x0 := by
  ext i j; simp [XL, XP_86, specP, specPt]

include hxy in
theorem inv_of_mul_eq_one : x0⁻¹ = y0 := Matrix.inv_eq_right_inv hxy

theorem EL_map_specL :
    EL.map (specL x0 y0 hxy t0) = y0 * Matrix.fromBlocks 1 0 0 0 * x0 := by
  rw [EL, Matrix.map_mul, Matrix.map_mul, ← map_inv_of _ _ XL_isUnit_det, XL_map_specL,
    R_86.Comp.fromBlocks_map, inv_of_mul_eq_one x0 y0 hxy]

theorem specL_tL : specL x0 y0 hxy t0 tL = t0 := by simp [tL, specP, specPt]

/-- **The specialization** `R_86 →+* M₂(ℚ)`. -/
noncomputable def spec86 : R_86 →+* Matrix (Fin 2) (Fin 2) ℚ :=
  (specL x0 y0 hxy t0).mapMatrix.comp lift86

theorem spec86_eE (p q : Fin 2) :
    spec86 x0 y0 hxy t0 (eE p q) = blk (y0 * Matrix.fromBlocks 1 0 0 0 * x0) p q := by
  rw [spec86, RingHom.comp_apply, RingHom.mapMatrix_apply, lift86_eE, ELb_eq_blk, blk_map, EL_map_specL]

theorem spec86_tE (p q : Fin 2) :
    spec86 x0 y0 hxy t0 (tE p q) = t0 • blk (y0 * Matrix.fromBlocks 1 0 0 0 * x0) p q := by
  rw [spec86, RingHom.comp_apply, RingHom.mapMatrix_apply, lift86_tE, map_smul_hom, specL_tL, ELb_eq_blk, blk_map, EL_map_specL]

theorem spec86_ratR (r : ℚ) : spec86 x0 y0 hxy t0 (ratR r) = algebraMap ℚ _ r := by
  rw [show ratR r = algebraMap ℚ ↥R_86sub r from rfl]
  exact RingHom.map_rat_algebraMap (R := ↥R_86sub) _ r

end Spec

/-! ### An upper-triangular specialization and two characters

At `X₁ = [[0,1,0,0],[0,0,0,1],[1,-1,0,0],[0,0,1,0]]` (any `t₀`) the blocks become
`E₀₀ ↦ e₁₂ + e₂₂`, `E₂₂ ↦ e₂₂`, `E₀₂, E₂₀ ↦ 0`: all upper triangular.  So the two diagonal
entries are ring homs `R_86 → ℚ`: `chi00` kills every `E_{pq}`, `tE_{pq}`, and `chi11` sends
`E₀₀ ↦ 1`, `tE₀₀ ↦ t₀`. -/

section Characters

/-- `X₁`. -/
def X1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks !![0, 1; 0, 0] !![0, 0; 0, 1] !![1, -1; 0, 0] !![0, 0; 1, 0]

/-- `X₁⁻¹`. -/
def Y1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks !![1, 0; 1, 0] !![1, 0; 0, 0] !![0, 0; 0, 1] !![0, 1; 0, 0]

theorem X1_mul_Y1 : X1 * Y1 = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [X1, Y1, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The specialization at `X₁`, `t ↦ t₀`. -/
noncomputable abbrev spX (t0 : ℚ) : R_86 →+* Matrix (Fin 2) (Fin 2) ℚ :=
  spec86 X1 Y1 X1_mul_Y1 t0

/-- The blocks of `X₁⁻¹ [[I,0],[0,0]] X₁`. -/
def bX1 : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℚ
  | 0, 0 => !![0, 1; 0, 1]
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => !![0, 0; 0, 1]

theorem blkX1 (p q : Fin 2) :
    blk (Y1 * Matrix.fromBlocks 1 0 0 0 * X1) p q =
      bX1 p q := by
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blk, bX1, X1, Y1, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.one_apply]

theorem spX_eE (t0 : ℚ) (p q : Fin 2) :
    spX t0 (eE p q) = bX1 p q := by
  rw [spec86_eE, blkX1]

theorem spX_tE (t0 : ℚ) (p q : Fin 2) :
    spX t0 (tE p q) = t0 • bX1 p q := by
  rw [spec86_tE, blkX1]

theorem spX_upper (t0 : ℚ) (r : R_86) : spX t0 r 1 0 = 0 := by
  induction r using induction86 with
  | gen p q => rw [spX_eE]; fin_cases p <;> fin_cases q <;> simp [bX1]
  | tgen p q => rw [spX_tE]; fin_cases p <;> fin_cases q <;> simp [bX1]
  | alg r => rw [spec86_ratR]; simp [Matrix.algebraMap_eq_diagonal]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

/-- The character `r ↦ spX t₀ r (0,0)`. -/
noncomputable def chi00 (t0 : ℚ) : R_86 →+* ℚ where
  toFun r := spX t0 r 0 0
  map_one' := by simp
  map_mul' x y := by simp [Matrix.mul_apply, Fin.sum_univ_two, spX_upper]
  map_zero' := by simp
  map_add' x y := by simp

/-- The character `r ↦ spX t₀ r (1,1)`. -/
noncomputable def chi11 (t0 : ℚ) : R_86 →+* ℚ where
  toFun r := spX t0 r 1 1
  map_one' := by simp
  map_mul' x y := by simp [Matrix.mul_apply, Fin.sum_univ_two, spX_upper]
  map_zero' := by simp
  map_add' x y := by simp

theorem chi00_eE (t0 : ℚ) (p q : Fin 2) : chi00 t0 (eE p q) = 0 := by
  change spX t0 (eE p q) 0 0 = 0
  rw [spX_eE]; fin_cases p <;> fin_cases q <;> simp [bX1]

theorem chi00_tE (t0 : ℚ) (p q : Fin 2) : chi00 t0 (tE p q) = 0 := by
  change spX t0 (tE p q) 0 0 = 0
  rw [spX_tE]; fin_cases p <;> fin_cases q <;> simp [bX1]

theorem chi11_eE00 (t0 : ℚ) : chi11 t0 (eE 0 0) = 1 := by
  change spX t0 (eE 0 0) 1 1 = 1
  rw [spX_eE]; simp [bX1]

theorem chi11_tE00 (t0 : ℚ) : chi11 t0 (tE 0 0) = t0 := by
  change spX t0 (tE 0 0) 1 1 = t0
  rw [spX_tE]; simp [bX1]

theorem chi_ratR (t0 r : ℚ) : chi00 t0 (ratR r) = r ∧ chi11 t0 (ratR r) = r := by
  constructor
  · change spX t0 (ratR r) 0 0 = r
    rw [spec86_ratR]; simp [Matrix.algebraMap_eq_diagonal]
  · change spX t0 (ratR r) 1 1 = r
    rw [spec86_ratR]; simp [Matrix.algebraMap_eq_diagonal]

end Characters

/-! ### Basic facts about the generators -/

theorem eE_idem (i k : Fin 2) : eE i 0 * eE 0 k + eE i 1 * eE 1 k = eE i k := by
  apply val86_injective
  rw [map_add, map_mul, map_mul, val86_eE, val86_eE, val86_eE, val86_eE, val86_eE]
  have h := E_86_isIdempotentElem
  rw [IsIdempotentElem, ← Matrix.fromBlocks_toBlocks E_86, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  fin_cases i <;> fin_cases k
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem eE00_ne_zero : eE 0 0 ≠ 0 := fun h =>
  R_86.Comp.E_86_blocks_00_ne_zero (by simpa using congrArg val86 h)

theorem tE00_ne_zero : tE 0 0 ≠ 0 := fun h => by
  have h1 : t_86 • E_86_blocks 0 0 = 0 := by simpa using congrArg val86 h
  exact R_86.Comp.E_86_blocks_00_ne_zero ((smul_eq_zero.1 h1).resolve_left R_86.t_86_ne_zero)

end R_86

end DartLean
