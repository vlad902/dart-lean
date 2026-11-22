module

public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingTheorems.T_370
public import DartLean.Slop.Rings.R_86.Def
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace DartLean

open MvPolynomial Matrix

/-! # `PROP_000144` (compressible) for `RING_000086` and its `2 × 2` matrix ring

Bergman, *Some examples of non-compressible rings*, Comm. Algebra 12 (1984) 1–8, §2:
`R_86` is a domain, so it is Abelian and hence compressible (DaRT's reason: "Logic 370: Abelian
===> compressible"); `M₂(R_86)` is **not** compressible (`not_P_144_matrix_R_86`). -/

/-- `RING_000086` is Abelian (`PROP_000040`): a domain has only the idempotents `0` and `1`. -/
@[dart_ring_property]
theorem P_40_R_86 : P_40 R_86 := by
  have : IsDomain R_86 := R_86_isDomain
  intro e he x
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl <;> simp

/-- **`PROP_000144` (compressible) holds for `RING_000086`.** -/
@[dart_ring_property]
theorem P_144_R_86 : P_144 R_86 := T_370 P_40_R_86

/-! ### Bergman's specialization: `t · I ∉ R`

The entries of `E = X⁻¹ [[I,0],[0,0]] X` lie in `L = ℚ[t, x_{ij}][1/det X] ⊆ K`.  Specializing
`X` to the permutation matrix `P` of the transposition `(inl 1, inr 0)` (so `det P = ±1` and
`P⁻¹ = P`) is a ring map `σ : L → ℚ[t]` fixing `t`, and it sends
`E ↦ P [[I,0],[0,0]] P = diag(1,0,1,0)`, i.e. `E_{00}, E_{22} ↦ diag(1,0)` and
`E_{02}, E_{20} ↦ 0`.  So every element of `R` is the image of a matrix over `L` whose
specialization lies in `{[[a,0],[0,b]] : a ∈ ℚ[t], b ∈ ℚ}`; `t · I` is not (Bergman's (iii)). -/

namespace R_86.Comp

/-- `L = ℚ[t, x_{ij}][1/det X]`. -/
abbrev L_86 : Type := Localization.Away XP_86.det

theorem isUnit_algebraMap_det : IsUnit (algebraMap Poly_86 K_86 XP_86.det) :=
  isUnit_iff_ne_zero.2 fun h =>
    XP_86_det_ne_zero (IsFractionRing.injective Poly_86 K_86 (by simpa using h))

/-- The inclusion `L ↪ K`. -/
noncomputable def iota : L_86 →+* K_86 :=
  IsLocalization.Away.lift XP_86.det isUnit_algebraMap_det

@[simp] theorem iota_algebraMap (p : Poly_86) :
    iota (algebraMap Poly_86 L_86 p) = algebraMap Poly_86 K_86 p :=
  IsLocalization.Away.lift_eq _ _ p

theorem iota_injective : Function.Injective iota := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers XP_86.det) a
  have h1 : iota (IsLocalization.mk' L_86 p s) * algebraMap Poly_86 K_86 s =
      algebraMap Poly_86 K_86 p := by
    rw [← iota_algebraMap, ← iota_algebraMap, ← map_mul, IsLocalization.mk'_spec]
  rw [ha, zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective Poly_86 K_86)] at h1
  simp [h1]

/-- The permutation `(inl 1, inr 0)` of the four indices. -/
def swp : Equiv.Perm (Fin 2 ⊕ Fin 2) := Equiv.swap (Sum.inl 1) (Sum.inr 0)

/-- Its permutation matrix, over `ℚ[t]`. -/
noncomputable def Pm : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial ℚ) :=
  fun i j => if swp i = j then 1 else 0

/-- The specialization `t ↦ t`, `x_{ij} ↦ P_{ij}` on polynomials. -/
noncomputable def psi : Poly_86 →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (Polynomial ℚ)) fun v =>
    match v with
    | none => Polynomial.X
    | some (i, j) => Pm i j

theorem XP_86_map_psi : XP_86.map psi = Pm := by
  ext i j
  simp [XP_86, psi]

theorem Pm_mul_self : Pm * Pm = 1 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Pm, swp, Matrix.mul_apply, Fintype.sum_sum_type, Equiv.swap_apply_def]

theorem isUnit_psi_det : IsUnit (psi XP_86.det) := by
  rw [RingHom.map_det, show psi.mapMatrix XP_86 = XP_86.map psi from rfl, XP_86_map_psi]
  exact IsUnit.of_mul_eq_one Pm.det (by rw [← Matrix.det_mul, Pm_mul_self, Matrix.det_one])

/-- The specialization `σ : L → ℚ[t]`. -/
noncomputable def sig : L_86 →+* Polynomial ℚ :=
  IsLocalization.Away.lift XP_86.det isUnit_psi_det

@[simp] theorem sig_algebraMap (p : Poly_86) : sig (algebraMap Poly_86 L_86 p) = psi p :=
  IsLocalization.Away.lift_eq _ _ p

/-- The generic matrix over `L`. -/
noncomputable def XL : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) L_86 :=
  XP_86.map (algebraMap Poly_86 L_86)

theorem XL_isUnit_det : IsUnit XL.det := by
  rw [XL, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `E` over `L`. -/
noncomputable def EL : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) L_86 :=
  XL⁻¹ * Matrix.fromBlocks 1 0 0 0 * XL

theorem map_inv_of {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) (hA : IsUnit A.det) :
    (A.map f)⁻¹ = A⁻¹.map f := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hA, Matrix.map_one f (map_zero f) (map_one f)]

theorem map_smul_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (A : Matrix (Fin 2) (Fin 2) R) : (c • A).map f = f c • A.map f := by
  ext i j; simp

theorem fromBlocks_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R).map f =
      Matrix.fromBlocks 1 0 0 0 := by
  rw [Matrix.fromBlocks_map, Matrix.map_one f (map_zero f) (map_one f),
    Matrix.map_zero f (map_zero f)]

theorem XL_map_iota : XL.map iota = X_86 := by
  ext i j; simp [XL, X_86]

theorem EL_map_iota : EL.map iota = E_86 := by
  rw [EL, Matrix.map_mul, Matrix.map_mul, ← map_inv_of _ _ XL_isUnit_det, XL_map_iota,
    fromBlocks_map, E_86, P0_86]

theorem XL_map_sig : XL.map sig = Pm := by
  rw [← XP_86_map_psi]; ext i j; simp [XL]

theorem Pm_inv : Pm⁻¹ = Pm := Matrix.inv_eq_left_inv Pm_mul_self

theorem EL_map_sig : EL.map sig = Pm * Matrix.fromBlocks 1 0 0 0 * Pm := by
  rw [EL, Matrix.map_mul, Matrix.map_mul, ← map_inv_of _ _ XL_isUnit_det, XL_map_sig,
    fromBlocks_map, Pm_inv]

/-- The blocks `E_{pq}` over `L`. -/
noncomputable def ELb : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) L_86
  | 0, 0 => EL.toBlocks₁₁
  | 0, 1 => EL.toBlocks₁₂
  | 1, 0 => EL.toBlocks₂₁
  | 1, 1 => EL.toBlocks₂₂

theorem ELb_map_iota (p q : Fin 2) : (ELb p q).map iota = E_86_blocks p q := by
  ext i j
  fin_cases p <;> fin_cases q <;>
    exact congrFun (congrFun EL_map_iota _) _

/-- The specialized blocks: `diag(1,0)` on the diagonal, `0` off it. -/
noncomputable def Fb : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (Polynomial ℚ)
  | 0, 0 => Matrix.single 0 0 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => Matrix.single 0 0 1

theorem ELb_map_sig (p q : Fin 2) : (ELb p q).map sig = Fb p q := by
  have h := EL_map_sig
  refine Matrix.ext fun i j => ?_
  have hij := congrFun (congrFun h
    (match p with | 0 => Sum.inl i | 1 => Sum.inr i)) (match q with | 0 => Sum.inl j | 1 => Sum.inr j)
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simpa [ELb, Fb, Pm, swp, Matrix.mul_apply, Fintype.sum_sum_type, Equiv.swap_apply_def,
      Matrix.fromBlocks, Matrix.one_apply, Matrix.single, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] using hij

/-- The target shape `{[[a,0],[0,b]] : b ∈ ℚ}`. -/
def Tsub : Subring (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 ∈ Set.range Polynomial.C}
  mul_mem' := by
    rintro M N ⟨h1, h2, a, h3⟩ ⟨k1, k2, b, k3⟩
    refine ⟨?_, ?_, a * b, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, k1, k2, ← h3, ← k3]
  one_mem' := ⟨by simp, by simp, 1, by simp⟩
  add_mem' := by
    rintro M N ⟨h1, h2, a, h3⟩ ⟨k1, k2, b, k3⟩
    exact ⟨by simp [h1, k1], by simp [h2, k2], a + b, by simp [← h3, ← k3]⟩
  zero_mem' := ⟨by simp, by simp, 0, by simp⟩
  neg_mem' := by
    rintro M ⟨h1, h2, a, h3⟩
    exact ⟨by simp [h1], by simp [h2], -a, by simp [← h3]⟩

/-- Everything in `R` comes from `L` with specialization in `Tsub`. -/
noncomputable def Q : Subring (Matrix (Fin 2) (Fin 2) K_86) :=
  (Tsub.comap sig.mapMatrix).map iota.mapMatrix

/-- `t` in `L`. -/
noncomputable def tL : L_86 := algebraMap Poly_86 L_86 (X none)

@[simp] theorem iota_tL : iota tL = t_86 := by simp [tL, t_86]

@[simp] theorem sig_tL : sig tL = Polynomial.X := by simp [tL, psi]

theorem R_86sub_le_Q {A : Matrix (Fin 2) (Fin 2) K_86} (hA : A ∈ R_86sub) : A ∈ Q := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with ⟨⟨p, q⟩, rfl⟩ | ⟨⟨p, q⟩, rfl⟩
      · refine ⟨ELb p q, ?_, ELb_map_iota p q⟩
        change (ELb p q).map sig ∈ Tsub
        rw [ELb_map_sig]
        fin_cases p <;> fin_cases q <;>
          exact ⟨by simp [Fb], by simp [Fb], 0, by simp [Fb]⟩
      · refine ⟨tL • ELb p q, ?_, ?_⟩
        · change (tL • ELb p q).map sig ∈ Tsub
          rw [map_smul_hom, ELb_map_sig, sig_tL]
          fin_cases p <;> fin_cases q <;>
            exact ⟨by simp [Fb], by simp [Fb], 0, by simp [Fb]⟩
        · change (tL • ELb p q).map iota = _
          rw [map_smul_hom, ELb_map_iota, iota_tL]
  | algebraMap r =>
      refine ⟨Matrix.diagonal fun _ => algebraMap Poly_86 L_86 (MvPolynomial.C r), ?_, ?_⟩
      · change (Matrix.diagonal _).map sig ∈ Tsub
        rw [Matrix.diagonal_map (map_zero sig)]
        exact ⟨by simp, by simp, r, by simp [psi]⟩
      · change (Matrix.diagonal _).map iota = _
        rw [Matrix.diagonal_map (map_zero iota), Matrix.algebraMap_eq_diagonal]
        congr 1
        ext
        simp [IsScalarTower.algebraMap_apply ℚ Poly_86 K_86]
  | add x y _ _ hx hy => exact Q.add_mem hx hy
  | mul x y _ _ hx hy => exact Q.mul_mem hx hy

theorem iota_mapMatrix_injective :
    Function.Injective (iota.mapMatrix : Matrix (Fin 2) (Fin 2) L_86 →+* _) := by
  intro A B h
  ext i j
  exact iota_injective (congrFun (congrFun h i) j)

/-- **Bergman's (iii)**: `t · I ∉ R`. -/
theorem t_smul_one_not_mem : (t_86 • (1 : Matrix (Fin 2) (Fin 2) K_86)) ∉ R_86sub := by
  intro h
  obtain ⟨B, hB, hBt⟩ := R_86sub_le_Q h
  have hB' : B = tL • (1 : Matrix (Fin 2) (Fin 2) L_86) := by
    refine iota_mapMatrix_injective (hBt.trans ?_)
    change _ = (tL • (1 : Matrix (Fin 2) (Fin 2) L_86)).map iota
    rw [map_smul_hom, Matrix.map_one iota (map_zero iota) (map_one iota),
      iota_tL]
  subst hB'
  obtain ⟨-, -, a, ha⟩ := hB
  have : Polynomial.C a = Polynomial.X := by simpa using ha
  have h2 := congrArg Polynomial.natDegree this
  simp at h2

/-- `E_{00} ≠ 0`. -/
theorem E_86_blocks_00_ne_zero : E_86_blocks 0 0 ≠ 0 := by
  intro h
  have h1 : ELb 0 0 = 0 := iota_mapMatrix_injective (by
    change (ELb 0 0).map iota = (0 : Matrix (Fin 2) (Fin 2) L_86).map iota
    rw [ELb_map_iota, h, Matrix.map_zero iota (map_zero iota)])
  have h2 := ELb_map_sig 0 0
  rw [h1, Matrix.map_zero sig (map_zero sig)] at h2
  have := congrFun (congrFun h2 0) 0
  simp [Fb] at this

end R_86.Comp

/-- **`M₂(R_86)` is not compressible** (Bergman 1984, §2, p. 6–7): for the idempotent
`E = (E_{pq}) ∈ M₂(R)`, `tE` lies in `Z(E M₂(R) E)` (it is a scalar multiple of `E` in `M₄(K)`)
but not in `E Z(M₂(R)) E`: that would force `c E_{00} = t E_{00}` for a central `c ∈ R`, hence
(quaternionic specialization: `E_{00}` becomes invertible) `c = t · I ∈ R`, contradicting
Bergman's specialization `R_86.Comp.t_smul_one_not_mem`. -/
theorem not_P_144_matrix_R_86 : ¬ P_144 (Matrix (Fin 2) (Fin 2) R_86) := by
  intro hP
  -- the block idempotent `E = (E_{pq})`, viewed in `M₂(M₂(K))`
  let Eb : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) K_86) := fun p q => E_86_blocks p q
  have hEb : Eb * Eb = Eb := by
    have h := E_86_isIdempotentElem
    rw [IsIdempotentElem, ← Matrix.fromBlocks_toBlocks E_86, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_inj] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q
    · exact (Matrix.mul_apply ..).trans ((Fin.sum_univ_two _).trans h1)
    · exact (Matrix.mul_apply ..).trans ((Fin.sum_univ_two _).trans h2)
    · exact (Matrix.mul_apply ..).trans ((Fin.sum_univ_two _).trans h3)
    · exact (Matrix.mul_apply ..).trans ((Fin.sum_univ_two _).trans h4)
  let e : Matrix (Fin 2) (Fin 2) R_86 := fun p q =>
    ⟨E_86_blocks p q, Algebra.subset_adjoin (Or.inl ⟨(p, q), rfl⟩)⟩
  let x : Matrix (Fin 2) (Fin 2) R_86 := fun p q =>
    ⟨t_86 • E_86_blocks p q, Algebra.subset_adjoin (Or.inr ⟨(p, q), rfl⟩)⟩
  let Ψ : Matrix (Fin 2) (Fin 2) R_86 →+* Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) K_86) :=
    (R_86sub.val : ↥R_86sub →+* Matrix (Fin 2) (Fin 2) K_86).mapMatrix
  have hΨinj : Function.Injective Ψ := fun A B h =>
    Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have hΨe : Ψ e = Eb := rfl
  let T : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) K_86) :=
    Matrix.scalar (Fin 2) (t_86 • (1 : Matrix (Fin 2) (Fin 2) K_86))
  have hTc : ∀ N, Commute T N := fun N =>
    Matrix.scalar_commute _ (fun r' => (Commute.one_left r').smul_left t_86) N
  have hΨx : Ψ x = T * Eb := by
    refine Matrix.ext fun p q => ?_
    change t_86 • E_86_blocks p q =
      ((Matrix.diagonal (fun _ => t_86 • (1 : Matrix (Fin 2) (Fin 2) K_86)) * Eb :
        Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) K_86)) p q)
    rw [Matrix.diagonal_mul, smul_mul_assoc, one_mul]
  have he : IsIdempotentElem e := hΨinj (by rw [map_mul, hΨe]; exact hEb)
  have hx : x ∈ cornerCenter e := by
    refine ⟨⟨x, hΨinj ?_⟩, ?_⟩
    · rw [map_mul, map_mul, hΨe, hΨx, ← mul_assoc, ← (hTc Eb).eq, mul_assoc T, mul_assoc T,
        hEb, hEb]
    · rintro y ⟨r, rfl⟩
      apply hΨinj
      change Ψ (x * (e * r * e)) = Ψ (e * r * e * x)
      have hY1 : Eb * (Eb * Ψ r * Eb) = Eb * Ψ r * Eb := by simp only [← mul_assoc, hEb]
      have hY2 : Eb * Ψ r * Eb * Eb = Eb * Ψ r * Eb := by simp only [mul_assoc, hEb]
      simp only [map_mul, hΨe, hΨx]
      rw [mul_assoc T, hY1, ← mul_assoc _ T,
        ← (hTc _).eq]
      simp only [mul_assoc, hEb]
  rw [hP e he] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  rw [Matrix.center_eq_scalar_image] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  have hcomm : Commute (Matrix.scalar (Fin 2) c) e :=
    Matrix.scalar_commute c (fun r' => (Semigroup.mem_center_iff.mp hc r').symm) e
  have hxe : x = Matrix.scalar (Fin 2) c * e := by
    have hzx' : e * Matrix.scalar (Fin 2) c * e = x := hzx
    rw [← hzx']
    calc e * Matrix.scalar (Fin 2) c * e = Matrix.scalar (Fin 2) c * e * e := by
          rw [← hcomm.eq]
      _ = Matrix.scalar (Fin 2) c * e := by rw [mul_assoc, he.eq]
  -- entry `(0,0)`: `t E_{00} = c E_{00}` in `M₂(K)`
  have h00 : t_86 • E_86_blocks 0 0 =
      (show ↥R_86sub from c).val * E_86_blocks 0 0 := by
    have h0 : x 0 0 = c * e 0 0 := by
      rw [hxe, Matrix.scalar_apply, Matrix.diagonal_mul]
    exact congrArg (fun a : R_86 => (show ↥R_86sub from a).val) h0
  -- quaternionic specialization: `E_{00}` becomes invertible, so `c = t · I`
  set c' : Matrix (Fin 2) (Fin 2) K_86 := (show ↥R_86sub from c).val with hc'def
  have hc' : c' ∈ R_86sub := (show ↥R_86sub from c).property
  set F := (E_86_blocks 0 0).map phi_86 with hF
  have hFne : F ≠ 0 := fun h => R_86.Comp.E_86_blocks_00_ne_zero (map_phi_eq_zero_86 h)
  have hu : IsUnit F.det :=
    isUnit_iff_ne_zero.2 (isQ2_det_ne_zero_86 (E_86_blocks_map_isQ 0 0) hFne)
  have hmap : c'.map phi_86 * F = phi_86 t_86 • F := by
    rw [hF, ← Matrix.map_mul, ← h00, R_86.Comp.map_smul_hom]
  have hcφ : c'.map phi_86 = phi_86 t_86 • (1 : Matrix (Fin 2) (Fin 2) N_86) := by
    calc c'.map phi_86 = c'.map phi_86 * F * F⁻¹ := by
          rw [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
      _ = phi_86 t_86 • (1 : Matrix (Fin 2) (Fin 2) N_86) := by
          rw [hmap, smul_mul_assoc, Matrix.mul_nonsing_inv _ hu]
  have hct : c' = t_86 • (1 : Matrix (Fin 2) (Fin 2) K_86) := by
    refine sub_eq_zero.mp (map_phi_eq_zero_86 ?_)
    rw [Matrix.map_sub _ (map_sub phi_86), hcφ, R_86.Comp.map_smul_hom, Matrix.map_one phi_86 (map_zero _) (map_one _),
      sub_self]
  exact R_86.Comp.t_smul_one_not_mem (hct ▸ hc')

end DartLean
