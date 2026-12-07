module

public import DartLean.Slop.Rings.R_135.Dimension
public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.Completion.AdicCompletionSection
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

open PowerSeries

namespace DartLean

namespace Issue185

open scoped TensorProduct

universe u

/-! # Issue #185: Stacks [02JE] is **not** quasi-excellent over a perfect field of characteristic `p > 0`

[dart_data issue #185](https://github.com/rschwiebert/dart_data/issues/185).  Wikipedia (and
Matsumura (34.B), without proof) calls Nagata's 2-dimensional catenary, not universally catenary
local domain a G-ring.  For Stacks [02JE] over an arbitrary field `k` this fails as soon as `k` is
perfect of characteristic `p > 0` (e.g. `k = 𝔽₂`, `not_forall_P_135_R_135`): `A = k + rad(B)` is
not even a G-ring (`PROP_000133`).

The argument (`R_135P135.not_isGrothendieckRing_A`):

* `B` is finite over `A` (`R_135.instFiniteAB`), and the G-ring property ascends along
  finite-type maps (Stacks [07PV], `IsGrothendieckRing.of_finiteType`), so `B` would be a G-ring,
  hence so would its localization `B_{𝔪B} ≅ R_𝔪 =: D`.
* `D` is a DVR with completion `k⟦x⟧` (`complEquiv`, via `AdicCompletionSection.equiv`), and its
  generic formal fibre is `k((x))` over `κ(0) = Frac R = k(x, z)`.
* `k((x)) / k(x, z)` is **not separable**: with `L = κ(0)(x^{1/p}, z^{1/p})` and
  `w_r = ∑_m a_{pm+r}^{1/p} xᵐ ∈ k⟦x⟧` (this is where `k` perfect is used), the element
  `n = z^{1/p} ⊗ 1 − ∑_{r<p} x^{r/p} ⊗ w_r ∈ L ⊗_D k⟦x⟧` satisfies `nᵖ = 0`
  (`sum_X_pow_mul_wr_pow`: `z = ∑_{r<p} xʳ w_rᵖ`), but `n ≠ 0` because `z^{1/p} ∉ κ(0)(x^{1/p})`
  (`tL_notMem_span`), which in turn is `z ∉ κ(0)ᵖ[x]` (`iotaR_z_ne_sum`) — proved by clearing
  denominators into `k[x][z]` and applying `∂/∂z`, which kills `κ(0)ᵖ[x]` but not `z`.

So the fibre `L ⊗_D D^∧` is not reduced, hence not regular. -/

namespace R_135P135

open R_135

variable {k : Type u} [Field k] (prm : R_135.FieldParam k)

/-! ### The DVR `D = R_𝔪` and its completion `k⟦x⟧` -/

noncomputable instance instCommRingT (prm : R_135.FieldParam k) : CommRing (R_135T prm) :=
  inferInstanceAs (CommRing ↥(R_135Sub prm))

/-- `D = R_𝔪`, the localization of `R = k[x, z₁, z₂, …]` at `𝔪 = (x)`. -/
noncomputable abbrev D (prm : R_135.FieldParam k) : Type u := Localization.AtPrime (m_135 prm)

/-- The inclusion `R → k⟦x⟧`. -/
noncomputable def psi (prm : R_135.FieldParam k) : R_135T prm →+* PowerSeries (R_135k prm) :=
  (R_135Sub prm).val.toRingHom

theorem psi_apply (f : R_135T prm) : psi prm f = (f : PowerSeries (R_135k prm)) := rfl

theorem psi_injective : Function.Injective (psi prm) := Subtype.val_injective

theorem isUnit_psi (s : (m_135 prm).primeCompl) : IsUnit (psi prm s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, psi_apply, ← cc_135_apply]
  refine isUnit_iff_ne_zero.mpr fun h => s.property ?_
  have hs : (s : R_135T prm) ∈ RingHom.ker (cc_135 prm) := h
  rwa [ker_cc_135] at hs

/-- `φ : D → k⟦x⟧`, the extension of the inclusion `R → k⟦x⟧`. -/
noncomputable def phiD (prm : R_135.FieldParam k) : D prm →+* PowerSeries (R_135k prm) :=
  IsLocalization.lift (M := (m_135 prm).primeCompl) (isUnit_psi prm)

@[simp] theorem phiD_algebraMap (f : R_135T prm) :
    phiD prm (algebraMap (R_135T prm) (D prm) f) = psi prm f :=
  IsLocalization.lift_eq (isUnit_psi prm) f

/-- `x ∈ D`. -/
noncomputable def xD (prm : R_135.FieldParam k) : D prm := algebraMap (R_135T prm) (D prm) (x_135 prm)

theorem phiD_xD : phiD prm (xD prm) = X := by
  rw [xD, phiD_algebraMap]; rfl

theorem phiD_surj (c : R_135k prm) : ∃ a : D prm, constantCoeff (phiD prm a) = c :=
  ⟨algebraMap (R_135T prm) (D prm) (algebraMap (R_135k prm) (R_135T prm) c), by
    rw [phiD_algebraMap, psi_apply]; simp⟩

theorem phiD_ker (a : D prm) (h : constantCoeff (phiD prm a) = 0) : a ∈ Ideal.span {xD prm} := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_135 prm).primeCompl a
  have hspec := IsLocalization.mk'_spec (D prm) r s
  have h1 : phiD prm (IsLocalization.mk' (D prm) r s) * psi prm s = psi prm r := by
    rw [← phiD_algebraMap, ← map_mul, hspec, phiD_algebraMap]
  have hr : cc_135 prm r = 0 := by
    rw [cc_135_apply, ← psi_apply, ← h1, map_mul, h, zero_mul]
  have hrm : r ∈ m_135 prm := by
    have hr' : r ∈ RingHom.ker (cc_135 prm) := hr
    rwa [ker_cc_135] at hr'
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hrm
  rw [Ideal.mem_span_singleton']
  refine ⟨IsLocalization.mk' (D prm) g s, ?_⟩
  change _ = IsLocalization.mk' (D prm) (g * x_135 prm) s
  rw [xD, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm]

/-- **`R_𝔪^∧ = k⟦x⟧`.** -/
noncomputable def complEquiv (prm : R_135.FieldParam k) :
    AdicCompletion (Ideal.span {xD prm}) (D prm) ≃+* PowerSeries (R_135k prm) :=
  AdicCompletionSection.equiv (phiD_xD prm) (phiD_surj prm) (phiD_ker prm)

@[simp] theorem complEquiv_of (a : D prm) :
    complEquiv prm (AdicCompletion.of _ _ a) = phiD prm a := by
  unfold complEquiv AdicCompletionSection.equiv
  simp only [AlgEquiv.symm_toRingEquiv, RingEquiv.symm_mk, AlgEquiv.toEquiv_eq_coe,
    AlgEquiv.symm_toEquiv_eq_symm, RingEquiv.coe_trans, RingEquiv.coe_mk, EquivLike.coe_coe,
    Function.comp_apply, adicCompletionEquivOfLevelwise_of, AdicCompletion.ofAlgEquiv_symm_of]

theorem maximalIdeal_D : IsLocalRing.maximalIdeal (D prm) = Ideal.span {xD prm} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  change Ideal.map _ (Ideal.span {x_135 prm}) = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

/-! ### The generic point `κ = Frac R` and `p`-th powers in it -/

instance instIsDomainD : IsDomain (D prm) :=
  IsLocalization.isDomain_localization (m_135 prm).primeCompl_le_nonZeroDivisors

instance instIsPrimeBotD : (⊥ : Ideal (D prm)).IsPrime := Ideal.isPrime_bot

/-- `κ(0)`, the residue field of the generic point of `D`. -/
noncomputable abbrev kap (prm : R_135.FieldParam k) : Type u := Ideal.ResidueField (R := D prm) ⊥

/-- `R → κ(0)`. -/
noncomputable def iotaR (prm : R_135.FieldParam k) : R_135T prm →+* kap prm :=
  (algebraMap (D prm) (kap prm)).comp (algebraMap (R_135T prm) (D prm))

section TestExtension

-- Placed early: elaborating the wrapped `Field (bigL prm p)` instance blocks until the proofs
-- before it are done, so as few proofs as possible should precede it.
variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The test extension `L = κ(0)(x^{1/p}, z^{1/p})` -/

/-- An algebraic closure of `κ(0)`. -/
noncomputable abbrev Om (prm : R_135.FieldParam k) : Type u := AlgebraicClosure (kap prm)

/-- `x^{1/p} ∈ Ω`. -/
noncomputable def s0 : Om prm :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap (kap prm) (Om prm) (iotaR prm (x_135 prm)))
    hp.out.pos).choose

/-- `z^{1/p} ∈ Ω`. -/
noncomputable def t0 : Om prm :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap (kap prm) (Om prm) (iotaR prm (zR prm)))
    hp.out.pos).choose

/-- `L = κ(0)(x^{1/p}, z^{1/p})`, a finite extension of `κ(0)`. -/
noncomputable def bigL : Type u := ↥(IntermediateField.adjoin (kap prm) {s0 prm p, t0 prm p})

noncomputable instance instFieldBigL : Field (bigL prm p) :=
  inferInstanceAs (Field ↥(IntermediateField.adjoin (kap prm) {s0 prm p, t0 prm p}))

noncomputable instance instAlgebraKapBigL : Algebra (kap prm) (bigL prm p) :=
  inferInstanceAs (Algebra (kap prm) ↥(IntermediateField.adjoin (kap prm) {s0 prm p, t0 prm p}))

instance instFiniteKapBigL : Module.Finite (kap prm) (bigL prm p) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y

/-- The `D`-algebra structure on `L` through `κ(0)`, as in `HasGeometricallyRegularFormalFibers`. -/
noncomputable instance instAlgebraDBigL : Algebra (D prm) (bigL prm p) :=
  ((algebraMap (kap prm) (bigL prm p)).comp (algebraMap (D prm) (kap prm))).toAlgebra

instance instIsScalarTowerDKapBigL : IsScalarTower (D prm) (kap prm) (bigL prm p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `x^{1/p} ∈ L`. -/
noncomputable def sL : bigL prm p :=
  ⟨s0 prm p, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩

/-- `z^{1/p} ∈ L`. -/
noncomputable def tL : bigL prm p :=
  ⟨t0 prm p, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩

theorem sL_pow : sL prm p ^ p = algebraMap (kap prm) (bigL prm p) (iotaR prm (x_135 prm)) :=
  Subtype.ext (IsAlgClosed.exists_pow_nat_eq
    (algebraMap (kap prm) (Om prm) (iotaR prm (x_135 prm))) hp.out.pos).choose_spec

theorem tL_pow : tL prm p ^ p = algebraMap (kap prm) (bigL prm p) (iotaR prm (zR prm)) :=
  Subtype.ext (IsAlgClosed.exists_pow_nat_eq
    (algebraMap (kap prm) (Om prm) (iotaR prm (zR prm))) hp.out.pos).choose_spec

end TestExtension

theorem algebraMap_RD_injective : Function.Injective (algebraMap (R_135T prm) (D prm)) :=
  IsLocalization.injective (D prm) (m_135 prm).primeCompl_le_nonZeroDivisors

theorem iotaR_injective : Function.Injective (iotaR prm) :=
  (IsFractionRing.injective (D prm) (kap prm)).comp (algebraMap_RD_injective prm)

theorem iotaR_mk' (r : R_135T prm) (s : (m_135 prm).primeCompl) :
    algebraMap (D prm) (kap prm) (IsLocalization.mk' (D prm) r s) * iotaR prm s = iotaR prm r :=
  (map_mul (algebraMap (D prm) (kap prm)) _ _).symm.trans
    (congrArg (algebraMap (D prm) (kap prm)) (IsLocalization.mk'_spec (D prm) r s))

private theorem div_mul_mul_aux {K : Type*} [Field K] {a b x y : K} (hb : b ≠ 0) :
    a / b * (b * x * y) = a * y * x := by
  rw [mul_assoc b, ← mul_assoc, div_mul_cancel₀ _ hb, mul_comm x y, mul_assoc]

/-- `exists_frac` over an abstract localization `D = R[M⁻¹]` with fraction field `K` (instance
search on the concrete rings is slow). -/
private theorem exists_frac_aux {R D K : Type*} [CommRing R] [IsDomain R] [CommRing D]
    [Nontrivial D] [Field K] [Algebra R D] [Algebra D K] [IsFractionRing D K] (M : Submonoid R)
    [IsLocalization M D] (h0 : (0 : R) ∉ M) (c : K) :
    ∃ u v : R, v ≠ 0 ∧
      c * algebraMap D K (algebraMap R D v) = algebraMap D K (algebraMap R D u) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) c
  obtain ⟨⟨r1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective M a
  obtain ⟨⟨r2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective M b
  have hB : algebraMap D K (IsLocalization.mk' D r2 s2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr (nonZeroDivisors.ne_zero hb)
  have key : ∀ (r : R) (s : M), algebraMap D K (IsLocalization.mk' D r s) *
      algebraMap D K (algebraMap R D s) = algebraMap D K (algebraMap R D r) := fun r s ↦
    ((algebraMap D K).map_mul _ _).symm.trans
      (congrArg (algebraMap D K) (IsLocalization.mk'_spec D r s))
  refine ⟨r1 * s2, r2 * s1, ?_, ?_⟩
  · refine mul_ne_zero (fun h => hB ?_) (fun h => h0 (h ▸ s1.property))
    rw [h, IsLocalization.mk'_zero, (algebraMap D K).map_zero]
  · rw [(algebraMap R D).map_mul, (algebraMap R D).map_mul, (algebraMap D K).map_mul,
      (algebraMap D K).map_mul, ← key r1 s1, ← key r2 s2]
    exact div_mul_mul_aux hB

/-- Every element of `κ(0)` is a fraction of elements of `R`. -/
theorem exists_frac (c : kap prm) : ∃ u v : R_135T prm, v ≠ 0 ∧ c * iotaR prm v = iotaR prm u :=
  exists_frac_aux (D := D prm) (m_135 prm).primeCompl (fun h ↦ h (Ideal.zero_mem _)) c

/-- `j : k[x][z] → κ(0)`, `x ↦ x`, `z ↦ z`. -/
noncomputable def jP (prm : R_135.FieldParam k) :
    Polynomial (Polynomial (R_135k prm)) →+* kap prm :=
  (iotaR prm).comp (phiR prm)

theorem jP_injective : Function.Injective (jP prm) :=
  (iotaR_injective prm).comp (phiR_injective prm)

/-- Every element of `κ(0)` is a quotient of two polynomials in `x` and `z`. -/
theorem exists_poly_frac (c : kap prm) :
    ∃ P Q : Polynomial (Polynomial (R_135k prm)), Q ≠ 0 ∧ c * jP prm Q = jP prm P := by
  obtain ⟨u, v, hv, h⟩ := exists_frac prm c
  obtain ⟨N, P, hP⟩ := exists_phiR prm u
  obtain ⟨M, Q, hQ⟩ := exists_phiR prm v
  refine ⟨P * Polynomial.C (Polynomial.X ^ M), Q * Polynomial.C (Polynomial.X ^ N), ?_, ?_⟩
  · refine mul_ne_zero (fun hQ0 => ?_) (by simp)
    rw [hQ0, map_zero] at hQ
    exact hv ((mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ (x_ne_zero prm)))
  · simp only [jP, RingHom.comp_apply, RingHom.map_mul, phiR_C_X_pow, ← hP, ← hQ]
    rw [← h]
    ring

/-- Fraction arithmetic through a ring hom `j`, over an abstract field (cheaper than in `κ(0)`). -/
private theorem frac_add_aux {A K : Type*} [CommRing A] [Field K] (j : A →+* K) {y₁ y₂ : K}
    {P₁ Q₁ P₂ Q₂ : A} (e₁ : y₁ * j Q₁ = j P₁) (e₂ : y₂ * j Q₂ = j P₂) :
    (y₁ + y₂) * j (Q₁ * Q₂) = j (P₁ * Q₂ + P₂ * Q₁) := by
  rw [RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, ← e₁, ← e₂]; ring

private theorem frac_mul_aux {A K : Type*} [CommRing A] [Field K] (j : A →+* K) {y₁ y₂ : K}
    {P₁ Q₁ P₂ Q₂ : A} (e₁ : y₁ * j Q₁ = j P₁) (e₂ : y₂ * j Q₂ = j P₂) :
    (y₁ * y₂) * j (Q₁ * Q₂) = j (P₁ * P₂) := by
  rw [RingHom.map_mul, RingHom.map_mul, ← e₁, ← e₂]; ring

private theorem frac_pow_aux {A K : Type*} [CommRing A] [Field K] (j : A →+* K) {y : K}
    {P Q : A} (e : y * j Q = j P) (n : ℕ) : y ^ n * j (Q ^ n) = j (P ^ n) := by
  rw [RingHom.map_pow, RingHom.map_pow, ← e, mul_pow]

section CharP

variable (p : ℕ) [hp : Fact p.Prime] [CharP (R_135k prm) p]

/-- The elements of `κ(0)` that are quotients of two polynomials killed by `∂/∂z`. -/
def InW (y : kap prm) : Prop :=
  ∃ P Q : Polynomial (Polynomial (R_135k prm)), Q ≠ 0 ∧ Polynomial.derivative P = 0 ∧
    Polynomial.derivative Q = 0 ∧ y * jP prm Q = jP prm P

omit hp [CharP (R_135k prm) p] in
theorem inW_add {y₁ y₂ : kap prm} (h₁ : InW prm y₁) (h₂ : InW prm y₂) : InW prm (y₁ + y₂) := by
  obtain ⟨P₁, Q₁, hQ₁, hP₁', hQ₁', e₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, hP₂', hQ₂', e₂⟩ := h₂
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_, ?_, ?_⟩
  · simp [Polynomial.derivative_mul, hP₁', hP₂', hQ₁', hQ₂']
  · simp [Polynomial.derivative_mul, hQ₁', hQ₂']
  · exact frac_add_aux (jP prm) e₁ e₂

omit hp [CharP (R_135k prm) p] in
theorem inW_mul {y₁ y₂ : kap prm} (h₁ : InW prm y₁) (h₂ : InW prm y₂) : InW prm (y₁ * y₂) := by
  obtain ⟨P₁, Q₁, hQ₁, hP₁', hQ₁', e₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, hP₂', hQ₂', e₂⟩ := h₂
  refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_, ?_, ?_⟩
  · simp [Polynomial.derivative_mul, hP₁', hP₂']
  · simp [Polynomial.derivative_mul, hQ₁', hQ₂']
  · exact frac_mul_aux (jP prm) e₁ e₂

omit hp [CharP (R_135k prm) p] in
theorem inW_zero : InW prm 0 := ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩

omit hp [CharP (R_135k prm) p] in
theorem inW_x : InW prm (iotaR prm (x_135 prm)) :=
  ⟨Polynomial.C Polynomial.X, 1, one_ne_zero, by simp, by simp, by
    simp only [jP, RingHom.comp_apply, map_one, mul_one]
    congr 1
    simp⟩

omit hp [CharP (R_135k prm) p] in
theorem inW_pow {y : kap prm} (h : InW prm y) (n : ℕ) : InW prm (y ^ n) := by
  induction n with
  | zero => exact ⟨1, 1, one_ne_zero, by simp, by simp, by simp⟩
  | succ n ih => rw [pow_succ]; exact inW_mul prm ih h

omit hp in
theorem derivative_pow_char (P : Polynomial (Polynomial (R_135k prm))) :
    Polynomial.derivative (P ^ p) = 0 := by
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]

omit hp in
theorem inW_pow_char (c : kap prm) : InW prm (c ^ p) := by
  obtain ⟨P, Q, hQ, e⟩ := exists_poly_frac prm c
  refine ⟨P ^ p, Q ^ p, pow_ne_zero _ hQ, derivative_pow_char prm p P,
    derivative_pow_char prm p Q, ?_⟩
  exact frac_pow_aux (jP prm) e p

omit hp [CharP (R_135k prm) p] in
theorem not_inW_z : ¬ InW prm (iotaR prm (zR prm)) := by
  rintro ⟨P, Q, hQ, hP', hQ', e⟩
  have h1 : jP prm (Polynomial.X * Q) = jP prm P := by
    rw [RingHom.map_mul, ← e]
    simp [jP]
  have h2 := congrArg Polynomial.derivative (jP_injective prm h1)
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, hQ', hP', one_mul, mul_zero,
    add_zero] at h2
  exact hQ h2

omit hp in
/-- **`z ∉ κ(0)ᵖ[x]`**: `z` is not of the form `∑_{r<p} c_rᵖ xʳ` in `κ(0)`. -/
theorem iotaR_z_ne_sum (c : Fin p → kap prm) :
    iotaR prm (zR prm) ≠ ∑ r : Fin p, c r ^ p * iotaR prm (x_135 prm) ^ (r : ℕ) := by
  intro h
  refine not_inW_z prm (h ▸ Finset.sum_induction _ (InW prm) (fun _ _ => inW_add prm)
    (inW_zero prm) fun r _ => inW_mul prm (inW_pow_char prm p (c r)) (inW_pow prm (inW_x prm) _))

end CharP

/-! ### `k⟦x⟧` as a `D`-algebra -/

/-- `k⟦x⟧` as a `D`-algebra, via `φ`. -/
noncomputable instance instAlgebraDC : Algebra (D prm) (PowerSeries (R_135k prm)) :=
  (phiD prm).toAlgebra

theorem algebraMap_DC (a : D prm) :
    algebraMap (D prm) (PowerSeries (R_135k prm)) a = phiD prm a := rfl

theorem phiD_injective : Function.Injective (phiD prm) := by
  refine (injective_iff_map_eq_zero (phiD prm).toAddMonoidHom).2 fun a (ha : phiD prm a = 0) => ?_
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_135 prm).primeCompl a
  have h1 : phiD prm (IsLocalization.mk' (D prm) r s) * psi prm s = psi prm r := by
    rw [← phiD_algebraMap, ← map_mul, IsLocalization.mk'_spec, phiD_algebraMap]
  have hr : r = 0 := psi_injective prm (by rw [← h1]; simp [ha])
  change IsLocalization.mk' (D prm) r s = 0
  rw [hr, IsLocalization.mk'_zero]

/-! The next lemmas are stated over abstract rings: instance search on the concrete
`D = R_𝔪`, `κ(0)`, `L` and `k⟦x⟧` is slow. -/

/-- `tmul_one_ne_zero`, abstractly: `K ⊗_D C ≠ 0` for `K = Frac D` and `D ↪ C` a domain. -/
private theorem tmul_one_ne_zero_aux {D K C : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] [CommRing C] [IsDomain C] [Algebra D C]
    (hDC : Function.Injective (algebraMap D C)) {c : K} (hc : c ≠ 0) :
    c ⊗ₜ[D] (1 : C) ≠ 0 := by
  let F := FractionRing C
  have hinj : Function.Injective (algebraMap D F) := by
    rw [IsScalarTower.algebraMap_eq D C F]
    exact (IsFractionRing.injective C F).comp hDC
  let κF : K →ₐ[D] F :=
    { IsFractionRing.lift (A := D) hinj with
      commutes' := fun a => IsFractionRing.lift_algebraMap (A := D) hinj a }
  let Φ := Algebra.TensorProduct.lift κF (IsScalarTower.toAlgHom D C F) fun _ _ => Commute.all _ _
  intro h
  have h3 : κF c * IsScalarTower.toAlgHom D C F 1 = 0 :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).symm.trans ((congrArg Φ h).trans Φ.map_zero)
  rw [map_one, mul_one] at h3
  exact hc (κF.toRingHom.injective (h3.trans κF.toRingHom.map_zero.symm))

/-- `κ(0) ⊗_D k⟦x⟧ ≠ 0`, witnessed on the elements `c ⊗ 1`, `c ≠ 0`. -/
theorem tmul_one_ne_zero {c : kap prm} (hc : c ≠ 0) :
    c ⊗ₜ[D prm] (1 : PowerSeries (R_135k prm)) ≠ 0 :=
  tmul_one_ne_zero_aux (phiD_injective prm) hc

/-- `tL_notMem_span`, abstractly: if `sᵖ = a` and `tᵖ = b` in characteristic `p`, and `b` is
not of the form `∑_{r<p} c_rᵖ aʳ`, then `t ∉ K⟨1, s, …, s^{p-1}⟩`. -/
private theorem notMem_span_aux {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ)
    [Fact p.Prime] [CharP L p] {s t : L} {a b : K} (hs : s ^ p = algebraMap K L a)
    (ht : t ^ p = algebraMap K L b) (hb : ∀ c : Fin p → K, b ≠ ∑ r : Fin p, c r ^ p * a ^ (r : ℕ)) :
    t ∉ Submodule.span K (Set.range fun r : Fin p => s ^ (r : ℕ)) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp h
  have h2 : (∑ r : Fin p, c r • s ^ (r : ℕ)) ^ p = t ^ p := by rw [hc]
  rw [sum_pow_char, ht] at h2
  have h3 : ∀ r : Fin p, (c r • s ^ (r : ℕ)) ^ p = algebraMap K L (c r ^ p * a ^ (r : ℕ)) :=
    fun r => by
      rw [Algebra.smul_def, mul_pow, ← pow_mul, mul_comm (r : ℕ) p, pow_mul, hs, RingHom.map_mul,
        RingHom.map_pow, RingHom.map_pow]
  simp only [h3, ← map_sum] at h2
  exact hb c ((algebraMap K L).injective h2).symm

/-- `nT_ne_zero`, abstractly: a `K`-linear functional on `L` killing `1, s, …, s^{p-1}` but not
`t` separates `t ⊗ 1 − ∑ sʳ ⊗ w_r` from `0`, provided `K ⊗_D C` has no nonzero `c ⊗ 1`. -/
private theorem nT_ne_zero_aux {D K L C : Type*} [CommRing D] [Field K] [Field L] [CommRing C]
    [Algebra D K] [Algebra K L] [Algebra D L] [IsScalarTower D K L] [Algebra D C] {p : ℕ}
    {s t : L} (w : Fin p → C) (ht : t ∉ Submodule.span K (Set.range fun r : Fin p => s ^ (r : ℕ)))
    (hne : ∀ c : K, c ≠ 0 → c ⊗ₜ[D] (1 : C) ≠ 0) :
    t ⊗ₜ[D] (1 : C) - ∑ r : Fin p, (s ^ (r : ℕ)) ⊗ₜ[D] w r ≠ 0 := by
  obtain ⟨f, hft, hfs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have hfs' : ∀ r : Fin p, f (s ^ (r : ℕ)) = 0 := fun r => by
    have : f (s ^ (r : ℕ)) ∈ (Submodule.span K (Set.range fun r : Fin p => s ^ (r : ℕ))).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨r, rfl⟩)
    rwa [hfs, Submodule.mem_bot] at this
  let g : L ⊗[D] C →ₗ[D] K ⊗[D] C := (f.restrictScalars D).rTensor C
  have hgn : g (t ⊗ₜ[D] (1 : C) - ∑ r : Fin p, (s ^ (r : ℕ)) ⊗ₜ[D] w r) = f t ⊗ₜ 1 := by
    simp only [g, LinearMap.map_sub, map_sum, LinearMap.rTensor_tmul, LinearMap.coe_restrictScalars,
      hfs', TensorProduct.zero_tmul, Finset.sum_const_zero, sub_zero]
  exact fun h => hne _ hft (hgn.symm.trans ((congrArg g h).trans g.map_zero))

/-- `nT_pow_eq_zero`, abstractly: if `sᵖ`, `tᵖ` come from `D` and `z = ∑_{r<p} xʳ w_rᵖ` in `C`,
then `(t ⊗ 1 − ∑ sʳ ⊗ w_r)ᵖ = 0`. -/
private theorem nT_pow_eq_zero_aux {D L C : Type*} [CommRing D] [CommRing L] [CommRing C]
    [Algebra D L] [Algebra D C] (p : ℕ) [Fact p.Prime] [CharP (L ⊗[D] C) p] {s t : L}
    (w : Fin p → C) {dx dz : D} {x z : C} (hs : s ^ p = algebraMap D L dx)
    (ht : t ^ p = algebraMap D L dz) (hx : algebraMap D C dx = x) (hz : algebraMap D C dz = z)
    (hsum : ∑ r : Fin p, x ^ (r : ℕ) * w r ^ p = z) :
    (t ⊗ₜ[D] (1 : C) - ∑ r : Fin p, (s ^ (r : ℕ)) ⊗ₜ[D] w r) ^ p = 0 := by
  have key : ∀ (d : D) (m : C), algebraMap D L d ⊗ₜ[D] m = 1 ⊗ₜ (algebraMap D C d * m) :=
    fun d m => by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]
  simp only [sub_pow_char, sum_pow_char, Algebra.TensorProduct.tmul_pow, one_pow]
  have hs' : ∀ r : Fin p, ((s ^ (r : ℕ)) ^ p) ⊗ₜ[D] (w r ^ p) = 1 ⊗ₜ (x ^ (r : ℕ) * w r ^ p) :=
    fun r => by
      rw [← pow_mul, mul_comm, pow_mul, hs, ← RingHom.map_pow, key, RingHom.map_pow, hx]
  rw [ht, key, mul_one, hz, Finset.sum_congr rfl fun r _ => hs' r, ← TensorProduct.tmul_sum,
    hsum, sub_self]

/-! ### `z` is a `p`-th power in `k⟦x^{1/p}⟧`, when `k` is perfect

Writing `z = ∑ aₙ xⁿ` and `w_r = ∑_m a_{pm+r}^{1/p} xᵐ` (`r < p`), one has
`z = ∑_{r<p} xʳ w_rᵖ` in `k⟦x⟧`. -/

section Perfect

variable (p : ℕ) [hp : Fact p.Prime] [CharP (R_135k prm) p] [PerfectRing (R_135k prm) p]

/-- `w_r = ∑_m a_{pm+r}^{1/p} xᵐ`. -/
noncomputable def wr (r : ℕ) : PowerSeries (R_135k prm) :=
  PowerSeries.mk fun m => (frobeniusEquiv (R_135k prm) p).symm (coeff (p * m + r) prm.z)

theorem coeff_wr_pow (r n : ℕ) :
    coeff n (wr prm p r ^ p) = if p ∣ n then coeff (p * (n / p) + r) prm.z else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← map_frobenius_expand p hp0, PowerSeries.coeff_map, coeff_expand]
  split_ifs
  · rw [wr, coeff_mk, frobenius_apply_frobeniusEquiv_symm]
  · exact map_zero _

theorem sum_X_pow_mul_wr_pow :
    ∑ r : Fin p, (X : PowerSeries (R_135k prm)) ^ (r : ℕ) * wr prm p r ^ p = prm.z := by
  have hp0 : 0 < p := hp.out.pos
  ext n
  rw [map_sum, Finset.sum_eq_single ⟨n % p, Nat.mod_lt n hp0⟩]
  · have hle := Nat.mod_le n p
    have h1 : p * ((n - n % p) / p) = n - n % p := Nat.mul_div_cancel' (Nat.dvd_sub_mod n)
    simp only [coeff_X_pow_mul', hle, coeff_wr_pow, Nat.dvd_sub_mod, h1, ite_true]
    rw [Nat.sub_add_cancel hle]
  · intro r _ hr
    rw [coeff_X_pow_mul']
    split_ifs with hrn
    · rw [coeff_wr_pow]
      split_ifs with hdvd
      · exfalso
        apply hr
        obtain ⟨c, hc⟩ := hdvd
        have hn : n = r + p * c := by omega
        ext
        simp only
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

instance instCharPkap : CharP (kap prm) p :=
  CharP.of_ringHom_of_ne_zero ((iotaR prm).comp (algebraMap (R_135k prm) (R_135T prm))) p
    hp.out.ne_zero

instance instCharPbigL : CharP (bigL prm p) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (kap prm) (bigL prm p)) p hp.out.ne_zero

omit [PerfectRing (R_135k prm) p] in
/-- **`z^{1/p} ∉ κ(0)(x^{1/p})`**: `t` is not a `κ(0)`-combination of `1, s, …, s^{p-1}`. -/
theorem tL_notMem_span :
    tL prm p ∉ Submodule.span (kap prm) (Set.range fun r : Fin p => sL prm p ^ (r : ℕ)) :=
  notMem_span_aux p (sL_pow prm p) (tL_pow prm p) fun c h => iotaR_z_ne_sum prm p c h

/-! ### The formal fibre over `(0)`, base-changed to `L`, is not reduced -/

instance instCharPD : CharP (D prm) p :=
  CharP.of_ringHom_of_ne_zero ((algebraMap (R_135T prm) (D prm)).comp
    (algebraMap (R_135k prm) (R_135T prm))) p hp.out.ne_zero

/-- `n = z^{1/p} ⊗ 1 − ∑_{r<p} x^{r/p} ⊗ w_r ≠ 0`, by a `κ(0)`-linear functional killing
`1, s, …, s^{p-1}` but not `t`. -/
private theorem nT_ne_zero :
    tL prm p ⊗ₜ[D prm] (1 : PowerSeries (R_135k prm)) -
      ∑ r : Fin p, (sL prm p ^ (r : ℕ)) ⊗ₜ[D prm] wr prm p r ≠ 0 :=
  nT_ne_zero_aux (fun r : Fin p => wr prm p r) (tL_notMem_span prm p)
    fun _ hc => tmul_one_ne_zero prm hc

/-- `nᵖ = 0`, since `z = ∑_{r<p} xʳ w_rᵖ`. -/
private theorem nT_pow_eq_zero [CharP (bigL prm p ⊗[D prm] PowerSeries (R_135k prm)) p] :
    (tL prm p ⊗ₜ[D prm] (1 : PowerSeries (R_135k prm)) -
      ∑ r : Fin p, (sL prm p ^ (r : ℕ)) ⊗ₜ[D prm] wr prm p r) ^ p = 0 :=
  nT_pow_eq_zero_aux p (fun r : Fin p => wr prm p r) (sL_pow prm p) (tL_pow prm p)
    (phiD_xD prm) (by rw [algebraMap_DC, phiD_algebraMap, psi_apply, coe_zR])
    (sum_X_pow_mul_wr_pow prm p)

theorem not_isRegularRing_T :
    ¬ IsRegularRing (bigL prm p ⊗[D prm] PowerSeries (R_135k prm)) := by
  intro hreg
  have hn0 := nT_ne_zero prm p
  have : Nontrivial (bigL prm p ⊗[D prm] PowerSeries (R_135k prm)) := ⟨⟨_, 0, hn0⟩⟩
  have : CharP (bigL prm p ⊗[D prm] PowerSeries (R_135k prm)) p :=
    CharP.of_ringHom_of_ne_zero
      (algebraMap (D prm) (bigL prm p ⊗[D prm] PowerSeries (R_135k prm))) p hp.out.ne_zero
  exact hn0 ((TauCeti.IsRegularRing.isReduced).eq_zero _ ⟨p, nT_pow_eq_zero prm p⟩)

/-- `R_𝔪^∧ ≃ k⟦x⟧`, for any ideal equal to `(x)` (in practice, the maximal ideal of `D`). -/
noncomputable def complEquivI (I : Ideal (D prm)) (hI : I = Ideal.span {xD prm}) :
    AdicCompletion I (D prm) ≃+* PowerSeries (R_135k prm) := by
  subst hI; exact complEquiv prm

theorem complEquivI_of (I : Ideal (D prm)) (hI : I = Ideal.span {xD prm}) (a : D prm) :
    complEquivI prm I hI (AdicCompletion.of _ _ a) = phiD prm a := by
  subst hI; exact complEquiv_of prm a

end Perfect

/-- Regularity of `L ⊗_D D^∧` transported along `D^∧ ≃ C`, over abstract rings. -/
private theorem isRegularRing_tensor_of_adicEquiv {D L C : Type*} [CommRing D] [CommRing L]
    [CommRing C] [Algebra D L] [Algebra D C] (I : Ideal D) (e : AdicCompletion I D ≃+* C)
    (he : ∀ a, e (AdicCompletion.of I D a) = algebraMap D C a)
    [IsRegularRing (L ⊗[D] AdicCompletion I D)] : IsRegularRing (L ⊗[D] C) :=
  IsRegularRing.of_ringEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R := D) (A₁ := L))
    (AlgEquiv.ofCommutes e he)).toRingEquiv

/-- **The DVR `R_𝔪` is not a G-ring**: its generic formal fibre `k((x))` is not geometrically
reduced over `κ(0) = k(x, z)` — after base change to `L = κ(0)(x^{1/p}, z^{1/p})` the element
`z^{1/p} ⊗ 1 − ∑_{r<p} x^{r/p} ⊗ w_r` is a nonzero nilpotent. -/
theorem not_hasGeometricallyRegularFormalFibers_D (p : ℕ) [Fact p.Prime]
    [CharP (R_135k prm) p] [PerfectRing (R_135k prm) p] :
    ¬ HasGeometricallyRegularFormalFibers (D prm) := by
  intro h
  have h2 := h ⊥ (bigL prm p) (instFiniteKapBigL prm p)
  exact not_isRegularRing_T prm p (isRegularRing_tensor_of_adicEquiv _
    (complEquivI prm _ (maximalIdeal_D prm)) (complEquivI_of prm _ (maximalIdeal_D prm)))



theorem hasGRFF_D_of_A (hG : IsGrothendieckRing ↥(A_135 prm)) :
    HasGeometricallyRegularFormalFibers (D prm) := by
  have hB : IsGrothendieckRing (B_135 prm) := hG.of_finiteType inferInstance
  have h1 := hB.2 (mB prm)
  let alg : Algebra (R_135T prm) (Localization.AtPrime (mB prm)) :=
    ((algebraMap (B_135 prm) (Localization.AtPrime (mB prm))).comp
      (algebraMap (R_135T prm) (B_135 prm))).toAlgebra
  let : Algebra (R_135T prm) (Localization.AtPrime (mB prm)) := alg
  let : SMul (R_135T prm) (Localization.AtPrime (mB prm)) := alg.toSMul
  have : IsScalarTower (R_135T prm) (B_135 prm) (Localization.AtPrime (mB prm)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hl : IsLocalization
      ((mB prm).comap (algebraMap (R_135T prm) (B_135 prm))).primeCompl
      (Localization.AtPrime (mB prm)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (M := S_135 prm) (T := Localization.AtPrime (mB prm)) (mB prm)
  have h3 := DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv'
    (IsLocalization.ringEquivOfRingEquiv
      (M := ((mB prm).comap (algebraMap (R_135T prm) (B_135 prm))).primeCompl)
      (T := ((mB prm).comap (algebraMap (R_135T prm) (B_135 prm))).primeCompl)
      (Localization.AtPrime ((mB prm).comap (algebraMap (R_135T prm) (B_135 prm))))
      (Localization.AtPrime (mB prm)) (RingEquiv.refl (R_135T prm)) (by simp)).symm h1
  have key : ∀ (P : Ideal (R_135T prm)) [P.IsPrime], P = m_135 prm →
      HasGeometricallyRegularFormalFibers (Localization.AtPrime P) →
      HasGeometricallyRegularFormalFibers (D prm) := by
    intro P _ hP hh
    subst hP
    exact hh
  exact key _ (under_mB prm) h3

/-- **`A = k + rad(B)` is not a G-ring** when `k` is perfect of characteristic `p > 0`: the
G-ring property ascends along the finite map `A → B` (Stacks 07PV), and `B_{𝔪B} = R_𝔪` is not a
G-ring. -/
theorem not_isGrothendieckRing_A (p : ℕ) [Fact p.Prime] [CharP (R_135k prm) p]
    [PerfectRing (R_135k prm) p] : ¬ IsGrothendieckRing ↥(A_135 prm) := fun hG =>
  not_hasGeometricallyRegularFormalFibers_D prm p (hasGRFF_D_of_A prm hG)

end R_135P135

/-- **`RING_000135` is not a G-ring (`PROP_000133`) when `k` is a perfect field of
characteristic `p > 0`** (e.g. `k = 𝔽_p`).  See `R_135P135.not_isGrothendieckRing_A`. -/
theorem not_P_133_R_135_of_perfectRing {k : Type u} [Field k] (prm : R_135.FieldParam k) (p : ℕ) [Fact p.Prime]
    [CharP (R_135k prm) p] [PerfectRing (R_135k prm) p] : ¬ P_133 ↥(A_135 prm) := by
  rintro ⟨_, hG⟩
  exact R_135P135.not_isGrothendieckRing_A prm p hG

/-- **`RING_000135` is not quasi-excellent (`PROP_000135`) when `k` is a perfect field of
characteristic `p > 0`** (e.g. `k = 𝔽_p`): it is not even a G-ring. -/
theorem not_P_135_R_135_of_perfectRing {k : Type u} [Field k] (prm : R_135.FieldParam k) (p : ℕ) [Fact p.Prime]
    [CharP (R_135k prm) p] [PerfectRing (R_135k prm) p] : ¬ P_135 ↥(A_135 prm) := by
  rintro ⟨_, hG, _⟩
  exact R_135P135.not_isGrothendieckRing_A prm p hG

/-- **Quasi-excellence fails for some choice of `(k, z)`**: take `k = 𝔽₂`. -/
theorem not_forall_P_135_R_135 :
    ¬ ∀ (k : Type u) [Field k] (prm : R_135.FieldParam k), P_135 ↥(A_135 prm) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz0, hz⟩ := exists_transcendental_powerSeries (ULift.{u} (ZMod 2))
  let prm : R_135.FieldParam (ULift.{u} (ZMod 2)) :=
    { z := z, constantCoeff_eq := hz0, transcendental := hz }
  exact not_P_135_R_135_of_perfectRing prm 2 (h _ prm)

end Issue185

end DartLean
