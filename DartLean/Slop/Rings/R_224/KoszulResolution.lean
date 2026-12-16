module

public import DartLean.Slop.Rings.R_224.Def
public import DartLean.Slop.Rings.R_125.P_71
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-! # Koszul resolution and row scalars for the restricted Weyl product

## The Weyl Koszul pair in the restricted product -/

namespace DartLean.R_224

open Filter DiffPoly

/-- A constant sequence from the second Weyl algebra. -/
noncomputable def constWeyl (a : R_125) : R_224 :=
  RestrictedProduct.mk (fun _ => R_125.toFrac a) (.of_forall fun _ => ⟨a, rfl⟩)

@[simp] theorem eval_constWeyl (i : ℕ) (a : R_125) :
    eval i (constWeyl a) = R_125.toFrac a := rfl

/-- The derivative in the second Weyl pair. -/
noncomputable def koszulX : R_224 := constWeyl (X R_125.derivative)

/-- The generator `y` in the first Weyl pair. -/
noncomputable def koszulY : R_224 := constWeyl (C R_125.derivative (Polynomial.C R_66.y))

theorem koszulX_mul_Y : koszulX * koszulY = koszulY * koszulX := by
  ext i
  rw [map_mul, map_mul, koszulX, koszulY, eval_constWeyl, eval_constWeyl, ← map_mul, ← map_mul]
  exact congrArg R_125.toFrac R_125.X_mul_C_y

private theorem eval_koszulX_ne_zero (i : ℕ) : eval i koszulX ≠ 0 := by
  rw [koszulX, eval_constWeyl, ← map_zero R_125.toFrac]
  exact R_125.toFrac_injective.ne (X_ne_zero (d := R_125.derivative))

theorem mul_koszulX_injective : Function.Injective fun s : R_224 => s * koszulX := by
  intro r s h
  ext i
  have he := congrArg (eval i) h
  rw [map_mul, map_mul] at he
  exact mul_right_cancel₀ (eval_koszulX_ne_zero i) he

theorem exists_mul_koszul_of_add_eq_zero {r₁ r₂ : R_224}
    (h : r₁ * koszulX + r₂ * koszulY = 0) :
    ∃ s : R_224, r₁ = -(s * koszulY) ∧ r₂ = s * koszulX := by
  have hs (i : ℕ) : ∃ t : R_125.Frac,
      eval i r₁ = -(t * eval i koszulY) ∧ eval i r₂ = t * eval i koszulX ∧
      (eval i r₁ ∈ coefficientRing → eval i r₂ ∈ coefficientRing → t ∈ coefficientRing) := by
    have he := congrArg (eval i) h
    rw [map_add, map_mul, map_mul, map_zero] at he
    by_cases hc : eval i r₁ ∈ coefficientRing ∧ eval i r₂ ∈ coefficientRing
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
      have hh : (show DiffPoly R_125.derivative from a) * X R_125.derivative +
          (show DiffPoly R_125.derivative from b) * C R_125.derivative (Polynomial.C R_66.y) = 0 := by
        apply R_125.toFrac_injective
        rw [map_add, map_mul, map_mul, map_zero, ha, hb]
        simpa only [koszulX, koszulY, eval_constWeyl] using he
      obtain ⟨t, ht₁, ht₂⟩ := R_125.exists_mul_koszul_of_add_eq_zero hh
      refine ⟨R_125.toFrac t, ?_, ?_, fun _ _ => ⟨t, rfl⟩⟩
      · rw [koszulY, eval_constWeyl, ← map_mul, ← map_neg, ← ha]
        exact congrArg R_125.toFrac ht₁
      · rw [koszulX, eval_constWeyl, ← map_mul, ← hb]
        exact congrArg R_125.toFrac ht₂
    · refine ⟨eval i r₂ * (eval i koszulX)⁻¹, ?_, ?_, fun h₁ h₂ => (hc ⟨h₁, h₂⟩).elim⟩
      · apply mul_right_cancel₀ (eval_koszulX_ne_zero i)
        have hcomm : eval i koszulX * eval i koszulY = eval i koszulY * eval i koszulX := by
          simpa only [map_mul] using congrArg (eval i) koszulX_mul_Y
        have htx : (eval i r₂ * (eval i koszulX)⁻¹) * eval i koszulX = eval i r₂ := by
          rw [mul_assoc, inv_mul_cancel₀ (eval_koszulX_ne_zero i), mul_one]
        rw [neg_mul, mul_assoc, ← hcomm, ← mul_assoc, htx]
        exact eq_neg_of_add_eq_zero_left he
      · rw [mul_assoc, inv_mul_cancel₀ (eval_koszulX_ne_zero i), mul_one]
  choose t ht₁ ht₂ ht using hs
  let s : R_224 := RestrictedProduct.mk t ((r₁.property.and r₂.property).mono
    fun i hi => ht i hi.1 hi.2)
  refine ⟨s, ?_, ?_⟩
  · ext i
    rw [map_neg, map_mul]
    exact ht₁ i
  · ext i
    rw [map_mul]
    exact ht₂ i

theorem koszulX_mul_injective : Function.Injective fun s : R_224 => koszulX * s := by
  intro r s h
  ext i
  have he := congrArg (eval i) h
  rw [map_mul, map_mul] at he
  exact mul_left_cancel₀ (eval_koszulX_ne_zero i) he

theorem exists_koszul_mul_of_sub_eq_zero {u v : R_224}
    (h : koszulY * u - koszulX * v = 0) :
    ∃ t : R_224, u = koszulX * t ∧ v = koszulY * t := by
  have hs (i : ℕ) : ∃ t : R_125.Frac,
      eval i u = eval i koszulX * t ∧ eval i v = eval i koszulY * t ∧
      (eval i u ∈ coefficientRing → eval i v ∈ coefficientRing → t ∈ coefficientRing) := by
    have he := congrArg (eval i) h
    rw [map_sub, map_mul, map_mul, map_zero] at he
    by_cases hc : eval i u ∈ coefficientRing ∧ eval i v ∈ coefficientRing
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
      have hh : C R_125.derivative (Polynomial.C R_66.y) *
          (show DiffPoly R_125.derivative from a) - X R_125.derivative *
          (show DiffPoly R_125.derivative from b) = 0 := by
        apply R_125.toFrac_injective
        rw [map_sub, map_mul, map_mul, map_zero, ha, hb]
        simpa only [koszulX, koszulY, eval_constWeyl] using he
      obtain ⟨t, ht₁, ht₂⟩ := R_125.exists_koszul_mul_of_sub_eq_zero hh
      refine ⟨R_125.toFrac t, ?_, ?_, fun _ _ => ⟨t, rfl⟩⟩
      · rw [koszulX, eval_constWeyl, ← map_mul, ← ha]
        exact congrArg R_125.toFrac ht₁
      · rw [koszulY, eval_constWeyl, ← map_mul, ← hb]
        exact congrArg R_125.toFrac ht₂
    · let t := (eval i koszulX)⁻¹ * eval i u
      have hxt : eval i koszulX * t = eval i u := by
        dsimp [t]
        rw [← mul_assoc, mul_inv_cancel₀ (eval_koszulX_ne_zero i), one_mul]
      refine ⟨t, hxt.symm, ?_, fun h₁ h₂ => (hc ⟨h₁, h₂⟩).elim⟩
      apply mul_left_cancel₀ (eval_koszulX_ne_zero i)
      have hcomm : eval i koszulX * eval i koszulY = eval i koszulY * eval i koszulX := by
        simpa only [map_mul] using congrArg (eval i) koszulX_mul_Y
      rw [← mul_assoc, hcomm, mul_assoc, hxt]
      exact (sub_eq_zero.mp he).symm
  choose t ht₁ ht₂ ht using hs
  let s : R_224 := RestrictedProduct.mk t ((u.property.and v.property).mono
    fun i hi => ht i hi.1 hi.2)
  refine ⟨s, ?_, ?_⟩
  · ext i
    rw [map_mul]
    exact ht₁ i
  · ext i
    rw [map_mul]
    exact ht₂ i

theorem koszulY_mul_sub_koszulX_mul_ne_one (r s : R_224) :
    koszulY * r - koszulX * s ≠ 1 := by
  intro h
  obtain ⟨i, hi⟩ := (r.property.and s.property).exists
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hi
  change R_125.toFrac a = eval i r at ha
  change R_125.toFrac b = eval i s at hb
  apply R_125.C_mul_sub_X_mul_ne_one a b
  apply R_125.toFrac_injective
  rw [map_sub, map_mul, map_mul, map_one, ha, hb]
  simpa only [map_sub, map_mul, map_one, koszulY, koszulX, eval_constWeyl]
    using congrArg (eval i) h

end DartLean.R_224

/-! ## Central row scalars for the restricted Weyl product -/

namespace DartLean.R_224

open Filter

noncomputable def weylRat : ℚ →+* R_125 := R_125.ι.comp (algebraMap ℚ R_66)

noncomputable def fracRat : ℚ →+* R_125.Frac := R_125.toFrac.comp weylRat

theorem fracRat_commute (q : ℚ) (a : R_125.Frac) : Commute (fracRat q) a := by
  let : CharZero R_125.Frac := charZero_of_injective_ringHom fracRat.injective
  rw [Subsingleton.elim fracRat (Rat.castHom R_125.Frac)]
  exact Rat.cast_commute q a

/-- Rational scalars indexed by infinite rows of the restricted product. -/
abbrev RowScalars := ℕ → ℚ

def rowIndex (j : ℕ) : ℕ := (Nat.pairEquiv.symm j).1

/-- Embed a sequence of rational scalars, using a constant value along each row. -/
noncomputable def rowScalarsHom : RowScalars →+* R_224 where
  toFun c := RestrictedProduct.mk (fun j => fracRat (c (rowIndex j)))
    (.of_forall fun j => ⟨weylRat (c (rowIndex j)), rfl⟩)
  map_one' := ext fun j => (map_one fracRat).trans (map_one (eval j)).symm
  map_zero' := ext fun j => (map_zero fracRat).trans (map_zero (eval j)).symm
  map_add' c d := ext fun j => by
    rw [map_add]
    exact map_add fracRat (c (rowIndex j)) (d (rowIndex j))
  map_mul' c d := ext fun j => by
    rw [map_mul]
    exact map_mul fracRat (c (rowIndex j)) (d (rowIndex j))

noncomputable instance : Algebra RowScalars R_224 where
  algebraMap := rowScalarsHom
  smul c r := rowScalarsHom c * r
  commutes' c r := ext fun j => by
    rw [map_mul, map_mul]
    exact (fracRat_commute (c (rowIndex j)) (eval j r)).eq
  smul_def' _ _ := rfl

/-- Constant rational scalars in the restricted product. -/
noncomputable def constRat : ℚ →+* R_224 :=
  rowScalarsHom.comp (Pi.constRingHom ℕ ℚ)

noncomputable instance : Algebra ℚ R_224 where
  algebraMap := constRat
  smul c r := constRat c * r
  commutes' c r := ext fun j => by
    rw [map_mul, map_mul]
    exact (fracRat_commute c (eval j r)).eq
  smul_def' _ _ := rfl

/-- Restrict a Weyl sequence to one infinite row. -/
noncomputable def restrictRow (i : ℕ) : R_224 →+* R_224 where
  toFun r := RestrictedProduct.mk (fun j => eval (Nat.pairEquiv (i, j)) r)
    ((Nat.pairEquiv.injective.comp fun _ _ h => congrArg Prod.snd h).tendsto_cofinite.eventually
      r.property)
  map_zero' := ext fun j => (map_zero (eval _)).trans (map_zero (eval j)).symm
  map_one' := ext fun j => (map_one (eval _)).trans (map_one (eval j)).symm
  map_add' r s := ext fun j => by
    rw [map_add]
    exact map_add (eval (Nat.pairEquiv (i, j))) r s
  map_mul' r s := ext fun j => by
    rw [map_mul]
    exact map_mul (eval (Nat.pairEquiv (i, j))) r s

theorem restrictRow_constWeyl (i : ℕ) (a : R_125) :
    restrictRow i (constWeyl a) = constWeyl a := ext fun _ => rfl

theorem restrictRow_rowScalarsHom (i : ℕ) (c : RowScalars) :
    restrictRow i (rowScalarsHom c) = constRat (c i) := by
  ext j
  change fracRat (c (rowIndex (Nat.pairEquiv (i, j)))) = fracRat (c i)
  simp [rowIndex]

private noncomputable def dualDifferential : R_224 × R_224 →ₗ[ℚ] R_224 where
  toFun p := koszulY * p.1 - koszulX * p.2
  map_add' p q := by
    change koszulY * (p.1 + q.1) - koszulX * (p.2 + q.2) = _
    rw [mul_add, mul_add]
    abel
  map_smul' c p := by
    change koszulY * (c • p.1) - koszulX * (c • p.2) = c • (_ - _)
    rw [smul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]

theorem exists_ratFunctional :
    ∃ f : R_224 →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ u v, f (koszulY * u - koszulX * v) = 0 := by
  let I := LinearMap.range dualDifferential
  let y := I.mkQ 1
  have hy : y ≠ 0 := by
    intro hy
    obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero (p := I)).mp hy
    exact koszulY_mul_sub_koszulX_mul_ne_one p.1 p.2 hp
  let g : ℚ →ₗ[ℚ] R_224 ⧸ I := LinearMap.id.smulRight y
  have hg : LinearMap.ker g = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    change a • y = b • y at hab
    exact (smul_left_injective _ hy) hab
  obtain ⟨f, hf⟩ := g.exists_leftInverse_of_injective hg
  refine ⟨f.comp I.mkQ, ?_, ?_⟩
  · have h := LinearMap.congr_fun hf 1
    simpa only [LinearMap.comp_apply, g, LinearMap.smulRight_apply, LinearMap.id_apply,
      one_smul, y] using h
  · intro u v
    change f (I.mkQ (dualDifferential (u, v))) = 0
    rw [show I.mkQ (dualDifferential (u, v)) = 0 from
      (Submodule.Quotient.mk_eq_zero (p := I)).mpr ⟨(u, v), rfl⟩, map_zero]

noncomputable def ratFunctional : R_224 →ₗ[ℚ] ℚ :=
  Classical.choose exists_ratFunctional

/-- A row-wise coefficient functional that kills the terminal dual Koszul differential. -/
noncomputable def rowFunctional : R_224 →ₗ[RowScalars] RowScalars where
  toFun r i := ratFunctional (restrictRow i r)
  map_add' r s := funext fun i => by
    simp only [map_add, Pi.add_apply]
  map_smul' c r := funext fun i => by
    change ratFunctional (restrictRow i (rowScalarsHom c * r)) =
      c i * ratFunctional (restrictRow i r)
    rw [map_mul, restrictRow_rowScalarsHom]
    change ratFunctional (c i • restrictRow i r) = _
    exact ratFunctional.map_smul _ _

theorem rowFunctional_one : rowFunctional 1 = 1 := funext fun i => by
  change ratFunctional (restrictRow i 1) = 1
  rw [map_one]
  exact (Classical.choose_spec exists_ratFunctional).1

theorem rowFunctional_dual (u v : R_224) :
    rowFunctional (koszulY * u - koszulX * v) = 0 := funext fun i => by
  change ratFunctional (restrictRow i (koszulY * u - koszulX * v)) = 0
  rw [map_sub, map_mul, map_mul]
  simp only [koszulY, koszulX, restrictRow_constWeyl]
  exact (Classical.choose_spec exists_ratFunctional).2 _ _

end DartLean.R_224

/-! ## The Koszul projective resolution over the restricted Weyl product -/

namespace DartLean.R_224

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable def koszulD₁ : R_224 × R_224 →ₗ[R_224] R_224 where
  toFun p := p.1 * koszulX + p.2 * koszulY
  map_add' p q := by
    change (p.1 + q.1) * koszulX + (p.2 + q.2) * koszulY = _
    rw [add_mul, add_mul]
    abel
  map_smul' c p := by
    change (c * p.1) * koszulX + (c * p.2) * koszulY = c * (_ + _)
    rw [mul_add, mul_assoc, mul_assoc]

noncomputable def koszulD₂ : R_224 →ₗ[R_224] R_224 × R_224 where
  toFun s := (-(s * koszulY), s * koszulX)
  map_add' s t := by simp [add_mul, add_comm]
  map_smul' c s := by
    change (-(c * s * koszulY), c * s * koszulX) =
      (c * -(s * koszulY), c * (s * koszulX))
    rw [mul_neg, mul_assoc, mul_assoc]

theorem koszulD₂_injective : Function.Injective koszulD₂ := fun _ _ h =>
  mul_koszulX_injective (congrArg Prod.snd h)

theorem koszulD₁_exact : LinearMap.range koszulD₂ = LinearMap.ker koszulD₁ := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    change -(s * koszulY) * koszulX + s * koszulX * koszulY = 0
    rw [neg_mul, mul_assoc, mul_assoc, koszulX_mul_Y, neg_add_cancel]
  · intro hp
    obtain ⟨s, h₁, h₂⟩ := exists_mul_koszul_of_add_eq_zero
      (LinearMap.mem_ker.mp hp : p.1 * koszulX + p.2 * koszulY = 0)
    exact ⟨s, Prod.ext h₁.symm h₂.symm⟩

noncomputable def koszulModule : ModuleCat R_224 :=
  ModuleCat.of R_224 (R_224 ⧸ LinearMap.range koszulD₁)

noncomputable def koszulObj : ℕ → ModuleCat R_224
  | 0 => ModuleCat.of R_224 R_224
  | 1 => ModuleCat.of R_224 (R_224 × R_224)
  | 2 => ModuleCat.of R_224 R_224
  | _ + 3 => 0

noncomputable def koszulD : ∀ n, koszulObj (n + 1) ⟶ koszulObj n
  | 0 => ModuleCat.ofHom koszulD₁
  | 1 => ModuleCat.ofHom koszulD₂
  | _ + 2 => 0

theorem koszulD_sq (n : ℕ) : koszulD (n + 1) ≫ koszulD n = 0 := by
  rcases n with _ | _ | n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have hs := LinearMap.mem_range_self koszulD₂ s
    rw [koszulD₁_exact] at hs
    exact LinearMap.mem_ker.mp hs
  · exact zero_comp
  · exact zero_comp

noncomputable def koszulComplex : ChainComplex (ModuleCat R_224) ℕ :=
  ChainComplex.of koszulObj koszulD koszulD_sq

theorem koszulComplex_d (n : ℕ) : koszulComplex.d (n + 1) n = koszulD n :=
  ChainComplex.of_d _ _ _

noncomputable def koszulπ :
    koszulComplex ⟶ (ChainComplex.single₀ (ModuleCat R_224)).obj koszulModule :=
  (koszulComplex.toSingle₀Equiv koszulModule).symm
    ⟨ModuleCat.ofHom (LinearMap.range koszulD₁).mkQ, by
      rw [show koszulComplex.d 1 0 = koszulD 0 from koszulComplex_d 0]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      exact (Submodule.Quotient.mk_eq_zero (p := LinearMap.range koszulD₁)).mpr
        (LinearMap.mem_range_self koszulD₁ p)⟩

noncomputable def koszulResolution : ProjectiveResolution koszulModule where
  complex := koszulComplex
  projective n := by
    rw [koszulComplex, ChainComplex.of_X]
    rcases n with _ | _ | _ | n
    · exact inferInstanceAs (Projective (ModuleCat.of R_224 R_224))
    · exact inferInstanceAs (Projective (ModuleCat.of R_224 (R_224 × R_224)))
    · exact inferInstanceAs (Projective (ModuleCat.of R_224 R_224))
    · exact (isZero_zero (ModuleCat R_224)).projective
  π := koszulπ
  quasiIso := by
    constructor
    intro n
    rcases n with _ | _ | _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change (koszulComplex.d 1 0).hom.range = (koszulπ.f 0).hom.ker
        rw [show koszulπ.f 0 = ModuleCat.ofHom (LinearMap.range koszulD₁).mkQ from
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _,
          show koszulComplex.d 1 0 = koszulD 0 from koszulComplex_d 0]
        exact (Submodule.ker_mkQ _).symm
      · rw [ModuleCat.epi_iff_surjective]
        exact (LinearMap.range koszulD₁).mkQ_surjective
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change (koszulComplex.d 2 1).hom.range = (koszulComplex.d 1 0).hom.ker
      rw [show koszulComplex.d 2 1 = koszulD 1 from koszulComplex_d 1,
        show koszulComplex.d 1 0 = koszulD 0 from koszulComplex_d 0]
      exact koszulD₁_exact
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ 3 2 1 (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change (koszulComplex.d 3 2).hom.range = (koszulComplex.d 2 1).hom.ker
      rw [show koszulComplex.d 3 2 = koszulD 2 from koszulComplex_d 2,
        show koszulComplex.d 2 1 = koszulD 1 from koszulComplex_d 1]
      change LinearMap.range (0 : (koszulObj 3) →ₗ[R_224] R_224) = _
      rw [LinearMap.range_zero]
      exact (LinearMap.ker_eq_bot.mpr koszulD₂_injective).symm
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      apply HomologicalComplex.ExactAt.of_isZero
      rw [koszulComplex, ChainComplex.of_X]
      exact isZero_zero _

end DartLean.R_224
