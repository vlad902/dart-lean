module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_174.Properties
public import DartLean.Slop.Rings.R_80.Def

@[expose] public section

namespace DartLean

universe u

open EndFinsupp

namespace RR_78

variable (F : Type u) [Field F]

theorem ext_single {φ ψ : Module.End F (ℕ →₀ F)}
    (h : ∀ j, φ (Finsupp.single j 1) = ψ (Finsupp.single j 1)) : φ = ψ :=
  Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by simpa using h j)

/-! ### The action on all sequences `ℕ → F`, via the dual of `ℕ →₀ F` -/

/-- `g` acting on `ℕ → F ≃ (ℕ →₀ F)*` by precomposition (the transpose action). -/
noncomputable def xpart (g : Module.End F (ℕ →₀ F)) : Module.End F (ℕ → F) :=
  (Finsupp.llift F F F ℕ).symm.toLinearMap ∘ₗ g.dualMap ∘ₗ (Finsupp.llift F F F ℕ).toLinearMap

theorem xpart_apply (g : Module.End F (ℕ →₀ F)) (x : ℕ → F) (i : ℕ) :
    xpart F g x i = (g (Finsupp.single i 1)).sum fun j r => r • x j := rfl

theorem xpart_one : xpart F 1 = 1 := by
  ext x i; simp [xpart_apply]

theorem xpart_mul (g h : Module.End F (ℕ →₀ F)) : xpart F (g * h) = xpart F h * xpart F g := by
  ext x i
  simp [xpart, LinearMap.dualMap_apply]

theorem xpart_add (g h : Module.End F (ℕ →₀ F)) : xpart F (g + h) = xpart F g + xpart F h := by
  ext x i
  simp [xpart, LinearMap.dualMap_apply, Finsupp.sum_add_index', add_mul]

theorem xpart_zero : xpart F 0 = 0 := by
  ext x i; simp [xpart, LinearMap.dualMap_apply]

variable [CharZero F]

/-! ### Extension of scalars `End_ℚ(ℕ →₀ ℚ) → End_F(ℕ →₀ F)` -/

/-- The image of a rational vector in `ℕ →₀ F`. -/
noncomputable abbrev cast (v : ℕ →₀ ℚ) : ℕ →₀ F := v.mapRange (algebraMap ℚ F) (map_zero _)

/-- A column-finite rational matrix acting on `ℕ →₀ F`. -/
noncomputable def bc (f : Module.End ℚ (ℕ →₀ ℚ)) : Module.End F (ℕ →₀ F) :=
  Finsupp.linearCombination F fun j => cast F (f (Finsupp.single j 1))

theorem bc_single (f : Module.End ℚ (ℕ →₀ ℚ)) (j : ℕ) :
    bc F f (Finsupp.single j 1) = cast F (f (Finsupp.single j 1)) := by
  rw [bc, Finsupp.linearCombination_single, one_smul]

theorem cast_add (v w : ℕ →₀ ℚ) : cast F (v + w) = cast F v + cast F w :=
  Finsupp.mapRange_add (map_add _) v w

theorem cast_single (i : ℕ) (c : ℚ) :
    cast F (Finsupp.single i c) = Finsupp.single i (algebraMap ℚ F c) :=
  Finsupp.mapRange_single

theorem cast_smul (c : ℚ) (v : ℕ →₀ ℚ) : cast F (c • v) = algebraMap ℚ F c • cast F v := by
  ext k; simp

theorem bc_cast (f : Module.End ℚ (ℕ →₀ ℚ)) (v : ℕ →₀ ℚ) : bc F f (cast F v) = cast F (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [cast_add, map_add, hv, hw, map_add, cast_add]
  | single i c =>
    have h1 : Finsupp.single i (algebraMap ℚ F c) = algebraMap ℚ F c • Finsupp.single i (1 : F) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : Finsupp.single i c = c • Finsupp.single i (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [cast_single, h1, map_smul, bc_single, h2, map_smul, cast_smul]

/-- Extension of scalars as a ring hom. -/
noncomputable def bcHom : Module.End ℚ (ℕ →₀ ℚ) →+* Module.End F (ℕ →₀ F) where
  toFun := bc F
  map_one' := ext_single F fun j => by
    rw [bc_single, one_apply_eq_self, one_apply_eq_self, cast_single, map_one]
  map_mul' f g := ext_single F fun j => by
    rw [mul_apply_eq_comp, bc_single, bc_single, bc_cast, mul_apply_eq_comp]
  map_zero' := ext_single F fun j => by rw [bc_single]; simp
  map_add' f g := ext_single F fun j => by
    rw [LinearMap.add_apply, bc_single, bc_single, bc_single, LinearMap.add_apply, cast_add]

theorem bcHom_injective : Function.Injective (bcHom F) := by
  intro f g h
  refine Finsupp.lhom_ext fun j c => ?_
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  have h2 := congrArg (fun φ => φ (Finsupp.single j 1)) h
  simp only [bcHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, bc_single] at h2
  exact Finsupp.mapRange_injective _ (map_zero _) (algebraMap ℚ F).injective h2

/-- `A ↦` the row-finite action `x ↦ (∑ⱼ A_{ij} xⱼ)ᵢ` of `A` on all sequences: the transpose
action of `Aᵀ` (`R_174` is closed under transposition, `R_174.starRing`). -/
noncomputable def xHom : R_174 →+* Module.End F (ℕ → F) :=
  letI := R_174.starRing
  { toFun := fun A => xpart F (bcHom F (star A).val)
    map_one' := by simp [xpart_one]
    map_mul' := fun A B => by
      rw [star_mul]
      exact (congrArg (xpart F) (map_mul (bcHom F) (star B).val (star A).val)).trans (xpart_mul F _ _)
    map_zero' := by simp [xpart_zero]
    map_add' := fun A B => by
      rw [star_add]
      exact (congrArg (xpart F) (map_add (bcHom F) (star A).val (star B).val)).trans
        (xpart_add F _ _) }

/-- The embedding `A ↦ [[A, 0], [0, A]]` into `End_F((ℕ → F) × (ℕ →₀ F))`. -/
noncomputable def ρ : R_174 →+* Module.End F ((ℕ → F) × (ℕ →₀ F)) :=
  (LinearMap.prodMapRingHom F (ℕ → F) (ℕ →₀ F)).comp ((xHom F).prod ((bcHom F).comp R_174.toEnd))

theorem ρ_apply (A : R_174) (u : ℕ → F) (y : ℕ →₀ F) :
    ρ F A (u, y) = (xHom F A u, bcHom F A.val y) := rfl

theorem ρ_injective : Function.Injective (ρ F) := by
  intro A B h
  refine R_174.toEnd_injective (bcHom_injective F (LinearMap.ext fun y => ?_))
  have := congrArg (fun φ => (φ (0, y)).2) h
  simp only [ρ_apply] at this
  exact this

end RR_78

/-- `RINGRELATION_000078`: `RING_000174` (`RCFM_ω(ℚ)`) `SUBRING_OF` `RING_000080` (O'Meara's
infinite matrix algebra `[[U, M], [N, V]]` over a field `F` of characteristic zero).
DaRT's hint: `A ↦ [[A, 0], [0, A]]` — `A` acts on all sequences `ℕ → F` by the row-finite
product (`U`-block) and on `ℕ →₀ F` by the column-finite one (`V`-block). -/
@[dart_ring_rel]
theorem RR_78 : ∀ prm : R_80.Param.{u}, SubringOf R_174 (R_80 prm) := by
  intro prm
  refine ⟨(RR_78.ρ (F_80 prm)).codRestrict (R_80.sub prm) fun A => ⟨fun i => ?_, ?_⟩,
    fun _ _ h => RR_78.ρ_injective _ (congrArg Subtype.val h)⟩
  · let _inst : StarRing R_174 := R_174.starRing
    refine ⟨(RR_78.bcHom (F_80 prm) (star A).val (Finsupp.single i 1)).support, fun u hu => ?_⟩
    rw [RR_78.ρ_apply]
    change (RR_78.xpart _ _ u i) = 0
    rw [RR_78.xpart_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun j hj => by rw [hu j hj, smul_zero]
  · exact ⟨∅, ∅, fun u _ => by simp [RR_78.ρ_apply], fun u i _ => by simp [RR_78.ρ_apply]⟩

end DartLean
