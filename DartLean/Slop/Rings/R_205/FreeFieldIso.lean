module

public import DartLean.Slop.Rings.R_205.Generators
public import DartLean.Slop.Localization.UnivLocSpecialization

@[expose] public section

/-! # `RING_000205`: Cohn's `L = E(t; α, δ)` is the free field on `a, b₀, b₁, …`

`toL : A = F⟨a, b₀, b₁, …⟩ → L` makes `L` the universal field of fractions `U = 𝔘(A)`
(`isUniversal_L`); concretely there is a ring isomorphism `θ : L ≃+* U` with `θ ∘ toL = ι`
(`equivU`, `θ_toL`).

Proof (no general specialization theory is needed):
* `Σ` = the square matrices over `A` inverted by `toL`; `A_Σ` the universal `Σ`-inverting ring,
  `λ : A_Σ → L`, `μ : A_Σ → U` (a matrix invertible over the skew field `L` is full).
  `A_Σ` is local over `L` (`FreeField.Spec.isUnit_of_lam_ne_zero`), so `μ y = 0 ⇒ λ y = 0`.
* `κ : C → A` (`C = F⟨x_{ij}⟩`) with `toL ∘ κ = ofE ∘ ι_E`; a full matrix over `C` is invertible
  over `E ⊆ L`, so `C → A → A_Σ` is full-inverting and lifts to `ψ : E → A_Σ` with `λ ∘ ψ = ofE`.
* Cohn's relation `c t = t c^α + c^δ` holds for `ψ(c)` and `τ = toLoc a` on `C` (pulled back
  along the injective `toL`), and the set where it holds is a subfield of `E`, hence all of `E`.
  So `E[t; α, δ] → A_Σ` exists, and `λ` composed with it is the inclusion into `L`; hence
  `μ ∘ (E[t; α, δ] → A_Σ)` is injective and extends to the Ore fraction field: `θ : L → U`.
* `θ ∘ toL = ι` on generators; `θ` is a homomorphism of skew fields, hence injective, and its
  image is a subfield containing `ι(A)`, hence all of `U` (`U` is epic).

The specialization step is replaced by the locality of `A_Σ`.
-/

namespace DartLean.R_205

open DartLean.FreeField OreLocalization MulOpposite
open scoped nonZeroDivisors

universe u

variable (F : Type u) [Field F]

/-! ### `κ : C → A` -/

/-- `κ : C → A`, `c ↦ unop (revA (f (rv c)))` (two reversals), with `toL ∘ κ = ofE ∘ ι_E`. -/
noncomputable def κ : C F →+* A F :=
  (RingEquiv.opOp (A F)).symm.toRingHom.comp
    ((RingHom.op ((revA F).comp (f F).toRingHom)).comp (revC F))

theorem κ_apply (c : C F) : κ F c = unop (revA F (f F (rv F c))) := rfl

theorem toL_unop_revA_f (r : C F) :
    toL F (unop (revA F (f F r))) = ofE F (ιE F (rv F r)) := by
  apply unop_injective
  change Φ' F (unop (revA F (unop (revA F (f F r))))) = _
  rw [unop_revA_unop_revA, unop_ofE, Φ', RingHom.comp_apply, RingHom.comp_apply]
  change numeratorRingHom (G₀ F (φ F (f F r))) = _
  rw [φ_f, G₀, OrePoly.lift_C, coefP_apply]

theorem toL_κ (c : C F) : toL F (κ F c) = ofE F (ιE F c) := by
  rw [κ_apply, toL_unop_revA_f, rv_rv]

theorem κ_x_zero (j : ℕ) : κ F (x F (0, j)) = b F j := by
  rw [κ_apply, rv_x, f_x]
  simp [c, revA]

theorem κ_algebraMap (r : F) : κ F (algebraMap F (C F) r) = algebraMap F (A F) r := by
  rw [κ_apply, rv_algebraMap, AlgHom.commutes]
  simp [revA, MulOpposite.algebraMap_apply]

/-- Cohn's relation for the image of `C` in `A`: `κ c · a = a · κ (σ c) + κ (δ c)`. -/
theorem κ_rel (c : C F) : κ F c * a F = a F * κ F (σ F c) + κ F (δC F c) := by
  apply toL_injective F
  simp only [map_mul, map_add, toL_κ, toL_a]
  rw [ofE_mul_t, αE_ι, δE_ι]

/-! ### The universal field `U` of `A` and the localization `A_Σ` -/

/-- `U = 𝔘(A)`, the free field on `a, b₀, b₁, …`. -/
def U : Type u := FullLoc (A F)

noncomputable instance : DivisionRing (U F) := fullLocDivisionRing (R := A F)

/-- `ι : A → U`. -/
noncomputable def ιU : A F →+* U F := toFullLoc (A F)

theorem isUniversal_U : IsUniversalFieldOfFractions (U F) (ιU F) :=
  isUniversalFieldOfFractions_fullLoc (R := A F)

/-- `A_Σ`, `Σ` = matrices inverted by `toL`. -/
abbrev AS : Type u := Spec.Loc (toL F)

/-- `A → A_Σ`. -/
noncomputable abbrev toAS : A F →+* AS F := Spec.toLoc (toL F)

/-- `λ : A_Σ → L`. -/
noncomputable abbrev lamL : AS F →+* L F := Spec.lam (toL F)

theorem lamL_toAS (r : A F) : lamL F (toAS F r) = toL F r := Spec.lam_toLoc _ r

/-- `μ : A_Σ → U`: a matrix invertible over `L` is full, hence invertible over `U`. -/
noncomputable def μ : AS F →+* U F :=
  UnivLoc.lift (ιU F) fun n M hM =>
    (isUniversal_U F).fullInverting n M
      (isFull_of_isUnit_map (toL F) hM)

theorem μ_toAS (r : A F) : μ F (toAS F r) = ιU F r := UnivLoc.lift_toLoc _ _ r

/-! ### `ψ : E → A_Σ` -/

theorem fullInverting_toAS_κ : IsFullInverting ((toAS F).comp (κ F)) := by
  intro n M hM
  have h1 := ((isUniversal_E F).fullInverting n M hM).map (ofE F).mapMatrix
  have h2 : IsUnit ((M.map (κ F)).map (toL F)) := by
    convert h1 using 1
    ext i j
    simp [toL_κ]
  convert Spec.isUnit_map_toLoc h2 using 1
  rw [Matrix.map_map]
  rfl

/-- `ψ : E → A_Σ`, extending `toLoc ∘ κ`. -/
noncomputable def ψE : E F →+* AS F :=
  ((isUniversal_E F).exists_lift (AS F) _ (fullInverting_toAS_κ F)).choose

theorem ψE_ι (c : C F) : ψE F (ιE F c) = toAS F (κ F c) := by
  have := ((isUniversal_E F).exists_lift (AS F) _ (fullInverting_toAS_κ F)).choose_spec
  exact RingHom.congr_fun this c

theorem lamL_ψE (e : E F) : lamL F (ψE F e) = ofE F e := by
  have h : (lamL F).comp (ψE F) = ofE F :=
    (isUniversal_E F).ext (L F) _ _ (RingHom.ext fun c => by
      simp only [RingHom.comp_apply, ψE_ι, lamL_toAS, toL_κ])
  exact RingHom.congr_fun h e

/-- `τ = toLoc a ∈ A_Σ`. -/
noncomputable abbrev τ : AS F := toAS F (a F)

theorem δE_one : δE F 1 = 0 := δK_one _

theorem δE_zero : δE F 0 = 0 := δK_zero _

theorem δE_neg (e : E F) : δE F (-e) = -δE F e := δK_neg _ e

theorem δE_inv (e : E F) : δE F e⁻¹ = -(e⁻¹ * δE F e * (αE F e)⁻¹) := δK_inv _ e

/-- The elements of `E` for which Cohn's relation holds in `A_Σ`. -/
def relSet : Subfield (E F) where
  carrier := {e | ψE F e * τ F = τ F * ψE F (αE F e) + ψE F (δE F e)}
  zero_mem' := by simp [δE_zero]
  one_mem' := by simp [δE_one]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [δE_add]
    simp only [map_add, add_mul, hx, hy]
    noncomm_ring
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_neg, map_neg, δE_neg, map_neg, map_neg, neg_mul, hx]
    noncomm_ring
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [δE_mul]
    simp only [map_mul, map_add]
    rw [show ψE F x * ψE F y * τ F = ψE F x * (ψE F y * τ F) from mul_assoc _ _ _, hy, mul_add,
      ← mul_assoc, hx]
    noncomm_ring
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_cases h0 : x = 0
    · subst h0; simp [δE_zero]
    have hα : αE F x ≠ 0 := fun h => h0 ((αE F).injective (h.trans (map_zero _).symm))
    have h1 : ψE F x⁻¹ * ψE F x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    have h2 : ψE F (αE F x) * ψE F (αE F x)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    rw [map_inv₀ (αE F), δE_inv, map_neg, map_mul, map_mul]
    calc ψE F x⁻¹ * τ F
        = ψE F x⁻¹ * (τ F * ψE F (αE F x)) * ψE F (αE F x)⁻¹ := by
          rw [mul_assoc, mul_assoc, h2, mul_one]
      _ = ψE F x⁻¹ * (ψE F x * τ F - ψE F (δE F x)) * ψE F (αE F x)⁻¹ := by
          rw [hx]; abel_nf
      _ = (ψE F x⁻¹ * ψE F x) * τ F * ψE F (αE F x)⁻¹ -
            ψE F x⁻¹ * ψE F (δE F x) * ψE F (αE F x)⁻¹ := by noncomm_ring
      _ = τ F * ψE F (αE F x)⁻¹ + -(ψE F x⁻¹ * ψE F (δE F x) * ψE F (αE F x)⁻¹) := by
          rw [h1, one_mul]; abel

/-- **Cohn's relation in `A_Σ`**: `ψ(c) τ = τ ψ(c^α) + ψ(c^δ)` for every `c ∈ E`. -/
theorem ψE_mul_τ (e : E F) : ψE F e * τ F = τ F * ψE F (αE F e) + ψE F (δE F e) := by
  have hmem : ∀ c : C F, ιE F c ∈ relSet F := fun c => by
    change ψE F (ιE F c) * τ F = τ F * ψE F (αE F (ιE F c)) + ψE F (δE F (ιE F c))
    rw [αE_ι, δE_ι, ψE_ι, ψE_ι, ψE_ι, ← map_mul, ← map_mul, ← map_add, κ_rel]
  exact (isUniversal_E F).mem_of_forall hmem e

/-! ### `E[t; α, δ] → A_Σ` and the map `θ : L → U` -/

/-- `P = E[t; α, δ]ᵐᵒᵖ → A_Σᵐᵒᵖ`, `c ↦ ψ c`, `t ↦ τ`. -/
noncomputable def Ψ : P F →+* (AS F)ᵐᵒᵖ :=
  OrePoly.lift (δop F) (RingHom.op (ψE F)) (op (τ F)) fun c => by
    apply unop_injective
    simp only [unop_mul, unop_add, unop_op, RingHom.op_apply_apply, δop]
    exact ψE_mul_τ F c.unop

theorem Ψ_C (c : (E F)ᵐᵒᵖ) : Ψ F (OrePoly.C (δop F) c) = op (ψE F c.unop) :=
  OrePoly.lift_C _ _ _ _ _

theorem Ψ_X : Ψ F (OrePoly.X (δop F)) = op (τ F) := OrePoly.lift_X _ _ _ _

/-- `λ` read on `A_Σᵐᵒᵖ`, landing in `Lop`. -/
noncomputable def lamOp : (AS F)ᵐᵒᵖ →+* Lop F :=
  (RingEquiv.opOp (Lop F)).symm.toRingHom.comp (RingHom.op (lamL F))

theorem lamOp_Ψ (p : P F) : lamOp F (Ψ F p) = numeratorRingHom p := by
  have h : (lamOp F).comp (Ψ F) = numeratorRingHom :=
    OrePoly.ringHom_ext (δop F) (fun c => by
        rw [RingHom.comp_apply, Ψ_C]
        change unop (lamL F (ψE F c.unop)) = _
        rw [lamL_ψE, unop_ofE, op_unop])
      (by
        rw [RingHom.comp_apply, Ψ_X]
        change unop (lamL F (toAS F (a F))) = _
        rw [lamL_toAS, toL_a]
        rfl)
  exact RingHom.congr_fun h p

/-- `μ` on `A_Σᵐᵒᵖ`. -/
noncomputable def μΨ : P F →+* (U F)ᵐᵒᵖ := (RingHom.op (μ F)).comp (Ψ F)

theorem μΨ_injective : Function.Injective (μΨ F) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h1 : μ F (unop (Ψ F p)) = 0 := congrArg unop hp
  have h2 := Spec.lam_eq_zero_of_map_eq_zero (μ F) h1
  have h3 : numeratorRingHom p = (0 : Lop F) := by
    rw [← lamOp_Ψ]
    exact congrArg unop h2
  exact numerator_injective F (h3.trans (map_zero _).symm)

theorem isUnit_μΨ (s : (P F)⁰) : IsUnit (μΨ F s) := by
  refine Ne.isUnit fun h => ?_
  have := μΨ_injective F (h.trans (map_zero _).symm)
  exact nonZeroDivisors.coe_ne_zero s this

/-- `θop : Lop → Uᵐᵒᵖ`, the extension of `μΨ` to the Ore fraction field. -/
noncomputable def θop : Lop F →+* (U F)ᵐᵒᵖ :=
  universalHom (μΨ F)
    { toFun := fun s => (isUnit_μΨ F s).unit
      map_one' := Units.ext (by simp)
      map_mul' := fun s t => Units.ext (by simp) }
    fun s => (IsUnit.unit_spec _).symm

theorem θop_numerator (p : P F) : θop F (numeratorRingHom p) = μΨ F p := by
  exact universalHom_commutes (S := (P F)⁰) _ _ _

/-- **`θ : L → U`**. -/
noncomputable def θ : L F →+* U F :=
  (RingEquiv.opOp (U F)).symm.toRingHom.comp (RingHom.op (θop F))

theorem θ_apply (y : L F) : θ F y = unop (θop F (unop y)) := rfl

theorem θ_ofE (e : E F) : θ F (ofE F e) = μ F (ψE F e) := by
  rw [θ_apply, unop_ofE, θop_numerator, μΨ, RingHom.comp_apply, Ψ_C]
  rfl

theorem θ_t : θ F (t F) = ιU F (a F) := by
  rw [θ_apply, t, unop_op, θop_numerator, μΨ, RingHom.comp_apply, Ψ_X]
  exact μ_toAS F (a F)

theorem θ_toL_κ (c : C F) : θ F (toL F (κ F c)) = ιU F (κ F c) := by
  rw [toL_κ, θ_ofE, ψE_ι, μ_toAS]

/-- `θ ∘ toL = ι`. -/
theorem θ_toL (r : A F) : θ F (toL F r) = ιU F r := by
  induction r using FreeAlgebra.induction with
  | grade0 r => rw [← κ_algebraMap, θ_toL_κ]
  | grade1 o =>
    cases o with
    | none => exact (congrArg (θ F) (toL_a F)).trans (θ_t F)
    | some j =>
      have := θ_toL_κ F (x F (0, j))
      rwa [κ_x_zero] at this
  | mul r s hr hs => rw [map_mul, map_mul, hr, hs, map_mul]
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add]

theorem θ_bijective : Function.Bijective (θ F) := by
  refine ⟨(θ F).injective, fun y => ?_⟩
  have hy := (isUniversal_U F).mem_of_forall (L := (θ F).fieldRange)
    (fun r => ⟨toL F r, θ_toL F r⟩) y
  exact hy

/-- **`L ≅ 𝔘(F⟨a, b₀, b₁, …⟩)`**: Cohn's `E(t; α, δ)` is the free field. -/
noncomputable def equivU : L F ≃+* U F := RingEquiv.ofBijective (θ F) (θ_bijective F)

/-- `toL : F⟨a, b₀, b₁, …⟩ → L` is a universal field of fractions. -/
theorem isUniversal_L : IsUniversalFieldOfFractions (L F) (toL F) := by
  have h := isUniversalFieldOfFractions_trans
    (isUniversal_U F) (equivU F).symm
  convert h using 1
  ext r
  change toL F r = (equivU F).symm (ιU F r)
  rw [RingEquiv.eq_symm_apply]
  exact θ_toL F r

end DartLean.R_205
