module

public import DartLean.Slop.Rings.R_142.Dimension
public import DartLean.Slop.Rings.R_143.OffIdeal
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_143.Loewy
public import DartLean.Slop.Rings.R_143.Subsets
public import DartLean.Slop.Rings.R_142.Subsets

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

open CategoryTheory

/-! # `DIM_000004` for `RING_000143`: the left global dimension

DART records `DIM_000004 left = 3` for `R_143 = [[A, A/L], [0, ℚ]]` (`A = R_142`, `pd_A L = 1`),
with citation `CITE_000545` (L. W. Small, *Hereditary rings*, Proc. Nat. Acad. Sci. U.S.A. **55**
(1966) 25–27, Theorem 1 p. 26), and `DIM_000004 right = 1` by its rule 479
(`DartLean.R_143_globalDimension_op_eq`).

* **Left, lower bound** (`three_le_globalDimension_R_143`): Small's own route, *"`N = {(0 b; 0 0)}`
  … has `hd_T N = 2` from Theorem 2.1 of reference 1"*, reference 1 being S. U. Chase, *A
  generalization of the ring of triangular matrices*, Nagoya Math. J. **18** (1961) 13–25.  See
  `R_143.two_le_projectiveDimension_offIdeal` below.  The only input from `A` is that `L` is not
  projective.
* **Left, upper bound** (`R_143.globalDimension_le_three_of_globalDimension_R_142`, applied to
  `DartLean.R_142_globalDimension_eq`).  Small's justification is the unargued *"By an inspection of the left
  ideals of `T`, it is not hard to see that the left global dimension of `T` is 3"*.  The argument
  used here is the standard triangular one, specialised to a division ring in the `(2,2)` corner:
  for a left ideal `I`, the image of `𝔞 = ker (T ↠ ℚ)` in `T ⧸ I` is a module on which `T` acts
  through `π` (`mul_eq_of_mem_qIdeal`), so it has `pd_T ≤ l.gl.dim A = 2`; and `𝔞 ⊔ I` is either
  `𝔞` or `⊤` because `T ⧸ 𝔞 ≅ ℚ` is simple, so `T ⧸ (𝔞 ⊔ I)` is either `0` or `T ⧸ 𝔞`, which has
  `pd_T = 1 + pd_T 𝔞 ≤ 3`.  Auslander's reduction to cyclic modules finishes.

**The general machinery** is `DartLean/Slop/Modules/RestrictScalarsProjective.lean`: for a *surjective* ring map
`π : R ↠ S`, restriction of scalars `F` is full, hence reflects projectivity, and — once `F S` is
`R`-projective — it also preserves it and preserves projective dimension.  That is Chase's
Theorem 2.1 with the idempotent hypothesis traded for surjectivity.  It also records that
restriction of scalars preserves short exact sequences over arbitrary (possibly noncommutative)
rings, which Mathlib states only for commutative ones. -/

namespace R_143

/-! ## Chase's Theorem 2.1 for `π : T ↠ A`

The general statement — restriction of scalars along a surjective ring map reflects projectivity —
is `DartLean.projective_of_restrictScalars` (`DartLean/Slop/Modules/RestrictScalarsProjective.lean`).  Here we
supply the other half of Chase's hypothesis for `T = R_143`: that `F A` is `T`-projective, because
it is the direct summand `Te` of `T`. -/

/-- The `(1,1)`-entry ring epimorphism `π : T ↠ A`, `[[a, n], [0, b]] ↦ a`.

In Chase's language this is `T ↠ eTe` for the idempotent `e = [[1,0],[0,0]]`, which satisfies
`(1 - e) * T * e = 0`. -/
noncomputable def toBase : R_143 prm →+* R_142 where
  toFun t := t.fst.1
  map_one' := rfl
  map_mul' p q := by
    change (p * q).fst.1 = p.fst.1 * q.fst.1
    rw [R_143.fst_mul prm]
    rfl
  map_zero' := rfl
  map_add' p q := rfl

@[simp] theorem toBase_apply (t : R_143 prm) : toBase prm t = t.fst.1 := rfl

theorem toBase_surjective : Function.Surjective (toBase prm) :=
  fun a => ⟨R_143.diag prm (a, 0), rfl⟩

/-! `F`, restriction of scalars along `π`, is `ModuleCat.restrictScalars toBase`.  Because `R_142`
and `R_143N` are concrete types, `(restrictScalars toBase).obj (ModuleCat.of R_142 _)` reduces past
the `ModuleCat` wrapper during elaboration and the induced `R_143`-action has to be findable by
instance search; these two instances are exactly the ones `restrictScalars` puts there, so they
agree with it definitionally. -/

/-- `A` as a `T`-module through `π`: `t • a = π t * a`.  This is `F A`. -/
noncomputable instance instModuleR143Base : Module (R_143 prm) R_142 :=
  Module.compHom R_142 (toBase prm)

/-- `A/L` as a `T`-module through `π`.  This is `F (A/L)`, and `offIdealEquiv` identifies it with
the off-diagonal left ideal. -/
noncomputable instance instModuleR143Off : Module (R_143 prm) (R_143N prm) :=
  Module.compHom (R_143N prm) (toBase prm)

theorem smul_base_def (t : R_143 prm) (a : R_142) : t • a = toBase prm t * a := rfl

theorem smul_off_def (t : R_143 prm) (n : R_143N prm) : t • n = toBase prm t • n := rfl

/-- `a ↦ [[a, 0], [0, 0]]`, the corner embedding `F A → T` of left `T`-modules. -/
noncomputable def cornerIn : R_142 →ₗ[R_143 prm] (R_143 prm) where
  toFun a := R_143.diag prm (a, 0)
  map_add' a a' := by
    change R_143.diag prm ((a + a' : R_142), (0 : ℚ))
        = R_143.diag prm (a, 0) + R_143.diag prm (a', 0)
    rw [← map_add, Prod.mk_add_mk, add_zero]
  map_smul' t a := by
    change R_143.diag prm ((toBase prm t * a : R_142), (0 : ℚ)) = t * R_143.diag prm (a, 0)
    refine TrivSqZeroExt.ext ?_ ?_
    · change ((toBase prm t * a : R_142), (0 : ℚ)) = (t * R_143.diag prm (a, (0 : ℚ))).fst
      rw [R_143.fst_mul prm]
      change _ = t.fst * (a, (0 : ℚ))
      rw [Prod.mk_mul_mk, mul_zero]
      rfl
    · change (0 : R_143N prm) = (t * R_143.diag prm (a, (0 : ℚ))).snd
      rw [R_143.snd_mul prm]
      change (0 : R_143N prm) = t.fst • (0 : R_143N prm) + MulOpposite.op ((a, (0 : ℚ))) • t.snd
      rw [smul_zero, zero_add, R_143.op_smul_def prm]
      change (0 : R_143N prm) = (0 : ℚ) • t.snd
      rw [zero_smul]

/-- `π` itself, as a map of left `T`-modules `T → F A`. -/
noncomputable def cornerOut : R_143 prm →ₗ[R_143 prm] R_142 where
  toFun t := toBase prm t
  map_add' t t' := map_add (toBase prm) t t'
  map_smul' t u := by
    change (toBase prm) (t * u) = toBase prm t * toBase prm u
    rw [map_mul]

/-- **`F A ≅ Te` is a direct summand of `T`.**  This is where Chase's hypothesis
`(1 - e) * T * e = 0` is spent: the retraction `T ↠ F A` is `π` itself, split by the corner
embedding `a ↦ [[a, 0], [0, 0]]`. -/
noncomputable def baseRetract :
    Retract ((ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 R_142))
      (ModuleCat.of (R_143 prm) (R_143 prm)) where
  i := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 R_142))
    (Y := ModuleCat.of (R_143 prm) (R_143 prm)) (cornerIn prm)
  r := ModuleCat.ofHom
    (X := ModuleCat.of (R_143 prm) (R_143 prm))
    (Y := (ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 R_142)) (cornerOut prm)
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

theorem projective_restr_base :
    Projective ((ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 R_142)) := by
  have : HasProjectiveDimensionLT (ModuleCat.of (R_143 prm) (R_143 prm)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
      ((baseRetract prm).hasProjectiveDimensionLT 1)

/-! ## `T · off(A/L) ≅ F (A/L)` -/

/-- The off-diagonal left ideal is `A/L` regarded as a `T`-module through `π`: a left factor acts
on `[[0, n], [0, 0]]` through its `(1,1)` entry only (`mul_offDiag`). -/
noncomputable def offIdealEquiv : R_143N prm ≃ₗ[R_143 prm] ↥(offIdeal prm) :=
  LinearEquiv.ofBijective
    { toFun := fun n => ⟨R_143.offDiag prm n, offDiag_mem_offIdeal prm n⟩
      map_add' := fun n n' => Subtype.ext (map_add (R_143.offDiag prm) n n')
      map_smul' := fun t n => Subtype.ext (by
        change R_143.offDiag prm (toBase prm t • n) = t * R_143.offDiag prm n
        rw [mul_offDiag prm]
        rfl) }
    ⟨by
      intro n n' h
      have h' : R_143.offDiag prm n = R_143.offDiag prm n' := congrArg Subtype.val h
      simpa [R_143.offDiag] using congrArg TrivSqZeroExt.snd h',
     by
      rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
      refine ⟨t.fst.1 • oneBar prm, Subtype.ext ?_⟩
      change R_143.offDiag prm (t.fst.1 • oneBar prm) = t • R_143.offDiag prm (oneBar prm)
      rw [smul_eq_mul, mul_offDiag prm]⟩

theorem projectiveDimension_offIdeal :
    projectiveDimension (ModuleCat.of (R_143 prm) ↥(offIdeal prm))
      = projectiveDimension
          ((ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 (R_143N prm))) :=
  (projectiveDimension_eq_of_iso (offIdealEquiv prm).toModuleIso).symm

/-! ## The ideal `𝔞 = ker (T ↠ ℚ)`, and modules on which `T` acts through `π` -/
/-- The `(2,2)`-entry ring epimorphism `T ↠ ℚ`. -/
noncomputable def toQ : R_143 prm →+* ℚ where
  toFun t := t.fst.2
  map_one' := rfl
  map_mul' p q := by
    change (p * q).fst.2 = p.fst.2 * q.fst.2
    rw [R_143.fst_mul prm]; rfl
  map_zero' := rfl
  map_add' p q := rfl

/-- `𝔞 = Te ⊕ off N`, the kernel of `T ↠ ℚ`. -/
noncomputable def qIdeal : Ideal (R_143 prm) where
  carrier := {t | t.fst.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change (a + b).fst.2 = 0
    change a.fst.2 = 0 at ha; change b.fst.2 = 0 at hb
    change a.fst.2 + b.fst.2 = 0
    rw [ha, hb, add_zero]
  smul_mem' := by
    intro c x hx
    change (c * x).fst.2 = 0
    change x.fst.2 = 0 at hx
    rw [R_143.fst_mul prm]
    change c.fst.2 * x.fst.2 = 0
    rw [hx, mul_zero]

theorem mem_qIdeal {t : R_143 prm} : t ∈ qIdeal prm ↔ t.fst.2 = 0 := Iff.rfl

/-- **On `𝔞`, left multiplication only sees the `(1,1)` entry.**  This is Chase's
`(1 - e) * T * e = 0` again, in the form needed for quotients. -/
theorem mul_eq_of_mem_qIdeal (u : R_143 prm) {t : R_143 prm} (ht : t ∈ qIdeal prm) :
    u * t = R_143.diag prm (toBase prm u, 0) * t := by
  have ht' : t.fst.2 = 0 := ht
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [R_143.fst_mul prm, R_143.fst_mul prm]
    change u.fst * t.fst = (toBase prm u, (0 : ℚ)) * t.fst
    refine Prod.ext rfl ?_
    change u.fst.2 * t.fst.2 = 0 * t.fst.2
    rw [ht', mul_zero, mul_zero]
  · rw [R_143.snd_mul prm, R_143.snd_mul prm]
    change u.fst • t.snd + MulOpposite.op t.fst • u.snd
        = (toBase prm u, (0 : ℚ)) • t.snd + MulOpposite.op t.fst • (0 : R_143N prm)
    rw [smul_zero, add_zero]
    simp [R_143.smul_def prm, R_143.op_smul_def prm, ht']


/-- A `T`-module on which left multiplication factors through `π` is an `A`-module. -/
@[instance_reducible] noncomputable def baseModule {M : Type} [AddCommGroup M]
    [Module (R_143 prm) M]
    (hM : ∀ (u : R_143 prm) (y : M), u • y = R_143.diag prm (toBase prm u, 0) • y)
        : Module R_142 M where
  smul a y := R_143.diag prm (a, 0) • y
  one_smul y := by
    have h := hM 1 y
    rw [one_smul, map_one] at h
    exact h.symm
  mul_smul a b y := by
    change R_143.diag prm ((a * b : R_142), (0 : ℚ)) • y
        = R_143.diag prm (a, 0) • (R_143.diag prm (b, 0) • y)
    rw [← mul_smul, ← map_mul, Prod.mk_mul_mk, mul_zero]
  smul_zero a := smul_zero _
  smul_add a y z := smul_add _ _ _
  add_smul a b y := by
    change R_143.diag prm ((a + b : R_142), (0 : ℚ)) • y = _
    rw [show ((a + b : R_142), (0 : ℚ)) = (a, 0) + (b, 0) by rw [Prod.mk_add_mk, add_zero],
      map_add, add_smul]
    rfl
  zero_smul y := by
    change R_143.diag prm ((0 : R_142), (0 : ℚ)) • y = 0
    rw [show ((0 : R_142), (0 : ℚ)) = 0 from rfl, map_zero, zero_smul]

/-- Such a module is `F` of an `A`-module, so its projective dimension is bounded by
`l.gl.dim A`. -/
theorem hasProjectiveDimensionLT_of_actsThroughBase {M : Type} [AddCommGroup M]
    [Module (R_143 prm) M]
    (hM : ∀ (u : R_143 prm) (y : M), u • y = R_143.diag prm (toBase prm u, 0) • y) (n : ℕ)
    (hn : globalDimension.{0} R_142 < n) :
    HasProjectiveDimensionLT (ModuleCat.of (R_143 prm) M) n := by
  let _ : Module R_142 M := baseModule prm hM
  have hW : HasProjectiveDimensionLT (ModuleCat.of R_142 M) n := by
    rw [← projectiveDimension_lt_iff]
    exact lt_of_le_of_lt
      (le_iSup (fun X : ModuleCat.{0} R_142 => projectiveDimension X) (ModuleCat.of R_142 M)) hn
  have hF := hasProjectiveDimensionLT_restrictScalars_of_surjective (projective_restr_base prm) n
    (ModuleCat.of R_142 M) hW
  let e : (ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 M)
      ≅ ModuleCat.of (R_143 prm) M :=
    { hom := ModuleCat.ofHom
        (X := (ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 M))
        (Y := ModuleCat.of (R_143 prm) M)
        { toFun := fun y => y
          map_add' := fun _ _ => rfl
          map_smul' := fun t y => (hM t y).symm }
      inv := ModuleCat.ofHom
        (X := ModuleCat.of (R_143 prm) M)
        (Y := (ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 M))
        { toFun := fun y => y
          map_add' := fun _ _ => rfl
          map_smul' := fun t y => hM t y }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact hasProjectiveDimensionLT_of_iso e n

/-! ## The lower bound -/

/-- **`pd_T (T · off(A/L)) ≥ 2`** — Small's step, by his own route.

`off(A/L) ≅ F(A/L)`, and `pd_A (A/L) = 1 + pd_A L = 2`.  If `F(A/L)` had projective dimension `< 2`
then, applying the exact functor `F` to `0 → L → A → A/L → 0` — whose middle term `F A ≅ Te` is
`T`-projective — dimension shifting would make `F L` projective; and `F` reflects projectivity
because `π` is surjective, so `L` would be `A`-projective. -/
theorem two_le_projectiveDimension_offIdeal :
    (2 : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of (R_143 prm) ↥(offIdeal prm)) := by
  rw [projectiveDimension_offIdeal prm,
    show (2 : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) by simp, projectiveDimension_ge_iff]
  intro hFN
  have hSE := shortExact_map_restrictScalars (π := toBase prm) (idealShortComplex_shortExact prm.L)
  have h₂ : HasProjectiveDimensionLT
      ((idealShortComplex prm.L).map (ModuleCat.restrictScalars (toBase prm))).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (projective_restr_base prm)
  have h₁ : HasProjectiveDimensionLT
      ((idealShortComplex prm.L).map (ModuleCat.restrictScalars (toBase prm))).X₁ 1 :=
    hSE.hasProjectiveDimensionLT_X₁ 1 h₂ hFN
  have hproj : Projective (ModuleCat.of R_142 (prm.L : Type)) :=
    projective_of_restrictScalars (toBase_surjective prm)
      (projective_iff_hasProjectiveDimensionLT_one.mpr h₁)
  exact not_projective_R_143L prm ((IsProjective.iff_projective (R := R_142) _).mpr hproj)

/-! ### The matching upper bound `pd_T (T · off(A/L)) ≤ 2` -/

/-- `F` sends `A`-projectives to `T`-projectives (Chase, Thm 2.1, preservation half). -/
theorem projective_restr_obj {X : ModuleCat.{0} R_142} (h : Projective X) :
    Projective ((ModuleCat.restrictScalars (toBase prm)).obj X) :=
  projective_restrictScalars (projective_restr_base prm) h

/-- `pd_T (F L) ≤ 1`, from `pd_A L = 1` (`R_143.Param.projectiveDimension_eq`).

A free presentation `0 → K → P → L → 0` over `A` has `K` projective because `pd_A L ≤ 1`; `F`
sends both `K` and `P` to `T`-projectives, so `pd_T (F L) ≤ 1`. -/
theorem hasProjectiveDimensionLT_restr_R_143L :
    HasProjectiveDimensionLT
      ((ModuleCat.restrictScalars (toBase prm)).obj (ModuleCat.of R_142 (prm.L : Type))) 2 := by
  have hL : HasProjectiveDimensionLT (ModuleCat.of R_142 (prm.L : Type)) 2 := by
    rw [← projectiveDimension_lt_iff, prm.projectiveDimension_eq]
    norm_num
  have hSE := freePres_shortExact (ModuleCat.of R_142 (prm.L : Type))
  have h₂ : HasProjectiveDimensionLT (freePres (ModuleCat.of R_142 (prm.L : Type))).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  have hK : HasProjectiveDimensionLT (freePres (ModuleCat.of R_142 (prm.L : Type))).X₁ 1 :=
    hSE.hasProjectiveDimensionLT_X₁ 1 h₂ hL
  have hFSE := shortExact_map_restrictScalars (π := toBase prm) hSE
  have hFK : HasProjectiveDimensionLT
      ((freePres (ModuleCat.of R_142 (prm.L : Type))).map
        (ModuleCat.restrictScalars (toBase prm))).X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (projective_restr_obj prm (projective_iff_hasProjectiveDimensionLT_one.mpr hK))
  have hFP1 : HasProjectiveDimensionLT
      ((freePres (ModuleCat.of R_142 (prm.L : Type))).map
        (ModuleCat.restrictScalars (toBase prm))).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (projective_restr_obj prm inferInstance)
  have hFP : HasProjectiveDimensionLT
      ((freePres (ModuleCat.of R_142 (prm.L : Type))).map
        (ModuleCat.restrictScalars (toBase prm))).X₂ 2 :=
    hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  exact hFSE.hasProjectiveDimensionLT_X₃ 1 hFK hFP

/-- **`pd_T (T · off(A/L)) = 2`** — Chase's Theorem 2.1 in full for this module:
`pd_A (A/L) = 1 + pd_A L = 2`, and `F` preserves and reflects projective dimension. -/
theorem projectiveDimension_offIdeal_eq_two :
    projectiveDimension (ModuleCat.of (R_143 prm) ↥(offIdeal prm)) = 2 := by
  refine le_antisymm ?_ (two_le_projectiveDimension_offIdeal prm)
  rw [projectiveDimension_offIdeal prm,
    show (2 : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) by simp, projectiveDimension_le_iff]
  have hFSE := shortExact_map_restrictScalars (π := toBase prm) (idealShortComplex_shortExact prm.L)
  have hFA1 : HasProjectiveDimensionLT
      ((idealShortComplex prm.L).map (ModuleCat.restrictScalars (toBase prm))).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (projective_restr_base prm)
  have hFA : HasProjectiveDimensionLT
      ((idealShortComplex prm.L).map (ModuleCat.restrictScalars (toBase prm))).X₂ 3 :=
    hasProjectiveDimensionLT_of_ge _ 1 3 (by norm_num)
  exact hFSE.hasProjectiveDimensionLT_X₃ 2 (hasProjectiveDimensionLT_restr_R_143L prm) hFA

/-- `T ⧸ T·off(A/L)` is not projective: otherwise the ideal would be a direct summand. -/
theorem not_projective_quotient_offIdeal :
    ¬ Projective (ModuleCat.of (R_143 prm) (R_143 prm ⧸ offIdeal prm)) := by
  intro h
  have h1 : HasProjectiveDimensionLT (ModuleCat.of (R_143 prm) (R_143 prm ⧸ offIdeal prm)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp h
  have h2 : HasProjectiveDimensionLE (ModuleCat.of (R_143 prm) (R_143 prm ⧸ offIdeal prm)) 1 :=
    hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  exact not_projective_offIdeal prm
      (projective_of_hasProjectiveDimensionLE_quotient (offIdeal prm) h2)

/-! ## The upper bound `l.gl.dim R_143 ≤ 3` -/

/-- `T` acts on `𝔞` through `π`, so `pd_T 𝔞 ≤ l.gl.dim A`. -/
theorem hasProjectiveDimensionLT_qIdeal (n : ℕ) (hn : globalDimension.{0} R_142 < n) :
    HasProjectiveDimensionLT (ModuleCat.of (R_143 prm) (qIdeal prm : Type)) n :=
  hasProjectiveDimensionLT_of_actsThroughBase prm
    (fun u y => Subtype.ext (mul_eq_of_mem_qIdeal prm u y.property)) n hn

/-- `qIdeal ⊔ I` is either `qIdeal` or everything, because `T ⧸ 𝔞 ≅ ℚ` is a simple `T`-module. -/
theorem qIdeal_sup_eq (I : Ideal (R_143 prm)) :
    qIdeal prm ⊔ I = qIdeal prm ∨ qIdeal prm ⊔ I = ⊤ := by
  by_cases h : I ≤ qIdeal prm
  · exact Or.inl (sup_eq_left.mpr h)
  · refine Or.inr ?_
    obtain ⟨t, htI, htq⟩ := IsConcreteLE.not_le_iff_exists.mp h
    have hq : t.fst.2 ≠ 0 := htq
    have key : R_143.diag prm ((0 : R_142), (t.fst.2)⁻¹) * t
        = R_143.diag prm ((0 : R_142), (1 : ℚ)) := by
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [R_143.fst_mul prm]
        change ((0 : R_142), (t.fst.2)⁻¹) * t.fst = ((0 : R_142), (1 : ℚ))
        refine Prod.ext ?_ ?_
        · change (0 : R_142) * t.fst.1 = 0
          rw [zero_mul]
        · change (t.fst.2)⁻¹ * t.fst.2 = 1
          exact inv_mul_cancel₀ hq
      · rw [R_143.snd_mul prm]
        change ((0 : R_142), (t.fst.2)⁻¹) • t.snd + MulOpposite.op t.fst • (0 : R_143N prm)
          = (0 : R_143N prm)
        rw [smul_zero, add_zero, R_143.smul_def prm]
        change (0 : R_142) • t.snd = 0
        rw [zero_smul]
    have h1 : R_143.diag prm ((0 : R_142), (1 : ℚ)) ∈ qIdeal prm ⊔ I := by
      rw [← key]
      exact Ideal.mul_mem_left _ _ (Submodule.mem_sup_right htI)
    have h2 : R_143.diag prm ((1 : R_142), (0 : ℚ)) ∈ qIdeal prm ⊔ I :=
      Submodule.mem_sup_left (show (((1 : R_142), (0 : ℚ)) : R_142 × ℚ).2 = 0 from rfl)
    rw [Ideal.eq_top_iff_one]
    have hone : (1 : R_143 prm)
        = R_143.diag prm ((1 : R_142), (0 : ℚ)) + R_143.diag prm ((0 : R_142), 1) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add,
        show ((1 : R_142), (1 : ℚ)) = 1 from rfl, map_one]
    rw [hone]
    exact Submodule.add_mem _ h2 h1

/-- The short exact sequence `0 → 𝔞·(T ⧸ I) → T ⧸ I → T ⧸ (𝔞 ⊔ I) → 0`. -/
noncomputable def quotShortComplex (I : Ideal (R_143 prm)) :
    ShortComplex (ModuleCat.{0} (R_143 prm)) where
  X₁ := ModuleCat.of (R_143 prm) ((Submodule.map I.mkQ (qIdeal prm)) : Type)
  X₂ := ModuleCat.of (R_143 prm) (R_143 prm ⧸ I)
  X₃ := ModuleCat.of (R_143 prm) (R_143 prm ⧸ (qIdeal prm ⊔ I))
  f := ModuleCat.ofHom ((Submodule.map I.mkQ (qIdeal prm))).subtype
  g := ModuleCat.ofHom (I.liftQ (qIdeal prm ⊔ I).mkQ (by
        rw [Submodule.ker_mkQ]
        exact le_sup_right))
  zero := by
    ext y
    obtain ⟨t, ht, hty⟩ := y.property
    have hval : (y : R_143 prm ⧸ I) = I.mkQ t := hty.symm
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.subtype_apply, hval, Submodule.liftQ_apply, Submodule.mkQ_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left ht)

theorem ker_quotShortComplex_g (I : Ideal (R_143 prm)) :
    LinearMap.ker (I.liftQ (qIdeal prm ⊔ I).mkQ
      (by rw [Submodule.ker_mkQ]; exact le_sup_right)) = (Submodule.map I.mkQ (qIdeal prm)) := by
  rw [Submodule.ker_liftQ, Submodule.ker_mkQ, Submodule.map_sup,
    show Submodule.map I.mkQ I = ⊥ from eq_bot_iff.mpr
      (Submodule.map_le_iff_le_comap.mpr (by rw [Submodule.comap_bot, Submodule.ker_mkQ])),
    sup_bot_eq]

theorem quotShortComplex_shortExact (I : Ideal (R_143 prm)) :
    (quotShortComplex prm I).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ Subtype.val_injective ?_
  · rw [LinearMap.exact_iff]
    exact (ker_quotShortComplex_g prm I).trans (Submodule.range_subtype _).symm
  · intro y
    obtain ⟨t, rfl⟩ := (qIdeal prm ⊔ I).mkQ_surjective y
    exact ⟨I.mkQ t, rfl⟩

/-- `T` acts through `π` on the image of `𝔞` in `T ⧸ I`. -/
theorem hasProjectiveDimensionLT_quotImage (I : Ideal (R_143 prm)) (n : ℕ)
    (hn : globalDimension.{0} R_142 < n) :
    HasProjectiveDimensionLT
      (ModuleCat.of (R_143 prm) ((Submodule.map I.mkQ (qIdeal prm)) : Type)) n := by
  refine hasProjectiveDimensionLT_of_actsThroughBase prm
    (M := ((Submodule.map I.mkQ (qIdeal prm)) : Type)) (fun u y => Subtype.ext ?_) n hn
  obtain ⟨t, ht, hty⟩ := y.property
  have hval : (y : R_143 prm ⧸ I) = I.mkQ t := hty.symm
  change u • (y : R_143 prm ⧸ I) = R_143.diag prm (toBase prm u, 0) • (y : R_143 prm ⧸ I)
  rw [hval]
  change I.mkQ (u * t) = I.mkQ (R_143.diag prm (toBase prm u, 0) * t)
  rw [mul_eq_of_mem_qIdeal prm u ht]

/-- **`l.gl.dim R_143 ≤ 3`, given `l.gl.dim R_142 = 2`.**

For a left ideal `I`, the image of `𝔞` in `T ⧸ I` is a module on which `T` acts through `π`, so it
has `pd_T ≤ l.gl.dim A = 2`; and `T ⧸ (𝔞 ⊔ I)` is either `0` or `T ⧸ 𝔞`, which has
`pd_T = 1 + pd_T 𝔞 ≤ 3`.  Auslander's reduction to cyclic modules finishes. -/
theorem globalDimension_le_three_of_globalDimension_R_142
    (h142 : globalDimension.{0} R_142 = 2) : globalDimension.{0} (R_143 prm) ≤ 3 := by
  have hlt : globalDimension.{0} R_142 < 3 := by rw [h142]; norm_num
  have hquot : ∀ I : Ideal (R_143 prm),
      HasProjectiveDimensionLE (ModuleCat.of (R_143 prm) (R_143 prm ⧸ I)) 3 := by
    intro I
    have h₁' : HasProjectiveDimensionLT (quotShortComplex prm I).X₁ 3 :=
      hasProjectiveDimensionLT_quotImage prm I 3 hlt
    have h₁ : HasProjectiveDimensionLT (quotShortComplex prm I).X₁ 4 :=
      hasProjectiveDimensionLT_of_ge _ 3 4 (by norm_num)
    have h₃ : HasProjectiveDimensionLT (quotShortComplex prm I).X₃ 4 := by
      rcases (qIdeal_sup_eq prm) I with hI | hI
      · have hq : HasProjectiveDimensionLE (ModuleCat.of (R_143 prm) (R_143 prm ⧸ qIdeal prm)) 3 :=
          hasProjectiveDimensionLE_quotient_succ (qIdeal prm) 2
            (hasProjectiveDimensionLT_qIdeal prm 3 hlt)
        rw [show (quotShortComplex prm I).X₃
            = ModuleCat.of (R_143 prm) (R_143 prm ⧸ (qIdeal prm ⊔ I)) from rfl, hI]
        exact hq
      · have : Subsingleton (R_143 prm ⧸ (qIdeal prm ⊔ I)) := by
          constructor
          intro a b
          obtain ⟨x, rfl⟩ := (qIdeal prm ⊔ I).mkQ_surjective a
          obtain ⟨y, rfl⟩ := (qIdeal prm ⊔ I).mkQ_surjective b
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hI]
          trivial
        have hz : HasProjectiveDimensionLT (quotShortComplex prm I).X₃ 0 := by
          rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton]
          exact this
        exact hasProjectiveDimensionLT_of_ge _ 0 4 (by norm_num)
    exact (quotShortComplex_shortExact prm I).hasProjectiveDimensionLT_X₂ 4 h₁ h₃
  refine globalDimension_le_natCast_of_quotients (R_143 prm) 3 fun I => ?_
  have e : (Shrink.{0} (R_143 prm ⧸ I)) ≃ₗ[R_143 prm] (R_143 prm ⧸ I) := Shrink.linearEquiv _ _
  have := hquot I
  rw [← projectiveDimension_le_iff] at this ⊢
  rwa [projectiveDimension_eq_of_iso e.toModuleIso]

end R_143

/-- **`3 ≤ l.gl.dim R_143`** — DART's `DIM_000004 left = 3` for
`RING_000143`, lower half.

`pd_T (T ⧸ off(A/L)) = 1 + pd_T (off(A/L)) = 1 + 2`. -/
theorem three_le_globalDimension_R_143 : (3 : WithBot ℕ∞) ≤ globalDimension.{0} (R_143 prm) := by
  have key : projectiveDimension (ModuleCat.of (R_143 prm) (R_143 prm ⧸ R_143.offIdeal prm))
      = projectiveDimension (ModuleCat.of (R_143 prm) (R_143.offIdeal prm : Type)) + 1 :=
    (idealShortComplex_shortExact (R_143.offIdeal prm))
      |>.projectiveDimension_X₃_eq_succ_of_not_projective
      (inferInstanceAs (Projective (ModuleCat.of (R_143 prm) (R_143 prm))))
      (R_143.not_projective_quotient_offIdeal prm)
  have h3 : (3 : WithBot ℕ∞)
      ≤ projectiveDimension (ModuleCat.of (R_143 prm) (R_143 prm ⧸ R_143.offIdeal prm)) := by
    rw [key, show (3 : WithBot ℕ∞) = 2 + 1 by rfl]
    gcongr
    exact R_143.two_le_projectiveDimension_offIdeal prm
  exact h3.trans (le_iSup (fun M : ModuleCat.{0} (R_143 prm) => projectiveDimension M) _)

/-- **`RING_000143` has cardinality `𝔠`** (`DIM_000003`): as a set
`R_143 = (R_142 × ℚ) × R_142/L`, with `#R_142 = 𝔠` and `R_142/L` a quotient of `R_142`. -/
@[dart_ring_fact]
theorem R_143_card_eq : Cardinal.mk (R_143 prm) = Cardinal.continuum := by
  have hN : Cardinal.mk (R_143N prm) ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_surjective (Submodule.mkQ_surjective prm.L)).trans R_142_card_eq.le
  have hQ : Cardinal.mk ℚ ≤ Cardinal.continuum := by
    rw [Cardinal.mkRat]; exact Cardinal.aleph0_le_continuum
  change Cardinal.mk ((R_142 × ℚ) × R_143N prm) = _
  simp only [Cardinal.mk_prod, Cardinal.lift_id, R_142_card_eq]
  rw [Cardinal.mul_eq_left Cardinal.aleph0_le_continuum hQ (Cardinal.mk_ne_zero _),
    Cardinal.mul_eq_left Cardinal.aleph0_le_continuum hN (Cardinal.mk_ne_zero _)]

/-- **`DIM_000001` for `RING_000143`: `2`.**  The square-zero corner `A/L` lies in every prime, so
`dim ((A × ℚ) ⋉ A/L) = dim (A × ℚ) = max (dim A) (dim ℚ) = max 2 0` (`R_142_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_143_krullDim_eq : ringClassicalKrullDim (R_143 prm) = 2 := by
  change ringClassicalKrullDim (TrivSqZeroExt (R_142 × ℚ) (R_143N prm)) = 2
  rw [ringClassicalKrullDim_trivSqZeroExt, ringClassicalKrullDim_prod,
    R_142_krullDim_eq, ringClassicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_field]
  decide

/-- `DIM_000004` (global dimension) of `RING_000143` on the left. -/
@[dart_ring_fact]
theorem R_143_globalDimension_eq : globalDimension.{0} (R_143 prm) = 3 :=
  le_antisymm (R_143.globalDimension_le_three_of_globalDimension_R_142 prm R_142_globalDimension_eq)
    (three_le_globalDimension_R_143 prm)

/-- `DIM_000004` (global dimension) of `RING_000143` on the right. -/
@[dart_ring_fact]
theorem R_143_globalDimension_op_eq : globalDimension.{0} (R_143 prm)ᵐᵒᵖ = 1 := by
  refine le_antisymm ((globalDimension_le_one_iff (R_143 prm)ᵐᵒᵖ).mpr (P_70_right_R_143 prm)) ?_
  refine one_le_of_not_le_zero fun hle => ?_
  have hss : IsSemisimpleRing (R_143 prm) :=
    isSemisimpleRing_mulOpposite_iff.mp
      ((globalDimension_eq_zero_iff (R_143 prm)ᵐᵒᵖ).mp
        (le_antisymm hle (zero_le_globalDimension (R_143 prm)ᵐᵒᵖ)))
  exact R_143.not_projective_offIdeal prm
    (Module.projective_of_isSemisimpleRing (R_143 prm) (R_143.offIdeal prm : Type))

section
open MulOpposite LoewyOps
open R_143
open Classical in
/-- **`DIM_000007` left for `RING_000143`**: `4` if the left `A`-module `A/L` has Loewy length `3`,
else `3` (`A = R_142`, `L = prm.L`); equivalently `max 3 (ℓ(A/L) + 1)`, as `ℓ(A/L) ≤ ℓ(A) = 3`. -/
@[dart_ring_fact]
theorem R_143_loewyLength_eq :
    loewyLengthLeft (R_143 prm) = if loewyLength R_142 (R_143N prm) = 3 then 4 else 3 := by
  have hA3 : loewySeries R_142 R_142 ((3 : ℕ) : Ordinal) = ⊤ :=
    (loewyLength_le_nat_iff 3).1 R_142.loewyLengthLeft_le_three
  have hA2 : loewySeries R_142 R_142 ((2 : ℕ) : Ordinal) ≠ ⊤ := fun h =>
    R_142.not_loewyLengthLeft_le_two ((loewyLength_le_nat_iff 2).2 h)
  have hN3 : loewySeries R_142 (R_143N prm) ((3 : ℕ) : Ordinal) = ⊤ :=
    loewySeries_eq_top_of_surjective (Submodule.mkQ_surjective _) hA3
  have hlow3 : ¬ loewyLengthLeft (R_143 prm) ≤ ((2 : ℕ) : WithTop Ordinal) := fun h => hA2 <|
    (series_C1_iff prm 2).1 <| loewySeries_eq_top_of_surjective
      (toCol_surjective prm (mul_e1_mem prm) (mul_e1_of_mem prm)) ((loewyLength_le_nat_iff 2).1 h)
  by_cases h2 : loewySeries R_142 (R_143N prm) ((2 : ℕ) : Ordinal) = ⊤
  · have hne : loewyLength R_142 (R_143N prm) ≠ 3 := fun h3 => by
      have hle : loewyLength R_142 (R_143N prm) ≤ ((2 : ℕ) : WithTop Ordinal) :=
        (loewyLength_le_nat_iff 2).2 h2
      rw [h3] at hle
      exact absurd hle (by exact_mod_cast (by norm_num : ¬ (3 : ℕ) ≤ 2))
    simp only [hne, ↓reduceIte]
    have := LoewyLayers.loewyLength_eq_natCast_succ (n := 2)
      ((loewyLength_le_nat_iff 3).2 (series_T_of prm 3 hA3 h2 (by norm_num))) hlow3
    exact_mod_cast this
  · have hN : loewyLength R_142 (R_143N prm) = 3 := by
      have := LoewyLayers.loewyLength_eq_natCast_succ (n := 2)
        ((loewyLength_le_nat_iff 3).2 hN3) (fun h => h2 ((loewyLength_le_nat_iff 2).1 h))
      exact_mod_cast this
    simp only [hN, ↓reduceIte]
    have hle : loewyLengthLeft (R_143 prm) ≤ ((3 + 1 : ℕ) : WithTop Ordinal) :=
      (loewyLength_le_nat_iff 4).2 (series_T_of prm 4
        (eq_top_iff.2 (hA3 ▸ loewySeries_mono (by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 4))))
        hN3 (by norm_num))
    have hnot : ¬ loewyLengthLeft (R_143 prm) ≤ ((3 : ℕ) : WithTop Ordinal) := fun h => h2 <|
      (series_K_iff prm 2).1 <| loewySeries_eq_top_of_local (K_ne_top prm) (local_C2 prm) 2 <|
        loewySeries_eq_top_of_surjective (toCol_surjective prm (mul_e2_mem prm) (mul_e2_of_mem prm))
          ((loewyLength_le_nat_iff 3).1 h)
    have := LoewyLayers.loewyLength_eq_natCast_succ (n := 3) hle hnot
    exact_mod_cast this
end

section
open MulOpposite LoewyOps
open R_143
open Classical in
/-- **`DIM_000007` right for `RING_000143`**: `3` if `C ⊗ C ⊆ L`, else `4` (`C ⊗ C = Soc(A)`). -/
@[dart_ring_fact]
theorem R_143_loewyLength_op_eq :
    loewyLengthLeft (R_143 prm)ᵐᵒᵖ = if Ring.socle R_142 ≤ prm.L then 3 else 4 := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  have hA3 := R_142.loewyLengthRight_le_three
  have hA2 := R_142.not_loewyLengthRight_le_two
  split_ifs with hCC
  · have hX : ∀ x : (R_143 prm)ᵐᵒᵖ, x ∈ Ring.socle (R_143 prm)ᵐᵒᵖ
      ↔ piOp prm x ∈ Ring.socle R_142ᵐᵒᵖ := by
      intro x
      rw [R_143_mem_socle_op_iff prm, R_142_mem_socle_op_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, smul_eq_zero_of_isBot prm hCC h⟩⟩
    have key : ∀ k : ℕ, loewyLengthRight (R_143 prm) ≤ ((k + 1 : ℕ) : WithTop Ordinal) ↔
        loewyLengthRight R_142 ≤ ((k + 1 : ℕ) : WithTop Ordinal) := fun k => by
      rw [loewyLength_op_le_succ_iff prm hX, loewyLengthRight, loewyLengthLeft,
        loewyLength_le_succ_iff_quotient_socle]
    have := LoewyLayers.loewyLength_eq_natCast_succ (n := 2) ((key 2).2 hA3)
      (fun h => hA2 ((key 1).1 h))
    exact_mod_cast this
  · have hX : ∀ x : (R_143 prm)ᵐᵒᵖ, x ∈ Ring.socle (R_143 prm)ᵐᵒᵖ
      ↔ piOp prm x ∈ (⊥ : Submodule R_142ᵐᵒᵖ _) := by
      intro x
      rw [R_143_mem_socle_op_iff prm, Submodule.mem_bot]
      constructor
      · intro h
        by_contra hne
        refine hCC (socle_le_of_annN prm (a := x.unop.fst.1) (fun h0 => hne ?_) h.2)
        exact unop_injective h0
      · intro h
        have h0 : x.unop.fst.1 = 0 := congrArg unop h
        rw [h0]
        exact ⟨⟨map_zero _, map_zero _⟩, fun m => zero_smul _ m⟩
    have hbot : loewyLength R_142ᵐᵒᵖ (R_142ᵐᵒᵖ ⧸ (⊥ : Submodule R_142ᵐᵒᵖ R_142ᵐᵒᵖ)) =
        loewyLengthRight R_142 :=
      loewyLength_linearEquiv (Submodule.quotEquivOfEqBot _ rfl)
    have key : ∀ k : ℕ, loewyLengthRight (R_143 prm) ≤ ((k + 1 : ℕ) : WithTop Ordinal) ↔
        loewyLengthRight R_142 ≤ (k : WithTop Ordinal) := fun k => by
      rw [loewyLength_op_le_succ_iff prm hX, hbot]
    have := LoewyLayers.loewyLength_eq_natCast_succ (n := 3) ((key 3).2 hA3)
      (fun h => hA2 ((key 2).1 h))
    exact_mod_cast this
end

end DartLean
