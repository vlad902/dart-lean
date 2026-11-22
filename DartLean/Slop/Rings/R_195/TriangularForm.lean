module

public import DartLean.Slop.Triangular.TriangularGlobalDimension
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.Slop.Rings.R_195.Socle
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.EReal.Inv

@[expose] public section

namespace DartLean

/-! # `RING_000195` as an iterated triangular ring, and `l.gl.dim R_195 ≤ 2`

Ordering the idempotents as `e₀, e₁, e₃, e₂` (positions `(0,0) = ℤ`, `(1,1) = 𝔽₂`, `(3,3) = 𝔽₂`,
`(2,2) = ℤ`), Small's ring is

* `A₂ = [[ℤ, 𝔽₂], [0, 𝔽₂]]` (entries `a, b, u`),
* `A' = [[A₂, P], [0, 𝔽₂]]` with `P = 𝔽₂²` the column `(d, v)` (entries `d, v, z`),
  which is the projective left `A₂`-module `A₂ e₁₁`,
* `R ≅ [[A', ℤ], [0, ℤ]]` with the column `(c, 0, 0)` (entries `c, w`), on which `A'` acts
  through its corner `a`.

`TriGlDim.globalDimension_le_of_principal` (`m = 1`) applies three times: the lower-right corners
`𝔽₂, 𝔽₂, ℤ` are principal ideal domains over which the off-diagonal columns are torsion-free,
and the quotients `N / N β` have `pd ≤ 1` (`ℤ/2` over `ℤ`; `P` projective or `0`; `ℤ/β` pulled
back from `ℤ` along a corner, Chase). -/

namespace R_195

open CategoryTheory ModuleCat

/-- `A₂ = [[ℤ, 𝔽₂], [0, 𝔽₂]]`. -/
abbrev A2 : Type := Triangular ℤ (ZMod 2) (ZMod 2)

/-- The column `(d, v)`, a left `A₂`-module and right `𝔽₂`-module. -/
def P : Type := ZMod 2 × ZMod 2

instance : AddCommGroup P := inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2))

/-- The column `(d, v)`. -/
def P.mk (d v : ZMod 2) : P := (d, v)

/-- The entry `d`. -/
def P.d (p : P) : ZMod 2 := (show ZMod 2 × ZMod 2 from p).1

/-- The entry `v`. -/
def P.v (p : P) : ZMod 2 := (show ZMod 2 × ZMod 2 from p).2

@[simp] theorem P.d_mk (d v : ZMod 2) : (P.mk d v).d = d := rfl
@[simp] theorem P.v_mk (d v : ZMod 2) : (P.mk d v).v = v := rfl
theorem P.mk_d_v (p : P) : P.mk p.d p.v = p := rfl

instance : Module (ZMod 2)ᵐᵒᵖ P := inferInstanceAs (Module (ZMod 2)ᵐᵒᵖ (ZMod 2 × ZMod 2))

/-- `[[a, b], [0, u]] · (d, v) = (a d + b v, u v)`. -/
def actFun (x : A2) (p : P) : P :=
  (((x.fst.1 : ZMod 2) * (show ZMod 2 × ZMod 2 from p).1 +
      x.snd.val * (show ZMod 2 × ZMod 2 from p).2,
    x.fst.2 * (show ZMod 2 × ZMod 2 from p).2) : ZMod 2 × ZMod 2)

/-- The action of `A₂` on `P` as a ring hom into `End_ℤ P`. -/
noncomputable def rho : A2 →+* Module.End ℤ P where
  toFun x := AddMonoidHom.toIntLinearMap
    { toFun := actFun x
      map_zero' := by
        refine Prod.ext ?_ ?_
        · change (_ : ZMod 2) * 0 + _ * 0 = 0; simp
        · change (_ : ZMod 2) * 0 = 0; simp
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · change (_ : ZMod 2) * (p.1 + q.1) + _ * (p.2 + q.2) =
            ((_ : ZMod 2) * p.1 + _ * p.2) + ((_ : ZMod 2) * q.1 + _ * q.2)
          ring
        · change (_ : ZMod 2) * (p.2 + q.2) = _ * p.2 + _ * q.2
          ring }
  map_one' := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · change (((1 : A2).fst.1 : ℤ) : ZMod 2) * p.1 + (1 : A2).snd.val * p.2 = p.1
      simp
    · change (1 : A2).fst.2 * p.2 = p.2
      simp
  map_mul' x y := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · change (((x * y).fst.1 : ℤ) : ZMod 2) * p.1 + (x * y).snd.val * p.2 =
        (x.fst.1 : ZMod 2) * ((y.fst.1 : ZMod 2) * p.1 + y.snd.val * p.2) +
          x.snd.val * (y.fst.2 * p.2)
      rw [Triangular.fst_mul, Triangular.snd_mul, TriBimod.val_add]
      change (((x.fst.1 * y.fst.1 : ℤ)) : ZMod 2) * p.1 +
        (x.fst.1 • y.snd.val + x.snd.val * y.fst.2) * p.2 = _
      rw [zsmul_eq_mul]
      push_cast
      ring
    · change (x * y).fst.2 * p.2 = x.fst.2 * (y.fst.2 * p.2)
      rw [Triangular.fst_mul, Prod.snd_mul, mul_assoc]
  map_zero' := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · change (((0 : A2).fst.1 : ℤ) : ZMod 2) * p.1 + (0 : A2).snd.val * p.2 = 0
      simp
    · change (0 : A2).fst.2 * p.2 = 0
      simp
  map_add' x y := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · change (((x + y).fst.1 : ℤ) : ZMod 2) * p.1 + (x + y).snd.val * p.2 =
        ((x.fst.1 : ZMod 2) * p.1 + x.snd.val * p.2) + ((y.fst.1 : ZMod 2) * p.1 + y.snd.val * p.2)
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TriBimod.val_add, Prod.fst_add]
      push_cast
      ring
    · change (x + y).fst.2 * p.2 = x.fst.2 * p.2 + y.fst.2 * p.2
      rw [TrivSqZeroExt.fst_add, Prod.snd_add, add_mul]

noncomputable instance : Module A2 P := Module.compHom P rho

theorem smul_def (x : A2) (p : P) : x • p = actFun x p := rfl

instance : SMulCommClass A2 (ZMod 2)ᵐᵒᵖ P where
  smul_comm x z p := by
    rw [smul_def, smul_def]
    change actFun x ((p.1 * z.unop, p.2 * z.unop) : ZMod 2 × ZMod 2) =
      (((actFun x p).1 * z.unop, (actFun x p).2 * z.unop) : ZMod 2 × ZMod 2)
    refine Prod.ext ?_ ?_ <;> simp only [actFun] <;> ring

/-- `A' = [[A₂, P], [0, 𝔽₂]]`. -/
abbrev A3 : Type := Triangular A2 (ZMod 2) P

/-- The corner `A' → ℤ`, `x ↦ a`. -/
noncomputable abbrev cornerA : A3 →+* ℤ :=
  (TriGlDim.piA ℤ (ZMod 2) (ZMod 2)).comp (TriGlDim.piA A2 (ZMod 2) P)

/-- The column `(c, 0, 0)`, a left `A'`-module through `cornerA` and a right `ℤ`-module. -/
def Zc : Type := ℤ

instance : AddCommGroup Zc := inferInstanceAs (AddCommGroup ℤ)

/-- `c ∈ ℤ` as an entry of the column. -/
def Zc.mk (c : ℤ) : Zc := c

/-- The entry `c`. -/
def Zc.val (c : Zc) : ℤ := c

@[simp] theorem Zc.val_mk (c : ℤ) : (Zc.mk c).val = c := rfl
theorem Zc.mk_val (c : Zc) : Zc.mk c.val = c := rfl

instance : Module ℤᵐᵒᵖ Zc := inferInstanceAs (Module ℤᵐᵒᵖ ℤ)

noncomputable instance : Module A3 Zc := Module.compHom (show Type from ℤ) cornerA

instance : SMulCommClass A3 ℤᵐᵒᵖ Zc where
  smul_comm x z p := by
    change cornerA x * ((show ℤ from p) * z.unop) = cornerA x * (show ℤ from p) * z.unop
    rw [mul_assoc]

/-- `R' = [[A', ℤ], [0, ℤ]]`. -/
abbrev R' : Type := Triangular A3 ℤ Zc

open R_195 in
/-- Reading `R_195` as `R'`. -/
noncomputable def toFun (x : R_195) : R' :=
  Triangular.mk (Triangular.mk (Triangular.mk (πa x) (πu x) (sb x)) (πz x) (P.mk (sd x) (sv x)))
    (πw x) (Zc.mk (sc x))

/-- Reading `R'` back as `R_195`. -/
def invFun (y : R') : R_195 :=
  e195 y.fst.1.fst.1.fst.1 y.fst.1.fst.1.snd.val y.snd.val.val y.fst.1.snd.val.d
    y.fst.1.fst.1.fst.2 y.fst.1.snd.val.v y.fst.2 y.fst.1.fst.2

open R_195 in
theorem toFun_e195 (a b c d u v w z : _) :
    toFun (e195 a b c d u v w z) = Triangular.mk (Triangular.mk (Triangular.mk a u b) z
      (P.mk d v)) w (Zc.mk c) := by
  simp [toFun]

theorem invFun_mk (a b c d u v w z : _) :
    invFun (Triangular.mk (Triangular.mk (Triangular.mk a u b) z (P.mk d v)) w (Zc.mk c)) =
      e195 a b c d u v w z := by
  simp [invFun]

/-- **`R_195 ≅ [[[[ℤ, 𝔽₂], [0, 𝔽₂]], 𝔽₂²], [0, 𝔽₂]], ℤ], [0, ℤ]]`.** -/
noncomputable def equiv : R_195 ≃+* R' where
  toFun := toFun
  invFun := invFun
  left_inv x := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    rw [toFun_e195, invFun_mk]
  right_inv y := by
    rw [← Triangular.mk_fst_snd y, ← Triangular.mk_fst_snd y.fst.1,
      ← Triangular.mk_fst_snd y.fst.1.fst.1]
    generalize y.fst.1.fst.1.fst.1 = a, y.fst.1.fst.1.fst.2 = u, y.fst.1.fst.1.snd.val = b,
      y.fst.1.fst.2 = z, y.fst.1.snd.val = dv, y.fst.2 = w, y.snd.val = c
    rw [← P.mk_d_v dv, ← Zc.mk_val c, invFun_mk, toFun_e195]
  map_mul' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, toFun_e195, toFun_e195, toFun_e195, Triangular.mk_mul_mk,
      Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff,
      Triangular.mk_eq_mk_iff, Triangular.mk_eq_mk_iff]
    refine ⟨⟨⟨rfl, rfl, by rw [zsmul_eq_mul]; rfl⟩, rfl, ?_⟩, rfl, ?_⟩
    · rw [smul_def]
      refine Prod.ext ?_ ?_
      · change _ = (actFun _ _).1 + (d * z')
        simp [actFun, P.mk]
      · change _ = (actFun _ _).2 + (v * z')
        simp [actFun, P.mk]
    · change a * c' + c * w' =
        cornerA (Triangular.mk (Triangular.mk a u b) z (P.mk d v)) * c' + c * w'
      simp [cornerA]
  map_add' x y := by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_add, toFun_e195, toFun_e195, toFun_e195, Triangular.mk_add_mk,
      Triangular.mk_add_mk, Triangular.mk_add_mk]
    rfl

/-! ### `l.gl.dim ≤ 2` -/

open CategoryTheory

theorem hZ (X : ModuleCat.{0} ℤ) : HasProjectiveDimensionLT X 2 := by
  have h : ∀ I : Ideal ℤ, Module.Projective ℤ I :=
    fun I => projective_ideal_of_isPrincipalIdealRing I
  exact (globalDimension_le_iff ℤ 1).mp (by simpa using (globalDimension_le_one_iff ℤ).mpr h) X

theorem hZ3 (X : ModuleCat.{0} ℤ) : HasProjectiveDimensionLT X 3 :=
  haveI := hZ X; hasProjectiveDimensionLT_of_ge _ 2 3 (by norm_num)

/-- Over a division ring `B`, `N β = N` for `β ≠ 0`. -/
theorem rangeR_eq_top {A B N : Type} [Ring A] [DivisionRing B] [AddCommGroup N] [Module A N]
    [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] {β : B} (hβ : β ≠ 0) :
    TriGlDim.rangeR A B N β = ⊤ := by
  refine eq_top_iff.mpr fun n _ => ⟨(MulOpposite.op β⁻¹ : Bᵐᵒᵖ) • n, ?_⟩
  rw [smul_smul, ← MulOpposite.op_mul, inv_mul_cancel₀ hβ, MulOpposite.op_one, one_smul]

theorem hasPDLT_quot_top {A B N : Type} [Ring A] [DivisionRing B] [AddCommGroup N] [Module A N]
    [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] {β : B} (hβ : β ≠ 0) (k : ℕ) :
    HasProjectiveDimensionLT
      (ModuleCat.of A (TriBimod A B N ⧸ TriGlDim.rangeR A B N β)) k := by
  have h0 : HasProjectiveDimensionLT
      (ModuleCat.of A (TriBimod A B N ⧸ TriGlDim.rangeR A B N β)) 0 := by
    rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton]
    rw [rangeR_eq_top hβ]
    infer_instance
  exact hasProjectiveDimensionLT_of_ge _ 0 k (by omega)

/-- `l.gl.dim A₂ ≤ 2`. -/
theorem hA2 (X : ModuleCat.{0} A2) : HasProjectiveDimensionLT X 3 := by
  have h : globalDimension.{0} A2 ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) :=
    TriGlDim.globalDimension_le_of_principal (A := ℤ) (B := ZMod 2) (N := ZMod 2) 1 hZ3
      (fun β => hZ _) (fun Y => IsPrincipalIdealRing.principal Y)
      (fun β hβ b hb => (mul_eq_zero.mp hb).resolve_right hβ)
      (fun β hβ n hn => (mul_eq_zero.mp (show TriBimod.val n * β = 0 from hn)).resolve_right hβ)
  exact (globalDimension_le_iff A2 2).mp h X

/-- `P ≅ A₂ e₂₂`, so `P` is a projective `A₂`-module. -/
noncomputable def colTwoEquiv : TriGlDim.colTwo ℤ (ZMod 2) (ZMod 2) ≃ₗ[A2] P where
  toFun x := P.mk x.val.snd.val x.val.fst.2
  invFun p := ⟨Triangular.mk 0 p.v p.d, by
    change (Triangular.mk (0 : ℤ) p.v p.d : A2).fst.1 = 0
    simp⟩
  map_add' x y := by
    change P.mk (x.val + y.val).snd.val (x.val + y.val).fst.2 = P.mk _ _ + P.mk _ _
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, TriBimod.val_add, Prod.snd_add]
    rfl
  map_smul' t x := by
    have hx : x.val.fst.1 = 0 := x.property
    change P.mk (t * x.val).snd.val (t * x.val).fst.2 = actFun t (P.mk x.val.snd.val x.val.fst.2)
    rw [Triangular.snd_mul, Triangular.fst_mul, TriBimod.val_add, Prod.snd_mul]
    refine Prod.ext ?_ ?_
    · change t.fst.1 • x.val.snd.val + t.snd.val * x.val.fst.2 =
        (t.fst.1 : ZMod 2) * x.val.snd.val + t.snd.val * x.val.fst.2
      rw [zsmul_eq_mul]
    · rfl
  left_inv x := by
    have hx : x.val.fst.1 = 0 := x.property
    refine Subtype.ext ?_
    change Triangular.mk 0 x.val.fst.2 x.val.snd.val = x.val
    rw [← hx]
    exact Triangular.mk_fst_snd _
  right_inv p := by
    change P.mk (Triangular.mk (0 : ℤ) p.v p.d : A2).snd.val
      (Triangular.mk (0 : ℤ) p.v p.d : A2).fst.2 = p
    simp only [Triangular.snd_mk, Triangular.fst_mk, TriBimod.val_of]
    rfl

/-- `l.gl.dim A' ≤ 2`. -/
theorem hA3 (X : ModuleCat.{0} A3) : HasProjectiveDimensionLT X 3 := by
  have hQ : ∀ β : ZMod 2, HasProjectiveDimensionLT
      (ModuleCat.of A2 (TriBimod A2 (ZMod 2) P ⧸ TriGlDim.rangeR A2 (ZMod 2) P β)) 2 := by
    intro β
    by_cases hβ : β = 0
    · subst hβ
      have hbot : TriGlDim.rangeR A2 (ZMod 2) P 0 = ⊥ := by
        refine eq_bot_iff.mpr ?_
        rintro _ ⟨m, rfl⟩
        rw [MulOpposite.op_zero, zero_smul]
        exact Submodule.zero_mem _
      let e : TriGlDim.colTwo ℤ (ZMod 2) (ZMod 2) ≃ₗ[A2]
          (TriBimod A2 (ZMod 2) P ⧸ TriGlDim.rangeR A2 (ZMod 2) P 0) :=
        colTwoEquiv.trans ((Submodule.quotEquivOfEqBot _ hbot).symm.trans
          (LinearEquiv.refl A2 _))
      have : Module.Projective A2 (TriGlDim.colTwo ℤ (ZMod 2) (ZMod 2)) :=
        TriGlDim.projective_colTwo
      have hp : Module.Projective A2
          (TriBimod A2 (ZMod 2) P ⧸ TriGlDim.rangeR A2 (ZMod 2) P 0) :=
        Module.Projective.of_equiv e
      have : Projective (ModuleCat.of A2
          (TriBimod A2 (ZMod 2) P ⧸ TriGlDim.rangeR A2 (ZMod 2) P 0)) :=
        (IsProjective.iff_projective (R := A2) _).mp hp
      exact hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
    · exact hasPDLT_quot_top hβ 2
  have h : globalDimension.{0} A3 ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) :=
    TriGlDim.globalDimension_le_of_principal (A := A2) (B := ZMod 2) (N := P) 1 hA2
      hQ (fun Y => IsPrincipalIdealRing.principal Y)
      (fun β hβ b hb => (mul_eq_zero.mp hb).resolve_right hβ)
      (fun β hβ n hn => by
        have : ((show ZMod 2 × ZMod 2 from n).1 * β, (show ZMod 2 × ZMod 2 from n).2 * β) =
            ((0 : ZMod 2), (0 : ZMod 2)) := hn
        rw [Prod.mk.injEq] at this
        exact Prod.ext ((mul_eq_zero.mp this.1).resolve_right hβ)
          ((mul_eq_zero.mp this.2).resolve_right hβ))
  exact (globalDimension_le_iff A3 2).mp h X

/-- `ℤ/β`, pulled back to `A'` along the corner `a`, has `pd ≤ 1` (Chase, twice). -/
theorem hQ3 (β : ℤ) : HasProjectiveDimensionLT
    (ModuleCat.of A3 (TriBimod A3 ℤ Zc ⧸ TriGlDim.rangeR A3 ℤ Zc β)) 2 := by
  let Q := TriBimod A3 ℤ Zc ⧸ TriGlDim.rangeR A3 ℤ Zc β
  let X : ModuleCat.{0} ℤ := ModuleCat.of ℤ Q
  have h1 : HasProjectiveDimensionLT
      ((ModuleCat.restrictScalars (TriGlDim.piA ℤ (ZMod 2) (ZMod 2))).obj X) 2 :=
    hasProjectiveDimensionLT_restrictScalars_of_surjective TriGlDim.projective_restrictScalars_piA
      2 X (hZ X)
  have h2 : HasProjectiveDimensionLT ((ModuleCat.restrictScalars (TriGlDim.piA A2 (ZMod 2) P)).obj
      ((ModuleCat.restrictScalars (TriGlDim.piA ℤ (ZMod 2) (ZMod 2))).obj X)) 2 :=
    hasProjectiveDimensionLT_restrictScalars_of_surjective TriGlDim.projective_restrictScalars_piA
      2 _ h1
  let e : ((ModuleCat.restrictScalars (TriGlDim.piA A2 (ZMod 2) P)).obj
      ((ModuleCat.restrictScalars (TriGlDim.piA ℤ (ZMod 2) (ZMod 2))).obj X)) ≅
      ModuleCat.of A3 Q :=
    LinearEquiv.toModuleIso (show ((ModuleCat.restrictScalars (TriGlDim.piA A2 (ZMod 2) P)).obj
      ((ModuleCat.restrictScalars (TriGlDim.piA ℤ (ZMod 2) (ZMod 2))).obj X)) ≃ₗ[A3] Q from
      { toFun := fun q => (show Q from q)
        invFun := fun q => q
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r q => by
          obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ (show Q from q)
          change Submodule.Quotient.mk (cornerA r • n) =
            (cornerA r) • (Submodule.Quotient.mk n : Q)
          exact map_zsmul (TriGlDim.rangeR A3 ℤ Zc β).mkQ (cornerA r) n })
  exact hasProjectiveDimensionLT_of_iso e 2

/-- **`l.gl.dim R' ≤ 2`.** -/
theorem globalDimension_R'_le : globalDimension.{0} R' ≤ 2 := by
  have h : globalDimension.{0} R' ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) :=
    TriGlDim.globalDimension_le_of_principal (A := A3) (B := ℤ) (N := Zc) 1 hA3
      hQ3 (fun Y => IsPrincipalIdealRing.principal Y)
      (fun β hβ b hb => (mul_eq_zero.mp hb).resolve_right hβ)
      (fun β hβ n hn => (mul_eq_zero.mp (show (show ℤ from TriBimod.val n) * β = 0 from hn)
        ).resolve_right hβ)
  simpa using h

end R_195

end DartLean
