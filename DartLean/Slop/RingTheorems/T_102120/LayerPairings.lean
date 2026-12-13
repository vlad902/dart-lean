module

public import DartLean.Slop.Modules.SimpleModuleSurjectiveScalars
public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.RingTheorems.T_102120.BasicStructure
public import TauCeti.RingTheory.Idempotents.Jacobson

@[expose] public section

/-! # Radical layers, pairings and cutters

Multiplication pairings on radical layers with their reciprocal annihilator
ideals, the matched socle lines of a basic semilocal dual ring, and the cutters
whose represented functionals control the radical and reciprocal layers.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102120/LayerPairings.lean)

section

/-! # Multiplication pairings on radical layers

For an interval of left ideals, the reciprocal interval of right annihilators pairs
with the layer by multiplication. Left duality makes the pairings represent kernels
of simple-image maps. Equality of the two annihilators of a radical power makes this
construction applicable to the two consecutive pairings in the radical argument.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite _root_.NCAdicCompletion

variable {R : Type*} [Ring R]

/-- View the interval from the intersection with `K` to `I) as a quotient module. -/
abbrev IdealLayer {A : Type*} [Ring A] (I K : Ideal A) :=
  I ⧸ Submodule.comap I.subtype K

/-- A right multiplier vanishing on `K` induces a left-linear functional on the layer. -/
def layerFunctional (I K : Ideal R) (y : rAnnOp K) :
    IdealLayer I K →ₗ[R] R :=
  (Submodule.comap I.subtype K).liftQ ((LinearMap.mulRight R y.val.unop).comp I.subtype)
    fun x hx => LinearMap.mem_ker.mpr (y.property x hx)

@[simp] theorem layerFunctional_mk (I K : Ideal R) (y : rAnnOp K) (x : I) :
    layerFunctional I K y (Submodule.Quotient.mk x) = (x : R) * y.val.unop := rfl

/-- Right multipliers induce a right-linear map into the space of left functionals. -/
def layerFunctionalMap (I K : Ideal R) :
    rAnnOp K →ₗ[Rᵐᵒᵖ] (IdealLayer I K →ₗ[R] R) where
  toFun := layerFunctional I K
  map_add' x y := by
    ext z
    change (z : R) * (x.val.unop + y.val.unop) = z.val * x.val.unop + z.val * y.val.unop
    exact mul_add _ _ _
  map_smul' a y := by
    ext z
    change (z : R) * (y.val.unop * a.unop) = (z.val * y.val.unop) * a.unop
    exact (mul_assoc _ _ _).symm

@[simp] theorem layerFunctionalMap_ker (I K : Ideal R) :
    (layerFunctionalMap I K).ker = Submodule.comap (rAnnOp K).subtype (rAnnOp I) := by
  ext y
  rw [LinearMap.mem_ker]
  change layerFunctional I K y = 0 ↔ (y : Rᵐᵒᵖ) ∈ rAnnOp I
  constructor
  · intro h x hx
    exact LinearMap.congr_fun h (Submodule.Quotient.mk ⟨x, hx⟩)
  · intro h
    ext z
    exact h z z.property

/-- The reciprocal annihilator layer embeds by right multipliers in the full left
functional space. -/
def layerMultiplication (I K : Ideal R) :
    IdealLayer (rAnnOp K) (rAnnOp I) →ₗ[Rᵐᵒᵖ] (IdealLayer I K →ₗ[R] R) :=
  (Submodule.comap (rAnnOp K).subtype (rAnnOp I)).liftQ (layerFunctionalMap I K)
    ((layerFunctionalMap_ker I K).ge)

@[simp] theorem layerMultiplication_mk (I K : Ideal R) (y : rAnnOp K) :
    layerMultiplication I K (Submodule.Quotient.mk y) = layerFunctional I K y := rfl

theorem layerMultiplication_injective (I K : Ideal R) :
    Function.Injective (layerMultiplication I K) := by
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy => ?_)
  obtain ⟨y, rfl⟩ := (Submodule.comap (rAnnOp K).subtype (rAnnOp I)).mkQ_surjective y
  have h : y ∈ (layerFunctionalMap I K).ker := hy
  rw [layerFunctionalMap_ker] at h
  exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr h)

/-- Every simple-image functional on a layer has the kernel of a right multiplier.
The statement retains the kernel, since a left dual ring need not realize prescribed
values of a functional by multiplication. -/
theorem exists_layerFunctional_ker_eq (hd : P_91.left R) {I K : Ideal R} (hKI : K ≤ I)
    {N : Type*} [AddCommGroup N] [Module R N] [IsSimpleModule R N]
    (f : IdealLayer I K →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ y : rAnnOp K, (layerFunctional I K y).ker = f.ker := by
  let q := (Submodule.comap I.subtype K).mkQ
  let B : Ideal R := (f.comp q).ker.map I.subtype
  let : Nontrivial N := IsSimpleModule.nontrivial R N
  obtain ⟨w, hw⟩ := exists_ne (0 : N)
  obtain ⟨z, hz⟩ := hf w
  obtain ⟨x, rfl⟩ := (Submodule.comap I.subtype K).mkQ_surjective z
  have hx : x.val ∉ B := by
    rintro ⟨x', hx', hx'x⟩
    have he : x' = x := Subtype.ext hx'x
    subst x'
    exact hw (hz.symm.trans (LinearMap.mem_ker.mp hx'))
  have hsep : x.val ∉ lAnnOp (rAnnOp B) := fun h =>
    hx (lAnnOp_rAnnOp hd B ▸ h)
  change ¬ ∀ y ∈ rAnnOp B, x.val * y.unop = 0 at hsep
  push Not at hsep
  obtain ⟨y, hy, hxy⟩ := hsep
  have hKB : K ≤ B := by
    intro k hk
    refine ⟨⟨k, hKI hk⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    change f (q ⟨k, hKI hk⟩) = 0
    have hq : q ⟨k, hKI hk⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hk
    rw [hq, map_zero]
  let a : rAnnOp K := ⟨y, rAnnOp_antitone hKB hy⟩
  let g := layerFunctional I K a
  have hle : f.ker ≤ g.ker := by
    intro z hz
    obtain ⟨w, rfl⟩ := (Submodule.comap I.subtype K).mkQ_surjective z
    exact LinearMap.mem_ker.mpr (hy w ⟨w, hz, rfl⟩)
  have hg : g.ker ≠ ⊤ := by
    intro h
    have hh : q x ∈ g.ker := h ▸ Submodule.mem_top
    exact hxy (LinearMap.mem_ker.mp hh)
  exact ⟨a, ((LinearMap.isCoatom_ker_of_surjective hf).le_iff.mp hle).resolve_left hg⟩

/-- Both sides of the common annihilator filtration are lowered by the radical. -/
theorem jacobson_mul_layerAnn_le (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    Ring.jacobson R * layerAnn R (n + 1) ≤ layerAnn R n := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [layerAnn_eq_rightAnnihilator hd h24 hK] at hb ⊢
  intro x hx
  rw [← mul_assoc]
  apply hb
  rw [Submodule.pow_succ]
  exact Ideal.mul_mem_mul hx ha

theorem rAnnOp_radicalPower_eq_opLayerAnn (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    rAnnOp (Ring.jacobson R ^ n) = NCAdicCompletion.opIdeal' (layerAnn R n) := by
  ext x
  rw [NCAdicCompletion.mem_opIdeal', layerAnn_eq_rightAnnihilator hd h24 hK]
  rfl

/-- The first multiplication pairing takes values in the common socle. -/
theorem radicalPower_mul_layerAnn_le_first (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    Ring.jacobson R ^ n * layerAnn R (n + 1) ≤ layerAnn R 1 := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [mem_layerAnn, Submodule.pow_one]
  intro j hj
  rw [mul_assoc]
  have hbj := layerAnn_mul_jacobson_le n (Ideal.mul_mem_mul hb hj)
  rw [layerAnn_eq_rightAnnihilator hd h24 hK] at hbj
  exact hbj a ha

/-- The second multiplication pairing takes values in the same common socle. -/
theorem layerAnn_mul_radicalPower_le_first (n : ℕ) :
    layerAnn R (n + 1) * Ring.jacobson R ^ n ≤ layerAnn R 1 := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  rw [mem_layerAnn, Submodule.pow_one]
  intro j hj
  rw [mul_assoc]
  apply mem_layerAnn.mp ha
  rw [Submodule.pow_succ]
  exact Ideal.mul_mem_mul hb hj

/-- Functionals from the first pairing land in the common socle. -/
theorem radicalLayerMultiplication_mem_first (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ)
    (y : IdealLayer (rAnnOp (Ring.jacobson R ^ (n + 1))) (rAnnOp (Ring.jacobson R ^ n)))
    (x : IdealLayer (Ring.jacobson R ^ n) (Ring.jacobson R ^ (n + 1))) :
    layerMultiplication _ _ y x ∈ layerAnn R 1 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  change x.val * y.val.unop ∈ layerAnn R 1
  apply radicalPower_mul_layerAnn_le_first hd h24 hK n
  exact Ideal.mul_mem_mul x.property (NCAdicCompletion.mem_opIdeal'.mp (rAnnOp_radicalPower_eq_opLayerAnn
    hd h24 hK (n + 1) ▸ y.property))

/-- Under the double annihilator identity at depth `n`, the second pairing also
takes values in the common socle. -/
theorem annihilatorLayerMultiplication_mem_first {n : ℕ}
    (hann : rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n))
    (y : IdealLayer (rAnnOp (layerAnn R n)) (rAnnOp (layerAnn R (n + 1))))
    (x : IdealLayer (layerAnn R (n + 1)) (layerAnn R n)) :
    layerMultiplication _ _ y x ∈ layerAnn R 1 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  change x.val * y.val.unop ∈ layerAnn R 1
  apply layerAnn_mul_radicalPower_le_first n
  exact Ideal.mul_mem_mul x.property (NCAdicCompletion.mem_opIdeal'.mp (hann ▸ y.property))

section TwoSidedLayers

variable (I K : TwoSidedIdeal R)

/-- Right multiplication on an ideal quotient preserves the left-module structure. -/
def rightMulLayer (r : R) : Module.End R (IdealLayer I.asIdeal K.asIdeal) :=
  (Submodule.comap I.asIdeal.subtype K.asIdeal).liftQ
    ((Submodule.comap I.asIdeal.subtype K.asIdeal).mkQ.comp
      (((LinearMap.mulRight R r).comp I.asIdeal.subtype).codRestrict I.asIdeal fun x =>
        I.asIdeal.mul_mem_right r x.property))
    fun _x hx => LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      (K.asIdeal.mul_mem_right r hx))

/-- A left submodule of an ideal quotient is a bimodule if all right multipliers
preserve it. -/
def RightStableLayer (U : Submodule R (IdealLayer I.asIdeal K.asIdeal)) : Prop :=
  ∀ r x, x ∈ U → rightMulLayer I K r x ∈ U

/-- An ideal between the two terms induces a right-stable submodule of the quotient. -/
def idealLayerImage (T : TwoSidedIdeal R) :
    Submodule R (IdealLayer I.asIdeal K.asIdeal) :=
  (Submodule.comap I.asIdeal.subtype T.asIdeal).map
    (Submodule.comap I.asIdeal.subtype K.asIdeal).mkQ

theorem idealLayerImage_monotone : Monotone (idealLayerImage I K) := by
  intro T T' h
  exact Submodule.map_mono (Submodule.comap_mono (TwoSidedIdeal.asIdeal.monotone h))

theorem rightStableLayer_idealLayerImage (T : TwoSidedIdeal R) :
    RightStableLayer I K (idealLayerImage I K T) := by
  intro r _ hx
  obtain ⟨x, hxT, rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨⟨x.val * r, I.asIdeal.mul_mem_right r x.property⟩,
    T.asIdeal.mul_mem_right r hxT, rfl⟩

/-- Images in the quotient reflect equality for the ideals in the interval. -/
theorem idealLayerImage_injective_on :
    Set.InjOn (idealLayerImage I K) (Set.Icc K I) := by
  intro X hx Y hy hXY
  let q := (Submodule.comap I.asIdeal.subtype K.asIdeal).mkQ
  have hcomap (T : TwoSidedIdeal R) (hT : K ≤ T) :
      Submodule.comap q (idealLayerImage I K T) = Submodule.comap I.asIdeal.subtype T.asIdeal := by
    change Submodule.comap q (Submodule.map q _) = _
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr]
    exact Submodule.comap_mono (TwoSidedIdeal.asIdeal.monotone hT)
  have he := congrArg (Submodule.comap q) hXY
  rw [hcomap X hx.1, hcomap Y hy.1] at he
  ext x
  constructor
  · intro hxX
    have hxI : x ∈ I := hx.2 hxX
    exact (SetLike.ext_iff.mp he ⟨x, TwoSidedIdeal.mem_asIdeal.mpr hxI⟩).mp hxX
  · intro hxY
    have hxI : x ∈ I := hy.2 hxY
    exact (SetLike.ext_iff.mp he ⟨x, TwoSidedIdeal.mem_asIdeal.mpr hxI⟩).mpr hxY

/-- ACC on right-stable quotient submodules gives ACC on the original ideal interval. -/
theorem intervalACC_of_rightStableLayers
    (hacc : ∀ (f : ℕ → Submodule R (IdealLayer I.asIdeal K.asIdeal)),
      Monotone f → (∀ n, RightStableLayer I K (f n)) → ∃ m, ∀ n ≥ m, f n = f m) :
    IntervalACC K I := by
  intro f hf hlo hhi
  obtain ⟨m, hm⟩ := hacc (idealLayerImage I K ∘ f)
    ((idealLayerImage_monotone I K).comp hf) (fun n => rightStableLayer_idealLayerImage I K (f n))
  exact ⟨m, fun n hn => idealLayerImage_injective_on I K
    ⟨hlo n, hhi n⟩ ⟨hlo m, hhi m⟩ (hm n hn)⟩

/-- Right multiplication gives the opposite ring's action on a layer. -/
def rightMulLayerHom : Rᵐᵒᵖ →+* Module.End R (IdealLayer I.asIdeal K.asIdeal) where
  toFun r := rightMulLayer I K r.unop
  map_zero' := by
    ext x
    change Submodule.Quotient.mk (⟨x.val * 0, _⟩ : I.asIdeal) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by change x.val * 0 ∈ K.asIdeal; simp)
  map_one' := by
    ext x
    change Submodule.Quotient.mk (⟨x.val * 1, _⟩ : I.asIdeal) = Submodule.Quotient.mk x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_one _))
  map_add' r s := by
    ext x
    let q := (Submodule.comap I.asIdeal.subtype K.asIdeal).mkQ
    change q ⟨x.val * (r.unop + s.unop), _⟩ =
      q ⟨x.val * r.unop, _⟩ + q ⟨x.val * s.unop, _⟩
    rw [← map_add]
    exact congrArg q (Subtype.ext (mul_add _ _ _))
  map_mul' r s := by
    ext x
    change Submodule.Quotient.mk (⟨x.val * (s.unop * r.unop), _⟩ : I.asIdeal) =
      Submodule.Quotient.mk (⟨(x.val * s.unop) * r.unop, _⟩ : I.asIdeal)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_assoc _ _ _).symm)

/-- Right scalar action on a two-sided ideal quotient. -/
abbrev rightLayerModule : Module Rᵐᵒᵖ (IdealLayer I.asIdeal K.asIdeal) :=
  Module.compHom _ (rightMulLayerHom I K)

/-- The left and right scalar actions on a two-sided ideal quotient commute. -/
theorem rightLayer_smulCommClass :
    letI := rightLayerModule I K
    SMulCommClass R Rᵐᵒᵖ (IdealLayer I.asIdeal K.asIdeal) :=
  letI := rightLayerModule I K
  ⟨fun r s x => ((rightMulLayerHom I K) s).map_smul r x |>.symm⟩

/-- If multiplication by an ideal lowers a layer on the left, its left action on
the layer factors through that ideal's quotient ring. -/
theorem idealLayer_torsion_left (J : TwoSidedIdeal R) (h : J.asIdeal * I.asIdeal ≤ K.asIdeal) :
    Module.IsTorsionBySet R (IdealLayer I.asIdeal K.asIdeal) J.asIdeal := by
  intro x r
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  change Submodule.Quotient.mk (⟨r.val * x.val, _⟩ : I.asIdeal) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h (Ideal.mul_mem_mul r.property x.property))

/-- The analogous right action factors through the opposite quotient ring. -/
theorem idealLayer_torsion_right (J : TwoSidedIdeal R) (h : I.asIdeal * J.asIdeal ≤ K.asIdeal) :
    letI := rightLayerModule I K
    Module.IsTorsionBySet Rᵐᵒᵖ (IdealLayer I.asIdeal K.asIdeal) (NCAdicCompletion.opIdeal' J.asIdeal) := by
  let : Module Rᵐᵒᵖ (IdealLayer I.asIdeal K.asIdeal) := rightLayerModule I K
  intro x r
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  change Submodule.Quotient.mk (⟨x.val * r.val.unop, _⟩ : I.asIdeal) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (h (Ideal.mul_mem_mul x.property (NCAdicCompletion.mem_opIdeal'.mp r.property)))

end TwoSidedLayers

/-- The left action on a radical power layer descends to the semisimple top. -/
theorem radicalLayer_torsion_left (n : ℕ) :
    Module.IsTorsionBySet R
      (IdealLayer (radicalPower R n).asIdeal (radicalPower R (n + 1)).asIdeal)
      (Ring.jacobson R) := by
  let J := asTwoSided (Ring.jacobson R)
  have he : J.asIdeal = Ring.jacobson R := asTwoSided_asIdeal _
  rw [← he]
  apply idealLayer_torsion_left
  dsimp [radicalPower, J]
  rw [asTwoSided_asIdeal, asTwoSided_asIdeal, asTwoSided_asIdeal, ← Ideal.IsTwoSided.pow_succ]

/-- The right action on a radical power layer descends to the opposite of the
semisimple top. -/
theorem radicalLayer_torsion_right (n : ℕ) :
    letI := rightLayerModule (radicalPower R n) (radicalPower R (n + 1))
    Module.IsTorsionBySet Rᵐᵒᵖ
      (IdealLayer (radicalPower R n).asIdeal (radicalPower R (n + 1)).asIdeal)
      (Ring.jacobson Rᵐᵒᵖ) := by
  let : Module Rᵐᵒᵖ (IdealLayer (radicalPower R n).asIdeal (radicalPower R (n + 1)).asIdeal) :=
    rightLayerModule (radicalPower R n) (radicalPower R (n + 1))
  have h : Module.IsTorsionBySet Rᵐᵒᵖ
      (IdealLayer (radicalPower R n).asIdeal (radicalPower R (n + 1)).asIdeal)
      (NCAdicCompletion.opIdeal' (asTwoSided (Ring.jacobson R)).asIdeal) :=
    idealLayer_torsion_right (radicalPower R n) (radicalPower R (n + 1))
      (asTwoSided (Ring.jacobson R)) (by simp [radicalPower, Submodule.pow_succ])
  intro x r
  exact h (x := x) (a := ⟨r, NCAdicCompletion.mem_opIdeal'.mpr (by
    rw [asTwoSided_asIdeal]
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp
      (show op r.val.unop ∈ Ring.jacobson (Rᵐᵒᵖ) by simp))⟩)

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/LayerBlockBridge.lean)

section

/-! # The descended multiplication pairings

A layer of two-sided ideals pairs with the reciprocal layer of right
annihilators. When the actions are killed by the radical and multiplication
takes values in the common socle, the pairing descends to the semisimple top.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite _root_.NCAdicCompletion

universe u

variable {R : Type u} [Ring R]

/-- View the right annihilator of a two-sided ideal as a two-sided ideal. -/
def reciprocal (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  asTwoSided (rightAnnihilatorIdeal I.asIdeal)

@[simp] theorem mem_reciprocal {I : TwoSidedIdeal R} {x : R} :
    x ∈ (reciprocal I).asIdeal ↔ ∀ z ∈ I.asIdeal, z * x = 0 := by
  rw [reciprocal, asTwoSided_asIdeal, mem_rightAnnihilatorIdeal]

variable (I K : TwoSidedIdeal R)

abbrev regularLayer := IdealLayer I.asIdeal K.asIdeal

abbrev reciprocalLayer := regularLayer (reciprocal K) (reciprocal I)

/-- Multiplication written with both quotient layers in the original ring. -/
def layerPair : reciprocalLayer I K →+ (regularLayer I K →ₗ[R] R) := by
  let f : (reciprocal K).asIdeal →+ (regularLayer I K →ₗ[R] R) :=
    { toFun := fun y => layerFunctional _ _ ⟨op y.val, (mem_reciprocal.mp y.property)⟩
      map_zero' := by
        ext x
        change x.val * 0 = 0
        simp
      map_add' y z := by
        ext x
        exact mul_add x.val y.val z.val }
  let Q := Submodule.comap (reciprocal K).asIdeal.subtype (reciprocal I).asIdeal
  exact QuotientAddGroup.lift Q.toAddSubgroup f <| by
    intro y hy
    ext x
    exact (mem_reciprocal.mp hy) x.val x.property

@[simp] theorem layerPair_mk (x : I.asIdeal) (y : (reciprocal K).asIdeal) :
    layerPair I K (Submodule.Quotient.mk y) (Submodule.Quotient.mk x) = x.val * y.val := rfl

theorem layerPair_injective : Function.Injective (layerPair I K) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).1
  apply le_antisymm ?_ bot_le
  intro y hy
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  have he : layerPair I K (Submodule.Quotient.mk y) = 0 := hy
  apply AddSubgroup.mem_bot.2
  apply (Submodule.Quotient.mk_eq_zero _).2
  apply mem_reciprocal.mpr
  intro x hx
  exact DFunLike.congr_fun he (Submodule.Quotient.mk ⟨x, hx⟩)

theorem layerPair_balanced (r : R) (y : reciprocalLayer I K) (x : regularLayer I K) :
    layerPair I K (r • y) x = layerPair I K y (rightMulLayer I K r x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  exact (mul_assoc _ _ _).symm

theorem layerPair_rightMul (r : R) (y : reciprocalLayer I K) (x : regularLayer I K) :
    layerPair I K (rightMulLayer (reciprocal K) (reciprocal I) r y) x =
      layerPair I K y x * r := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  exact (mul_assoc _ _ _).symm

/-- Left duality realizes the kernel of every simple-image map by the reciprocal layer. -/
theorem exists_layerPair_ker (h : P_91.left R) (hKI : K ≤ I)
    {N : Type u} [AddCommGroup N] [Module R N] [IsSimpleModule R N]
    (f : regularLayer I K →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ y, (layerPair I K y).ker = f.ker := by
  obtain ⟨a, ha⟩ := exists_layerFunctional_ker_eq h (TwoSidedIdeal.asIdeal.monotone hKI) f hf
  let y : (reciprocal K).asIdeal := ⟨unop a.val, mem_reciprocal.mpr a.property⟩
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  exact ha

/-- The reciprocal of a radical power is the common annihilator at that depth. -/
theorem reciprocal_radicalPower (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    reciprocal (radicalPower R n) = asTwoSided (layerAnn R n) := by
  ext x
  change x ∈ (reciprocal (radicalPower R n)).asIdeal ↔ x ∈ (asTwoSided (layerAnn R n)).asIdeal
  rw [asTwoSided_asIdeal, layerAnn_eq_rightAnnihilator hd h24 hK,
    mem_rightAnnihilatorIdeal, mem_reciprocal]
  simp [radicalPower]

/-- At a depth where the double annihilator identity holds, the reciprocal of
the common annihilator is the corresponding radical power. -/
theorem reciprocal_layerAnn {n : ℕ}
    (hann : rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n)) :
    reciprocal (asTwoSided (layerAnn R n)) = radicalPower R n := by
  ext x
  change x ∈ (reciprocal (asTwoSided (layerAnn R n))).asIdeal ↔ x ∈ radicalPower R n
  rw [mem_radicalPower, mem_reciprocal, asTwoSided_asIdeal]
  change op x ∈ rAnnOp (layerAnn R n) ↔ _
  rw [hann, NCAdicCompletion.mem_opIdeal', unop_op]

/-- The first reciprocal pairing takes values in the common socle. -/
theorem radicalPair_mem_socle (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) (y : reciprocalLayer (radicalPower R n) (radicalPower R (n + 1)))
    (x : regularLayer (radicalPower R n) (radicalPower R (n + 1))) :
    layerPair _ _ y x ∈ layerAnn R 1 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  change x.val * y.val ∈ layerAnn R 1
  apply radicalPower_mul_layerAnn_le_first hd h24 hK n
  rcases y with ⟨y, hy⟩
  rw [reciprocal_radicalPower hd h24 hK, asTwoSided_asIdeal] at hy
  exact Ideal.mul_mem_mul (mem_radicalPower.mp x.property) hy

/-- The next reciprocal pairing takes values in the same common socle. -/
theorem annihilatorPair_mem_socle {n : ℕ}
    (hann : rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n))
    (y : reciprocalLayer (asTwoSided (layerAnn R (n + 1))) (asTwoSided (layerAnn R n)))
    (x : regularLayer (asTwoSided (layerAnn R (n + 1))) (asTwoSided (layerAnn R n))) :
    layerPair _ _ y x ∈ layerAnn R 1 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  change x.val * y.val ∈ layerAnn R 1
  apply layerAnn_mul_radicalPower_le_first n
  rcases y with ⟨y, hy⟩
  rw [reciprocal_layerAnn hann, radicalPower, asTwoSided_asIdeal] at hy
  exact Ideal.mul_mem_mul (by simpa using x.property) hy

section TargetIdeal

variable (S : Ideal R) [S.IsTwoSided]

/-- Right multiplication by an opposite scalar preserves a two-sided ideal. -/
def rightIdealHom : Rᵐᵒᵖ →+* Module.End R ↥S where
  toFun r := (((LinearMap.mulRight R r.unop).comp S.subtype).codRestrict S
    fun x => S.mul_mem_right r.unop x.property)
  map_zero' := by ext x; exact mul_zero x.val
  map_one' := by ext x; exact mul_one x.val
  map_add' r s := by ext x; exact mul_add x.val r.unop s.unop
  map_mul' r s := by ext x; exact (mul_assoc x.val s.unop r.unop).symm

/-- The right scalar action on a two-sided ideal. -/
abbrev rightIdealModule : Module Rᵐᵒᵖ ↥S := Module.compHom _ (rightIdealHom S)

theorem rightIdeal_smulCommClass :
    letI := rightIdealModule S
    SMulCommClass R Rᵐᵒᵖ ↥S :=
  letI := rightIdealModule S
  ⟨fun r s x => ((rightIdealHom S) s).map_smul r x |>.symm⟩

/-- If the range lies in a fixed ideal, multiplication is a bimodule pairing
with that ideal as codomain. -/
def layerPairInto (hS : ∀ (y : reciprocalLayer I K) (x : regularLayer I K),
    layerPair I K y x ∈ S) :
    letI := rightLayerModule I K
    letI := rightLayerModule (reciprocal K) (reciprocal I)
    letI := rightIdealModule S
    BimodulePairing R (regularLayer I K) (reciprocalLayer I K) ↥S := by
  let : Module Rᵐᵒᵖ (regularLayer I K) := rightLayerModule I K
  let : Module Rᵐᵒᵖ (reciprocalLayer I K) := rightLayerModule (reciprocal K) (reciprocal I)
  let : Module Rᵐᵒᵖ ↥S := rightIdealModule S
  let F : reciprocalLayer I K →+ (regularLayer I K →ₗ[R] ↥S) :=
    { toFun := fun y => (layerPair I K y).codRestrict S (hS y)
      map_zero' := by
        ext x
        exact DFunLike.congr_fun (map_zero (layerPair I K)) (Submodule.Quotient.mk x)
      map_add' y z := by
        ext x
        exact DFunLike.congr_fun (map_add (layerPair I K) y z) (Submodule.Quotient.mk x) }
  exact ⟨F, fun r y x => Subtype.ext (layerPair_balanced I K r y x),
    fun r y x => Subtype.ext (layerPair_rightMul I K r.unop y x)⟩

theorem layerPairInto_injective (hS : ∀ (y : reciprocalLayer I K) (x : regularLayer I K),
    layerPair I K y x ∈ S) :
    letI := rightLayerModule I K
    letI := rightLayerModule (reciprocal K) (reciprocal I)
    letI := rightIdealModule S
    Function.Injective (layerPairInto I K S hS).map := by
  let : Module Rᵐᵒᵖ (regularLayer I K) := rightLayerModule I K
  let : Module Rᵐᵒᵖ (reciprocalLayer I K) := rightLayerModule (reciprocal K) (reciprocal I)
  let : Module Rᵐᵒᵖ ↥S := rightIdealModule S
  intro y z h
  apply layerPair_injective I K
  ext x
  exact congrArg Subtype.val (DFunLike.congr_fun h (Submodule.Quotient.mk x))

end TargetIdeal

section Descend

variable {A U V S : Type u} [Ring A]
  [AddCommGroup U] [Module R U] [Module Rᵐᵒᵖ U]
  [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V]
  [AddCommGroup S] [Module R S] [Module Rᵐᵒᵖ S]

variable (E : R ⧸ Ring.jacobson R ≃+* A)
variable (hUL : Module.IsTorsionBySet R U (Ring.jacobson R))
variable (hUR : Module.IsTorsionBySet Rᵐᵒᵖ U (Ring.jacobson Rᵐᵒᵖ))
variable (hVL : Module.IsTorsionBySet R V (Ring.jacobson R))
variable (hVR : Module.IsTorsionBySet Rᵐᵒᵖ V (Ring.jacobson Rᵐᵒᵖ))
variable (hSL : Module.IsTorsionBySet R S (Ring.jacobson R))
variable (hSR : Module.IsTorsionBySet Rᵐᵒᵖ S (Ring.jacobson Rᵐᵒᵖ))

/-- Descend all the scalar actions in a pairing at once. -/
noncomputable def BimodulePairing.top (p : BimodulePairing R U V S) :
    letI := topModule E hUL
    letI := topRightModule E hUR
    letI := topModule E hVL
    letI := topRightModule E hVR
    letI := topModule E hSL
    letI := topRightModule E hSR
    BimodulePairing A U V S := by
  let : Module A U := topModule E hUL
  let : Module Aᵐᵒᵖ U := topRightModule E hUR
  let : Module A V := topModule E hVL
  let : Module Aᵐᵒᵖ V := topRightModule E hVR
  let : Module A S := topModule E hSL
  let : Module Aᵐᵒᵖ S := topRightModule E hSR
  let F : V →+ (U →ₗ[A] S) :=
    { toFun := fun v => topLinear E hUL hSL (p.map v)
      map_zero' := by
        ext x
        exact DFunLike.congr_fun (map_zero p.map) x
      map_add' v w := by
        ext x
        exact DFunLike.congr_fun (map_add p.map v w) x }
  refine ⟨F, ?_, ?_⟩
  · intro a v x
    obtain ⟨r, rfl⟩ := topMap_surjective E a
    rw [topModule_smul E hVL, topRightModule_smul E hUR]
    exact p.balanced r v x
  · intro a v x
    obtain ⟨r, hr⟩ := topMap_surjective E a.unop
    rw [← op_unop a, ← hr, topRightModule_smul E hVR, topRightModule_smul E hSR]
    exact p.map_op_smul (op r) v x

end Descend

section Interpolation

variable {ι : Type} {D : ι → Type u} [∀ i, DivisionRing (D i)]
variable (E : R ⧸ Ring.jacobson R ≃+* ∀ i, D i)

-- These torsion facts are verified separately for each pair of successive layers.
variable (hUL : Module.IsTorsionBySet R (regularLayer I K) (Ring.jacobson R))
variable (hUR : letI := rightLayerModule I K
  Module.IsTorsionBySet Rᵐᵒᵖ (regularLayer I K) (Ring.jacobson Rᵐᵒᵖ))
variable (hVL : Module.IsTorsionBySet R (reciprocalLayer I K) (Ring.jacobson R))
variable (hVR : letI := rightLayerModule (reciprocal K) (reciprocal I)
  Module.IsTorsionBySet Rᵐᵒᵖ (reciprocalLayer I K) (Ring.jacobson Rᵐᵒᵖ))
variable (S : Ideal R) [S.IsTwoSided]
variable (hSL : Module.IsTorsionBySet R ↥S (Ring.jacobson R))
variable (hSR : letI := rightIdealModule S
  Module.IsTorsionBySet Rᵐᵒᵖ ↥S (Ring.jacobson Rᵐᵒᵖ))
variable (hS : ∀ (y : reciprocalLayer I K) (x : regularLayer I K), layerPair I K y x ∈ S)

/-- The descended pairing still realizes the kernels of maps to a simple
coordinate of the semisimple top. -/
theorem exists_topLayerPair_ker (hd : P_91.left R) (hKI : K ≤ I) (i : ι) :
    letI := rightLayerModule I K
    letI := rightLayerModule (reciprocal K) (reciprocal I)
    letI := rightIdealModule S
    letI := topModule E hUL
    letI := topRightModule E hUR
    letI := topModule E hVL
    letI := topRightModule E hVR
    letI := topModule E hSL
    letI := topRightModule E hSR
    letI : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
    ∀ f : regularLayer I K →ₗ[∀ i, D i] D i, Function.Surjective f →
      ∃ y, (((layerPairInto I K S hS).top E hUL hUR hVL hVR hSL hSR).map y).ker = f.ker := by
  let : Module Rᵐᵒᵖ (regularLayer I K) := rightLayerModule I K
  let : Module Rᵐᵒᵖ (reciprocalLayer I K) := rightLayerModule (reciprocal K) (reciprocal I)
  let : Module Rᵐᵒᵖ ↥S := rightIdealModule S
  let : Module (∀ i, D i) (regularLayer I K) := topModule E hUL
  let : Module (∀ i, D i)ᵐᵒᵖ (regularLayer I K) := topRightModule E hUR
  let : Module (∀ i, D i) (reciprocalLayer I K) := topModule E hVL
  let : Module (∀ i, D i)ᵐᵒᵖ (reciprocalLayer I K) := topRightModule E hVR
  let : Module (∀ i, D i) ↥S := topModule E hSL
  let : Module (∀ i, D i)ᵐᵒᵖ ↥S := topRightModule E hSR
  let : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
  intro f hf
  let q := (Pi.evalRingHom D i).comp (topMap E)
  let : Module R (D i) := Module.compHom _ q
  have hsimple : IsSimpleModule R (D i) :=
    isSimpleModule_of_surjective_smul q (by
      intro a
      classical
      obtain ⟨r, hr⟩ := topMap_surjective E (Pi.single i a)
      exact ⟨r, by change topMap E r i = a; rw [hr, Pi.single_eq_same]⟩)
      (fun _ _ => rfl) inferInstance
  let f' : regularLayer I K →ₗ[R] D i :=
    { toFun := f
      map_add' := f.map_add
      map_smul' r x := by
        change f (r • x) = topMap E r i • f x
        rw [← topModule_smul E hUL r x]
        exact f.map_smul (topMap E r) x }
  obtain ⟨y, hy⟩ := exists_layerPair_ker I K hd hKI f' hf
  refine ⟨y, ?_⟩
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hx
    have hh : layerPair I K y x = 0 := congrArg Subtype.val hx
    exact (show x ∈ f'.ker from hy ▸ LinearMap.mem_ker.mpr hh)
  · intro hx
    have hh : x ∈ (layerPair I K y).ker := hy.symm ▸ (show x ∈ f'.ker from hx)
    exact Subtype.ext (LinearMap.mem_ker.mp hh)

end Interpolation

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/RadicalBlocks.lean)

section

/-! # The consecutive radical layers over the semisimple top

The radical powers and their reciprocal annihilator ideals are two-sided. The
three quotients needed for their first and second multiplication pairings carry
left and right actions of the radical quotient. The third is a quotient of the
first through a map preserving both actions.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- The left and right radical actions vanish on the given quotient of two-sided ideals. -/
structure LayerTop (I K : TwoSidedIdeal R) : Prop where
  left : Module.IsTorsionBySet R (regularLayer I K) (Ring.jacobson R)
  right : letI := rightLayerModule I K
    Module.IsTorsionBySet Rᵐᵒᵖ (regularLayer I K) (Ring.jacobson Rᵐᵒᵖ)

namespace LayerTop

variable {I K : TwoSidedIdeal R} {A : Type u} [Ring A]
    (E : R ⧸ Ring.jacobson R ≃+* A) (h : LayerTop I K)

noncomputable abbrev moduleLeft : Module A (regularLayer I K) :=
  topModule E h.left

noncomputable abbrev moduleRight : Module Aᵐᵒᵖ (regularLayer I K) :=
  letI := rightLayerModule I K
  topRightModule E h.right

theorem smulComm :
    letI := h.moduleLeft E
    letI := h.moduleRight E
    SMulCommClass A Aᵐᵒᵖ (regularLayer I K) :=
  letI := rightLayerModule I K
  letI := rightLayer_smulCommClass I K
  top_smulCommClass E h.left h.right

end LayerTop

/-- Containment of both radical products gives the descended actions. -/
theorem layerTop_of_mul_le {I K : TwoSidedIdeal R}
    (hL : Ring.jacobson R * I.asIdeal ≤ K.asIdeal)
    (hR : I.asIdeal * Ring.jacobson R ≤ K.asIdeal) : LayerTop I K := by
  let J := asTwoSided (Ring.jacobson R)
  have he : J.asIdeal = Ring.jacobson R := asTwoSided_asIdeal _
  constructor
  · have hh := idealLayer_torsion_left I K J (he ▸ hL)
    rwa [he] at hh
  · let : Module Rᵐᵒᵖ (regularLayer I K) := rightLayerModule I K
    have hh := idealLayer_torsion_right I K J (he ▸ hR)
    intro x r
    exact hh (x := x) (a := ⟨r, by
      change r.val ∈ NCAdicCompletion.opIdeal' J.asIdeal
      rw [NCAdicCompletion.mem_opIdeal', he]
      exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp
        (show op r.val.unop ∈ Ring.jacobson Rᵐᵒᵖ by simp)⟩)

theorem radicalLayerTop (n : ℕ) : LayerTop (radicalPower R n) (radicalPower R (n + 1)) :=
  ⟨radicalLayer_torsion_left n, radicalLayer_torsion_right n⟩

theorem annihilatorLayerTop (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    LayerTop (asTwoSided (layerAnn R (n + 1))) (asTwoSided (layerAnn R n)) := by
  apply layerTop_of_mul_le
  · simpa only [asTwoSided_asIdeal] using jacobson_mul_layerAnn_le hd h24 hK n
  · simpa only [asTwoSided_asIdeal] using layerAnn_mul_jacobson_le (R := R) n

theorem reciprocalRadicalLayerTop (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    LayerTop (reciprocal (radicalPower R (n + 1))) (reciprocal (radicalPower R n)) := by
  rw [reciprocal_radicalPower hd h24 hK (n + 1), reciprocal_radicalPower hd h24 hK n]
  exact annihilatorLayerTop hd h24 hK n

theorem radicalPower_le_reciprocal_rec (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    radicalPower R n ≤ reciprocal (reciprocal (radicalPower R n)) := by
  rw [reciprocal_radicalPower hd h24 hK n]
  intro x hx
  apply TwoSidedIdeal.mem_asIdeal.mp
  rw [mem_reciprocal, asTwoSided_asIdeal]
  intro y hy
  exact mem_layerAnn.mp hy x (mem_radicalPower.mp hx)

theorem reciprocal_antitone : Antitone (reciprocal (R := R)) := by
  intro I K h x hx
  apply TwoSidedIdeal.mem_asIdeal.mp
  rw [mem_reciprocal]
  intro z hz
  exact mem_reciprocal.mp (TwoSidedIdeal.mem_asIdeal.mpr hx) z
    (TwoSidedIdeal.mem_asIdeal.mpr (h (TwoSidedIdeal.mem_asIdeal.mp hz)))

theorem secondReciprocalRadicalLayerTop (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) {n : ℕ}
    (hann : rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n)) :
    LayerTop (reciprocal (reciprocal (radicalPower R n)))
      (reciprocal (reciprocal (radicalPower R (n + 1)))) := by
  rw [reciprocal_radicalPower hd h24 hK n, reciprocal_layerAnn hann]
  have hK' := TwoSidedIdeal.asIdeal.monotone (radicalPower_le_reciprocal_rec hd h24 hK (n + 1))
  apply layerTop_of_mul_le
  · simp only [radicalPower, asTwoSided_asIdeal] at hK' ⊢
    rw [← Ideal.IsTwoSided.pow_succ]
    exact hK'
  · simp only [radicalPower, asTwoSided_asIdeal] at hK' ⊢
    rw [← Submodule.pow_succ]
    exact hK'

/-- Enlarging the denominator ideal yields a surjection on layers. -/
def layerQuotient {I K L : TwoSidedIdeal R} (hKL : K ≤ L) :
    regularLayer I K →ₗ[R] regularLayer I L :=
  (Submodule.comap I.asIdeal.subtype K.asIdeal).mapQ
    (Submodule.comap I.asIdeal.subtype L.asIdeal) LinearMap.id <|
      Submodule.comap_mono (TwoSidedIdeal.asIdeal.monotone hKL)

theorem layerQuotient_surjective {I K L : TwoSidedIdeal R} (hKL : K ≤ L) :
    Function.Surjective (layerQuotient (I := I) hKL) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem layerQuotient_rightMul {I K L : TwoSidedIdeal R} (hKL : K ≤ L) (r : R)
    (x : regularLayer I K) :
    layerQuotient hKL (rightMulLayer I K r x) =
      rightMulLayer I L r (layerQuotient hKL x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

section TopQuotient

variable {A : Type u} [Ring A] (E : R ⧸ Ring.jacobson R ≃+* A)
    {I K I' K' : TwoSidedIdeal R} (hI : I = I') (hK : K ≤ K')
    (h : LayerTop I K) (h' : LayerTop I' K')

/-- The descended quotient with a possibly rewritten numerator. -/
noncomputable def layerTopQuotient :
    letI := h.moduleLeft E
    letI := h'.moduleLeft E
    regularLayer I K →ₗ[A] regularLayer I' K' := by
  subst I'
  exact topLinear E h.left h'.left (layerQuotient hK)

theorem layerTopQuotient_surjective :
    Function.Surjective (layerTopQuotient E hI hK h h') := by
  subst I'
  exact layerQuotient_surjective hK

theorem layerTopQuotient_op_smul :
    letI := h.moduleRight E
    letI := h'.moduleRight E
    ∀ (a : Aᵐᵒᵖ) (x : regularLayer I K),
      layerTopQuotient E hI hK h h' (a • x) = a • layerTopQuotient E hI hK h h' x := by
  subst I'
  let := rightLayerModule I K
  let := rightLayerModule I K'
  let := h.moduleRight E
  let := h'.moduleRight E
  intro a x
  obtain ⟨r, hr⟩ := topMap_surjective E a.unop
  rw [← op_unop a, ← hr, topRightModule_smul E h.right, topRightModule_smul E h'.right]
  exact layerQuotient_rightMul hK r x

end TopQuotient

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/BasicSocle.lean)

section

/-! # Matched socle lines of a basic semilocal dual ring

Each primitive column of the common socle is simple on the left. Left Kasch
ensures that every left type occurs, so the support of the columns is indexed
by a permutation. The finite right socle gives finite right degree for the
right action on each such left line.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite MinInjKasch

universe u

variable {ι : Type*} [DecidableEq ι] (D : ι → Type u) [∀ i, DivisionRing (D i)]
variable (S : Type u) [AddCommGroup S] [Module (∀ i, D i) S]
  [Module (∀ i, D i)ᵐᵒᵖ S] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S]

/-- The nonzero socle blocks are left lines, with one column for each row. -/
structure BasicSocleMatching where
  perm : Equiv.Perm ι
  line (i : ι) : basicBlock D S i (perm i) ≃ₗ[D i] D i
  left_support (i : ι) {x : S} : op (basicIdem D (perm i)) • x = x → basicIdem D i • x = x
  right_support (i : ι) {x : S} : basicIdem D i • x = x → op (basicIdem D (perm i)) • x = x
  finiteRight (i : ι) : Module.Finite (D (perm i))ᵐᵒᵖ (basicBlock D S i (perm i))

namespace BasicSocleMatching

variable {D S} (p : BasicSocleMatching D S)

private theorem line_smul_eq (i : ι) (a : (D (p.perm i))ᵐᵒᵖ)
    (x : basicBlock D S i (p.perm i)) :
    p.line i (a • x) = p.line i x * p.line i (a • (p.line i).symm 1) := by
  conv_lhs => rw [show x = p.line i x • (p.line i).symm 1 by
    apply (p.line i).injective
    simp]
  rw [← smul_comm, map_smul, smul_eq_mul]

/-- Right multiplication on a left line induces a ring embedding into its left scalars. -/
def rightEmbedding (i : ι) : D (p.perm i) →+* D i where
  toFun a := p.line i (op a • (p.line i).symm 1)
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by rw [op_add, add_smul, map_add]
  map_mul' a b := by
    rw [op_mul, mul_smul, p.line_smul_eq]

theorem line_smul_right (i : ι) (a : D (p.perm i)) (x : basicBlock D S i (p.perm i)) :
    p.line i (op a • x) = p.line i x * p.rightEmbedding i a :=
  p.line_smul_eq i (op a) x

theorem finiteRightScalars (i : ι) :
    letI : Module (D (p.perm i))ᵐᵒᵖ (D i) :=
      Module.compHom (D i) (p.rightEmbedding i).op
    Module.Finite (D (p.perm i))ᵐᵒᵖ (D i) := by
  let : Module (D (p.perm i))ᵐᵒᵖ (D i) := Module.compHom (D i) (p.rightEmbedding i).op
  let : Module.Finite (D (p.perm i))ᵐᵒᵖ (basicBlock D S i (p.perm i)) := p.finiteRight i
  let f : basicBlock D S i (p.perm i) →ₗ[(D (p.perm i))ᵐᵒᵖ] D i :=
    { toFun := p.line i
      map_add' := (p.line i).map_add
      map_smul' a x := by
        change p.line i (a • x) = p.line i x * p.rightEmbedding i a.unop
        simpa only [op_unop] using p.line_smul_right i a.unop x }
  exact Module.Finite.of_surjective f (p.line i).surjective

theorem vanish (i j : ι) (h : j ≠ p.perm i) : Subsingleton (basicBlock D S i j) := by
  refine ⟨fun x y => ?_⟩
  have eq_zero (z : basicBlock D S i j) : z = 0 := by
    apply Subtype.ext
    have hr := p.right_support i z.property.1
    rw [basicBlock_smul_right D S] at hr
    simpa [basicIdem, Pi.single_eq_of_ne h] using hr.symm
  rw [eq_zero x, eq_zero y]

end BasicSocleMatching

variable {R : Type u} [Ring R]

theorem socleTorsionLeft (h24 : P_24 R) :
    Module.IsTorsionBySet R ↥(Ring.socle R) (Ring.jacobson R) := by
  let := isSemisimpleRing_top h24
  intro s ⟨j, hj⟩
  apply Subtype.ext
  change j * s.val = 0
  let a := s.val
  have hs : a ∈ Ring.socle R := s.property
  rw [socle_eq_rightAnnihilatorIdeal_jacobson] at hs
  exact hs j hj

theorem socleTorsionRight (hd : P_91.left R) (h24 : P_24 R) (hK : P_81.right R) :
    letI := rightIdealModule (Ring.socle R)
    Module.IsTorsionBySet Rᵐᵒᵖ ↥(Ring.socle R) (Ring.jacobson Rᵐᵒᵖ) := by
  let := rightIdealModule (Ring.socle R)
  let := isSemisimpleRing_top h24
  intro s ⟨j, hj⟩
  apply Subtype.ext
  change s.val * j.unop = 0
  let a := s.val
  have hs : a ∈ Ring.socle R := s.property
  rw [socle_eq_rightAnnihilatorIdeal_jacobson, ← layerAnn_one_eq_rightAnnihilator hd h24 hK,
    mem_layerAnn, Submodule.pow_one] at hs
  exact hs _ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hj)

section Coordinates

variable {ι : Type*} [DecidableEq ι] (D : ι → Type u) [∀ i, DivisionRing (D i)]
variable (S : Type u) [AddCommGroup S] [Module (∀ i, D i) S]
  [Module (∀ i, D i)ᵐᵒᵖ S] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S]

private theorem basicIdem_mul_of_ne {i j : ι} (h : i ≠ j) :
    basicIdem D i * basicIdem D j = 0 := by
  rw [basicIdem_mul_eq_single]
  simp [basicIdem, Pi.single_eq_of_ne h]

private theorem basicIdem_sum [Fintype ι] : (∑ i, basicIdem D i) = 1 := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basicIdem]
  · intro k _ h
    simp [basicIdem, Pi.single_eq_of_ne h.symm]
  · simp

omit [Module (∀ i, D i)ᵐᵒᵖ S] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S] in
private theorem sum_leftIdem_smul [Fintype ι] (x : S) :
    ∑ i, basicIdem D i • x = x := by
  rw [← Finset.sum_smul, basicIdem_sum, one_smul]

omit [Module (∀ i, D i) S] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S] in
private theorem sum_rightIdem_smul [Fintype ι] (x : S) :
    ∑ j, op (basicIdem D j) • x = x := by
  rw [← Finset.sum_smul, ← Finset.op_sum, basicIdem_sum, op_one, one_smul]

omit [Module (∀ i, D i)ᵐᵒᵖ S] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S] in
private theorem eq_zero_of_two_left {i j : ι} (h : i ≠ j) {s : S}
    (hi : basicIdem D i • s = s) (hj : basicIdem D j • s = s) : s = 0 := by
  calc s = basicIdem D i • (basicIdem D j • s) := by rw [hj, hi]
    _ = 0 := by rw [← mul_smul, basicIdem_mul_of_ne D h, zero_smul]

private noncomputable def lineFromGenerator {i j : ι} (v : basicBlock D S i j) (hv0 : v ≠ 0)
    (hspan : ∀ x : basicBlock D S i j, ∃ a : D i, x = a • v) :
    basicBlock D S i j ≃ₗ[D i] D i :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (D i) (basicBlock D S i j) v)
    ⟨fun a b hab => sub_eq_zero.mp <|
      (smul_eq_zero.mp (show (a - b) • v = 0 by
        rw [sub_smul, sub_eq_zero]
        exact hab)).resolve_right hv0,
      fun x => let ⟨a, ha⟩ := hspan x; ⟨a, ha.symm⟩⟩).symm

private noncomputable def matchingOfColumns [Fintype ι]
    (hColumn : ∀ j, ∃ i, ∃ v : basicBlock D S i j, v ≠ 0 ∧
      ∀ x : S, op (basicIdem D j) • x = x →
        ∃ a : D i, x = ((a • v : basicBlock D S i j) : S))
    (hoccurs : ∀ i, ∃ x : S, x ≠ 0 ∧ basicIdem D i • x = x)
    (hfin : ∀ i j, Module.Finite (D j)ᵐᵒᵖ (basicBlock D S i j)) :
    BasicSocleMatching D S := by
  classical
  choose σ v hv hColumn using hColumn
  have hsupp (j : ι) {x : S} (hx : op (basicIdem D j) • x = x) :
      basicIdem D (σ j) • x = x := by
    obtain ⟨a, rfl⟩ := hColumn j x hx
    exact basicIdem_smul_coe D S (a • v j)
  have hσ : Function.Surjective σ := by
    intro i
    obtain ⟨x, hx, hix⟩ := hoccurs i
    obtain ⟨j, hj⟩ : ∃ j, op (basicIdem D j) • x ≠ 0 := by
      by_contra! h
      exact hx (by rw [← sum_rightIdem_smul D S x, Finset.sum_eq_zero fun j _ => h j])
    let y := op (basicIdem D j) • x
    have hiy : basicIdem D i • y = y := by
      dsimp [y]
      rw [smul_comm, hix]
    have hjy : op (basicIdem D j) • y = y := by
      dsimp [y]
      rw [← mul_smul, ← op_mul, basicIdem_mul]
    by_cases h : σ j = i
    · exact ⟨j, h⟩
    · exact (hj (eq_zero_of_two_left D S h (hsupp j hjy) hiy)).elim
  have hbij : Function.Bijective σ :=
    ⟨Finite.injective_iff_surjective.mpr hσ, hσ⟩
  let e := (Equiv.ofBijective σ hbij).symm
  have he (i : ι) : σ (e i) = i := e.symm_apply_apply i
  have hleft (i : ι) {x : S} (h : op (basicIdem D (e i)) • x = x) :
      basicIdem D i • x = x := he i ▸ hsupp (e i) h
  have hright (i : ι) {x : S} (h : basicIdem D i • x = x) :
      op (basicIdem D (e i)) • x = x := by
    conv_rhs => rw [← sum_rightIdem_smul D S x]
    symm
    refine Finset.sum_eq_single (e i) (fun j _ hj => ?_) (by simp)
    let y := op (basicIdem D j) • x
    have hiy : basicIdem D i • y = y := by
      dsimp [y]
      rw [smul_comm, h]
    have hjy : op (basicIdem D j) • y = y := by
      dsimp [y]
      rw [← mul_smul, ← op_mul, basicIdem_mul]
    exact eq_zero_of_two_left D S (fun h => hj (hbij.1 (h.trans (he i).symm)))
      (hsupp j hjy) hiy
  refine ⟨e, fun i => ?_, hleft, hright, fun i => hfin i (e i)⟩
  have H (j : ι) : basicBlock D S (σ j) j ≃ₗ[D (σ j)] D (σ j) :=
    lineFromGenerator D S (v j) (hv j) fun x => by
      obtain ⟨a, ha⟩ := hColumn j x x.property.2
      exact ⟨a, Subtype.ext ha⟩
  have hh := H (e i)
  have hi := he i
  generalize e i = j at hh hi ⊢
  exact hi ▸ hh

end Coordinates

section Socle

variable {ι : Type} [DecidableEq ι] {D : ι → Type u} [∀ i, DivisionRing (D i)]
variable (E : R ⧸ Ring.jacobson R ≃+* ∀ i, D i)
variable (hd : P_91.left R) (h24 : P_24 R) (hK : P_81.right R)

omit [DecidableEq ι] in
private theorem eq_zero_of_topMap_idem {x : R} (hx : IsIdempotentElem x)
    (h : topMap E x = 0) : x = 0 := by
  apply IsIdempotentElem.eq_zero_of_mem_jacobson hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply E.injective
  exact h.trans E.map_zero.symm

include hd hK in
private theorem exists_primitive_lift (j : ι) :
    ∃ e : R, TauCeti.IsPrimitiveIdempotent e ∧ topMap E e = basicIdem D j := by
  obtain ⟨x, hx⟩ := topMap_surjective E (basicIdem D j)
  have heq : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) x) := by
    refine E.injective ?_
    rw [map_mul]
    change topMap E x * topMap E x = topMap E x
    rw [hx, basicIdem_mul]
  have hsp := (DualKasch.P_25_P_101_left_of_P_91_left_of_P_81_right hd hK).1
  obtain ⟨e, he, hq⟩ := hsp.2 x heq
  have heq : topMap E e = basicIdem D j := (congrArg E hq).trans hx
  refine ⟨e, TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he ?_ ?_, heq⟩
  · intro h
    rw [h, map_zero] at heq
    have := congrFun heq j
    simp [basicIdem] at this
  · intro f hf hef hfe
    have hfe' : topMap E f * basicIdem D j = topMap E f := by
      rw [← heq, ← map_mul, hfe]
    have hsingle : topMap E f = Pi.single j (topMap E f j) :=
      hfe'.symm.trans (mul_basicIdem_eq_single D j (topMap E f))
    have hj : IsIdempotentElem (topMap E f j) :=
      hf.map ((Pi.evalRingHom D j).comp (topMap E))
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hj with h | h
    · exact Or.inl (eq_zero_of_topMap_idem E hf (by rw [hsingle, h, Pi.single_zero]))
    · have hzero : topMap E (e - f) = 0 := by
        rw [map_sub, heq, hsingle, h, ← basicIdem, sub_self]
      exact Or.inr ((sub_eq_zero.mp
        (eq_zero_of_topMap_idem E (IsIdempotentElem.sub hf he hfe hef) hzero)).symm)

noncomputable abbrev socleLeftModule : Module (∀ i, D i) ↥(Ring.socle R) :=
  topModule E (socleTorsionLeft h24)

noncomputable abbrev socleRightModule : Module (∀ i, D i)ᵐᵒᵖ ↥(Ring.socle R) :=
  letI := rightIdealModule (Ring.socle R)
  topRightModule E (socleTorsionRight hd h24 hK)

omit [DecidableEq ι] in
/-- The descended left and right scalar actions on the common socle commute. -/
theorem socleComm :
    letI := socleLeftModule E h24
    letI := socleRightModule E hd h24 hK
    SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ ↥(Ring.socle R) := by
  let := rightIdealModule (Ring.socle R)
  let := rightIdeal_smulCommClass (Ring.socle R)
  exact top_smulCommClass E (socleTorsionLeft h24) (socleTorsionRight hd h24 hK)

private theorem socleColumns [Finite ι] (j : ι) :
    letI := socleLeftModule E h24
    letI := socleRightModule E hd h24 hK
    letI := socleComm E hd h24 hK
    ∃ i, ∃ v : basicBlock D ↥(Ring.socle R) i j, v ≠ 0 ∧
      ∀ x : ↥(Ring.socle R), op (basicIdem D j) • x = x →
        ∃ a : D i, x = ((a • v : basicBlock D ↥(Ring.socle R) i j) : ↥(Ring.socle R)) := by
  let := rightIdealModule (Ring.socle R)
  let := socleLeftModule E h24
  let := socleRightModule E hd h24 hK
  let := socleComm E hd h24 hK
  let := Fintype.ofFinite ι
  obtain ⟨e, he, hE⟩ := exists_primitive_lift E hd hK j
  obtain ⟨v, hV, hAtom, -⟩ := exists_socleColumn hd hK he
  have hv : v ≠ 0 := fun h => hAtom.1 (by simp [h])
  have hs : v ∈ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact (le_sSup hAtom : Ideal.span {v} ≤ sSup {N : Ideal R | IsAtom N})
      (Ideal.mem_span_singleton_self v)
  let u : ↥(Ring.socle R) := ⟨v, hs⟩
  have hun : u ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hu : op (basicIdem D j) • u = u := by
    rw [← hE, topRightModule_smul]
    apply Subtype.ext
    change v * e = v
    have hmem : v ∈ Submodule.map (LinearMap.toSpanSingleton R R e) (Ring.socle R) :=
      hV.symm ▸ Ideal.mem_span_singleton_self v
    obtain ⟨b, _, hb⟩ := Submodule.mem_map.mp hmem
    change b * e = v at hb
    rw [← hb, mul_assoc, he.isIdempotentElem.eq]
  obtain ⟨i, hi⟩ : ∃ i, basicIdem D i • u ≠ 0 := by
    by_contra! h
    exact hun (by rw [← sum_leftIdem_smul D ↥(Ring.socle R) u, Finset.sum_eq_zero fun i _ => h i])
  let w := basicProject D ↥(Ring.socle R) i j u
  have hw : w ≠ 0 := by
    intro h
    have hh := congrArg Subtype.val h
    change basicIdem D i • (op (basicIdem D j) • u) = (0 : ↥(Ring.socle R)) at hh
    exact hi (by simpa only [hu] using hh)
  have hColumn (x : ↥(Ring.socle R)) (hx : op (basicIdem D j) • x = x) :
      x.val ∈ Ideal.span {v} := by
    rw [← hV]
    refine Submodule.mem_map.mpr ⟨x.val, x.property, ?_⟩
    rw [← hE, topRightModule_smul] at hx
    exact congrArg Subtype.val hx
  have hspan : Ideal.span {((w : ↥(Ring.socle R)) : R)} = Ideal.span {v} := by
    exact (hAtom.le_iff.mp
      (span_singleton_le_iff.2 (hColumn w w.property.2))).resolve_left
      (span_singleton_ne_bot fun hz => hw (Subtype.ext (Subtype.ext hz)))
  refine ⟨i, w, hw, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hspan.symm ▸ hColumn x hx)
  refine ⟨topMap E a i, ?_⟩
  rw [← basicBlock_smul_left, topModule_smul]
  exact Subtype.ext ha.symm

include hd in
private theorem socleAllLeftTypes (i : ι) :
    letI := socleLeftModule E h24
    ∃ x : ↥(Ring.socle R), x ≠ 0 ∧ basicIdem D i • x = x := by
  let := socleLeftModule E h24
  let q := (Pi.evalRingHom D i).comp (topMap E)
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨r, hr⟩ := topMap_surjective E (Pi.single i a)
    exact ⟨r, by simp [q, hr]⟩
  obtain ⟨v, hAtom, hann⟩ :=
    exists_kasch_elem (T_121 hd) (RingHom.ker_isMaximal_of_surjective q hq)
  have hv : v ≠ 0 := fun h => hAtom.1 (by simp [h])
  have hs : v ∈ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact (le_sSup hAtom : Ideal.span {v} ≤ sSup {N : Ideal R | IsAtom N})
      (Ideal.mem_span_singleton_self v)
  let u : ↥(Ring.socle R) := ⟨v, hs⟩
  obtain ⟨e, he⟩ := topMap_surjective E (basicIdem D i)
  have he1 : q e = 1 := by simp [q, he, basicIdem]
  have ha : (1 - e) * v = 0 := by
    apply (hann _).2
    exact RingHom.mem_ker.mpr (by rw [map_sub, map_one, he1, sub_self])
  refine ⟨u, fun h => hv (congrArg Subtype.val h), ?_⟩
  rw [← he, topModule_smul]
  apply Subtype.ext
  change e * v = v
  rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at ha

include hd h24 hK in
private theorem socle_op_eq :
    Ring.socle Rᵐᵒᵖ = NCAdicCompletion.opIdeal' (Ring.socle R) := by
  let := isSemisimpleRing_top h24
  let := isSemisimpleRing_top (P_24.symmetric h24 : P_24 Rᵐᵒᵖ)
  ext z
  rw [NCAdicCompletion.mem_opIdeal', socle_eq_rightAnnihilatorIdeal_jacobson R,
    ← layerAnn_one_eq_rightAnnihilator hd h24 hK, mem_layerAnn, Submodule.pow_one,
    socle_eq_rightAnnihilatorIdeal_jacobson Rᵐᵒᵖ, mem_rightAnnihilatorIdeal]
  constructor
  · intro hz j hj
    exact congrArg unop (hz (op j) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj))
  · intro hz j hj
    exact congrArg op (hz j.unop (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hj))

private theorem basicProject_right_smul (i j : ι) :
    letI := socleLeftModule E h24
    letI := socleRightModule E hd h24 hK
    letI := socleComm E hd h24 hK
    ∀ (b : (∀ i, D i)ᵐᵒᵖ) (x : ↥(Ring.socle R)),
      basicProject D ↥(Ring.socle R) i j (b • x) = op (b.unop j) • basicProject D ↥(Ring.socle R) i j x := by
  let := socleLeftModule E h24
  let := socleRightModule E hd h24 hK
  let := socleComm E hd h24 hK
  intro b x
  apply Subtype.ext
  rw [← basicBlock_smul_right D ↥(Ring.socle R)]
  change basicIdem D i • (op (basicIdem D j) • (b • x)) =
    b • (basicIdem D i • (op (basicIdem D j) • x))
  rw [← smul_comm (basicIdem D i), ← mul_smul, ← mul_smul]
  have he : op (basicIdem D j) * b = b * op (basicIdem D j) := by
    rw [← op_unop b, ← op_mul, ← op_mul]
    exact congrArg op (basicIdem_central D j b.unop).eq.symm
  rw [he]

private theorem socleBlockFinite (hs : P_99.right R) (i j : ι) :
    letI := socleLeftModule E h24
    letI := socleRightModule E hd h24 hK
    letI := socleComm E hd h24 hK
    Module.Finite (D j)ᵐᵒᵖ (basicBlock D ↥(Ring.socle R) i j) := by
  let := rightIdealModule (Ring.socle R)
  let := socleLeftModule E h24
  let := socleRightModule E hd h24 hK
  let := socleComm E hd h24 hK
  let q := ((Pi.evalRingHom D j).comp (topMap E)).op
  let g (x : Ring.socle Rᵐᵒᵖ) : ↥(Ring.socle R) :=
    ⟨x.val.unop, NCAdicCompletion.mem_opIdeal'.mp (socle_op_eq hd h24 hK ▸ x.property)⟩
  have hg : Function.Surjective g := by
    intro x
    exact ⟨⟨op x.val, (socle_op_eq hd h24 hK).symm ▸ NCAdicCompletion.mem_opIdeal'.mpr x.property⟩, rfl⟩
  let f : (Ring.socle Rᵐᵒᵖ : Type u) →ₛₗ[q] basicBlock D ↥(Ring.socle R) i j :=
    { toFun := fun x => basicProject D ↥(Ring.socle R) i j (g x)
      map_add' x y := by
        change basicProject D ↥(Ring.socle R) i j (g x + g y) = _
        rw [basicProject_add]
      map_smul' a x := by
        have h : g (a • x) = op (topMap E a.unop) • g x := by
          rw [topRightModule_smul]
          exact Subtype.ext (by rw [← op_unop a]; rfl)
        simp only [h, basicProject_right_smul, unop_op]
        rfl }
  let : Module.Finite Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ) := Module.Finite.iff_fg.mpr hs
  refine Module.Finite.of_surjective f fun x => ?_
  obtain ⟨y, hy⟩ := hg (x : ↥(Ring.socle R))
  refine ⟨y, ?_⟩
  change basicProject D ↥(Ring.socle R) i j (g y) = x
  rw [hy, basicProject_coe]

/-- The common socle of a basic semilocal left dual right Kasch ring has a
nonzero block at each coordinate of a permutation. -/
theorem basicSocleMatching [Finite ι] (hs : P_99.right R) :
    letI := rightIdealModule (Ring.socle R)
    letI := topModule E (socleTorsionLeft h24)
    letI := topRightModule E (socleTorsionRight hd h24 hK)
    letI := socleComm E hd h24 hK
    Nonempty (BasicSocleMatching D ↥(Ring.socle R)) := by
  let := rightIdealModule (Ring.socle R)
  let := socleLeftModule E h24
  let := socleRightModule E hd h24 hK
  let := socleComm E hd h24 hK
  let := Fintype.ofFinite ι
  exact ⟨matchingOfColumns D ↥(Ring.socle R) (socleColumns E hd h24 hK)
    (socleAllLeftTypes E hd h24) (socleBlockFinite E hd h24 hK hs)⟩

end Socle

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/PairingCutter.lean)

section

/-! # The represented functionals of a compressed pairing

The multiplication actions retained by a block pairing are precisely the
precomposition and output actions on the representing space.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite

universe u

variable {ι : Type} [DecidableEq ι] {D : ι → Type u} [∀ i, DivisionRing (D i)]

variable {U V S : Type u}
  [AddCommGroup U] [Module (∀ i, D i) U] [Module (∀ i, D i)ᵐᵒᵖ U]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ U]
  [AddCommGroup V] [Module (∀ i, D i) V] [Module (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [AddCommGroup S] [Module (∀ i, D i) S] [Module (∀ i, D i)ᵐᵒᵖ S]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S]

variable (p : BimodulePairing (∀ i, D i) U V S) {i j k : ι}

/-- The matched block of a pairing gives a space of represented functionals. -/
def BimodulePairing.cutter (line : basicBlock D S i k ≃ₗ[D i] D i)
    (τ : D k →+* D i)
    (hline : ∀ (c : D k) (s : basicBlock D S i k), line (op c • s) = line s * τ c)
    (hleft : ∀ s : S, op (basicIdem D k) • s = s → basicIdem D i • s = s)
    (hright : ∀ s : S, basicIdem D i • s = s → op (basicIdem D k) • s = s)
    (hinj : Function.Injective p.map)
    (hcut : letI : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
      ∀ f : U →ₗ[∀ i, D i] D i, Function.Surjective f → ∃ v, (p.map v).ker = f.ker) :
    Cutter (B := D j) τ (basicBlock D U i j) (basicBlock D V j k) where
  map :=
    { toFun := p.compressedFunctional line
      map_zero' := by
        ext x
        rw [LinearMap.zero_apply, p.compressedFunctional_eq_zero_iff]
        exact DFunLike.congr_fun (map_zero p.map) (x : U)
      map_add' v w := by
        ext x
        change line ⟨p.map ((v : V) + (w : V)) (x : U), _⟩ =
          line ⟨p.map (v : V) (x : U), _⟩ + line ⟨p.map (w : V) (x : U), _⟩
        rw [← map_add]
        exact congrArg line (Subtype.ext (DFunLike.congr_fun (map_add p.map (v : V) (w : V)) (x : U))) }
  injective := p.compressedFunctional_injective line hleft hinj
  precomp b v x := by
    change line ⟨p.map (Pi.single j b • (v : V)) (x : U), _⟩ =
      line ⟨p.map (v : V) (op (Pi.single j b) • (x : U)), _⟩
    exact congrArg line (Subtype.ext (p.balanced _ _ _))
  output c v x := by
    change line ⟨p.map (op (Pi.single k c) • (v : V)) (x : U), _⟩ =
      line ⟨p.map (v : V) (x : U), _⟩ * τ c
    rw [← hline c]
    exact congrArg line (Subtype.ext (p.map_op_smul _ _ _))
  meets := p.compressedFunctional_meets_lines line hright hcut

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/RadicalCutters.lean)

section

/-! # Cutters on the radical and reciprocal layers -/

namespace DartLean.SemilocalDualRadical

open MulOpposite

universe u

variable {R : Type u} [Ring R]
variable {ι : Type} [DecidableEq ι] {D : ι → Type u} [∀ i, DivisionRing (D i)]
variable (E : R ⧸ Ring.jacobson R ≃+* ∀ i, D i)
variable (hd : P_91.left R) (h24 : P_24 R) (hK : P_81.right R)

include hd h24 hK in
theorem layerAnn_one_eq_socle : layerAnn R 1 = Ring.socle R := by
  let : IsSemisimpleRing (R ⧸ Ring.jacobson R) := isSemisimpleRing_top h24
  rw [layerAnn_one_eq_rightAnnihilator hd h24 hK, socle_eq_rightAnnihilatorIdeal_jacobson]

include hd h24 hK in
theorem reciprocalRadicalPair_mem_socle {n : ℕ}
    (hann : rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n)) :
    ∀ (y : reciprocalLayer (reciprocal (radicalPower R (n + 1))) (reciprocal (radicalPower R n)))
      (x : regularLayer (reciprocal (radicalPower R (n + 1))) (reciprocal (radicalPower R n))),
      layerPair (reciprocal (radicalPower R (n + 1))) (reciprocal (radicalPower R n)) y x ∈
        Ring.socle R := by
  rw [reciprocal_radicalPower hd h24 hK (n + 1), reciprocal_radicalPower hd h24 hK n,
    ← layerAnn_one_eq_socle hd h24 hK]
  exact annihilatorPair_mem_socle hann

/-- Compress a socle-valued multiplication pairing to a matched pair of blocks. -/
noncomputable def layerBlockCutter {I K : TwoSidedIdeal R} (hKI : K ≤ I)
    (hU : LayerTop I K) (hV : LayerTop (reciprocal K) (reciprocal I))
    (hS : ∀ (y : reciprocalLayer I K) (x : regularLayer I K), layerPair I K y x ∈ Ring.socle R) :
    letI := socleLeftModule E h24
    letI := socleRightModule E hd h24 hK
    letI := socleComm E hd h24 hK
    letI := hU.moduleLeft E
    letI := hU.moduleRight E
    letI := hU.smulComm E
    letI := hV.moduleLeft E
    letI := hV.moduleRight E
    letI := hV.smulComm E
    ∀ (s : BasicSocleMatching D ↥(Ring.socle R)) (i j : ι),
      Cutter (B := D j) (s.rightEmbedding i)
        (basicBlock D (regularLayer I K) i j) (basicBlock D (reciprocalLayer I K) j (s.perm i)) := by
  let U := regularLayer I K
  let V := reciprocalLayer I K
  let S := Ring.socle R
  let : Module Rᵐᵒᵖ ↥S := rightIdealModule S
  let := socleLeftModule E h24
  let := socleRightModule E hd h24 hK
  let := socleComm E hd h24 hK
  let : Module Rᵐᵒᵖ U := rightLayerModule I K
  let : Module Rᵐᵒᵖ V := rightLayerModule (reciprocal K) (reciprocal I)
  let := hU.moduleLeft E
  let := hU.moduleRight E
  let := hU.smulComm E
  let := hV.moduleLeft E
  let := hV.moduleRight E
  let := hV.smulComm E
  let hSL := socleTorsionLeft h24
  let hSR := socleTorsionRight hd h24 hK
  let P := (layerPairInto I K S hS).top E hU.left hU.right hV.left hV.right hSL hSR
  have hP : Function.Injective P.map := by
    intro y z hyz
    apply layerPairInto_injective I K S hS
    exact LinearMap.ext fun x => DFunLike.congr_fun hyz x
  intro s i j
  exact P.cutter (j := j) (s.line i) (s.rightEmbedding i) (s.line_smul_right i)
    (fun _ => s.left_support i) (fun _ => s.right_support i) hP
    (exists_topLayerPair_ker I K E hU.left hU.right hV.left hV.right S hSL hSR hS hd hKI i)

/-- The quotient on consecutive layers restricts to a surjection on each block. -/
theorem rank_basicBlock_layerTop_quotient {I K I' K' : TwoSidedIdeal R}
    (hI : I = I') (hK : K ≤ K') (h : LayerTop I K) (h' : LayerTop I' K') (i j : ι) :
    letI := h.moduleLeft E
    letI := h.moduleRight E
    letI := h.smulComm E
    letI := h'.moduleLeft E
    letI := h'.moduleRight E
    letI := h'.smulComm E
    Module.rank (D i) (basicBlock D (regularLayer I' K') i j) ≤
      Module.rank (D i) (basicBlock D (regularLayer I K) i j) := by
  let := h.moduleLeft E
  let := h.moduleRight E
  let := h.smulComm E
  let := h'.moduleLeft E
  let := h'.moduleRight E
  let := h'.smulComm E
  let F := layerTopQuotient E hI hK h h'
  let H := layerTopQuotient_op_smul E hI hK h h'
  exact (basicBlockMap D (regularLayer I K) F H i j).rank_le_of_surjective
    (basicBlockMap_surjective D (regularLayer I K) F H (layerTopQuotient_surjective E hI hK h h') i j)

end DartLean.SemilocalDualRadical

end
