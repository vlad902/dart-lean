module

public import DartLean.Slop.PI.PISemisimpleFiniteCenter
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingTheorems.T_101458.Filtration
public import DartLean.Slop.RingTheorems.T_115
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

/-! # Artinian symmetry for PI rings with finitely generated left socle

Multiplication pairs the radical layer at degree `k` with the socle term at degree `k + 1`.
Evaluation at finitely many right generators of the socle term gives a quotient of
the radical layer that is finite on both sides. Over the center of the semisimple
quotient, the dual of this finite bimodule controls the corresponding socle layer.

The socle hypothesis is weakened from finite uniform dimension to finite generation
of the socle. The converse follows from finite length of the Artinian regular module.

Kaplansky’s theorem gives the central finiteness of the semisimple quotient.
No published source for the full equivalence is known.
-/

/-! ## Finiteness of a dual with commuting actions

An operator that is linear over both scalar rings lies in a finite module of
endomorphisms over the second ring. Composing a finite family of functionals with
generators of those operators also accounts for all scalars from the first ring.
-/

namespace DartLean.ArtinianPI

section CommutingActions

variable (A B X W : Type*) [CommRing A] [CommRing B]
variable [AddCommGroup X] [Module A X] [Module B X] [SMulCommClass A B X]
variable [AddCommGroup W] [Module A W]

/-- Linear maps with the second scalar action given by precomposition. -/
def PrecompHom := X →ₗ[A] W

instance : AddCommGroup (PrecompHom A X W) :=
  inferInstanceAs (AddCommGroup (X →ₗ[A] W))

variable {A B X W}

def PrecompHom.toLinearMap (f : PrecompHom A X W) : X →ₗ[A] W := f

def PrecompHom.ofLinearMap (f : X →ₗ[A] W) : PrecompHom A X W := f

theorem PrecompHom.ext {f g : PrecompHom A X W}
    (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g := LinearMap.ext h

variable (B) in
def scalarOperator (b : B) : X →ₗ[A] X where
  toFun x := b • x
  map_add' := smul_add b
  map_smul' a x := (smul_comm a b x).symm

instance : SMul B (PrecompHom A X W) :=
  ⟨fun b f => PrecompHom.ofLinearMap (f.toLinearMap.comp (scalarOperator B b))⟩

@[simp] theorem PrecompHom.smul_apply (b : B) (f : PrecompHom A X W) (x : X) :
    (b • f).toLinearMap x = f.toLinearMap (b • x) := rfl

instance : Module B (PrecompHom A X W) where
  one_smul f := PrecompHom.ext fun x => by rw [PrecompHom.smul_apply, one_smul]
  mul_smul a b f := PrecompHom.ext fun x => by
    simp only [PrecompHom.smul_apply, mul_smul]
    rw [← mul_smul, mul_comm, mul_smul]
  smul_zero b := PrecompHom.ext fun _ => rfl
  smul_add b f g := PrecompHom.ext fun _ => rfl
  add_smul a b f := PrecompHom.ext fun x => by
    change f.toLinearMap ((a + b) • x) = f.toLinearMap (a • x) + f.toLinearMap (b • x)
    rw [add_smul, map_add]
  zero_smul f := PrecompHom.ext fun x => by
    change f.toLinearMap ((0 : B) • x) = 0
    rw [zero_smul, map_zero]

def commuting : Submodule B (X →ₗ[B] X) where
  carrier := {g | ∀ (a : A) (x : X), g (a • x) = a • g x}
  zero_mem' := fun a _ => (smul_zero a).symm
  add_mem' hf hg a x := by simp only [LinearMap.add_apply, hf a x, hg a x, smul_add]
  smul_mem' b _ hg a x := by
    simp only [LinearMap.smul_apply, hg a x]
    exact (smul_comm a b _).symm

def commutingToLeft (g : commuting (A := A) (B := B) (X := X)) : X →ₗ[A] X where
  toFun := g.val
  map_add' := g.val.map_add
  map_smul' := g.property

def precompose (f : X →ₗ[A] W) :
    commuting (A := A) (B := B) (X := X) →ₗ[B] PrecompHom A X W where
  toFun g := PrecompHom.ofLinearMap (f.comp (commutingToLeft g))
  map_add' g h := PrecompHom.ext fun x => by
    change f (g.val x + h.val x) = f (g.val x) + f (h.val x)
    exact f.map_add _ _
  map_smul' b g := PrecompHom.ext fun x => by
    change f (b • g.val x) = f (g.val (b • x))
    exact congrArg f (g.val.map_smul b x).symm

def leftScalar (a : A) : commuting (A := A) (B := B) (X := X) :=
  ⟨{ toFun := fun x => a • x
     map_add' := smul_add a
     map_smul' := smul_comm a }, fun b x => by
     change a • b • x = b • a • x
     rw [← mul_smul, mul_comm, mul_smul]⟩

theorem finite_precompHom [IsNoetherianRing A] [IsNoetherianRing B]
    [Module.Finite A X] [Module.Finite B X] [Module.Finite A W] :
    Module.Finite B (PrecompHom A X W) := by
  classical
  obtain ⟨F, hF⟩ := Module.Finite.fg_top (R := A) (M := X →ₗ[A] W)
  let L : Submodule B (PrecompHom A X W) := ⨆ f : F, LinearMap.range (precompose f.val)
  have hL : L = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f.toLinearMap ∈ Submodule.span A (F : Set (X →ₗ[A] W)) :=
      hF ▸ Submodule.mem_top
    suffices h : ∀ g ∈ Submodule.span A (F : Set (X →ₗ[A] W)), ∀ a : A,
        PrecompHom.ofLinearMap (a • g) ∈ L by
      change PrecompHom.ofLinearMap f.toLinearMap ∈ L
      simpa only [one_smul] using h f.toLinearMap hf 1
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      intro a
      apply le_iSup (fun f : F => LinearMap.range (precompose f.val)) ⟨g, hg⟩
      exact ⟨leftScalar a, PrecompHom.ext fun x => g.map_smul a x⟩
    | zero => intro a; rw [smul_zero]; exact L.zero_mem
    | add f g _ _ hf hg =>
      intro a
      rw [smul_add]
      exact L.add_mem (hf a) (hg a)
    | smul a f _ hf =>
      intro b
      simpa only [mul_smul] using hf (b * a)
  constructor
  rw [← hL]
  exact Submodule.fg_iSup _ fun _ => Module.Finite.iff_fg.mp inferInstance

end CommutingActions

end DartLean.ArtinianPI

/-! ## Right actions on socle-pairing quotients of radical layers -/

namespace DartLean.ArtinianPI

open SemiprimaryLayerDual MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- View a two-sided ideal as a submodule of the right regular module. -/
def rightSubmodule (I : Ideal R) [I.IsTwoSided] : Submodule Rᵐᵒᵖ R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' r _ hx := I.mul_mem_right r.unop hx

theorem rightLayer_smul_mk (k : ℕ) (r : R) (y : Jp R k) :
    op (Ideal.Quotient.mk _ r : K R) • (Submodule.Quotient.mk y : Layer R k) =
      Submodule.Quotient.mk ⟨y.val * r, mul_mem_Jp_right y.property r⟩ :=
  DuoDualLayer.rmul_mk k r y

instance [IsNoetherianRing Rᵐᵒᵖ] : IsNoetherian Rᵐᵒᵖ R :=
  let f : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] R :=
    { toFun := unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr unop_surjective)

theorem finite_rightLayer [IsNoetherianRing Rᵐᵒᵖ] (k : ℕ) :
    Module.Finite (K R)ᵐᵒᵖ (Layer R k) := by
  let f : rightSubmodule (Jp R k) →ₛₗ[(Ideal.Quotient.mk (Ring.jacobson R)).op] Layer R k :=
    { toFun := fun y => Submodule.Quotient.mk ⟨y.val, y.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r y => (rightLayer_smul_mk k r.unop ⟨y.val, y.property⟩).symm }
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨⟨x.val, x.property⟩, rfl⟩
  have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R)).op :=
    ⟨fun z => by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z.unop
      exact ⟨op r, unop_injective hr⟩⟩
  exact Module.Finite.of_surjective f hf

section Bimodule

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M] [Module A M] [Module B M]
    [SMulCommClass A B M]

variable (N : Submodule A M)
variable (hN : ∀ (b : B) (x : M), x ∈ N → b • x ∈ N)

/-- The right action descends through a stable submodule. -/
def quotientRightHom : B →+* Module.End A (M ⧸ N) where
  toFun b := N.mapQ N
    { toFun := fun x => b • x
      map_add' := smul_add b
      map_smul' := fun a x => (smul_comm a b x).symm } (fun x hx => hN b x hx)
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk ((1 : B) • x) = _
    rw [one_smul]
    rfl
  map_mul' b c := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk ((b * c) • x) = Submodule.Quotient.mk (b • c • x)
    rw [mul_smul]
  map_zero' := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk ((0 : B) • x) = _
    rw [zero_smul, Submodule.Quotient.mk_zero]
    rfl
  map_add' b c := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk ((b + c) • x) = _
    rw [add_smul, Submodule.Quotient.mk_add]
    rfl

/-- The descended right scalar structure. -/
abbrev quotientRightModule : Module B (M ⧸ N) := Module.compHom _ (quotientRightHom N hN)

theorem quotientRight_smul_mk (b : B) (x : M) :
    letI := quotientRightModule N hN
    b • (Submodule.Quotient.mk x : M ⧸ N) = Submodule.Quotient.mk (b • x) := rfl

theorem quotientRightComm :
    letI := quotientRightModule N hN
    SMulCommClass A B (M ⧸ N) :=
  let := quotientRightModule N hN
  ⟨fun a b q => ((quotientRightHom N hN) b).map_smul a q |>.symm⟩

theorem quotientRightFinite [Module.Finite B M] :
    letI := quotientRightModule N hN
    Module.Finite B (M ⧸ N) := by
  let := quotientRightModule N hN
  let f : M →ₗ[B] (M ⧸ N) :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => Submodule.Quotient.mk_add N
      map_smul' := fun _ _ => (quotientRight_smul_mk N hN _ _).symm }
  exact Module.Finite.of_surjective f (Submodule.Quotient.mk_surjective N)

end Bimodule

end DartLean.ArtinianPI

namespace DartLean

open MulOpposite SemiprimaryLayerDual PISemisimple

namespace ArtinianPI

universe u

variable {R : Type u} [Ring R]

/-- The submodule annihilated on the left by the `k`-th power of the radical. -/
abbrev socTerm (R : Type u) [Ring R] (k : ℕ) := rightAnnihilatorIdeal (Jp R k)

instance (k : ℕ) : (socTerm R k).IsTwoSided where
  mul_mem_of_left {a} b hx := fun j hj => by rw [← mul_assoc, hx j hj, zero_mul]

theorem socTerm_mono (k : ℕ) : socTerm R k ≤ socTerm R (k + 1) :=
  fun _ hx j hj => hx j (Jp_succ_le k hj)

theorem socTerm_one (R : Type u) [Ring R] [IsSemiprimaryRing R] :
    socTerm R 1 = Ring.socle R := by
  ext x
  rw [socle_eq_rightAnnihilatorIdeal_jacobson R]
  change (∀ j ∈ Jp R 1, j * x = 0) ↔ (∀ j ∈ Ring.jacobson R, j * x = 0)
  simp only [Jp, Submodule.pow_one]

theorem socTerm_zero (R : Type u) [Ring R] : socTerm R 0 = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  have h : (1 : R) ∈ Jp R 0 := by
    rw [show Jp R 0 = ⊤ by rw [show Jp R 0 = Ring.jacobson R ^ 0 from rfl, Submodule.pow_zero,
      Ideal.one_eq_top]]
    trivial
  simpa using hx 1 h

/-- The preceding socle term viewed inside the next one. -/
def socInner (R : Type u) [Ring R] (k : ℕ) : Submodule R (socTerm R (k + 1)) :=
  Submodule.comap (socTerm R (k + 1)).subtype (socTerm R k)

/-- The `k`-th socle layer. -/
abbrev SocLayer (R : Type u) [Ring R] (k : ℕ) :=
  socTerm R (k + 1) ⧸ socInner R k

theorem socLayer_torsion (k : ℕ) :
    Module.IsTorsionBySet R (SocLayer R k) (Ring.jacobson R) := by
  intro q j
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  intro y hy
  change y * (j.val * x.val) = 0
  rw [← mul_assoc]
  exact x.property _ (CentralLayerCount.mul_mem_Jp_succ_right hy j.property)

noncomputable instance (k : ℕ) : Module (K R) (SocLayer R k) :=
  (socLayer_torsion k).module

theorem socle_torsion :
    Module.IsTorsionBySet R (Ring.socle R) (Ring.jacobson R) :=
  fun x j => Subtype.ext (jacobson_mul_socle_eq_zero j.property x.property)

noncomputable instance : Module (K R) (Ring.socle R) :=
  socle_torsion.module

section Pairing

variable [IsSemiprimaryRing R]

theorem mem_socle_of_mul (k : ℕ) (y : Jp R k) (x : socTerm R (k + 1)) :
    y.val * x.val ∈ Ring.socle R := by
  rw [← socTerm_one R]
  intro j hj
  rw [← mul_assoc]
  exact x.property _ (mul_mem_Jp_succ (by simpa only [Jp, Submodule.pow_one] using hj) y.property)

def rawPair (k : ℕ) (x : socTerm R (k + 1)) : Jp R k →ₗ[R] Ring.socle R where
  toFun y := ⟨y.val * x.val, mem_socle_of_mul k y x⟩
  map_add' y z := Subtype.ext (add_mul y.val z.val x.val)
  map_smul' r y := Subtype.ext (mul_assoc r y.val x.val)

/-- Multiplication of a radical layer by an element of the corresponding socle term. -/
def pair (k : ℕ) (x : socTerm R (k + 1)) : Layer R k →ₗ[K R] Ring.socle R := by
  let f := (sub R k).liftQ (rawPair k x) fun y hy => Subtype.ext (x.property y.val hy)
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact f.map_smul a y }

theorem pair_mk (k : ℕ) (x : socTerm R (k + 1)) (y : Jp R k) :
    (pair k x (Submodule.Quotient.mk y)).val = y.val * x.val := rfl

theorem pair_right_smul (k : ℕ) (x : socTerm R (k + 1)) (r : R) (y : Layer R k) :
    pair k (r • x) y = pair k x (op (Ideal.Quotient.mk _ r : K R) • y) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [rightLayer_smul_mk]
  exact Subtype.ext (mul_assoc y.val r x.val).symm

/-- Left multiplications by the radical layer are detected on finitely many right generators. -/
theorem finite_socleLayer [IsNoetherianRing Rᵐᵒᵖ] [Module.Finite R (Ring.socle R)]
    [Module.Finite (Subring.center (K R)) (K R)]
    [Module.Finite (Subring.center (K R)ᵐᵒᵖ) (K R)ᵐᵒᵖ] (k : ℕ) :
    IsArtinian R (SocLayer R k) := by
  classical
  let P := socTerm R (k + 1)
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := Rᵐᵒᵖ) (M := rightSubmodule P)
  let g (i : b) : P := ⟨i.val.val, i.val.property⟩
  let E : Layer R k →ₗ[K R] b → Ring.socle R :=
    LinearMap.pi fun i => pair k (g i)
  let N := LinearMap.ker E
  have memN : ∀ y, y ∈ N ↔ ∀ x : P, pair k x y = 0 := by
    intro y
    constructor
    · intro hy x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      let f : rightSubmodule P →ₗ[Rᵐᵒᵖ] R :=
        { toFun := fun x => y.val * x.val
          map_add' := fun a b => mul_add y.val a.val b.val
          map_smul' := fun r x => (mul_assoc y.val x.val r.unop).symm }
      have hker : Submodule.span Rᵐᵒᵖ (b : Set (rightSubmodule P)) ≤ LinearMap.ker f := by
        refine Submodule.span_le.mpr fun t ht => ?_
        change f t = 0
        exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hy) ⟨t, ht⟩)
      have hx := hker (hb ▸ Submodule.mem_top (x := (⟨x.val, x.property⟩ : rightSubmodule P)))
      exact Subtype.ext (LinearMap.mem_ker.mp hx)
    · intro h
      exact LinearMap.mem_ker.mpr (funext fun i => h (g i))
  have hN (a : (K R)ᵐᵒᵖ) (y : Layer R k) (hy : y ∈ N) : a • y ∈ N := by
    obtain ⟨a, rfl⟩ := op_surjective a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (memN _).mpr fun x => by rw [← pair_right_smul]; exact (memN _).mp hy (r • x)
  let T := Layer R k ⧸ N
  let : Module (K R)ᵐᵒᵖ T := quotientRightModule N hN
  have : SMulCommClass (K R) (K R)ᵐᵒᵖ T := quotientRightComm N hN
  have : Module.Finite (K R)ᵐᵒᵖ (Layer R k) := finite_rightLayer k
  have : Module.Finite (K R)ᵐᵒᵖ T := quotientRightFinite N hN
  have : Module.Finite (K R) (Ring.socle R) :=
    Module.Finite.of_surjective socle_torsion.semilinearMap Function.surjective_id
  have : Module.Finite (K R) T := by
    let f := N.liftQ E le_rfl
    have hf : Function.Injective f := by
      exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N E le_rfl le_rfl)
    exact Module.Finite.of_injective f hf
  let A := Subring.center (K R)
  let B := Subring.center (K R)ᵐᵒᵖ
  let e : B ≃+* A := (Subring.centerToMulOpposite (R := K R)).symm
  let c : B →+* K R := A.subtype.comp e.toRingHom
  let : Module B (SocLayer R k) := Module.compHom _ c
  have : IsSemisimpleRing A := MP_10_P_5 (R := K R)
    (show IsSemisimpleRing (K R) from inferInstance)
  have : IsSemisimpleRing B := e.symm.isSemisimpleRing
  have : Module.Finite A T := Module.Finite.trans (K R) T
  let : Module B T := Module.compHom _ B.subtype
  have : SMulCommClass A B T := ⟨fun a b y => smul_comm (a : K R) (b : (K R)ᵐᵒᵖ) y⟩
  have : IsScalarTower B (K R)ᵐᵒᵖ T := ⟨fun b a x => mul_smul (b : (K R)ᵐᵒᵖ) a x⟩
  have : Module.Finite B T := Module.Finite.trans (K R)ᵐᵒᵖ T
  have : Module.Finite A (Ring.socle R) := Module.Finite.trans (K R) (Ring.socle R)
  let D := PrecompHom A T (Ring.socle R)
  have : Module.Finite B D := finite_precompHom
  let pair' (x : P) : T →ₗ[K R] Ring.socle R :=
    N.liftQ (pair k x) fun y hy => (memN y).mp hy x
  let f : P →+ D :=
    { toFun := fun x => PrecompHom.ofLinearMap ((pair' x).restrictScalars A)
      map_zero' := PrecompHom.ext fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact Subtype.ext (mul_zero y.val)
      map_add' := fun x z => PrecompHom.ext fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact Subtype.ext (mul_add y.val x.val z.val) }
  let F : SocLayer R k →+ D :=
    QuotientAddGroup.lift (socInner R k).toAddSubgroup f
      (fun x hx => PrecompHom.ext fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact Subtype.ext ((show x.val ∈ socTerm R k from hx) y.val y.property))
  let G : SocLayer R k →ₗ[B] D :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun b q => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (unop (b : (K R)ᵐᵒᵖ))
        have hbr : c b = Ideal.Quotient.mk _ r := hr.symm
        apply PrecompHom.ext
        intro y
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change (F ((c b) • (Submodule.Quotient.mk x : SocLayer R k))).toLinearMap _
          = _
        rw [hbr, PrecompHom.smul_apply]
        change pair' (r • x) (Submodule.Quotient.mk y) =
          pair' x ((b : (K R)ᵐᵒᵖ) • (Submodule.Quotient.mk y : T))
        rw [quotientRight_smul_mk, ← show op (Ideal.Quotient.mk _ r : K R) = (b : (K R)ᵐᵒᵖ)
          from unop_injective hr]
        exact pair_right_smul k x r y }
  have hinj : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    intro y hy
    exact congrArg (fun z : D => (z.toLinearMap (Submodule.Quotient.mk
      (Submodule.Quotient.mk (⟨y, hy⟩ : Jp R k) : Layer R k))).val) hq
  have hk : IsArtinian (K R) (SocLayer R k) := by
    let : Module B (K R) := Module.compHom _ c
    have : IsScalarTower B (K R) (SocLayer R k) := ⟨fun b a x => mul_smul (c b) a x⟩
    exact isArtinian_of_tower B (isArtinian_of_injective G hinj)
  exact (socLayer_torsion k).semilinearMap.isArtinian_iff_of_bijective
    Function.bijective_id |>.mpr hk

end Pairing

/-- The Artinianity of the socle layers propagates up to the regular module. -/
theorem isArtinian_of_socle [IsArtinianRing Rᵐᵒᵖ] [Module.Finite R (Ring.socle R)]
    (hpi : P_51 R) : IsArtinianRing R := by
  have : IsSemiprimaryRing R := (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := R)).mp inferInstance
  have : IsSemisimpleRing (K R)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  have hk := CentralLayerCount.P_51_K hpi
  have : Module.Finite (Subring.center (K R)) (K R) := finite_center_of_semisimple hk
  have : Module.Finite (Subring.center (K R)ᵐᵒᵖ) (K R)ᵐᵒᵖ :=
    finite_center_of_semisimple ((P_51.symmetric_iff' (K R)).mp hk)
  have h : ∀ k, IsArtinian R (socTerm R k) := by
    intro k
    induction k with
    | zero =>
      rw [socTerm_zero R]
      infer_instance
    | succ k ih =>
      let N := socInner R k
      have hN : IsArtinian R N :=
        isArtinian_of_linearEquiv
          (Submodule.comapSubtypeEquivOfLe (socTerm_mono (R := R) k)).symm
      exact (isArtinian_iff_submodule_quotient N).mpr ⟨hN, finite_socleLayer k⟩
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have htop : socTerm R k = ⊤ := by
    refine top_le_iff.mp fun _ _ j hj => ?_
    have : j = 0 := Ideal.mem_bot.mp (show j ∈ (⊥ : Ideal R) from (show Jp R k = ⊥ from hk) ▸ hj)
    rw [this, zero_mul]
  exact isArtinian_of_surjective (socTerm R k) (socTerm R k).subtype fun x =>
    ⟨⟨x, htop ▸ Submodule.mem_top⟩, rfl⟩

end ArtinianPI

/-- A right Artinian PI ring is left Artinian exactly when its left socle is finitely generated. -/
@[dart_ring_theorem]
theorem T_101582 {R : Type*} [Ring R] :
    P_63.right R ∧ P_51 R ∧ P_99.left R ↔ P_63.right R ∧ P_51 R ∧ P_63.left R := by
  constructor
  · rintro ⟨ha, hp, hs⟩
    have : IsArtinianRing Rᵐᵒᵖ := ha
    have : Module.Finite R (Ring.socle R) := Module.Finite.of_fg hs
    exact ⟨ha, hp, ArtinianPI.isArtinian_of_socle hp⟩
  · rintro ⟨ha, hp, hs⟩
    have : IsArtinianRing R := hs
    exact ⟨ha, hp, IsNoetherian.noetherian _⟩

/-- The opposite-ring form. -/
theorem T_101582_left {R : Type*} [Ring R] :
    P_63.left R ∧ P_51 R ∧ P_99.right R ↔ P_63.left R ∧ P_51 R ∧ P_63.right R := by
  simpa only [← RingProperty.left_iff_right_op R, ← RingProperty.right_iff_left_op R,
    ← P_51.symmetric_iff' R] using (T_101582 (R := Rᵐᵒᵖ))

/-- The finite-uniform-dimension form follows from finite generation of the socle. -/
theorem T_101582_of_finiteUniformDimension {R : Type*} [Ring R] :
    P_63.right R ∧ P_51 R ∧ P_85.left R → P_63.left R :=
  fun ⟨ha, hp, hu⟩ => (T_101582.mp ⟨ha, hp, T_115 hu⟩).2.2

end DartLean
