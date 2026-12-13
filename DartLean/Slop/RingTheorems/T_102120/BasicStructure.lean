module

public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.CSContinuous.DualKaschQuasiContinuous
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Matrix.SemiperfectBasicCorner
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.QuasiFrobenius.SemiNoetherianDual
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingProperties.P_20.Meta
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_91.Meta
public import DartLean.Slop.RingProperties.P_99.Meta
public import DartLean.Slop.RingTheorems.T_101802
public import DartLean.Slop.RingTheorems.T_102120.RankDefects
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Blocks and the common socle of a semilocal dual ring

Blocks of a bimodule over a product of division rings, the descent of killed
actions to the basic radical quotient, right Kasch for a left dual ring, the
common socle of a semilocal dual ring, and the reduction to the ascending chain
condition on the interval above a radical power.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102120/BasicBlocks.lean)

section

/-! # Blocks of a bimodule over a product of division rings

The diagonal idempotents of a product of division rings cut a bimodule into
division-ring bimodules. A functional on one block extends to a functional on
the ambient left module by projecting onto that block.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite

universe u

variable {ι : Type*} [DecidableEq ι] (D : ι → Type u) [∀ i, DivisionRing (D i)]

/-- The diagonal idempotent of a product of division rings. -/
def basicIdem (i : ι) : (j : ι) → D j := Pi.single i 1

@[simp] theorem basicIdem_mul (i : ι) : basicIdem D i * basicIdem D i = basicIdem D i := by
  rw [basicIdem, ← Pi.single_mul, one_mul]

theorem basicIdem_mul_eq_single (i : ι) (x : ∀ i, D i) :
    basicIdem D i * x = Pi.single i (x i) := by
  rw [basicIdem, ← Pi.single_mul_left, one_mul]

theorem mul_basicIdem_eq_single (i : ι) (x : ∀ i, D i) :
    x * basicIdem D i = Pi.single i (x i) := by
  rw [basicIdem, ← Pi.single_mul_right, mul_one]

theorem basicIdem_central (i : ι) (x : ∀ i, D i) : Commute (basicIdem D i) x := by
  rw [Commute, SemiconjBy, basicIdem_mul_eq_single, mul_basicIdem_eq_single]

variable (M : Type u) [AddCommGroup M] [Module (∀ i, D i) M]
  [Module (∀ i, D i)ᵐᵒᵖ M] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M]

/-- The block cut out by one diagonal idempotent on each side. -/
def basicBlock (i j : ι) : AddSubgroup M where
  carrier := {x | basicIdem D i • x = x ∧ op (basicIdem D j) • x = x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hxi, hxj⟩ ⟨hyi, hyj⟩
    change _ • (x + y) = x + y ∧ _ • (x + y) = x + y
    simp [smul_add, hxi, hxj, hyi, hyj]
  neg_mem' := by
    rintro x ⟨hxi, hxj⟩
    change _ • (-x) = -x ∧ _ • (-x) = -x
    simp [hxi, hxj]

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M] in
@[simp] theorem basicIdem_smul_coe {i j : ι} (x : basicBlock D M i j) :
    basicIdem D i • (x : M) = (x : M) := x.property.1

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M] in
@[simp] theorem op_basicIdem_smul_coe {i j : ι} (x : basicBlock D M i j) :
    op (basicIdem D j) • (x : M) = (x : M) := x.property.2

instance (i j : ι) : Module (D i) (basicBlock D M i j) where
  smul a x := ⟨Pi.single i a • (x : M), by
    constructor
    · rw [← mul_smul, basicIdem_mul_eq_single, Pi.single_eq_same]
    · rw [← smul_comm, op_basicIdem_smul_coe]⟩
  one_smul x := Subtype.ext (basicIdem_smul_coe D M x)
  mul_smul a b x := Subtype.ext (by
    change Pi.single i (a * b) • (x : M) = Pi.single i a • (Pi.single i b • (x : M))
    rw [← mul_smul, Pi.single_mul])
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul a b x := Subtype.ext (by
    change Pi.single i (a + b) • (x : M) =
      Pi.single i a • (x : M) + Pi.single i b • (x : M)
    rw [Pi.single_add, add_smul])
  zero_smul x := Subtype.ext (by
    change Pi.single i (0 : D i) • (x : M) = 0
    rw [Pi.single_zero, zero_smul])

instance (i j : ι) : Module (D j)ᵐᵒᵖ (basicBlock D M i j) where
  smul a x := ⟨op (Pi.single j a.unop) • (x : M), by
    constructor
    · rw [smul_comm, basicIdem_smul_coe]
    · rw [← mul_smul, ← op_mul, mul_basicIdem_eq_single, Pi.single_eq_same]⟩
  one_smul x := Subtype.ext (op_basicIdem_smul_coe D M x)
  mul_smul a b x := Subtype.ext (by
    change op (Pi.single j (b.unop * a.unop)) • (x : M) =
      op (Pi.single j a.unop) • (op (Pi.single j b.unop) • (x : M))
    rw [← mul_smul, ← op_mul, Pi.single_mul])
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul a b x := Subtype.ext (by
    change op (Pi.single j (a.unop + b.unop)) • (x : M) =
      op (Pi.single j a.unop) • (x : M) + op (Pi.single j b.unop) • (x : M)
    rw [Pi.single_add, op_add, add_smul])
  zero_smul x := Subtype.ext (by
    change op (Pi.single j (0 : D j)) • (x : M) = 0
    rw [Pi.single_zero, op_zero, zero_smul])

instance (i j : ι) : SMulCommClass (D i) (D j)ᵐᵒᵖ (basicBlock D M i j) :=
  ⟨fun a b x => Subtype.ext (smul_comm (Pi.single i a) (op (Pi.single j b.unop)) (x : M))⟩

@[simp] theorem basicBlock_coe_smul {i j : ι} (a : D i) (x : basicBlock D M i j) :
    ((a • x : basicBlock D M i j) : M) = Pi.single i a • (x : M) := rfl

@[simp] theorem basicBlock_coe_op_smul {i j : ι} (b : (D j)ᵐᵒᵖ) (x : basicBlock D M i j) :
    ((b • x : basicBlock D M i j) : M) = op (Pi.single j b.unop) • (x : M) := rfl

/-- Projection onto a selected block. -/
def basicProject (i j : ι) (x : M) : basicBlock D M i j :=
  ⟨basicIdem D i • (op (basicIdem D j) • x), by
    constructor
    · rw [← mul_smul, basicIdem_mul]
    · rw [← smul_comm (basicIdem D i), ← mul_smul, ← op_mul, basicIdem_mul]⟩

@[simp] theorem basicProject_coe {i j : ι} (x : basicBlock D M i j) :
    basicProject D M i j (x : M) = x := Subtype.ext (by
  change basicIdem D i • (op (basicIdem D j) • (x : M)) = (x : M)
  simp)

@[simp] theorem basicProject_add (i j : ι) (x y : M) :
    basicProject D M i j (x + y) = basicProject D M i j x + basicProject D M i j y := by
  apply Subtype.ext
  change basicIdem D i • (op (basicIdem D j) • (x + y)) =
    basicIdem D i • (op (basicIdem D j) • x) + basicIdem D i • (op (basicIdem D j) • y)
  simp only [smul_add]

@[simp] theorem basicProject_smul (i j : ι) (a : ∀ i, D i) (x : M) :
    basicProject D M i j (a • x) = a i • basicProject D M i j x := by
  apply Subtype.ext
  rw [basicBlock_coe_smul]
  change basicIdem D i • (op (basicIdem D j) • (a • x)) =
    Pi.single i (a i) • (basicIdem D i • (op (basicIdem D j) • x))
  rw [← smul_comm a (op (basicIdem D j)), ← mul_smul, ← mul_smul,
    basicIdem_mul_eq_single, mul_basicIdem_eq_single, Pi.single_eq_same]

/-- The left action on a block sees only its left scalar. -/
theorem basicBlock_smul_left {i j : ι} (a : ∀ i, D i) (x : basicBlock D M i j) :
    a • (x : M) = ((a i • x : basicBlock D M i j) : M) := by
  rw [basicBlock_coe_smul, ← mul_basicIdem_eq_single, mul_smul, basicIdem_smul_coe]

/-- The right action on a block sees only its right scalar. -/
theorem basicBlock_smul_right {i j : ι} (a : (∀ i, D i)ᵐᵒᵖ) (x : basicBlock D M i j) :
    a • (x : M) = ((op (a.unop j) • x : basicBlock D M i j) : M) := by
  rw [basicBlock_coe_op_smul, unop_op, ← basicIdem_mul_eq_single, op_mul, mul_smul,
    op_basicIdem_smul_coe]
  rfl

/-- The sum of the mixed projections recovers the element. -/
theorem sum_basicProject [Fintype ι] (x : M) :
    ∑ i, ∑ j, (basicProject D M i j x : M) = x := by
  have he : (∑ i, basicIdem D i) = 1 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [basicIdem]
    · intro k _ h
      simp [basicIdem, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  change ∑ i, ∑ j, basicIdem D i • (op (basicIdem D j) • x) = x
  simp only [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, he, op_one, one_smul]

/-- A functional on a block extends across the ambient product module. -/
def basicExtend (i j : ι) (f : basicBlock D M i j →ₗ[D i] D i) :
    letI : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
    M →ₗ[∀ i, D i] D i :=
  letI : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
  { toFun := fun x => f (basicProject D M i j x)
    map_add' x y := by rw [basicProject_add, map_add]
    map_smul' a x := by
      change f (basicProject D M i j (a • x)) = a i • f (basicProject D M i j x)
      rw [basicProject_smul, map_smul] }

/-- The subspace obtained by restricting a submodule to one block. -/
def basicBlockSubmodule (i j : ι) (N : Submodule (∀ i, D i) M) :
    Submodule (D i) (basicBlock D M i j) where
  carrier := {x | (x : M) ∈ N}
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' a _ hx := N.smul_mem (Pi.single i a) hx

@[simp] theorem mem_basicBlockSubmodule (i j : ι) (N : Submodule (∀ i, D i) M)
    (x : basicBlock D M i j) :
    x ∈ basicBlockSubmodule D M i j N ↔ (x : M) ∈ N := Iff.rfl

theorem basicBlockSubmodule_mono (i j : ι) :
    Monotone (basicBlockSubmodule D M i j) := by
  intro N K h x hx
  exact h hx

/-- Block equality detects equality of submodules stable under the right action. -/
theorem eq_of_basicBlockSubmodule_eq [Finite ι] {N K : Submodule (∀ i, D i) M}
    (hN : ∀ a : (∀ i, D i)ᵐᵒᵖ, ∀ {x : M}, x ∈ N → a • x ∈ N)
    (hK : ∀ a : (∀ i, D i)ᵐᵒᵖ, ∀ {x : M}, x ∈ K → a • x ∈ K)
    (heq : ∀ i j, basicBlockSubmodule D M i j N = basicBlockSubmodule D M i j K) :
    N = K := by
  let := Fintype.ofFinite ι
  have le_of_eq {N K : Submodule (∀ i, D i) M}
      (hN : ∀ a : (∀ i, D i)ᵐᵒᵖ, ∀ {x : M}, x ∈ N → a • x ∈ N)
      (heq : ∀ i j, basicBlockSubmodule D M i j N = basicBlockSubmodule D M i j K) :
      N ≤ K := by
    intro x hx
    rw [← sum_basicProject D M x]
    apply K.sum_mem
    intro i _
    apply K.sum_mem
    intro j _
    have hp : basicProject D M i j x ∈ basicBlockSubmodule D M i j N :=
      N.smul_mem _ (hN _ hx)
    exact (heq i j ▸ hp : basicProject D M i j x ∈ basicBlockSubmodule D M i j K)
  exact le_antisymm (le_of_eq hN heq) (le_of_eq hK fun i j => (heq i j).symm)

/-- In a finite product a bimodule chain stabilizes once its block chains do. -/
theorem stabilizes_of_basicBlockSubmodule_stabilizes [Finite ι]
    (f : ℕ → Submodule (∀ i, D i) M)
    (hr : ∀ n (a : (∀ i, D i)ᵐᵒᵖ) {x : M}, x ∈ f n → a • x ∈ f n)
    (h : ∀ i j, ∃ m, ∀ n ≥ m,
      basicBlockSubmodule D M i j (f n) = basicBlockSubmodule D M i j (f m)) :
    ∃ m, ∀ n ≥ m, f n = f m := by
  classical
  let := Fintype.ofFinite ι
  choose m hm using h
  let N := Finset.univ.sup fun p : ι × ι => m p.1 p.2
  refine ⟨N, fun n hn => eq_of_basicBlockSubmodule_eq D M (hr n) (hr N) fun i j => ?_⟩
  have hN : m i j ≤ N := Finset.le_sup (f := fun p : ι × ι => m p.1 p.2)
    (Finset.mem_univ (i, j))
  exact (hm i j n (hN.trans hn)).trans (hm i j N hN).symm

section Maps

variable {N : Type u} [AddCommGroup N] [Module (∀ i, D i) N]
  [Module (∀ i, D i)ᵐᵒᵖ N] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ N]
variable (f : M →ₗ[∀ i, D i] N)
variable (hr : ∀ a : (∀ i, D i)ᵐᵒᵖ, ∀ x : M, f (a • x) = a • f x)

/-- A bimodule map preserves each block. -/
def basicBlockMap (i j : ι) : basicBlock D M i j →ₗ[D i] basicBlock D N i j where
  toFun x := ⟨f (x : M), by
    constructor
    · rw [← map_smul, basicIdem_smul_coe]
    · rw [← hr, op_basicIdem_smul_coe]⟩
  map_add' x y := Subtype.ext (map_add f (x : M) (y : M))
  map_smul' a x := Subtype.ext (map_smul f (Pi.single i a) (x : M))

/-- A surjective bimodule map induces a surjection on each mixed block,
since one can project an arbitrary preimage to the desired block. -/
theorem basicBlockMap_surjective (hf : Function.Surjective f) (i j : ι) :
    Function.Surjective (basicBlockMap D M f hr i j) := by
  intro y
  obtain ⟨x, hx⟩ := hf (y : N)
  refine ⟨basicProject D M i j x, Subtype.ext ?_⟩
  change f (basicIdem D i • (op (basicIdem D j) • x)) = (y : N)
  rw [map_smul, hr, hx, op_basicIdem_smul_coe, basicIdem_smul_coe]

end Maps

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/BasicScalars.lean)

section

/-! # Scalar descent to a basic radical quotient

Actions killed by the Jacobson radical descend to the product of division rings
in a basic ring. The descended left and right actions retain their commutation,
and a map linear for the original action is linear for the descended action.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite

universe u

variable {R : Type u} [Ring R] {A : Type u} [Ring A]

variable (E : R ⧸ Ring.jacobson R ≃+* A)

/-- The map to a presentation of the semisimple top. -/
def topMap : R →+* A := E.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R))

theorem topMap_surjective : Function.Surjective (topMap E) :=
  E.surjective.comp Ideal.Quotient.mk_surjective

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- Factor the left scalar action through the given presentation of the top. -/
noncomputable abbrev topModule (h : Module.IsTorsionBySet R M (Ring.jacobson R)) : Module A M :=
  let : Module (R ⧸ Ring.jacobson R) M := h.module
  Module.compHom M E.symm.toRingHom

@[simp] theorem topModule_smul (h : Module.IsTorsionBySet R M (Ring.jacobson R))
    (r : R) (x : M) :
    letI := topModule E h
    topMap E r • x = r • x := by
  let : Module (R ⧸ Ring.jacobson R) M := h.module
  change E.symm (E (Ideal.Quotient.mk (Ring.jacobson R) r)) • x = _
  rw [E.symm_apply_apply]
  exact h.mk_smul r x

variable [Module Rᵐᵒᵖ M]

/-- Factor the right scalar action through the opposite of the top. -/
noncomputable abbrev topRightModule
    (h : Module.IsTorsionBySet Rᵐᵒᵖ M (Ring.jacobson Rᵐᵒᵖ)) : Module Aᵐᵒᵖ M :=
  topModule ((P50.opQuotJacobsonEquiv R).symm.trans E.op) h

omit [Module R M] in
@[simp] theorem topRightModule_smul
    (h : Module.IsTorsionBySet Rᵐᵒᵖ M (Ring.jacobson Rᵐᵒᵖ)) (r : R) (x : M) :
    letI := topRightModule E h
    op (topMap E r) • x = op r • x := by
  have hh := topModule_smul ((P50.opQuotJacobsonEquiv R).symm.trans E.op) h (op r) x
  convert hh using 2
  simp [topMap, P50.opQuotJacobsonEquiv, TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk]

/-- Scalar descent preserves commutation of left and right actions. -/
theorem top_smulCommClass [SMulCommClass R Rᵐᵒᵖ M]
    (hl : Module.IsTorsionBySet R M (Ring.jacobson R))
    (hr : Module.IsTorsionBySet Rᵐᵒᵖ M (Ring.jacobson Rᵐᵒᵖ)) :
    letI := topModule E hl
    letI := topRightModule E hr
    SMulCommClass A Aᵐᵒᵖ M := by
  let : Module A M := topModule E hl
  let : Module Aᵐᵒᵖ M := topRightModule E hr
  refine ⟨fun a b x => ?_⟩
  obtain ⟨r, rfl⟩ := topMap_surjective E a
  obtain ⟨s, hs⟩ := topMap_surjective E b.unop
  rw [← op_unop b, ← hs]
  simp only [topModule_smul E hl, topRightModule_smul E hr, smul_comm r (op s)]

section Linear

variable {N : Type u} [AddCommGroup N] [Module R N]

/-- A linear map between modules killed by the radical descends with the scalars. -/
noncomputable def topLinear (hM : Module.IsTorsionBySet R M (Ring.jacobson R))
    (hN : Module.IsTorsionBySet R N (Ring.jacobson R)) (f : M →ₗ[R] N) :
    letI := topModule E hM
    letI := topModule E hN
    M →ₗ[A] N :=
  letI := topModule E hM
  letI := topModule E hN
  { toFun := f
    map_add' := f.map_add
    map_smul' a x := by
      obtain ⟨r, rfl⟩ := topMap_surjective E a
      rw [RingHom.id_apply, topModule_smul E hM, topModule_smul E hN, map_smul] }

/-- In the descended action a submodule for the original scalars is still stable. -/
noncomputable def topSubmodule (hM : Module.IsTorsionBySet R M (Ring.jacobson R))
    (N : Submodule R M) :
    letI := topModule E hM
    Submodule A M :=
  letI := topModule E hM
  { toAddSubmonoid := N.toAddSubmonoid
    smul_mem' a x hx := by
      obtain ⟨r, rfl⟩ := topMap_surjective E a
      rw [topModule_smul E hM]
      exact N.smul_mem r hx }

end Linear

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/RadicalImages.lean)

section

/-! # Stabilization of annihilated radical images

The right semi-Noetherian condition rules out any nonzero right ideal equal to its product
with the Jacobson radical. For a left dual ring, stabilization of the two-sided images
`l(J^(k+n)) * J^n` constructs such an ideal whenever the radical is not nilpotent.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite _root_.NCAdicCompletion

variable {R : Type*} [Ring R]

theorem opIdeal_jacobson : NCAdicCompletion.opIdeal' (Ring.jacobson R) = Ring.jacobson Rᵐᵒᵖ := by
  ext a
  change a.unop ∈ Ring.jacobson R ↔ a ∈ Ring.jacobson Rᵐᵒᵖ
  exact (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff (x := a.unop)).symm

theorem eq_bot_of_le_mul_jacobson_right (hsn : P_176.right R) (I : Ideal R) [I.IsTwoSided]
    (h : I ≤ I * Ring.jacobson R) : I = ⊥ := by
  have hOp : NCAdicCompletion.opIdeal' I ≤ Ring.jacobson Rᵐᵒᵖ * NCAdicCompletion.opIdeal' I := by
    rw [← opIdeal_jacobson, ← NCAdicCompletion.opIdeal'_mul]
    exact fun _ hx => h hx
  have hbot := SemiNoetherianRadical.eq_bot_of_le_jacobson_mul hsn hOp
  apply eq_bot_iff.mpr
  intro x hx
  have hxOp : op x ∈ NCAdicCompletion.opIdeal' I := hx
  rw [hbot, Submodule.mem_bot] at hxOp
  exact (Submodule.mem_bot _).mpr (op_injective hxOp)

instance (I : Ideal R) [I.IsTwoSided] : (rAnnOp I).IsTwoSided where
  mul_mem_of_left := fun {x} y hx a ha => by
    change a * (y.unop * x.unop) = 0
    rw [← mul_assoc, hx _ (I.mul_mem_right _ ha)]

instance (I : Ideal Rᵐᵒᵖ) [I.IsTwoSided] : (lAnnOp I).IsTwoSided where
  mul_mem_of_left := fun {x} y hx a ha => by
    rw [mul_assoc]
    exact hx (a * op y) (I.mul_mem_right _ ha)

/-- The left annihilator of the (n)-th radical power, as a left ideal. -/
def layerAnn (R : Type*) [Ring R] (n : ℕ) : Ideal R :=
  lAnnOp (NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n))

instance (n : ℕ) : (layerAnn R n).IsTwoSided := inferInstanceAs (lAnnOp _).IsTwoSided

theorem mem_layerAnn {n : ℕ} {x : R} :
    x ∈ layerAnn R n ↔ ∀ y ∈ Ring.jacobson R ^ n, x * y = 0 := by
  constructor
  · intro hx y hy
    exact hx (op y) hy
  · intro hx y hy
    exact hx y.unop hy

theorem monotone_layerAnn : Monotone (layerAnn R) := by
  apply monotone_nat_of_le_succ
  intro n
  apply lAnnOp_antitone
  intro x hx
  exact Ideal.pow_le_pow_right n.le_succ hx

theorem layerAnn_mul_jacobson_le (n : ℕ) :
    layerAnn R (n + 1) * Ring.jacobson R ≤ layerAnn R n := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  apply mem_layerAnn.mpr
  intro c hc
  rw [mul_assoc]
  apply mem_layerAnn.mp ha
  rw [Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul hb hc

/-- The two-sided image obtained by multiplying a higher annihilator by a radical power. -/
def radicalImage (R : Type*) [Ring R] (k n : ℕ) : Ideal R :=
  layerAnn R (k + n) * Ring.jacobson R ^ n

instance (k n : ℕ) : (radicalImage R k n).IsTwoSided :=
  inferInstanceAs (layerAnn R (k + n) * Ring.jacobson R ^ n).IsTwoSided

theorem antitone_radicalImage (k : ℕ) : Antitone (radicalImage R k) := by
  apply antitone_nat_of_succ_le
  intro n
  change layerAnn R (k + (n + 1)) * Ring.jacobson R ^ (n + 1) ≤
    layerAnn R (k + n) * Ring.jacobson R ^ n
  rw [Ideal.IsTwoSided.pow_succ, ← mul_assoc, ← Nat.add_assoc]
  exact Ideal.mul_mono (layerAnn_mul_jacobson_le (k + n)) le_rfl

theorem radicalImage_le (k n : ℕ) : radicalImage R k n ≤ layerAnn R k := by
  have h := antitone_radicalImage (R := R) k (Nat.zero_le n)
  change _ ≤ layerAnn R k * Ring.jacobson R ^ 0 at h
  rwa [Submodule.pow_zero, Ideal.IsTwoSided.mul_one] at h

theorem radicalImage_mul_jacobson (k n : ℕ) :
    radicalImage R (k + 1) n * Ring.jacobson R = radicalImage R k (n + 1) := by
  change (layerAnn R (k + 1 + n) * Ring.jacobson R ^ n) * Ring.jacobson R =
    layerAnn R (k + (n + 1)) * Ring.jacobson R ^ (n + 1)
  rw [mul_assoc, Submodule.pow_succ]
  congr 2
  omega

theorem le_rAnnOp_radicalImage (k n : ℕ) :
    NCAdicCompletion.opIdeal' (Ring.jacobson R ^ k) ≤ rAnnOp (radicalImage R k n) :=
  fun x hx _a ha => mem_layerAnn.mp (radicalImage_le k n ha) x.unop hx

theorem exists_stable_radicalImage_of_annihilator_acc
    (hd : P_91.left R)
    (hacc : ∀ k (f : ℕ → Ideal Rᵐᵒᵖ), Monotone f →
      (∀ n, (f n).IsTwoSided) → (∀ n, NCAdicCompletion.opIdeal' (Ring.jacobson R ^ k) ≤ f n) →
      ∃ m, ∀ n ≥ m, f n = f m) (k : ℕ) :
    ∃ m, ∀ n ≥ m, radicalImage R k n = radicalImage R k m := by
  obtain ⟨m, hm⟩ := hacc k (fun n => rAnnOp (radicalImage R k n))
    (fun _ _ hij => rAnnOp_antitone (antitone_radicalImage k hij))
    (fun _ => inferInstance) (le_rAnnOp_radicalImage k)
  exact ⟨m, fun n hn => by
    simpa only [lAnnOp_rAnnOp hd] using congrArg lAnnOp (hm n hn)⟩

theorem isNilpotent_of_radicalImages_stabilize (hsn : P_176.right R)
    (hann : ∀ n, rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n))
    (hstable : ∀ k, ∃ m, ∀ n ≥ m, radicalImage R k n = radicalImage R k m) :
    IsNilpotent (Ring.jacobson R) := by
  classical
  by_contra hn
  let J := Ring.jacobson R
  have hp (n : ℕ) : J ^ n ≠ ⊥ := by
    intro he
    apply hn
    exact ⟨n, by simpa [J] using he⟩
  have hstrict (n : ℕ) : J ^ (n + 1) ≠ J ^ n := by
    intro he
    apply hp n
    apply eq_bot_of_le_mul_jacobson_right hsn
    rw [← Submodule.pow_succ, he]
  have hImage (n : ℕ) : radicalImage R 1 n ≠ ⊥ := by
    intro he
    have hle : layerAnn R (n + 1) ≤ layerAnn R n := by
      intro a ha
      apply mem_layerAnn.mpr
      intro b hb
      have hh : a * b ∈ radicalImage R 1 n := by
        change a * b ∈ layerAnn R (1 + n) * J ^ n
        exact Ideal.mul_mem_mul (Nat.add_comm n 1 ▸ ha) hb
      simpa [he] using hh
    have hh := congrArg rAnnOp (le_antisymm hle (monotone_layerAnn n.le_succ))
    rw [hann, hann] at hh
    apply hstrict n
    ext x
    exact SetLike.ext_iff.mp hh (op x)
  choose m hm using hstable
  let E (k : ℕ) := radicalImage R k (m k)
  have heq (k n : ℕ) (h : m k ≤ n) : radicalImage R k n = E k := hm k n h
  have hprod (k : ℕ) : E (k + 1) * J = E k := by
    let n := max (m (k + 1)) (m k)
    rw [← heq (k + 1) n (le_max_left _ _), radicalImage_mul_jacobson]
    exact heq k (n + 1) ((le_max_right _ _).trans n.le_succ)
  let X := ⨆ k, E k
  let : X.IsTwoSided := ⟨fun b ha => by
    refine Submodule.iSup_induction E (motive := fun a => a * b ∈ X) ha ?_ ?_ ?_
    · intro k a h
      exact le_iSup E k (Ideal.mul_mem_right b _ h)
    · rw [zero_mul]
      exact X.zero_mem
    · intro a c ha hc
      rw [add_mul]
      exact X.add_mem ha hc⟩
  have hfixed : X ≤ X * J := by
    apply iSup_le
    intro k
    rw [← hprod k]
    exact Ideal.mul_mono (le_iSup E (k + 1)) le_rfl
  exact hImage (m 1) (le_bot_iff.mp ((le_iSup E 1).trans
    (eq_bot_of_le_mul_jacobson_right hsn X hfixed).le))

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/Kasch.lean)

section

/-! # Right Kasch from left duality and right semi-Noetherianity

A minimal two-sided ideal in each simple left type is killed by the radical on the right,
since otherwise it contradicts right semi-Noetherianity. Semilocality then gives a simple
right ideal inside that two-sided ideal. The annihilator types of simple modules can be
counted as in Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 5.49.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite _root_.NCAdicCompletion MinInjKasch

variable {R : Type*} [Ring R]

theorem isSemisimpleRing_top (h24 : P_24 R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)

/-- For each simple left type, choose a generator of a simple right ideal whose left span has
that type. The type is expressed as the two-sided annihilator of the simple left module. -/
theorem exists_right_atom_of_left_type (hd : P_91.left R) (h24 : P_24 R)
    (hsn : P_176.right R) {m : Ideal R} (hm : m.IsMaximal) :
    ∃ a : R, IsAtom (Ideal.span ({op a} : Set Rᵐᵒᵖ)) ∧
      ∀ x : R, (∀ r, x * r ∈ m) ↔ ∀ r, x * r * a = 0 := by
  let J := Ring.jacobson R
  let H := DualHeart.H m
  have hm' : IsCoatom m := hm.out
  obtain ⟨D, hD, hDH, hDr, hmin⟩ :=
    DualHeart.exists_heart hd hm' (DualHeart.H_ne_bot hd m hm')
  let : D.IsTwoSided := ⟨fun b hb => hDr _ hb b⟩
  have hDJle : D * J ≤ D := Ideal.mul_le_left
  have hDJ : D * J = ⊥ := by
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have he : D * J = D := le_antisymm hDJle <|
      hmin x (hDH (hDJle hx)) hx0 (D * J) (fun y hy r => Ideal.mul_mem_right r _ hy) hx
    exact hD (eq_bot_of_le_mul_jacobson_right hsn D he.ge)
  have hDJzero (x : R) (hx : x ∈ D) (y : R) (hy : y ∈ J) : x * y = 0 :=
    (Submodule.mem_bot _).mp (hDJ ▸ Ideal.mul_mem_mul hx hy)
  have := isSemisimpleRing_top (P_24.symmetric h24 : P_24 Rᵐᵒᵖ)
  have hdle : NCAdicCompletion.opIdeal' D ≤ Ring.socle Rᵐᵒᵖ := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson]
    intro x hx y hy
    rw [← opIdeal_jacobson] at hy
    exact unop_injective (hDJzero x.unop hx y.unop hy)
  have hdne : NCAdicCompletion.opIdeal' D ≠ ⊥ := by
    intro he
    apply hD
    apply eq_bot_iff.mpr
    intro x hx
    have hxo : op x ∈ NCAdicCompletion.opIdeal' D := hx
    rw [he, Submodule.mem_bot] at hxo
    exact (Submodule.mem_bot _).mpr (op_injective hxo)
  obtain ⟨U, hUle, hU⟩ :=
    exists_isSimpleModule_le_of_le_isSemisimpleModule
      (isSemisimpleModule_socle Rᵐᵒᵖ) hdle hdne
  have hUAtom := isSimpleModule_iff_isAtom.mp hU
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUAtom.1
  let a := v.unop
  have haD : a ∈ D := hUle hv
  have hvSpan := Ideal.span_singleton_le_iff_mem U |>.mpr hv
  have hEq : Ideal.span {v} = U :=
    (hUAtom.le_iff.mp hvSpan).resolve_left (span_singleton_ne_bot hv0)
  have haR : IsAtom (Ideal.span ({op a} : Set Rᵐᵒᵖ)) := by
    simp [a, hEq, hUAtom]
  let I : Ideal R :=
    { carrier := {x | ∀ r, x * r * a = 0}
      zero_mem' := fun r => by simp
      add_mem' := fun hx hy r => by simp only [add_mul, hx r, hy r, add_zero]
      smul_mem' := fun c x hx r => by
        change c * x * r * a = 0
        rw [mul_assoc c x r, mul_assoc c, hx r, mul_zero] }
  have hcore (x : R) (hx : ∀ r, x * r ∈ m) : x ∈ I := by
    have hspan (t : R) (ht : t ∈ H) : ∀ r : R, x * r * t = 0 := by
      change t ∈ Ideal.span (DualHeart.V m) at ht
      induction ht using Submodule.span_induction with
      | mem t ht => exact fun r => ht _ (hx r)
      | zero => simp
      | add t u _ _ h₁ h₂ => exact fun r => by rw [mul_add, h₁ r, h₂ r, add_zero]
      | smul c t _ h =>
        intro r
        change x * r * (c * t) = 0
        rw [← mul_assoc, mul_assoc x r c, h (r * c)]
    exact hspan a (hDH haD)
  refine ⟨a, haR, fun x => ⟨hcore x, fun hx r => ?_⟩⟩
  by_contra hxr
  have h1 := one_mem_of_coreL h24 hm I
    (fun x hx b r => by rw [mul_assoc x b r]; exact hx (b * r))
    hcore (show x ∈ I from hx) hxr
  have ha0 : a ≠ 0 := fun he => hv0 (unop_injective he)
  exact ha0 (by simpa using h1 1)

/-- A semilocal left dual ring that is right semi-Noetherian is right Kasch. -/
theorem right_kasch (hd : P_91.left R) (h24 : P_24 R) (hsn : P_176.right R) :
    P_81.right R := by
  classical
  let A : Set (Set R) := {P | ∃ m : Ideal R, m.IsMaximal ∧ P = {x | ∀ r, x * r ∈ m}}
  let tL (k : R) : Set R := {x | ∀ r, x * r * k = 0}
  let tR (k : R) : Set R := {x | ∀ r, k * r * x = 0}
  have hAfin : Finite A := (finite_setOf_coreL h24).to_subtype
  have hcoreR (T : Ideal Rᵐᵒᵖ) (hT : T.IsMaximal) :
      {x : R | ∀ r : Rᵐᵒᵖ, op x * r ∈ T} ∈ A := by
    obtain ⟨m, hm, h⟩ := exists_isMaximal_coreL_eq h24 hT
    exact ⟨m, hm, Set.ext fun x => (h x).symm⟩
  have htrans (k x : R) :
      (∀ r : Rᵐᵒᵖ, op x * r * op k = 0) ↔ x ∈ tR k := by
    constructor
    · intro h r
      simpa only [unop_mul, unop_op, unop_zero, mul_assoc] using congrArg unop (h (op r))
    · intro h r
      apply unop_injective
      simpa only [unop_mul, unop_op, unop_zero, mul_assoc] using h r.unop
  have htrans' (k x : R) :
      (∀ r : Rᵐᵒᵖ, op k * r * op x = 0) ↔ x ∈ tL k := by
    constructor
    · exact fun h r => by simpa [mul_assoc] using congrArg unop (h (op r))
    · exact fun h r => unop_injective (by simpa [mul_assoc] using h r.unop)
  have hg (P : A) : ∃ k : R, IsAtom (Ideal.span ({op k} : Set Rᵐᵒᵖ)) ∧ P.val = tL k := by
    obtain ⟨m, hm, hPm⟩ := P.property
    obtain ⟨k, hk, h⟩ := exists_right_atom_of_left_type hd h24 hsn hm
    exact ⟨k, hk, hPm.trans (Set.ext h)⟩
  choose κ hκa hκ using hg
  have htR (k : R) (hk : IsAtom (Ideal.span ({op k} : Set Rᵐᵒᵖ))) :
      tR k ∈ A := by
    unfold tR
    convert hcoreR _ (isMaximal_leftAnnihilator_of_isAtom hk) using 1
    ext x
    simp only [Set.mem_ofPred_eq, mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    exact (htrans k x).symm
  let g : A → A := fun P => ⟨tR (κ P), htR _ (hκa P)⟩
  have hginj : Function.Injective g := by
    intro P Q he
    have hright : tR (κ P) = tR (κ Q) := congrArg Subtype.val he
    have hmi : P_179.left Rᵐᵒᵖ := P_179_left_of_P_95 (T_475 hd)
    have h := typeR_eq_of_typeL_eq hmi (P_24.symmetric h24) (hκa P) (hκa Q) fun y => by
      rw [← op_unop y, htrans, htrans, hright]
    apply Subtype.ext
    rw [hκ P, hκ Q]
    ext x
    have hx := h (op x)
    rw [htrans', htrans'] at hx
    exact hx
  have hgsurj := Finite.injective_iff_surjective.mp hginj
  apply p81_left_of_forall_isMaximal_ann
  intro T hT
  let C : A := ⟨_, hcoreR T hT⟩
  obtain ⟨P, hP⟩ := hgsurj C
  have hPT : ∀ x : Rᵐᵒᵖ, (∀ r, x * r ∈ T) ↔ ∀ r, x * r * op (κ P) = 0 := by
    intro x
    rw [← op_unop x, htrans]
    exact (Set.ext_iff.mp (congrArg Subtype.val hP) x.unop).symm
  obtain ⟨w, -, hw, hAnn⟩ := exists_mem_span_leftAnn_eq
    (P_24.symmetric h24) hT (hκa P) hPT
  exact ⟨w, hw, fun x hx => (hAnn x).mpr hx⟩

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/CommonSocle.lean)

section

/-! # Common annihilators of radical powers

Left duality and right Kasch give left CS. Because the ring is semilocal, its regular module
decomposes into finitely many primitive columns. Each column is uniform and contains a simple
left ideal generated by an element of the right socle. The left and right socles thus agree,
and induction gives equality of the two annihilators of each radical power.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite _root_.NCAdicCompletion MinInjKasch

variable {R : Type*} [Ring R]

private theorem left_socle_contains_right_socle (hd : P_91.left R) {v : Rᵐᵒᵖ}
    (hv : v ∈ Ring.socle Rᵐᵒᵖ) : v.unop ∈ Ring.socle R := by
  let P := NCAdicCompletion.opIdeal' (Ring.socle R)
  have hle : Ring.socle Rᵐᵒᵖ ≤ P := by
    rw [socle_eq_sSup_atoms]
    apply sSup_le
    intro T hT w hw
    change w.unop ∈ Ring.socle R
    by_cases hw0 : w = 0
    · simp [hw0]
    have hspan : Ideal.span {w} = T := by
      exact (hT.le_iff.mp (span_singleton_le_iff.2 hw)).resolve_left (span_singleton_ne_bot hw0)
    have hwAtom : IsAtom (Ideal.span {w}) := hspan ▸ hT
    apply (show Ideal.span {w.unop} ≤ Ring.socle R from ?_) (Ideal.mem_span_singleton_self _)
    rw [socle_eq_sSup_atoms]
    apply le_sSup
    exact isAtom_unop_of_isAtom (P_179_left_of_P_95 (R := Rᵐᵒᵖ) (T_475 hd)) hwAtom
  exact hle hv

/-- A primitive column has a simple socle generated by an element of the right socle. -/
theorem exists_socleColumn (hd : P_91.left R) (hK : P_81.right R) {e : R}
    (hprim : TauCeti.IsPrimitiveIdempotent e) :
    ∃ v : R, Submodule.map (LinearMap.toSpanSingleton R R e) (Ring.socle R) = Ideal.span {v} ∧
      IsAtom (Ideal.span {v}) ∧ ∀ j ∈ Ring.jacobson R, v * j = 0 := by
  have hcs := isCSRing_of_P_110 (DualKasch.P_110_left_of_P_91_left_of_P_81_right hd hK)
  have hei := hprim.isIdempotentElem
  let B : Ideal Rᵐᵒᵖ := Ideal.span {op (1 - e)}
  have hBne : B ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rᵐᵒᵖ) ∈ B := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    have hr' : (1 - e) * r.unop = 1 := congrArg unop hr
    have hezero : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hei.eq, sub_self]
    exact hprim.ne_zero <| by
      calc e = e * ((1 - e) * r.unop) := by rw [hr', mul_one]
        _ = 0 := by rw [← mul_assoc, hezero, zero_mul]
  obtain ⟨M, hM, hBM⟩ := Ideal.exists_le_maximal B hBne
  obtain ⟨v, hv, hva⟩ := exists_kasch_elem hK hM
  have hve : v.unop * e = v.unop := by
    have h := (hva (op (1 - e))).mpr (hBM (Ideal.mem_span_singleton_self _))
    have hh : v.unop * (1 - e) = 0 := congrArg unop h
    rw [mul_sub, mul_one, sub_eq_zero] at hh
    exact hh.symm
  let V : Ideal R := Ideal.span {v.unop}
  have hVAtom : IsAtom V :=
    isAtom_unop_of_isAtom (P_179_left_of_P_95 (R := Rᵐᵒᵖ) (T_475 hd)) hv
  have hVle : V ≤ Ideal.span {e} :=
    span_singleton_le_iff.2 ((TauCeti.mem_span_singleton_iff_mul_eq_self hei).2 hve)
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R e
  have hSle : Ring.socle R ≤ Submodule.comap f V := by
    rw [socle_eq_sSup_atoms]
    apply sSup_le
    intro A hA
    apply Submodule.map_le_iff_le_comap.mp
    by_cases hzero : Submodule.map f A = ⊥
    · simp [hzero]
    have hAle : Submodule.map f A ≤ Ideal.span {e} := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hz
      exact Ideal.mem_span_singleton'.2 ⟨a, rfl⟩
    have hAtom := IsAtom.map_of_ne_bot hA f hzero
    have hbot := CSOrthFinite.inf_ne_bot_of_le_span hcs hprim hAle hVle hzero hVAtom.1
    have hEq : Submodule.map f A ⊓ V = Submodule.map f A :=
      (hAtom.le_iff.mp inf_le_left).resolve_left hbot
    exact hEq ▸ inf_le_right
  have hvS : v.unop ∈ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact (le_sSup hVAtom : V ≤ sSup {N : Ideal R | IsAtom N})
      (Ideal.mem_span_singleton_self v.unop)
  have heq : Submodule.map f (Ring.socle R) = V := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 hSle) ?_
    apply span_singleton_le_iff.2
    exact Submodule.mem_map.2 ⟨v.unop, hvS, by change v.unop * e = v.unop; exact hve⟩
  have hva' : ∀ j ∈ Ring.jacobson R, v.unop * j = 0 := by
    intro j hj
    have := (hva (op j)).mpr (Ring.jacobson_le_of_isMaximal M
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj))
    exact congrArg unop this
  exact ⟨v.unop, heq, hVAtom, hva'⟩

private theorem eq_mul_jacobson_zero_of_leftSocle (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) {s j : R} (hs : s ∈ Ring.socle R) (hj : j ∈ Ring.jacobson R) :
    s * j = 0 := by
  obtain ⟨l, hprim, -, -, hsum⟩ :=
    exists_splitsIntoPrimitives_one (orthogonallyFinite_of_isArtinianRing_quotient h24)
  have hpiece (e : R) (he : e ∈ l) : (s * e) * j = 0 := by
    obtain ⟨v, hV, -, hv⟩ := exists_socleColumn hd hK (hprim e he)
    have hse : s * e ∈ Ideal.span {v} :=
      hV ▸ Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton R R e) hs
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hse
    rw [← hr, mul_assoc, hv j hj, mul_zero]
  have ht (w : List R) (hw : ∀ e ∈ w, (s * e) * j = 0) : (s * w.sum) * j = 0 := by
    induction w with
    | nil => simp
    | cons e w ih =>
      rw [List.sum_cons, mul_add, add_mul, hw e (by simp), zero_add]
      exact ih fun f hf => hw f (by simp [hf])
  simpa [hsum] using ht l hpiece

theorem layerAnn_one_eq_rightAnnihilator (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) : layerAnn R 1 = rightAnnihilatorIdeal (Ring.jacobson R) := by
  have := isSemisimpleRing_top h24
  have := isSemisimpleRing_top (P_24.symmetric h24 : P_24 Rᵐᵒᵖ)
  ext a
  rw [mem_layerAnn, Submodule.pow_one, ← socle_eq_rightAnnihilatorIdeal_jacobson]
  constructor
  · intro ha
    apply left_socle_contains_right_socle hd (v := op a)
    rw [socle_eq_rightAnnihilatorIdeal_jacobson]
    intro x hx
    rw [← opIdeal_jacobson] at hx
    exact unop_injective (ha x.unop hx)
  · exact fun ha j hj => eq_mul_jacobson_zero_of_leftSocle hd h24 hK ha hj

/-- On a semilocal left dual right Kasch ring the two annihilators of every radical power agree. -/
theorem layerAnn_eq_rightAnnihilator (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) (n : ℕ) :
    layerAnn R n = rightAnnihilatorIdeal (Ring.jacobson R ^ n) := by
  induction n with
  | zero =>
    ext a
    rw [mem_layerAnn, mem_rightAnnihilatorIdeal, Submodule.pow_zero, Ideal.one_eq_top]
    exact ⟨fun h => by have hzero := h 1 trivial; simp at hzero; simp [hzero],
      fun h => by have hzero := h 1 trivial; simp at hzero; simp [hzero]⟩
  | succ n ih =>
    let J := Ring.jacobson R
    have h1 (a : R) : (∀ x ∈ J, a * x = 0) ↔ (∀ x ∈ J, x * a = 0) := by
      rw [← mem_rightAnnihilatorIdeal, ← layerAnn_one_eq_rightAnnihilator hd h24 hK,
        mem_layerAnn, Submodule.pow_one]
    have hn (a : R) : (∀ x ∈ J ^ n, a * x = 0) ↔ (∀ x ∈ J ^ n, x * a = 0) := by
      rw [← mem_rightAnnihilatorIdeal, ← ih, mem_layerAnn]
    ext a
    rw [mem_layerAnn, mem_rightAnnihilatorIdeal]
    change (∀ x ∈ J ^ (n + 1), a * x = 0) ↔ (∀ x ∈ J ^ (n + 1), x * a = 0)
    constructor
    · intro ha x hx
      rw [Submodule.pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (by simp +contextual [add_mul])
      rw [mul_assoc]
      apply (hn (z * a)).1 (fun w hw => ?_) _ hy
      rw [mul_assoc]
      exact (h1 (a * w)).1
        (fun v hv => by
          rw [mul_assoc]
          apply ha
          rw [Submodule.pow_succ]
          exact Ideal.mul_mem_mul hw hv)
        _ hz
    · intro ha x hx
      rw [Submodule.pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (by simp +contextual [mul_add])
      rw [← mul_assoc]
      apply (h1 (a * y)).2 (fun w hw => ?_) _ hz
      rw [← mul_assoc]
      exact (hn (w * a)).2
        (fun v hv => by
          rw [← mul_assoc]
          apply ha
          rw [Submodule.pow_succ]
          exact Ideal.mul_mem_mul hv hw)
        _ hy

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/BasicCorner.lean)

section

/-! # Reduction to a basic semiperfect ring

A full corner with a product of division rings as its radical quotient retains the
hypotheses of the semiprimary criterion. Semiprimaryness then passes back across
the Morita equivalence.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite RingRelationMeta

universe u

/-- Only basic semiperfect rings need the radical layer argument. -/
theorem semiprimary_of_basic_case
    (basicCase : ∀ {A : Type u} [Ring A], P_91.left A → P_24 A → P_176.right A →
      P_99.right A → ∀ {n : ℕ} {D : Fin n → Type u} [∀ i, DivisionRing (D i)],
        (A ⧸ Ring.jacobson A ≃+* ∀ i, D i) → P_20 A)
    {R : Type u} [Ring R] (hd : P_91.left R) (h24 : P_24 R)
    (hsn : P_176.right R) (hs : P_99.right R) : P_20 R := by
  let : TauCeti.IsSemiperfectRing R := (P_25_iff_tc).mp
    (DualKasch.P_25_P_101_left_of_P_91_left_of_P_81_right hd (right_kasch hd h24 hsn)).1
  obtain ⟨e, he, hfull, n, D, hD, ⟨E⟩⟩ := Corner.exists_basic_idempotent R
  let : ∀ i, DivisionRing (D i) := hD
  have hc : P_20 he.Corner :=
    basicCase (MP_8_P_91 he hfull hd) (MP_7_P_24 he h24)
      (P_176.well_defined (cornerOp he).symm (MP_7_P_176 (idemOp he) hsn))
      (P_99.well_defined (cornerOp he).symm (MP_8_P_99 (idemOp he) (span_op_eq_top hfull) hs)) E
  let : Algebra ℤ he.Corner := Ring.toIntAlgebra _
  have hmp : MP_1.{u} P_20 := MP_1_of_MP_2_and_MP_8 MP_2_P_20 MP_8_P_20
  exact hmp (Corner.corner_isMoritaEquivalent he hfull).symm hc

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/LayerReduction.lean)

section

/-! # Reduction to the ascending chain condition on radical layers

The interval of two-sided ideals above a radical power has ACC if the previous interval
and the intervening radical layer do. In such an interval, the double right annihilator
of the bottom is the bottom, by iterating the strict order embedding. This supplies
the annihilator equalities used in the next layer.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite _root_.NCAdicCompletion

variable {R : Type*} [Ring R]

/-- View an ideal with two-sided closure in the lattice of two-sided ideals. -/
def asTwoSided (I : Ideal R) [I.IsTwoSided] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' I I.zero_mem I.add_mem I.neg_mem (fun {x} {_} h => I.mul_mem_left x h) (fun {_} {x} h => I.mul_mem_right x h)

@[simp] theorem mem_asTwoSided {I : Ideal R} [I.IsTwoSided] {x : R} :
    x ∈ asTwoSided I ↔ x ∈ I := by simp [asTwoSided]

@[simp] theorem asTwoSided_asIdeal (I : Ideal R) [I.IsTwoSided] :
    (asTwoSided I).asIdeal = I := by
  ext x
  simp

/-- All increasing sequences in the indicated interval of two-sided ideals stabilize. -/
def IntervalACC (lo hi : TwoSidedIdeal R) : Prop :=
  ∀ f : ℕ → TwoSidedIdeal R, Monotone f → (∀ n, lo ≤ f n) → (∀ n, f n ≤ hi) →
    ∃ m, ∀ n ≥ m, f n = f m

theorem intervalACC_of_eq (I : TwoSidedIdeal R) : IntervalACC I I :=
  fun _f _ hlo hhi => ⟨0, fun n _ => (le_antisymm (hhi n) (hlo n)).trans
    (le_antisymm (hhi 0) (hlo 0)).symm⟩

theorem intervalACC_top_of_chain {A B : TwoSidedIdeal R} (hABle : A ≤ B)
    (hAB : IntervalACC A B) (hBt : IntervalACC B ⊤) : IntervalACC A ⊤ := by
  intro f hf hlo _
  obtain ⟨p, hp⟩ := hAB (fun n => f n ⊓ B) (fun _ _ h => inf_le_inf_right B (hf h))
    (fun n => le_inf (hlo n) hABle) (fun _ => inf_le_right)
  obtain ⟨q, hq⟩ := hBt (fun n => f n ⊔ B) (fun _ _ h => sup_le_sup_right (hf h) B)
    (fun _ => le_sup_right) (fun _ => le_top)
  let m := max p q
  refine ⟨m, fun n hn => le_antisymm (fun x hx => ?_) (hf hn)⟩
  have hp' : f n ⊓ B = f m ⊓ B := (hp n ((le_max_left _ _).trans hn)).trans
    (hp m (le_max_left _ _)).symm
  have hq' : f n ⊔ B = f m ⊔ B := (hq n ((le_max_right _ _).trans hn)).trans
    (hq m (le_max_right _ _)).symm
  have hxs : x ∈ f m ⊔ B := hq' ▸ TwoSidedIdeal.mem_sup_left hx
  obtain ⟨y, hy, z, hz, hyz⟩ := TwoSidedIdeal.mem_sup.mp hxs
  have hzf : z ∈ f n := by
    rw [show z = x - y from eq_sub_of_add_eq' hyz]
    exact (f n).sub_mem hx (hf hn hy)
  have hz' : z ∈ f n ⊓ B := ⟨hzf, hz⟩
  exact hyz ▸ (f m).add_mem hy ((show f m ⊓ B ≤ f m from inf_le_left) (hp' ▸ hz'))

/-- A strict order embedding sending the bottom of an ACC upper interval into that interval
must fix the bottom. -/
theorem eq_of_strictMono_of_intervalACC {A : TwoSidedIdeal R}
    (hA : IntervalACC A ⊤) {φ : TwoSidedIdeal R → TwoSidedIdeal R}
    (hφ : StrictMono φ) (h : A ≤ φ A) : φ A = A := by
  by_contra hn
  let f : ℕ → TwoSidedIdeal R := Nat.rec A (fun _ I => φ I)
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero => exact lt_of_le_of_ne h (Ne.symm hn)
    | succ n ih => exact hφ ih
  obtain ⟨m, hm⟩ := hA f hf.monotone (fun n => hf.monotone (Nat.zero_le n)) (fun _ => le_top)
  exact (hf (Nat.lt_succ_self m)).ne (hm (m + 1) m.le_succ).symm

/-- The right annihilator in the two-sided ideal lattice. -/
def annRight (I : TwoSidedIdeal R) : TwoSidedIdeal R := by
  let J := rightAnnihilatorIdeal I.asIdeal
  let : J.IsTwoSided := ⟨fun b ha x hx => by
    rw [← mul_assoc, ha x hx, zero_mul]⟩
  exact asTwoSided J

@[simp] theorem mem_annRight {I : TwoSidedIdeal R} {x : R} :
    x ∈ annRight I ↔ ∀ a ∈ I, a * x = 0 := by simp [annRight]

theorem annRight_strictAnti (hd : P_91.left R) : StrictAnti (annRight (R := R)) := by
  intro I K h
  have hle : annRight K ≤ annRight I := fun _ hx => mem_annRight.mpr (fun a ha => mem_annRight.mp hx a (h.le ha))
  refine lt_of_le_of_ne hle fun he => ?_
  have hAnn : rAnnOp K.asIdeal = rAnnOp I.asIdeal := by
    ext x
    change (∀ a ∈ K, a * x.unop = 0) ↔ (∀ a ∈ I, a * x.unop = 0)
    rw [← mem_annRight, ← mem_annRight, he]
  have hEq := congrArg lAnnOp hAnn
  rw [lAnnOp_rAnnOp hd, lAnnOp_rAnnOp hd] at hEq
  apply h.ne
  ext x
  exact (SetLike.ext_iff.mp hEq x).symm

/-- The radical power in the two-sided ideal lattice. -/
def radicalPower (R : Type*) [Ring R] (n : ℕ) : TwoSidedIdeal R :=
  asTwoSided (Ring.jacobson R ^ n)

@[simp] theorem mem_radicalPower {n : ℕ} {x : R} :
    x ∈ radicalPower R n ↔ x ∈ Ring.jacobson R ^ n := mem_asTwoSided

theorem radicalPower_succ_le (n : ℕ) : radicalPower R (n + 1) ≤ radicalPower R n :=
  fun _ hx => mem_radicalPower.mpr (Ideal.pow_le_pow_right n.le_succ (mem_radicalPower.mp hx))

theorem intervalACC_top_at_zero : IntervalACC (radicalPower R 0) ⊤ := by
  have he : radicalPower R 0 = ⊤ := by
    ext x
    simp [Submodule.pow_zero, Ideal.one_eq_top]
  rw [he]
  exact intervalACC_of_eq _

/-- The first quotient is semisimple, giving ACC on its left ideals. -/
theorem intervalACC_top_at_one (h24 : P_24 R) : IntervalACC (radicalPower R 1) ⊤ := by
  intro f hf hlo _
  let J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  have := isSemisimpleRing_top h24
  let F : ℕ →o Ideal (R ⧸ J) :=
    ⟨fun n => (f n).asIdeal.map π, fun _ _ h => Ideal.map_mono (TwoSidedIdeal.asIdeal.monotone (hf h))⟩
  have hcomap (n : ℕ) : (F n).comap π = (f n).asIdeal := by
    change Ideal.comap π (Ideal.map π (f n).asIdeal) = _
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective]
    change (f n).asIdeal ⊔ RingHom.ker π = _
    rw [Ideal.mk_ker]
    apply sup_eq_left.mpr
    intro x hx
    apply TwoSidedIdeal.mem_asIdeal.mpr (hlo n (mem_radicalPower.mpr ?_))
    simpa [Submodule.pow_one] using hx
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr (by infer_instance) F
  refine ⟨m, fun n hn => ?_⟩
  have hEq := congrArg (Ideal.comap π) (hm n hn)
  rw [hcomap, hcomap] at hEq
  ext x
  exact (SetLike.ext_iff.mp hEq x).symm

theorem rAnnOp_layerAnn_of_intervalACC (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R) {n : ℕ} (hacc : IntervalACC (radicalPower R n) ⊤) :
    rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n) := by
  have h := layerAnn_eq_rightAnnihilator hd h24 hK n
  let φ : TwoSidedIdeal R → TwoSidedIdeal R := fun I => annRight (annRight I)
  have hφ : StrictMono φ := fun _ _ hIK => annRight_strictAnti hd (annRight_strictAnti hd hIK)
  have hle : radicalPower R n ≤ φ (radicalPower R n) := by
    intro x hx
    change x ∈ annRight (annRight (radicalPower R n))
    rw [mem_annRight]
    intro a ha
    rw [mem_annRight] at ha
    have ha' : a ∈ rightAnnihilatorIdeal (Ring.jacobson R ^ n) :=
      fun b hb => ha b (mem_radicalPower.mpr hb)
    exact mem_layerAnn.mp (h.symm ▸ ha') x (mem_radicalPower.mp hx)
  have he := eq_of_strictMono_of_intervalACC hacc hφ hle
  ext x
  change (∀ a ∈ layerAnn R n, a * x.unop = 0) ↔ x.unop ∈ Ring.jacobson R ^ n
  rw [h]
  simpa only [φ, mem_annRight, mem_radicalPower, mem_rightAnnihilatorIdeal] using
    SetLike.ext_iff.mp he x.unop

/-- An ACC hypothesis on each radical layer gives ACC above every radical power. -/
theorem intervalACC_radicalPowers (hd : P_91.left R) (h24 : P_24 R)
    (hK : P_81.right R)
    (hstep : ∀ n, rAnnOp (layerAnn R n) = NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n) →
      IntervalACC (radicalPower R (n + 1)) (radicalPower R n)) :
    ∀ n, IntervalACC (radicalPower R n) ⊤ := by
  intro n
  induction n with
  | zero => exact intervalACC_top_at_zero
  | succ n ih =>
    exact intervalACC_top_of_chain (radicalPower_succ_le n)
      (hstep n (rAnnOp_layerAnn_of_intervalACC hd h24 hK ih)) ih

/-- An ACC above a radical power also holds for the corresponding opposite-ring ideals. -/
theorem opposite_chain_stabilizes {k : ℕ} (hacc : IntervalACC (radicalPower R k) ⊤)
    (f : ℕ → Ideal Rᵐᵒᵖ) (hf : Monotone f) (ht : ∀ n, (f n).IsTwoSided)
    (hle : ∀ n, NCAdicCompletion.opIdeal' (Ring.jacobson R ^ k) ≤ f n) :
    ∃ m, ∀ n ≥ m, f n = f m := by
  let F (n : ℕ) : TwoSidedIdeal R :=
    have : (f n).IsTwoSided := ht n
    (asTwoSided (f n)).unop
  have hmem {n : ℕ} {x : R} : x ∈ F n ↔ op x ∈ f n := by simp [F]
  have hF : Monotone F := fun _ _ h _ hx => hmem.mpr (hf h (hmem.mp hx))
  obtain ⟨m, hm⟩ := hacc F hF (fun n _ hx => hmem.mpr (hle n (mem_radicalPower.mp hx))) (fun _ => le_top)
  exact ⟨m, fun n hn => by
    ext x
    rw [← op_unop x, ← hmem, ← hmem, hm n hn]⟩

end DartLean.SemilocalDualRadical

end

-- (merged from DartLean/Slop/RingTheorems/T_102120/BlockPairing.lean)

section

/-! # Compression of a pairing to one division-ring block

When a left coordinate of the target matches a unique right coordinate, both
the injectivity and the kernel-representation property of multiplication
persist upon compressing to the matched block.
-/

namespace DartLean.SemilocalDualRadical

open MulOpposite

universe u v

variable {ι : Type*} [DecidableEq ι] {D : ι → Type u} [∀ i, DivisionRing (D i)]


variable {U V S : Type u}
  [AddCommGroup U] [Module (∀ i, D i) U] [Module (∀ i, D i)ᵐᵒᵖ U] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ U]
  [AddCommGroup V] [Module (∀ i, D i) V] [Module (∀ i, D i)ᵐᵒᵖ V] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [AddCommGroup S] [Module (∀ i, D i) S] [Module (∀ i, D i)ᵐᵒᵖ S] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S]

/-- A bimodule multiplication pairing, including compatibility with the middle action. -/
structure BimodulePairing (A : Type v) (U V S : Type u) [Ring A]
    [AddCommGroup U] [Module A U] [Module Aᵐᵒᵖ U]
    [AddCommGroup V] [Module A V] [Module Aᵐᵒᵖ V]
    [AddCommGroup S] [Module A S] [Module Aᵐᵒᵖ S] where
  map : V →+ (U →ₗ[A] S)
  balanced : ∀ (a : A) (v : V) (x : U), map (a • v) x = map v (op a • x)
  map_op_smul : ∀ (a : Aᵐᵒᵖ) (v : V) (x : U), map (a • v) x = a • map v x

namespace BimodulePairing

variable (p : BimodulePairing (∀ i, D i) U V S) {i j k : ι}

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ U] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S] in
theorem map_mem_basicBlock (v : basicBlock D V j k) (x : basicBlock D U i j) :
    p.map (v : V) (x : U) ∈ basicBlock D S i k := by
  constructor
  · rw [← map_smul, basicIdem_smul_coe]
  · rw [← p.map_op_smul, op_basicIdem_smul_coe]

/-- A pairing with values on the `(i,k)` line gives a functional over `D i`. -/
def compressedFunctional (line : basicBlock D S i k ≃ₗ[D i] D i)
    (v : basicBlock D V j k) : basicBlock D U i j →ₗ[D i] D i :=
  let f : basicBlock D U i j →ₗ[D i] basicBlock D S i k :=
    { toFun := fun x => ⟨p.map (v : V) (x : U), map_mem_basicBlock p v x⟩
      map_add' x y := Subtype.ext (map_add (p.map (v : V)) (x : U) (y : U))
      map_smul' a x := Subtype.ext <| by
        change p.map (v : V) (Pi.single i a • (x : U)) =
          Pi.single i a • p.map (v : V) (x : U)
        exact map_smul (p.map (v : V)) _ _ }
  line.toLinearMap.comp f

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V] in
theorem compressedFunctional_eq_zero_iff (line : basicBlock D S i k ≃ₗ[D i] D i)
    (v : basicBlock D V j k) (x : basicBlock D U i j) :
    p.compressedFunctional line v x = 0 ↔ p.map (v : V) (x : U) = 0 := by
  change line ⟨_, map_mem_basicBlock p v x⟩ = 0 ↔ _
  constructor
  · intro h
    exact congrArg Subtype.val (line.injective (h.trans (map_zero line).symm))
  · intro h
    have hz : (⟨p.map (v : V) (x : U), map_mem_basicBlock p v x⟩ : basicBlock D S i k) = 0 :=
      Subtype.ext h
    rw [hz, map_zero]

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ U] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S] in
private theorem map_project_right (v : basicBlock D V j k) (x : U) :
    p.map (v : V) (op (basicIdem D j) • x) = p.map (v : V) x := by
  rw [← p.balanced, basicIdem_smul_coe]

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ U] [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V]
  [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ S] in
private theorem map_project_left (v : V) (x : basicBlock D U i j) :
    p.map (basicIdem D j • v) (x : U) = p.map v (x : U) := by
  rw [p.balanced, op_basicIdem_smul_coe]

omit [SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ V] in
/-- Under uniqueness of left support on the selected right coordinate, the
compressed pairing retains injectivity in the right variable. -/
theorem compressedFunctional_injective (line : basicBlock D S i k ≃ₗ[D i] D i)
    (hleft : ∀ s : S, op (basicIdem D k) • s = s → basicIdem D i • s = s)
    (hinj : Function.Injective p.map) :
    Function.Injective (p.compressedFunctional (j := j) line) := by
  have hex (v : basicBlock D V j k) (x : U) :
      p.map (v : V) (basicProject D U i j x : U) = p.map (v : V) x := by
    change p.map (v : V) (basicIdem D i • (op (basicIdem D j) • x)) = _
    rw [map_smul, map_project_right p v x]
    exact hleft _ (by rw [← p.map_op_smul, op_basicIdem_smul_coe])
  intro v w h
  apply Subtype.ext
  apply hinj
  ext x
  rw [← hex v x, ← hex w x]
  have he := LinearMap.congr_fun h (basicProject D U i j x)
  change line ⟨_, map_mem_basicBlock p v _⟩ = line ⟨_, map_mem_basicBlock p w _⟩ at he
  exact congrArg Subtype.val (line.injective he)

/-- Under uniqueness of right support on the selected left coordinate, the
compressed pairings meet every nonzero output line. -/
theorem compressedFunctional_meets_lines (line : basicBlock D S i k ≃ₗ[D i] D i)
    (hright : ∀ s : S, basicIdem D i • s = s → op (basicIdem D k) • s = s)
    (hcut : letI : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
      ∀ f : U →ₗ[∀ i, D i] D i, Function.Surjective f → ∃ v, (p.map v).ker = f.ker)
    (f : basicBlock D U i j →ₗ[D i] D i) :
    ∃ a : D i, a ≠ 0 ∧ ∃ v, op a • f = p.compressedFunctional line v := by
  by_cases hf : f = 0
  · subst f
    refine ⟨1, one_ne_zero, 0, ?_⟩
    ext x
    rw [smul_zero, LinearMap.zero_apply, eq_comm, p.compressedFunctional_eq_zero_iff]
    exact LinearMap.congr_fun (map_zero p.map) (x : U)
  let : Module (∀ i, D i) (D i) := Module.compHom _ (Pi.evalRingHom D i)
  let F : U →ₗ[∀ i, D i] D i := basicExtend D U i j f
  have hf' : Function.Surjective F := by
    intro a
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    refine ⟨( (a * (f x)⁻¹) • x : basicBlock D U i j), ?_⟩
    change f (basicProject D U i j (((a * (f x)⁻¹) • x : basicBlock D U i j) : U)) = a
    rw [basicProject_coe, map_smul]
    change a * (f x)⁻¹ * f x = a
    rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
  obtain ⟨v, hker⟩ := hcut F hf'
  let w := basicProject D V j k v
  have heval (x : basicBlock D U i j) : p.map (w : V) (x : U) = p.map v (x : U) := by
    change p.map (basicIdem D j • (op (basicIdem D k) • v)) (x : U) = _
    rw [map_project_left p, p.map_op_smul]
    exact hright _ (by rw [← map_smul, basicIdem_smul_coe])
  have heq : (p.compressedFunctional line w).ker = f.ker := by
    ext x
    rw [LinearMap.mem_ker, p.compressedFunctional_eq_zero_iff, heval,
      ← LinearMap.mem_ker, hker, LinearMap.mem_ker, LinearMap.mem_ker]
    change f (basicProject D U i j x) = 0 ↔ f x = 0
    rw [basicProject_coe]
  have hnonzero : p.compressedFunctional line w ≠ 0 := by
    intro h
    apply hf
    apply LinearMap.ker_eq_top.mp
    rw [← heq, h, LinearMap.ker_zero]
  obtain ⟨a, ha, h⟩ := exists_op_smul_eq_of_ker_eq hf hnonzero heq.symm
  exact ⟨a, ha, w, h⟩

end BimodulePairing

end DartLean.SemilocalDualRadical

end
