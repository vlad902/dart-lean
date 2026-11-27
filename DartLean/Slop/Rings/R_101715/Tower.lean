module

public import DartLean.Slop.Rings.R_101715.StepData
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! # R_101715: the tower of division rings and the stages `Rₙ`

Given a `StepData` `S` (in the application `B D = A₁(D)`, `y = y`), this file builds

* the division rings `Dₙ = stage S n`: `D₀ = ℚ`, `Dₙ₊₁ = Frac (Bₙ)` with `Bₙ = S.B Dₙ`
  (left Ore fractions, `OreLocalization (Bₙ)⁰ Bₙ`);
* the ring maps `Dₙ → Bₙ → Dₙ₊₁` (`S.ι`, `toFrac`) and their composite `step S n : Dₙ →+* Dₙ₊₁`;
* the stages `Rstage S n : Subring Dₙ`: `R₀ = ℚ`, `Rₙ₊₁ = Rₙ ⊕ Bₙ yₙ` (viewed in `Dₙ₊₁`);
* the transition `Rstep S n : Rₙ →+* Rₙ₊₁` and the retraction `proj S n : Rₙ₊₁ →+* Rₙ`
  (`r + b y ↦ r`), with `proj ∘ Rstep = id`.

The one-step algebra is done once for an arbitrary `D : DivRing0` and an arbitrary subring
`T ⊆ D`: `StepData.ext S D T = {ι t + b y : t ∈ T, b ∈ B D}` is a subring of `B D`, its
decomposition `ι t + b y` is unique, and `StepData.extProj` is the ring map `ι t + b y ↦ t`.

## Indexing

The description (indexed from 1) writes `R₀ = ℚ = D₁`, `Bₙ = A₁(Dₙ)`, `Dₙ₊₁ = Frac Bₙ`,
`Rₙ = Rₙ₋₁ ⊕ Bₙ yₙ` (`n ≥ 1`).
Here the division rings, Weyl algebras and generators are indexed from `0`:
Lean `stage S n` is `Dₙ₊₁`, Lean `S.B (stage S n)` is `Bₙ₊₁`, Lean `yₙ` is `yₙ₊₁`,
while the stages agree: Lean `Rstage S n` is `Rₙ` (`Rₙ₊₁ = Rₙ ⊕ B_{n} y_{n}` in Lean indexing).
-/

namespace DartLean

namespace R_101715

open OreLocalization nonZeroDivisors

namespace StepData

variable (S : StepData) (D : DivRing0)

instance instIsDomainB : IsDomain (S.B D) := S.isDomain D

instance instOreSetB : OreSet (S.B D)⁰ := S.oreSet D

instance instCharZeroB : CharZero (S.B D) := S.charZero D

/-! ### The fraction division ring `Frac (B D)` -/

/-- The left Ore fraction division ring `Frac (B D) = (B D)[(B D)⁰⁻¹]`. -/
abbrev FracB : Type := OreLocalization (S.B D)⁰ (S.B D)

/-- The inclusion `B D → Frac (B D)`. -/
noncomputable abbrev toFrac : S.B D →+* S.FracB D := numeratorRingHom

theorem toFrac_injective : Function.Injective (S.toFrac D) :=
  numeratorHom_inj fun _ hs _ h => (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero hs)

instance instCharZeroFracB : CharZero (S.FracB D) :=
  charZero_of_injective_ringHom (S.toFrac_injective D)

/-- `Frac (B D)` as a `DivRing0`. -/
noncomputable def frac : DivRing0 := ⟨S.FracB D⟩

/-! ### The one-step extension `ι T ⊕ B y` -/

variable {D} in
/-- `Bᵧ T = {ι t + b y : t ∈ T, b ∈ B D}`, a subring of `B D` for any subring `T ⊆ D`. -/
def ext (T : Subring D) : Subring (S.B D) where
  carrier := {x | ∃ t ∈ T, ∃ b : S.B D, x = S.ι D t + b * S.y D}
  zero_mem' := ⟨0, T.zero_mem, 0, by simp⟩
  one_mem' := ⟨1, T.one_mem, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨t, ht, b, rfl⟩ ⟨t', ht', b', rfl⟩
    exact ⟨t + t', T.add_mem ht ht', b + b', by simp only [map_add, add_mul]; abel⟩
  neg_mem' := by
    rintro _ ⟨t, ht, b, rfl⟩
    exact ⟨-t, T.neg_mem ht, -b, by simp only [map_neg, neg_mul]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨t, ht, b, rfl⟩ ⟨t', ht', b', rfl⟩
    refine ⟨t * t', T.mul_mem ht ht', S.ι D t * b' + b * S.ι D t' + b * S.y D * b', ?_⟩
    have hc := S.y_comm D t'
    simp only [map_mul, add_mul, mul_add, mul_assoc]
    rw [← hc]
    abel

variable {D}

theorem mem_ext {T : Subring D} {x : S.B D} :
    x ∈ S.ext T ↔ ∃ t ∈ T, ∃ b : S.B D, x = S.ι D t + b * S.y D := Iff.rfl

theorem ι_add_mul_y_mem_ext {T : Subring D} {t : D} (ht : t ∈ T) (b : S.B D) :
    S.ι D t + b * S.y D ∈ S.ext T := ⟨t, ht, b, rfl⟩

theorem ι_mem_ext {T : Subring D} {t : D} (ht : t ∈ T) : S.ι D t ∈ S.ext T :=
  ⟨t, ht, 0, by simp⟩

theorem mul_y_mem_ext (T : Subring D) (b : S.B D) : b * S.y D ∈ S.ext T :=
  ⟨0, T.zero_mem, b, by simp⟩

theorem ι_injective : Function.Injective (S.ι D) := (S.ι D).injective

/-- The `D`-component of `ι t + b y` is unique. -/
theorem eq_of_ι_add_mul_y_eq {t t' : D} {b b' : S.B D}
    (h : S.ι D t + b * S.y D = S.ι D t' + b' * S.y D) : t = t' := by
  rw [← sub_eq_zero]
  refine S.eq_zero_of_ι_eq_mul_y D (t - t') (b' - b) ?_
  rw [map_sub, sub_mul, sub_eq_sub_iff_add_eq_add, h, add_comm]

/-- If moreover `y ≠ 0` (true for the Weyl algebra), the `B y`-component is unique too. -/
theorem eq_of_ι_add_mul_y_eq' (hy : S.y D ≠ 0) {t t' : D} {b b' : S.B D}
    (h : S.ι D t + b * S.y D = S.ι D t' + b' * S.y D) : b = b' := by
  have ht := S.eq_of_ι_add_mul_y_eq h
  subst ht
  exact mul_right_cancel₀ hy (add_left_cancel h)

/-- `ι t + b y = 0` forces `t = 0`. -/
theorem eq_zero_of_ι_add_mul_y_eq_zero {t : D} {b : S.B D} (h : S.ι D t + b * S.y D = 0) :
    t = 0 :=
  S.eq_of_ι_add_mul_y_eq (t' := 0) (b' := 0) (by simpa using h)

/-- The `D`-component of an element of `ext T`. -/
noncomputable def extComp {T : Subring D} (x : S.ext T) : T :=
  ⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩

theorem extComp_spec {T : Subring D} (x : S.ext T) :
    ∃ b : S.B D, (x : S.B D) = S.ι D (S.extComp x) + b * S.y D :=
  (Classical.choose_spec x.property).2

theorem extComp_eq {T : Subring D} (x : S.ext T) {t : D} {b : S.B D}
    (h : (x : S.B D) = S.ι D t + b * S.y D) : (S.extComp x : D) = t := by
  obtain ⟨b', hb'⟩ := S.extComp_spec x
  exact S.eq_of_ι_add_mul_y_eq (hb'.symm.trans h)

/-- The retraction `ext T →+* T`, `ι t + b y ↦ t` (its kernel is the left ideal `B y ∩ ext T`). -/
noncomputable def extProj (T : Subring D) : S.ext T →+* T where
  toFun := S.extComp
  map_one' := Subtype.ext <| S.extComp_eq 1 (b := 0) (by simp)
  map_zero' := Subtype.ext <| S.extComp_eq 0 (b := 0) (by simp)
  map_add' x x' := by
    obtain ⟨b, hb⟩ := S.extComp_spec x
    obtain ⟨b', hb'⟩ := S.extComp_spec x'
    refine Subtype.ext (S.extComp_eq _ (b := b + b') ?_)
    simp only [Subring.coe_add, hb, hb', map_add, add_mul]
    abel
  map_mul' x x' := by
    obtain ⟨b, hb⟩ := S.extComp_spec x
    obtain ⟨b', hb'⟩ := S.extComp_spec x'
    set t := (S.extComp x : D)
    set t' := (S.extComp x' : D)
    refine Subtype.ext (S.extComp_eq _
      (b := S.ι D t * b' + b * S.ι D t' + b * S.y D * b') ?_)
    have hc := S.y_comm D t'
    simp only [Subring.coe_mul, hb, hb', map_mul, add_mul, mul_add, mul_assoc]
    rw [← hc]
    abel

theorem extProj_apply {T : Subring D} (x : S.ext T) : S.extProj T x = S.extComp x := rfl

theorem extProj_eq {T : Subring D} (x : S.ext T) {t : D} {b : S.B D}
    (h : (x : S.B D) = S.ι D t + b * S.y D) : (S.extProj T x : D) = t :=
  S.extComp_eq x h

theorem extProj_ι {T : Subring D} {t : D} (ht : t ∈ T) :
    S.extProj T ⟨S.ι D t, S.ι_mem_ext ht⟩ = ⟨t, ht⟩ :=
  Subtype.ext (S.extProj_eq _ (b := 0) (by simp))

theorem extProj_mul_y {T : Subring D} (b : S.B D) :
    S.extProj T ⟨b * S.y D, S.mul_y_mem_ext T b⟩ = 0 :=
  Subtype.ext (S.extProj_eq _ (t := 0) (b := b) (by simp))

end StepData

/-! ## The tower -/

namespace Tower

variable (S : StepData)

/-- The division rings `D₀ = ℚ`, `Dₙ₊₁ = Frac (S.B Dₙ)`. -/
noncomputable def stage : ℕ → DivRing0
  | 0 => ⟨ℚ⟩
  | n + 1 => S.frac (stage n)

/-- `Bₙ = S.B Dₙ` (in the application, the Weyl algebra `A₁(Dₙ)`). -/
abbrev B (n : ℕ) : Type := S.B (stage S n)

/-- The generator `yₙ ∈ Bₙ`. -/
noncomputable abbrev y (n : ℕ) : B S n := S.y (stage S n)

/-- The inclusion `Dₙ →+* Bₙ`. -/
noncomputable abbrev ι (n : ℕ) : stage S n →+* B S n := S.ι (stage S n)

/-- The inclusion `Bₙ →+* Dₙ₊₁ = Frac Bₙ`. -/
noncomputable def toFrac (n : ℕ) : B S n →+* stage S (n + 1) := S.toFrac (stage S n)

theorem toFrac_injective (n : ℕ) : Function.Injective (toFrac S n) := S.toFrac_injective _

/-- The composite `Dₙ →+* Bₙ →+* Dₙ₊₁`. -/
noncomputable def step (n : ℕ) : stage S n →+* stage S (n + 1) := (toFrac S n).comp (ι S n)

theorem step_apply (n : ℕ) (x : stage S n) : step S n x = toFrac S n (ι S n x) := rfl

theorem step_injective (n : ℕ) : Function.Injective (step S n) := (step S n).injective

/-- The stages `R₀ = ℚ ⊆ D₀`, `Rₙ₊₁ = Rₙ ⊕ Bₙ yₙ ⊆ Bₙ ⊆ Dₙ₊₁`. -/
noncomputable def Rstage : (n : ℕ) → Subring (stage S n)
  | 0 => ⊤
  | n + 1 => (S.ext (Rstage n)).map (toFrac S n)

theorem Rstage_zero : Rstage S 0 = ⊤ := rfl

theorem mem_Rstage_zero (x : stage S 0) : x ∈ Rstage S 0 := Subring.mem_top x

theorem Rstage_succ (n : ℕ) : Rstage S (n + 1) = (S.ext (Rstage S n)).map (toFrac S n) := rfl

theorem mem_Rstage_succ {n : ℕ} {x : stage S (n + 1)} :
    x ∈ Rstage S (n + 1) ↔
      ∃ t ∈ Rstage S n, ∃ b : B S n, x = toFrac S n (ι S n t + b * y S n) := by
  rw [Rstage_succ, Subring.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, b, rfl⟩, rfl⟩
    exact ⟨t, ht, b, rfl⟩
  · rintro ⟨t, ht, b, rfl⟩
    exact ⟨_, ⟨t, ht, b, rfl⟩, rfl⟩

theorem toFrac_mem_Rstage_succ {n : ℕ} {t : stage S n} (ht : t ∈ Rstage S n) (b : B S n) :
    toFrac S n (ι S n t + b * y S n) ∈ Rstage S (n + 1) :=
  (mem_Rstage_succ S).2 ⟨t, ht, b, rfl⟩

theorem step_mem_Rstage_succ {n : ℕ} {t : stage S n} (ht : t ∈ Rstage S n) :
    step S n t ∈ Rstage S (n + 1) := by
  simpa [step_apply] using toFrac_mem_Rstage_succ S ht 0

theorem toFrac_mul_y_mem_Rstage_succ (n : ℕ) (b : B S n) :
    toFrac S n (b * y S n) ∈ Rstage S (n + 1) := by
  simpa using toFrac_mem_Rstage_succ S (Rstage S n).zero_mem b

/-- The inclusion `Rₙ →+* Rₙ₊₁` (restriction of `step`). -/
noncomputable def Rstep (n : ℕ) : Rstage S n →+* Rstage S (n + 1) :=
  (step S n).restrict _ _ fun _ ht => step_mem_Rstage_succ S ht

@[simp]
theorem coe_Rstep (n : ℕ) (x : Rstage S n) : (Rstep S n x : stage S (n + 1)) = step S n x := rfl

theorem Rstep_injective (n : ℕ) : Function.Injective (Rstep S n) := fun _ _ h =>
  Subtype.ext (step_injective S n (congrArg Subtype.val h))

/-- The layer element `b yₙ ∈ Rₙ₊₁`. -/
noncomputable def layerElt (n : ℕ) (b : B S n) : Rstage S (n + 1) :=
  ⟨toFrac S n (b * y S n), toFrac_mul_y_mem_Rstage_succ S n b⟩

@[simp]
theorem coe_layerElt (n : ℕ) (b : B S n) :
    (layerElt S n b : stage S (n + 1)) = toFrac S n (b * y S n) := rfl

/-- `b ↦ b yₙ` as an additive map `Bₙ →+ Rₙ₊₁`. -/
noncomputable def layerHom (n : ℕ) : B S n →+ Rstage S (n + 1) where
  toFun := layerElt S n
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp [add_mul])

theorem layerHom_apply (n : ℕ) (b : B S n) : layerHom S n b = layerElt S n b := rfl

/-- `Rₙ₊₁ ≃ ext Rₙ` (the copy inside `Bₙ`). -/
noncomputable def extEquiv (n : ℕ) : S.ext (Rstage S n) ≃+* Rstage S (n + 1) :=
  Subring.equivMapOfInjective _ _ (toFrac_injective S n)

theorem coe_extEquiv_symm (n : ℕ) (x : Rstage S (n + 1)) :
    toFrac S n ((extEquiv S n).symm x : B S n) = x := by
  conv_rhs => rw [← (extEquiv S n).apply_symm_apply x]
  rfl

/-- The retraction `Rₙ₊₁ →+* Rₙ`, `r + b yₙ ↦ r`. -/
noncomputable def proj (n : ℕ) : Rstage S (n + 1) →+* Rstage S n :=
  (S.extProj (Rstage S n)).comp (extEquiv S n).symm.toRingHom

theorem proj_eq {n : ℕ} (x : Rstage S (n + 1)) {t : stage S n} {b : B S n}
    (h : (x : stage S (n + 1)) = toFrac S n (ι S n t + b * y S n)) : (proj S n x : stage S n) = t :=
  S.extProj_eq _ (toFrac_injective S n ((coe_extEquiv_symm S n x).trans h))

/-- Every `x ∈ Rₙ₊₁` is `proj x + b yₙ`. -/
theorem exists_eq_step_proj_add (n : ℕ) (x : Rstage S (n + 1)) :
    ∃ b : B S n, (x : stage S (n + 1)) = toFrac S n (ι S n (proj S n x) + b * y S n) := by
  obtain ⟨t, ht, b, hx⟩ := (mem_Rstage_succ S).1 x.property
  refine ⟨b, ?_⟩
  rw [proj_eq S x hx, hx]

/-- Every `x ∈ Rₙ₊₁` is `Rstep (proj x) + layerElt b`. -/
theorem exists_eq_Rstep_proj_add_layerElt (n : ℕ) (x : Rstage S (n + 1)) :
    ∃ b : B S n, x = Rstep S n (proj S n x) + layerElt S n b := by
  obtain ⟨b, hb⟩ := exists_eq_step_proj_add S n x
  exact ⟨b, Subtype.ext (by rw [hb]; simp [step_apply])⟩

@[simp]
theorem proj_Rstep (n : ℕ) (x : Rstage S n) : proj S n (Rstep S n x) = x :=
  Subtype.ext (proj_eq S _ (b := 0) (by simp [step_apply]))

@[simp]
theorem proj_comp_Rstep (n : ℕ) : (proj S n).comp (Rstep S n) = RingHom.id _ :=
  RingHom.ext (proj_Rstep S n)

@[simp]
theorem proj_layerElt (n : ℕ) (b : B S n) : proj S n (layerElt S n b) = 0 :=
  Subtype.ext (proj_eq S _ (t := 0) (b := b) (by simp))

theorem proj_surjective (n : ℕ) : Function.Surjective (proj S n) :=
  fun x => ⟨Rstep S n x, proj_Rstep S n x⟩

/-- The kernel of `proj n` is exactly the layer `Bₙ yₙ`. -/
theorem proj_eq_zero_iff {n : ℕ} {x : Rstage S (n + 1)} :
    proj S n x = 0 ↔ ∃ b : B S n, x = layerElt S n b := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_eq_Rstep_proj_add_layerElt S n x
    exact ⟨b, by rw [hb, h, map_zero, zero_add]⟩
  · rintro ⟨b, rfl⟩
    exact proj_layerElt S n b

/-- `Rₙ ∩ Bₙ yₙ = 0` inside `Rₙ₊₁`. -/
theorem eq_zero_of_Rstep_eq_layerElt {n : ℕ} {x : Rstage S n} {b : B S n}
    (h : Rstep S n x = layerElt S n b) : x = 0 := by
  simpa using congrArg (proj S n) h

end Tower

end R_101715

end DartLean
