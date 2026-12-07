module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import DartLean.Slop.Rings.R_101715.Tower
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

/-! # R_101715: the absorbing Weyl tower `ℚ + Σₙ A₁(Dₙ) yₙ`, generic over a `StepData`

`Tower.lean` builds, from `S : StepData`, the division rings `Dₙ = Tower.stage S n`
(`D₀ = ℚ`, `Dₙ₊₁ = Frac Bₙ`, `Bₙ = S.B Dₙ`) and the stages `Rₙ = Tower.Rstage S n ⊆ Dₙ`
(`R₀ = ℚ`, `Rₙ₊₁ = Rₙ ⊕ Bₙ yₙ`), with inclusions `Rstep S n : Rₙ →+* Rₙ₊₁` and retractions
`proj S n : Rₙ₊₁ →+* Rₙ` (`r + b yₙ ↦ r`). Here

* `Tower.R S` is the union `R = ⋃ Rₙ`, modelled as Mathlib's (non-commutative) `DirectLimit` of the
  `Rₙ` along the inclusions `Rtrans S i j : Rᵢ →+* Rⱼ` (composites of `Rstep`);
* `ofStage S n : Rₙ →+* R` is the (injective) inclusion, `Rsub S n` its range;
* `π S j : R →+* Rⱼ` is the retraction `R = Rⱼ ⊕ Pⱼ → Rⱼ`, assembled from the `proj`s;
* `I S n : AddSubgroup R` is the layer `Bₙ yₙ`, `layerR S n b = b yₙ ∈ R`;
* `P S j : TwoSidedIdeal R` is `ker (π S j) = ⊕_{m ≥ j} Iₘ`.

Main API: `R = Rⱼ ⊕ Pⱼ` (`sub_ofStage_π_mem_P`, `eq_zero_of_mem_Rsub_of_mem_P`), `Iₘ ⊆ Pⱼ` for
`m ≥ j` (`I_le_P`), `Pⱼ₊₁ ⊆ Pⱼ` (`P_antitone`), `⋂ Pⱼ = 0` (`eq_zero_of_forall_mem_P`),
`Rₙ₊₁ = Rₙ ⊕ Iₙ` inside `R` (`exists_eq_ofStage_proj_add_layerR`), and `IsDomain`/`CharZero`.

## Design

The union is the direct limit of the *rings* `Rₙ` (not a subring of the direct limit of the
`Dₙ`): `DirectLimit.Ring.lift` then directly gives the retractions `π j` (so the `Pⱼ` are kernels,
hence two-sided ideals for free, and `R/Pⱼ ≅ Rⱼ` is the first isomorphism theorem for the
surjection `π j` with section `ofStage j`), and being a domain is inherited from the `Rₙ ⊆ Dₙ`.

## Indexing

The description (indexed from 1) writes `R₀ = ℚ = D₁`, `Bₙ = A₁(Dₙ)`, `Rₙ = Rₙ₋₁ ⊕ Bₙ yₙ`,
`Pⱼ = ⊕_{m≥j} Bₘ yₘ`, `R/Pⱼ ≅ Rⱼ₋₁`. Here `Dₙ, Bₙ, yₙ, Iₙ` are shifted down by one
(Lean `stage S n` is `Dₙ₊₁`, Lean `I S n` is `Bₙ₊₁ yₙ₊₁`), the stages agree (Lean `Rstage S n`
is `Rₙ`), and Lean `P S j` is `Pⱼ₊₁` (so Lean `R/P S j ≅ Rstage S j`, and Lean `P S 0` is
`P₁ ⊊ R`).
-/

namespace DartLean

namespace R_101715

/-! ### `ℕ`-indexed directed systems of rings from successor maps -/

namespace NatSystem

variable {G : ℕ → Type*} [∀ n, Semiring (G n)] (g : ∀ n, G n →+* G (n + 1))

/-- The composite `G i →+* G j` of successor maps, for `i ≤ j`. -/
def trans (i j : ℕ) (h : i ≤ j) : G i →+* G j :=
  Nat.leRec (motive := fun j _ => G i →+* G j) (RingHom.id _) (fun k _ φ => (g k).comp φ) h

@[simp]
theorem trans_self (i : ℕ) (h : i ≤ i) : trans g i i h = RingHom.id _ :=
  Nat.leRec_self _ _

theorem trans_succ {i j : ℕ} (h : i ≤ j) (h' : i ≤ j + 1) :
    trans g i (j + 1) h' = (g j).comp (trans g i j h) :=
  Nat.leRec_succ _ _ h

@[simp]
theorem trans_succ_self (i : ℕ) (h : i ≤ i + 1) : trans g i (i + 1) h = g i := by
  rw [trans_succ g le_rfl, trans_self, RingHom.comp_id]

theorem trans_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : G i) :
    trans g j k hjk (trans g i j hij x) = trans g i k (hij.trans hjk) x := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [trans_succ g hjk, trans_succ g (hij.trans hjk), RingHom.comp_apply, RingHom.comp_apply,
      ih]

instance directedSystem : DirectedSystem G (trans g · · ·) where
  map_self x := by simp
  map_map := by
    intro _ _ _ hij hjk x
    exact trans_trans g hij hjk x

theorem trans_injective (hg : ∀ n, Function.Injective (g n)) {i j : ℕ} (h : i ≤ j) :
    Function.Injective (trans g i j h) := by
  induction j, h using Nat.le_induction with
  | base => simpa using Function.injective_id
  | succ j hij ih =>
    rw [trans_succ g hij]
    exact (hg j).comp ih

/-- Maps out of the components compatible with the successor maps are compatible with all of
`trans`. -/
theorem compat {P : Type*} [Semiring P] (φ : ∀ n, G n →+* P)
    (hφ : ∀ n x, φ (n + 1) (g n x) = φ n x) (i j : ℕ) (hij : i ≤ j) (x : G i) :
    φ j (trans g i j hij x) = φ i x := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih => rw [trans_succ g hij, RingHom.comp_apply, hφ, ih]

end NatSystem

namespace Tower

open StepData

variable (S : StepData)

/-! ### The union `R = ⋃ Rₙ` -/

/-- The inclusion `Rᵢ →+* Rⱼ` for `i ≤ j`. -/
noncomputable abbrev Rtrans (i j : ℕ) (h : i ≤ j) : Rstage S i →+* Rstage S j :=
  NatSystem.trans (Rstep S) i j h

instance : DirectedSystem (fun n => Rstage S n) (Rtrans S · · ·) := NatSystem.directedSystem _

@[simp]
theorem Rtrans_succ_self (n : ℕ) (h : n ≤ n + 1) : Rtrans S n (n + 1) h = Rstep S n :=
  NatSystem.trans_succ_self _ n h

theorem Rtrans_Rtrans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : Rstage S i) :
    Rtrans S j k hjk (Rtrans S i j hij x) = Rtrans S i k (hij.trans hjk) x :=
  NatSystem.trans_trans (Rstep S) hij hjk x

theorem Rtrans_injective {i j : ℕ} (h : i ≤ j) : Function.Injective (Rtrans S i j h) :=
  NatSystem.trans_injective _ (Rstep_injective S) h

/-- **The ring** `R = ⋃ₙ Rₙ` (direct limit of the stages along the inclusions). -/
abbrev R : Type := DirectLimit (fun n => Rstage S n) (Rtrans S)

/-- The inclusion `Rₙ →+* R`. -/
noncomputable def ofStage (n : ℕ) : Rstage S n →+* R S :=
  DirectLimit.Ring.of (fun n => Rstage S n) (Rtrans S) n

theorem ofStage_injective (n : ℕ) : Function.Injective (ofStage S n) :=
  DirectLimit.mk_injective _ (fun _ _ h => Rtrans_injective S h) n

@[simp]
theorem ofStage_Rtrans {i j : ℕ} (h : i ≤ j) (x : Rstage S i) :
    ofStage S j (Rtrans S i j h x) = ofStage S i x :=
  DirectLimit.Ring.of_f (G := fun n => Rstage S n) (f := Rtrans S) h x

@[simp]
theorem ofStage_Rstep (n : ℕ) (x : Rstage S n) : ofStage S (n + 1) (Rstep S n x) = ofStage S n x := by
  have := ofStage_Rtrans S (show n ≤ n + 1 by omega) x
  rwa [Rtrans_succ_self] at this

theorem ofStage_comp_Rstep (n : ℕ) : (ofStage S (n + 1)).comp (Rstep S n) = ofStage S n :=
  RingHom.ext (ofStage_Rstep S n)

theorem exists_ofStage (x : R S) : ∃ n, ∃ r : Rstage S n, ofStage S n r = x := by
  obtain ⟨n, r, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨n, r, rfl⟩

/-- Every element of `R` comes from some stage `Rₙ` with `n ≥ m`. -/
theorem exists_ofStage_ge (x : R S) (m : ℕ) : ∃ n, m ≤ n ∧ ∃ r : Rstage S n, ofStage S n r = x := by
  obtain ⟨n, r, rfl⟩ := exists_ofStage S x
  exact ⟨max m n, le_max_left _ _, Rtrans S n _ (le_max_right _ _) r, ofStage_Rtrans ..⟩

/-- Two elements of `R` come from a common stage. -/
theorem exists_ofStage₂ (x x' : R S) :
    ∃ n, ∃ r r' : Rstage S n, ofStage S n r = x ∧ ofStage S n r' = x' := by
  obtain ⟨n, r, r', rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x x'
  exact ⟨n, r, r', rfl, rfl⟩

@[elab_as_elim]
theorem induction_on {C : R S → Prop} (x : R S) (h : ∀ n (r : Rstage S n), C (ofStage S n r)) :
    C x := by
  obtain ⟨n, r, rfl⟩ := exists_ofStage S x
  exact h n r

/-- `Rₙ` as a subring of `R`. -/
noncomputable def Rsub (n : ℕ) : Subring (R S) := (ofStage S n).range

theorem mem_Rsub {n : ℕ} {x : R S} : x ∈ Rsub S n ↔ ∃ r : Rstage S n, ofStage S n r = x :=
  RingHom.mem_range

theorem ofStage_mem_Rsub (n : ℕ) (r : Rstage S n) : ofStage S n r ∈ Rsub S n :=
  RingHom.mem_range_self _ r

theorem Rsub_mono : Monotone (Rsub S) := by
  intro i j h x hx
  obtain ⟨r, rfl⟩ := (mem_Rsub S).1 hx
  rw [← ofStage_Rtrans S h]
  exact ofStage_mem_Rsub S j _

theorem exists_mem_Rsub (x : R S) : ∃ n, x ∈ Rsub S n := by
  obtain ⟨n, r, rfl⟩ := exists_ofStage S x
  exact ⟨n, ofStage_mem_Rsub S n r⟩

theorem iSup_Rsub : ⨆ n, Rsub S n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, hn⟩ := exists_mem_Rsub S x
  exact le_iSup (Rsub S) n hn

/-! ### Basic instances -/

instance (n : ℕ) : IsDomain (Rstage S n) := inferInstance

instance : Nontrivial (R S) := inferInstance

instance : CharZero (R S) := by
  have : CharZero (Rstage S 0) := inferInstance
  exact charZero_of_injective_ringHom (ofStage_injective S 0)

instance : NoZeroDivisors (R S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x x'} h := by
    obtain ⟨n, r, r', rfl, rfl⟩ := exists_ofStage₂ S x x'
    rw [← map_mul, ← map_zero (ofStage S n)] at h
    rcases mul_eq_zero.mp (ofStage_injective S n h) with h | h <;> simp [h]

instance : IsDomain (R S) := NoZeroDivisors.to_isDomain _

/-! ### The layers `Iₙ = Bₙ yₙ` inside `R` -/

/-- The element `b yₙ ∈ Iₙ ⊆ R`. -/
noncomputable def layerR (n : ℕ) (b : B S n) : R S := ofStage S (n + 1) (layerElt S n b)

/-- `b ↦ b yₙ` as an additive map `Bₙ →+ R`. -/
noncomputable def layerRHom (n : ℕ) : B S n →+ R S :=
  (ofStage S (n + 1)).toAddMonoidHom.comp (layerHom S n)

theorem layerRHom_apply (n : ℕ) (b : B S n) : layerRHom S n b = layerR S n b := rfl

/-- The layer `Iₙ = Bₙ yₙ`, an additive subgroup of `R`. -/
noncomputable def I (n : ℕ) : AddSubgroup (R S) := (layerRHom S n).range

theorem mem_I {n : ℕ} {x : R S} : x ∈ I S n ↔ ∃ b : B S n, layerR S n b = x :=
  AddMonoidHom.mem_range

theorem layerR_mem_I (n : ℕ) (b : B S n) : layerR S n b ∈ I S n := (mem_I S).2 ⟨b, rfl⟩

theorem I_le_Rsub (n : ℕ) : (I S n : Set (R S)) ⊆ Rsub S (n + 1) := by
  rintro _ ⟨b, rfl⟩
  exact ofStage_mem_Rsub S _ _

/-- Inside `Rₙ₊₁`: `x = r + b yₙ` with `r = proj x ∈ Rₙ`. -/
theorem exists_eq_ofStage_proj_add_layerR (n : ℕ) (x : Rstage S (n + 1)) :
    ∃ b : B S n, ofStage S (n + 1) x = ofStage S n (proj S n x) + layerR S n b := by
  obtain ⟨b, hb⟩ := exists_eq_Rstep_proj_add_layerElt S n x
  refine ⟨b, ?_⟩
  conv_lhs => rw [hb]
  rw [map_add, ofStage_Rstep, layerR]

/-- `Rₙ₊₁ = Rₙ + Iₙ` inside `R`. -/
theorem exists_mem_Rsub_add_mem_I {n : ℕ} {x : R S} (hx : x ∈ Rsub S (n + 1)) :
    ∃ r ∈ Rsub S n, ∃ i ∈ I S n, x = r + i := by
  obtain ⟨x, rfl⟩ := (mem_Rsub S).1 hx
  obtain ⟨b, hb⟩ := exists_eq_ofStage_proj_add_layerR S n x
  exact ⟨_, ofStage_mem_Rsub S n _, _, layerR_mem_I S n b, hb⟩

/-- Left multiplication of the layer by `Rₙ₊₁` (a left `Bₙ`-module): `x · b yₙ = (x b) yₙ`, where
`x ∈ Rₙ₊₁` is viewed in `Bₙ` via `extEquiv`. -/
theorem mul_layerElt (n : ℕ) (x : Rstage S (n + 1)) (b : B S n) :
    x * layerElt S n b = layerElt S n (((extEquiv S n).symm x : B S n) * b) := by
  apply Subtype.ext
  simp only [Subring.coe_mul, coe_layerElt, ← coe_extEquiv_symm S n x, ← map_mul, mul_assoc]

/-- Right multiplication of the layer by `Rₙ`: `b yₙ · r = (b r) yₙ` (since `yₙ` commutes with
`Dₙ`). -/
theorem layerElt_mul_Rstep (n : ℕ) (b : B S n) (r : Rstage S n) :
    layerElt S n b * Rstep S n r = layerElt S n (b * ι S n r) := by
  apply Subtype.ext
  simp only [Subring.coe_mul, coe_layerElt, coe_Rstep, step_apply, ← map_mul, mul_assoc,
    S.y_comm]

theorem layerR_mul_ofStage (n : ℕ) (b : B S n) (r : Rstage S n) :
    layerR S n b * ofStage S n r = layerR S n (b * ι S n r) := by
  rw [layerR, layerR, ← ofStage_Rstep S n r, ← map_mul, layerElt_mul_Rstep]

/-! ### The retractions `π j : R →+* Rⱼ` -/

/-- The retraction `Rₙ →+* Rⱼ`: the inclusion if `n ≤ j`, iterated `proj` otherwise. -/
noncomputable def projTo (j : ℕ) : (n : ℕ) → Rstage S n →+* Rstage S j
  | 0 => Rtrans S 0 j (Nat.zero_le j)
  | n + 1 => if h : n + 1 ≤ j then Rtrans S (n + 1) j h else (projTo j n).comp (proj S n)

theorem projTo_of_le {j n : ℕ} (h : n ≤ j) : projTo S j n = Rtrans S n j h := by
  cases n with
  | zero => rfl
  | succ n => exact dite_eq_left h

theorem projTo_succ_of_le {j n : ℕ} (h : j ≤ n) :
    projTo S j (n + 1) = (projTo S j n).comp (proj S n) :=
  dite_eq_right (by omega)

theorem projTo_Rstep (j n : ℕ) (x : Rstage S n) :
    projTo S j (n + 1) (Rstep S n x) = projTo S j n x := by
  by_cases h : n + 1 ≤ j
  · rw [projTo_of_le S h, projTo_of_le S (n.le_succ.trans h), ← Rtrans_succ_self S n n.le_succ,
      Rtrans_Rtrans]
  · rw [projTo_succ_of_le S (by omega), RingHom.comp_apply, proj_Rstep]

/-- The retraction `π j : R →+* Rⱼ` along `R = Rⱼ ⊕ Pⱼ`. -/
noncomputable def π (j : ℕ) : R S →+* Rstage S j :=
  DirectLimit.Ring.lift _ _ _ (projTo S j) (NatSystem.compat _ _ (projTo_Rstep S j))

theorem π_ofStage (j n : ℕ) (x : Rstage S n) : π S j (ofStage S n x) = projTo S j n x := rfl

theorem π_ofStage_of_le {j n : ℕ} (h : n ≤ j) (x : Rstage S n) :
    π S j (ofStage S n x) = Rtrans S n j h x := by
  rw [π_ofStage, projTo_of_le S h]

@[simp]
theorem π_ofStage_self (j : ℕ) (x : Rstage S j) : π S j (ofStage S j x) = x := by
  rw [π_ofStage_of_le S le_rfl]
  exact DirectedSystem.map_self' (Rtrans S) x

theorem π_comp_ofStage_self (j : ℕ) : (π S j).comp (ofStage S j) = RingHom.id _ :=
  RingHom.ext (π_ofStage_self S j)

theorem π_surjective (j : ℕ) : Function.Surjective (π S j) :=
  fun x => ⟨ofStage S j x, π_ofStage_self S j x⟩

theorem π_ofStage_succ {j n : ℕ} (h : j ≤ n) (x : Rstage S (n + 1)) :
    π S j (ofStage S (n + 1) x) = π S j (ofStage S n (proj S n x)) := by
  rw [π_ofStage, π_ofStage, projTo_succ_of_le S h, RingHom.comp_apply]

/-- `π (j+1)` followed by `proj j` is `π j`. -/
theorem proj_π (j : ℕ) (x : R S) : proj S j (π S (j + 1) x) = π S j x := by
  obtain ⟨n, hn, r, rfl⟩ := exists_ofStage_ge S x (j + 1)
  induction n, hn using Nat.le_induction with
  | base => rw [π_ofStage_self, π_ofStage_succ S le_rfl, π_ofStage_self]
  | succ n hn ih =>
    rw [π_ofStage_succ S hn, π_ofStage_succ S (by omega), ih]

@[simp]
theorem π_layerR_of_le {j n : ℕ} (h : j ≤ n) (b : B S n) : π S j (layerR S n b) = 0 := by
  rw [layerR, π_ofStage_succ S h, proj_layerElt, map_zero, map_zero]

@[simp]
theorem π_succ_layerR (n : ℕ) (b : B S n) : π S (n + 1) (layerR S n b) = layerElt S n b :=
  π_ofStage_self S _ _

/-- `b ↦ b yₙ` is injective as soon as `yₙ ≠ 0` (not part of `StepData`; true for `A₁`). -/
theorem layerR_injective {n : ℕ} (hy : y S n ≠ 0) : Function.Injective (layerR S n) := by
  intro b b' h
  have h := congrArg Subtype.val (congrArg (π S (n + 1)) h)
  simp only [π_succ_layerR, coe_layerElt] at h
  exact mul_right_cancel₀ hy (toFrac_injective S n h)

/-! ### The ideals `Pⱼ = ker π j = ⊕_{m ≥ j} Iₘ` -/

/-- `Pⱼ = ker (π j) = ⊕_{m ≥ j} Iₘ` (Lean `P S j` is `Pⱼ₊₁` in the description's indexing). -/
noncomputable def P (j : ℕ) : TwoSidedIdeal (R S) := TwoSidedIdeal.ker (π S j)

theorem mem_P {j : ℕ} {x : R S} : x ∈ P S j ↔ π S j x = 0 := TwoSidedIdeal.mem_ker _

theorem layerR_mem_P {j n : ℕ} (h : j ≤ n) (b : B S n) : layerR S n b ∈ P S j :=
  (mem_P S).2 (π_layerR_of_le S h b)

theorem I_le_P {j n : ℕ} (h : j ≤ n) {x : R S} (hx : x ∈ I S n) : x ∈ P S j := by
  obtain ⟨b, rfl⟩ := (mem_I S).1 hx
  exact layerR_mem_P S h b

theorem P_succ_le (j : ℕ) {x : R S} (hx : x ∈ P S (j + 1)) : x ∈ P S j := by
  rw [mem_P] at hx ⊢
  rw [← proj_π, hx, map_zero]

theorem P_le {i j : ℕ} (h : i ≤ j) {x : R S} (hx : x ∈ P S j) : x ∈ P S i := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact ih (P_succ_le S j hx)

theorem P_antitone : Antitone (P S) := fun _ _ h _ hx => P_le S h hx

theorem one_notMem_P (j : ℕ) : (1 : R S) ∉ P S j := by
  rw [mem_P, map_one]
  exact one_ne_zero

theorem ofStage_mem_P_iff {j : ℕ} {r : Rstage S j} : ofStage S j r ∈ P S j ↔ r = 0 := by
  rw [mem_P, π_ofStage_self]

/-- `R = Rⱼ + Pⱼ`: `x - π j x ∈ Pⱼ`. -/
theorem sub_ofStage_π_mem_P (j : ℕ) (x : R S) : x - ofStage S j (π S j x) ∈ P S j := by
  rw [mem_P, map_sub, π_ofStage_self, sub_self]

/-- `Rⱼ ∩ Pⱼ = 0`. -/
theorem eq_zero_of_mem_Rsub_of_mem_P {j : ℕ} {x : R S} (h₁ : x ∈ Rsub S j) (h₂ : x ∈ P S j) :
    x = 0 := by
  obtain ⟨r, rfl⟩ := (mem_Rsub S).1 h₁
  rw [ofStage_mem_P_iff] at h₂
  rw [h₂, map_zero]

theorem mem_Rsub_iff_ofStage_π {j : ℕ} {x : R S} : x ∈ Rsub S j ↔ ofStage S j (π S j x) = x := by
  refine ⟨fun h => ?_, fun h => h ▸ ofStage_mem_Rsub S j _⟩
  obtain ⟨r, rfl⟩ := (mem_Rsub S).1 h
  rw [π_ofStage_self]

/-- `⋂ⱼ Pⱼ = 0`. -/
theorem eq_zero_of_forall_mem_P {x : R S} (h : ∀ j, x ∈ P S j) : x = 0 := by
  obtain ⟨n, hn⟩ := exists_mem_Rsub S x
  exact eq_zero_of_mem_Rsub_of_mem_P S hn (h n)

/-- Induction principle for `Pⱼ = ⊕_{m ≥ j} Iₘ`: every element of `Pⱼ` is a finite sum of layer
elements `b yₘ` with `m ≥ j`. -/
theorem P_induction {j : ℕ} {C : R S → Prop} (h0 : C 0) (hadd : ∀ x x', C x → C x' → C (x + x'))
    (hI : ∀ n, j ≤ n → ∀ b : B S n, C (layerR S n b)) {x : R S} (hx : x ∈ P S j) : C x := by
  obtain ⟨n, hn, r, rfl⟩ := exists_ofStage_ge S x j
  induction n, hn using Nat.le_induction with
  | base =>
    rw [ofStage_mem_P_iff] at hx
    rw [hx, map_zero]
    exact h0
  | succ n hn ih =>
    obtain ⟨b, hb⟩ := exists_eq_ofStage_proj_add_layerR S n r
    rw [hb] at hx ⊢
    refine hadd _ _ (ih _ ?_) (hI n hn b)
    rw [mem_P] at hx ⊢
    rwa [map_add, π_layerR_of_le S hn, add_zero] at hx

/-- `Pⱼ` is the additive span of the layers `Iₘ`, `m ≥ j`. -/
theorem mem_P_iff_mem_iSup {j : ℕ} {x : R S} : x ∈ P S j ↔ x ∈ ⨆ (n : ℕ) (_ : j ≤ n), I S n := by
  constructor
  · intro hx
    refine P_induction S (zero_mem _) (fun _ _ => add_mem) (fun n hn b => ?_) hx
    exact (le_iSup₂ (f := fun n (_ : j ≤ n) => I S n) n hn) (layerR_mem_I S n b)
  · intro hx
    refine AddSubgroup.iSup_induction' (C := fun x _ => x ∈ P S j) _ (fun n x hx => ?_)
      (zero_mem _) (fun _ _ _ _ => add_mem) hx
    refine AddSubgroup.iSup_induction' (C := fun x _ => x ∈ P S j) _ (fun hn x hx => ?_)
      (zero_mem _) (fun _ _ _ _ => add_mem) hx
    exact I_le_P S hn hx

/-- `Iₙ ⊄ Pₙ₊₁` (given `yₙ ≠ 0`): the chain `Pⱼ` is strictly decreasing. -/
theorem layerR_notMem_P_succ {n : ℕ} (hy : y S n ≠ 0) {b : B S n} (hb : b ≠ 0) :
    layerR S n b ∉ P S (n + 1) := by
  rw [mem_P, π_succ_layerR]
  intro h
  have h := congrArg Subtype.val h
  simp only [coe_layerElt, ZeroMemClass.coe_zero] at h
  exact mul_ne_zero hb hy ((map_eq_zero_iff _ (toFrac_injective S n)).1 h)

/-- `R / Pⱼ ≅ Rⱼ` (Lean indexing; `R/Pⱼ₊₁ ≅ Rⱼ` in the description's). -/
noncomputable def quotPEquiv (j : ℕ) : (P S j).ringCon.Quotient ≃+* Rstage S j :=
  RingCon.quotientKerEquivOfRightInverse (π S j) (ofStage S j) (π_ofStage_self S j)

end Tower

end R_101715

end DartLean
