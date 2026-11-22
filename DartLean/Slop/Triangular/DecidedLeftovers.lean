module

public import DartLean.Slop.Dimension.GlobalDimIdealQuotient
public import DartLean.Slop.Triangular.TriangularRing
public import TauCeti.Algebra.Module.Projective.Complement

@[expose] public section

universe u

namespace DartLean

open CategoryTheory ModuleCat

/-! # Global dimension `≤ 3` of a triangular ring over hereditary corners

Let `T = [[A, N], [0, B]]` (`Triangular A B N`) with `l.gl.dim A ≤ 1` and `A × B` left
hereditary.  Write `π : T ↠ A × B` for the diagonal and `πA : T ↠ A` for the top-left corner.

* `F_A(A) = T e₁₁` is a retract of `T`, so Chase's theorem
  (`hasProjectiveDimensionLT_restrictScalars_of_surjective`) gives `pd_T F_A(V) ≤ 1` for every
  `A`-module `V`.
* A free `(A × B)`-module `S^(ι)` has `pd_T ≤ 2`: `0 → F_A(N^(ι)) → T^(ι) → S^(ι) → 0`.
  Hence so does every projective `(A × B)`-module.
* A left ideal `L` of `T` sits in `0 → F_A(L') → L → π(L) → 0` with `L' = {n | (0, n) ∈ L}` and
  `π(L)` a projective left ideal of `A × B`, so `pd_T L ≤ 2` and `l.gl.dim T ≤ 3`.

The lower bound `3 ≤ l.gl.dim T` holds as soon as some regular `β ∈ B` acts surjectively on
`N` with a kernel `V = {n | n β = 0}` that is not `A`-projective (`three_le_globalDimension`):
with `P = T e₂₂` and `Q = P · (0, β)`,

* `0 → F_A(V) → P → Q → 0` (right multiplication by `(0, β)`), and
* `0 → Q → P → P ⧸ Q → 0`,

so `pd(P ⧸ Q) ≤ 2` would force `pd Q ≤ 1` and then `F_A(V)` projective, hence `V` projective
(restriction along a surjection reflects projectivity). -/

namespace TriGlDim

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N]
  [SMulCommClass A Bᵐᵒᵖ N]

/-- The diagonal `T → A × B`. -/
noncomputable abbrev piD (A B N : Type u) [Ring A] [Ring B] [AddCommGroup N] [Module A N]
    [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] : Triangular A B N →+* A × B :=
  TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N)

/-- The top-left corner `T → A`. -/
noncomputable abbrev piA (A B N : Type u) [Ring A] [Ring B] [AddCommGroup N] [Module A N]
    [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] : Triangular A B N →+* A :=
  (RingHom.fst A B).comp (piD A B N)

theorem piD_surjective : Function.Surjective (piD A B N) := fun s =>
  ⟨TrivSqZeroExt.inl s, rfl⟩

theorem piA_surjective : Function.Surjective (piA A B N) := fun a =>
  ⟨TrivSqZeroExt.inl (a, 0), rfl⟩

/-- `t · (0, n) = (0, πA(t) n)`. -/
theorem mul_inr (t : Triangular A B N) (n : TriBimod A B N) :
    t * TrivSqZeroExt.inr n = TrivSqZeroExt.inr (piA A B N t • n) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      MulOpposite.op_zero, zero_smul, add_zero]
    rfl

/-- `F_A(A) ≅ T e₁₁` is projective over `T`. -/
theorem projective_restrictScalars_piA :
    Projective ((restrictScalars (piA A B N)).obj (ModuleCat.of A A)) := by
  let i : (restrictScalars (piA A B N)).obj (ModuleCat.of A A) ⟶
      ModuleCat.of (Triangular A B N) (Triangular A B N) :=
    ModuleCat.ofHom (X := (restrictScalars (piA A B N)).obj (ModuleCat.of A A))
      { toFun := fun a => TrivSqZeroExt.inl ((show A from a), 0)
        map_add' := fun a b => by
          rw [← TrivSqZeroExt.inl_add, Prod.mk_add_mk, add_zero]
          rfl
        map_smul' := fun t a => by
          change (TrivSqZeroExt.inl ((piA A B N t * (show A from a), (0 : B))) :
              Triangular A B N) = t * TrivSqZeroExt.inl ((show A from a), (0 : B))
          refine TrivSqZeroExt.ext ?_ ?_
          · simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul]
            ext <;> simp
          · simp only [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
              smul_zero, zero_add]
            rw [TriBimod.op_smul_def]
            simp }
  let r : ModuleCat.of (Triangular A B N) (Triangular A B N) ⟶
      (restrictScalars (piA A B N)).obj (ModuleCat.of A A) :=
    ModuleCat.ofHom (Y := (restrictScalars (piA A B N)).obj (ModuleCat.of A A))
      { toFun := fun x => (show A from x.fst.1)
        map_add' := fun x y => rfl
        map_smul' := fun t x => by
          change (t * x).fst.1 = piA A B N t * x.fst.1
          simp }
  have h : Retract ((restrictScalars (piA A B N)).obj (ModuleCat.of A A))
      (ModuleCat.of (Triangular A B N) (Triangular A B N)) :=
    { i := i, r := r, retract := by ext a; rfl }
  have : Projective (ModuleCat.of (Triangular A B N) (Triangular A B N)) :=
    (IsProjective.iff_projective (R := Triangular A B N) _).mp inferInstance
  exact h.projective

/-- **Chase**: `pd_T F_A(V) ≤ 1` for every `A`-module `V`, when `l.gl.dim A ≤ 1`. -/
theorem hasPDLT_two_restrictA (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X 2)
    (X : ModuleCat.{u} A) : HasProjectiveDimensionLT ((restrictScalars (piA A B N)).obj X) 2 :=
  hasProjectiveDimensionLT_restrictScalars_of_surjective projective_restrictScalars_piA 2 X (hA X)

/-- A free `(A × B)`-module has `pd_T ≤ 2`. -/
theorem hasPDLT_three_restrictD_finsupp (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X 2)
    (ι : Type u) :
    HasProjectiveDimensionLT
      ((restrictScalars (piD A B N)).obj (ModuleCat.of (A × B) (ι →₀ A × B))) 3 := by
  let C : ShortComplex (ModuleCat.{u} (Triangular A B N)) :=
    { X₁ := (restrictScalars (piA A B N)).obj (ModuleCat.of A (ι →₀ TriBimod A B N))
      X₂ := ModuleCat.of (Triangular A B N) (ι →₀ Triangular A B N)
      X₃ := (restrictScalars (piD A B N)).obj (ModuleCat.of (A × B) (ι →₀ A × B))
      f := ModuleCat.ofHom
        (X := (restrictScalars (piA A B N)).obj (ModuleCat.of A (ι →₀ TriBimod A B N)))
        { toFun := fun v => Finsupp.mapRange TrivSqZeroExt.inr (TrivSqZeroExt.inr_zero (A × B))
            (show ι →₀ TriBimod A B N from v)
          map_add' := fun v w => Finsupp.mapRange_add (fun _ _ => TrivSqZeroExt.inr_add _ _ _) _ _
          map_smul' := fun t v => by
            refine Finsupp.ext fun i => ?_
            change TrivSqZeroExt.inr (piA A B N t • (show ι →₀ TriBimod A B N from v) i) =
              t * TrivSqZeroExt.inr ((show ι →₀ TriBimod A B N from v) i)
            rw [mul_inr] }
      g := finsuppMapRangeRestrict (piD A B N) ι
      zero := ModuleCat.hom_ext (LinearMap.ext fun v => Finsupp.ext fun i =>
        TrivSqZeroExt.fst_inr (A × B) ((show ι →₀ TriBimod A B N from v) i)) }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro f
      constructor
      · intro hf
        have hf' : ∀ i, (f i).fst = 0 := fun i => congrArg (fun g : ι →₀ A × B => g i) hf
        refine ⟨Finsupp.mapRange TrivSqZeroExt.snd TrivSqZeroExt.snd_zero f, ?_⟩
        ext i : 1
        change TrivSqZeroExt.inr (f i).snd = f i
        exact TrivSqZeroExt.ext (by simp [hf' i]) (by simp)
      · rintro ⟨g, rfl⟩
        exact congrArg (fun h => h g) (congrArg (fun h => ConcreteCategory.hom h) C.zero)
    · exact Finsupp.mapRange_injective _ (TrivSqZeroExt.inr_zero (A × B))
        TrivSqZeroExt.inr_injective
    · exact Finsupp.mapRange_surjective _ (map_zero (piD A B N)) piD_surjective
  have h₁ : HasProjectiveDimensionLT C.X₁ 2 := hasPDLT_two_restrictA hA _
  have h₂₁ : HasProjectiveDimensionLT C.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := Triangular A B N) _).mp inferInstance)
  have h₂ : HasProjectiveDimensionLT C.X₂ 3 := hasProjectiveDimensionLT_of_ge _ 1 3 (by norm_num)
  exact hC.hasProjectiveDimensionLT_X₃ 2 h₁ h₂

/-- A projective `(A × B)`-module has `pd_T ≤ 2`. -/
theorem hasPDLT_three_restrictD_of_projective
    (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X 2)
    {X : ModuleCat.{u} (A × B)} (hX : Projective X) :
    HasProjectiveDimensionLT ((restrictScalars (piD A B N)).obj X) 3 := by
  have hX' : Module.Projective (A × B) X := (IsProjective.iff_projective (R := A × B) _).mpr hX
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hX'
  let r : Retract X (ModuleCat.of (A × B) ((X : Type u) →₀ A × B)) :=
    { i := ModuleCat.ofHom s
      r := ModuleCat.ofHom (Finsupp.linearCombination (A × B) id)
      retract := by
        ext x
        exact LinearMap.congr_fun hs x }
  have := hasPDLT_three_restrictD_finsupp (B := B) (N := N) hA (X : Type u)
  exact (r.map (restrictScalars (piD A B N))).hasProjectiveDimensionLT 3

/-- The `A`-submodule `{n | (0, n) ∈ L}` of the off-diagonal entries of a left ideal `L`. -/
def offPart (L : Ideal (Triangular A B N)) : Submodule A (TriBimod A B N) where
  carrier := {n | TrivSqZeroExt.inr n ∈ L}
  add_mem' := fun {a b} ha hb => by
    change TrivSqZeroExt.inr (a + b) ∈ L
    rw [TrivSqZeroExt.inr_add]; exact L.add_mem ha hb
  zero_mem' := by change TrivSqZeroExt.inr 0 ∈ L; rw [TrivSqZeroExt.inr_zero]; exact L.zero_mem
  smul_mem' := fun c n hn => by
    change TrivSqZeroExt.inr (c • n) ∈ L
    have : TrivSqZeroExt.inr (c • n) = (TrivSqZeroExt.inl (c, (0 : B)) : Triangular A B N) *
        TrivSqZeroExt.inr n := by
      rw [mul_inr]; rfl
    rw [this]; exact L.mul_mem_left _ hn

/-- **Every left ideal of `T` has `pd_T ≤ 2`.** -/
theorem hasPDLE_two_ideal (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X 2)
    (hS : ∀ J : Ideal (A × B), Module.Projective (A × B) J) (L : Ideal (Triangular A B N)) :
    HasProjectiveDimensionLE (ModuleCat.of (Triangular A B N) L) 2 := by
  let π := piD A B N
  let C : ShortComplex (ModuleCat.{u} (Triangular A B N)) :=
    { X₁ := (restrictScalars (piA A B N)).obj (ModuleCat.of A (offPart L))
      X₂ := ModuleCat.of (Triangular A B N) L
      X₃ := (restrictScalars π).obj (ModuleCat.of (A × B) (L.map π))
      f := ModuleCat.ofHom (X := (restrictScalars (piA A B N)).obj (ModuleCat.of A (offPart L)))
        { toFun := fun n => ⟨TrivSqZeroExt.inr (show offPart L from n).val,
            (show offPart L from n).property⟩
          map_add' := fun n m => Subtype.ext (TrivSqZeroExt.inr_add _ _ _)
          map_smul' := fun t n => Subtype.ext (by
            change TrivSqZeroExt.inr (piA A B N t • ((show offPart L from n) : TriBimod A B N)) =
              t * TrivSqZeroExt.inr ((show offPart L from n) : TriBimod A B N)
            rw [mul_inr]) }
      g := ModuleCat.ofHom (Y := (restrictScalars π).obj (ModuleCat.of (A × B) (L.map π)))
        { toFun := fun x => (⟨π (x : Triangular A B N), Ideal.mem_map_of_mem π x.property⟩ : L.map π)
          map_add' := fun x y => Subtype.ext (map_add π (x : Triangular A B N) y)
          map_smul' := fun a x => Subtype.ext (map_mul π a (x : Triangular A B N)) }
      zero := ModuleCat.hom_ext (LinearMap.ext fun n => Subtype.ext
        (TrivSqZeroExt.fst_inr (A × B) ((show offPart L from n) : TriBimod A B N))) }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        have hx' : (x : Triangular A B N).fst = 0 := congrArg Subtype.val hx
        have hxe : TrivSqZeroExt.inr (x : Triangular A B N).snd = (x : Triangular A B N) :=
          TrivSqZeroExt.ext (by simp [hx']) (by simp)
        refine ⟨(⟨(x : Triangular A B N).snd, by
          change TrivSqZeroExt.inr _ ∈ L; rw [hxe]; exact x.property⟩ : offPart L), ?_⟩
        exact Subtype.ext hxe
      · rintro ⟨y, rfl⟩
        exact Subtype.ext
          (TrivSqZeroExt.fst_inr (A × B) ((show offPart L from y) : TriBimod A B N))
    · intro n m h
      exact Subtype.ext (TrivSqZeroExt.inr_injective (congrArg Subtype.val h :))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hxL, rfl⟩ := (Ideal.mem_map_iff_of_surjective π piD_surjective).mp hy
      exact ⟨⟨x, hxL⟩, rfl⟩
  have h₁₂ : HasProjectiveDimensionLT C.X₁ 2 := hasPDLT_two_restrictA hA _
  have h₁ : HasProjectiveDimensionLT C.X₁ 3 := hasProjectiveDimensionLT_of_ge _ 2 3 (by norm_num)
  have h₃ : HasProjectiveDimensionLT C.X₃ 3 :=
    hasPDLT_three_restrictD_of_projective hA
      ((IsProjective.iff_projective (R := A × B) _).mp (hS _))
  exact hC.hasProjectiveDimensionLT_X₂ 3 h₁ h₃

/-- **`l.gl.dim [[A, N], [0, B]] ≤ 3`** when `l.gl.dim A ≤ 1` and `A × B` is left hereditary. -/
theorem globalDimension_le_three (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X 2)
    (hS : ∀ J : Ideal (A × B), Module.Projective (A × B) J) :
    globalDimension.{u} (Triangular A B N) ≤ 3 := by
  have := globalDimension_le_succ_of_forall_ideal (Triangular A B N) 2 (hasPDLE_two_ideal hA hS)
  simpa using this

/-! ### The lower bound -/

section Lower

/-- A projective module over a domain has no nonzero element killed by a nonzero scalar. -/
theorem eq_zero_of_smul_eq_zero_of_projective [IsDomain A] {V : Type*} [AddCommGroup V]
    [Module A V] [Module.Projective A V] {α : A} (hα : α ≠ 0) {v : V} (hv : α • v = 0) :
    v = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective A V›
  have h1 : s v = 0 := by
    have h2 : α • s v = 0 := by rw [← map_smul, hv, map_zero]
    ext i
    have := congrArg (fun f => f i) h2
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hα
  have := LinearMap.congr_fun hs v
  simp only [LinearMap.coe_comp, Function.comp_apply, h1, map_zero, LinearMap.id_coe, id_eq]
    at this
  exact this.symm

variable (A B N) in
/-- The second column `P = T e₂₂ = {x | x₁₁ = 0}`. -/
def colTwo : Ideal (Triangular A B N) where
  carrier := {x | x.fst.1 = 0}
  add_mem' := fun {x y} hx hy => by
    change (x + y).fst.1 = 0
    rw [TrivSqZeroExt.fst_add, Prod.fst_add, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun t x hx => by
    change (t * x).fst.1 = 0
    rw [TrivSqZeroExt.fst_mul, Prod.fst_mul, hx, mul_zero]

variable (A B N) in
/-- The first column `T e₁₁ = {x | x₂₂ = 0, x₁₂ = 0}`. -/
def colOne : Ideal (Triangular A B N) where
  carrier := {x | x.fst.2 = 0 ∧ x.snd = 0}
  add_mem' := fun {x y} hx hy => by
    refine ⟨?_, ?_⟩
    · change (x + y).fst.2 = 0
      rw [TrivSqZeroExt.fst_add, Prod.snd_add, hx.1, hy.1, add_zero]
    · change (x + y).snd = 0
      rw [TrivSqZeroExt.snd_add, hx.2, hy.2, add_zero]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun t x hx => by
    refine ⟨?_, ?_⟩
    · change (t * x).fst.2 = 0
      rw [TrivSqZeroExt.fst_mul, Prod.snd_mul, hx.1, mul_zero]
    · change (t * x).snd = 0
      rw [TrivSqZeroExt.snd_mul, hx.2, smul_zero, zero_add, TriBimod.op_smul_def]
      change (MulOpposite.op x.fst.2 : Bᵐᵒᵖ) • t.snd = 0
      rw [hx.1, MulOpposite.op_zero, zero_smul]

theorem projective_colTwo : Module.Projective (Triangular A B N) (colTwo A B N) := by
  refine Module.Projective.of_isCompl (T' := colOne A B N)
    ⟨Submodule.disjoint_def.mpr fun x h1 h2 => ?_,
      Submodule.codisjoint_iff_exists_add_eq.mpr fun x => ?_⟩
  · exact TrivSqZeroExt.ext (Prod.ext h1 h2.1) h2.2
  · refine ⟨TrivSqZeroExt.inl ((0 : A), x.fst.2) + TrivSqZeroExt.inr x.snd,
      TrivSqZeroExt.inl (x.fst.1, (0 : B)), ?_, ⟨?_, ?_⟩, ?_⟩
    · change (TrivSqZeroExt.inl ((0 : A), x.fst.2) + TrivSqZeroExt.inr x.snd :
        Triangular A B N).fst.1 = 0
      simp
    · simp
    · simp
    · refine TrivSqZeroExt.ext ?_ ?_
      · ext <;> simp
      · simp

/-- **`3 ≤ l.gl.dim [[A, N], [0, B]]`** when `A` is a domain, `β ∈ B` is right regular and acts
surjectively on `N`, and `V = {n | n β = 0}` is nonzero and killed by some `α ≠ 0` of `A` (so it
is not `A`-projective). -/
theorem three_le_globalDimension [IsDomain A] {α : A} (hα : α ≠ 0) {β : B}
    (hβ : ∀ b : B, b * β = 0 → b = 0)
    (hdiv : ∀ n : N, ∃ n' : N, (MulOpposite.op β : Bᵐᵒᵖ) • n' = n)
    (hker : ∀ n : N, (MulOpposite.op β : Bᵐᵒᵖ) • n = 0 → α • n = 0)
    {v₀ : N} (hv₀ : v₀ ≠ 0) (hv₀β : (MulOpposite.op β : Bᵐᵒᵖ) • v₀ = 0) :
    (3 : WithBot ℕ∞) ≤ globalDimension.{u} (Triangular A B N) := by
  let T := Triangular A B N
  let P := colTwo A B N
  let z : T := TrivSqZeroExt.inl ((0 : A), β)
  have hxz : ∀ x : T, (x * z).fst = (x.fst.1 * 0, x.fst.2 * β) ∧
      (x * z).snd = (MulOpposite.op β : Bᵐᵒᵖ) • x.snd := fun x => by
    refine ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, zero_add,
        TriBimod.op_smul_def]
      rfl
  let Q : Submodule T P :=
    { carrier := {x | ∃ b : B, x.val.fst.2 = b * β}
      add_mem' := fun {x y} ⟨b, hb⟩ ⟨c, hc⟩ => ⟨b + c, by
        change (x.val + y.val).fst.2 = _
        rw [TrivSqZeroExt.fst_add, Prod.snd_add, hb, hc, add_mul]⟩
      zero_mem' := ⟨0, by change (0 : T).fst.2 = _; simp⟩
      smul_mem' := fun t x ⟨b, hb⟩ => ⟨t.fst.2 * b, by
        change (t * x.val).fst.2 = _
        rw [TrivSqZeroExt.fst_mul, Prod.snd_mul, hb, mul_assoc]⟩ }
  let V : Submodule A (TriBimod A B N) :=
    { carrier := {n | (MulOpposite.op β : Bᵐᵒᵖ) • n = 0}
      add_mem' := fun {m n} hm hn => by
        change (MulOpposite.op β : Bᵐᵒᵖ) • (m + n) = 0
        rw [smul_add, hm, hn, add_zero]
      zero_mem' := smul_zero _
      smul_mem' := fun c n hn => by
        change (MulOpposite.op β : Bᵐᵒᵖ) • (c • n) = 0
        rw [← smul_comm c (MulOpposite.op β : Bᵐᵒᵖ) n, hn, smul_zero] }
  have hinrP : ∀ n : TriBimod A B N, (TrivSqZeroExt.inr n : T) ∈ P := fun n => by
    change (TrivSqZeroExt.inr n : T).fst.1 = 0
    simp
  -- `0 → F_A(V) → P → Q → 0`
  let C₁ : ShortComplex (ModuleCat.{u} T) :=
    { X₁ := (restrictScalars (piA A B N)).obj (ModuleCat.of A V)
      X₂ := ModuleCat.of T P
      X₃ := ModuleCat.of T Q
      f := ModuleCat.ofHom (X := (restrictScalars (piA A B N)).obj (ModuleCat.of A V))
        { toFun := fun n => ⟨TrivSqZeroExt.inr (show V from n).val, hinrP _⟩
          map_add' := fun n m => Subtype.ext (TrivSqZeroExt.inr_add _ _ _)
          map_smul' := fun t n => Subtype.ext (by
            change TrivSqZeroExt.inr (piA A B N t • ((show V from n) : TriBimod A B N)) =
              t * TrivSqZeroExt.inr ((show V from n) : TriBimod A B N)
            rw [mul_inr]) }
      g := ModuleCat.ofHom
        { toFun := fun x => ⟨⟨x.val * z, by
              change (x.val * z).fst.1 = 0
              rw [(hxz x.val).1, mul_zero]⟩, ⟨x.val.fst.2, by
                change (x.val * z).fst.2 = _
                rw [(hxz x.val).1]⟩⟩
          map_add' := fun x y => Subtype.ext (Subtype.ext (add_mul x.val y.val z))
          map_smul' := fun t x => Subtype.ext (Subtype.ext (mul_assoc t x.val z)) }
      zero := ModuleCat.hom_ext (LinearMap.ext fun n => Subtype.ext (Subtype.ext (by
        change (TrivSqZeroExt.inr ((show V from n) : TriBimod A B N) : T) * z = 0
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [(hxz _).1]; simp
        · rw [(hxz _).2]; exact (show V from n).property))) }
  have hC₁ : C₁.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C₁ ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        have hx' : x.val * z = 0 := congrArg (fun y : Q => y.val.val) hx
        have h2 : x.val.fst.2 = 0 := hβ _ (by
          have := congrArg (fun y : T => y.fst.2) hx'
          simpa [(hxz x.val).1] using this)
        have h3 : (MulOpposite.op β : Bᵐᵒᵖ) • x.val.snd = 0 := by
          have := congrArg TrivSqZeroExt.snd hx'
          rwa [(hxz x.val).2] at this
        have h1 : x.val.fst.1 = 0 := x.property
        refine ⟨(⟨x.val.snd, h3⟩ : V), Subtype.ext ?_⟩
        change (TrivSqZeroExt.inr x.val.snd : T) = x.val
        exact TrivSqZeroExt.ext (Prod.ext (by simp [h1]) (by simp [h2])) (by simp)
      · rintro ⟨n, rfl⟩
        exact congrArg (fun h => h n) (congrArg (fun h => ConcreteCategory.hom h) C₁.zero)
    · intro n m h
      exact Subtype.ext (TrivSqZeroExt.inr_injective (congrArg (fun y : P => y.val) h :))
    · rintro ⟨⟨y, hyP⟩, b, hb⟩
      obtain ⟨m', hm'⟩ := hdiv y.snd
      refine ⟨⟨TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr (TriBimod.of m'), ?_⟩, ?_⟩
      · change (TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr (TriBimod.of m') :
          Triangular A B N).fst.1 = 0
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      · refine Subtype.ext (Subtype.ext ?_)
        change (TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr (TriBimod.of m') :
          Triangular A B N) * z = y
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [(hxz _).1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero]
          refine Prod.ext ?_ ?_
          · exact (mul_zero _).trans (show y.fst.1 = 0 from hyP).symm
          · exact hb.symm
        · rw [(hxz _).2, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add]
          exact hm'
  -- `0 → Q → P → P ⧸ Q → 0`
  let C₂ : ShortComplex (ModuleCat.{u} T) :=
    { X₁ := ModuleCat.of T Q
      X₂ := ModuleCat.of T P
      X₃ := ModuleCat.of T (P ⧸ Q)
      f := ModuleCat.ofHom Q.subtype
      g := ModuleCat.ofHom Q.mkQ
      zero := by ext x; simp [x.property] }
  have hC₂ : C₂.ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ Q)
      Subtype.val_injective Q.mkQ_surjective
  by_contra hcon
  have hle : globalDimension.{u} T ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    have hlt := not_le.mp hcon
    induction h : globalDimension.{u} T with
    | bot => exact bot_le
    | coe y =>
      rw [h] at hlt
      induction y with
      | top => exact absurd hlt (not_lt.mpr le_top)
      | coe k =>
        have h1 : (k : ℕ∞) < 3 := WithBot.coe_lt_coe.mp hlt
        have : k < 3 := by exact_mod_cast h1
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast (show k ≤ 2 by omega))
  have hpd := (globalDimension_le_iff T 2).mp hle (ModuleCat.of T (P ⧸ Q))
  have hP1 : HasProjectiveDimensionLT C₁.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := T) _).mp projective_colTwo)
  have hP2 : HasProjectiveDimensionLT C₂.X₂ 2 := hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have hQ : HasProjectiveDimensionLT C₂.X₁ 2 := hC₂.hasProjectiveDimensionLT_X₁ 2 hP2 hpd
  have hV : HasProjectiveDimensionLT C₁.X₁ 1 := hC₁.hasProjectiveDimensionLT_X₁ 1 hP1 hQ
  have hVproj : Projective (ModuleCat.of A V) :=
    projective_of_restrictScalars piA_surjective (projective_iff_hasProjectiveDimensionLT_one.mpr hV)
  have : Module.Projective A V := (IsProjective.iff_projective (R := A) _).mpr hVproj
  have h0 := eq_zero_of_smul_eq_zero_of_projective hα (v := (⟨TriBimod.of v₀, hv₀β⟩ : V))
    (Subtype.ext (hker v₀ hv₀β))
  exact hv₀ (congrArg (fun w : V => TriBimod.val w.val) h0)

end Lower

end TriGlDim

end DartLean
