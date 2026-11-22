module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

universe u

namespace DartLean

namespace DiffClosed

open TrivSqZeroExt

-- Force the canonical `ℤ`-algebra structure everywhere.
attribute [local instance 2000] Ring.toIntAlgebra

/-! ## Derivations as ring maps into dual numbers -/

/-- A ring map `ψ : B → B[ε]` whose first component is the identity has a derivation as its
second component. -/
noncomputable def derivOfDual {B : Type*} [CommRing B] (ψ : B →+* TrivSqZeroExt B B)
    (hψ : ∀ b, (ψ b).fst = b) : Derivation ℤ B B :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := fun b ↦ (ψ b).snd
        map_zero' := by simp
        map_add' := fun x y ↦ by simp })
    (fun a b ↦ by
      change (ψ (a * b)).snd = a • (ψ b).snd + b • (ψ a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hψ, hψ]
      simp [smul_eq_mul, mul_comm])

@[simp]
theorem derivOfDual_apply {B : Type*} [CommRing B] (ψ : B →+* TrivSqZeroExt B B)
    (hψ : ∀ b, (ψ b).fst = b) (b : B) : derivOfDual ψ hψ b = (ψ b).snd := rfl

/-- The ring map `K → L[ε]`, `c ↦ (e c, e (d c))`, attached to a derivation `d` of `K` and a ring
map `e : K → L`. -/
noncomputable def dualOf {K L : Type*} [CommRing K] [CommRing L] (e : K →+* L)
    (d : Derivation ℤ K K) : K →+* TrivSqZeroExt L L where
  toFun c := inl (e c) + inr (e (d c))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext
    (by simp only [fst_add, fst_inl, fst_inr, map_add]; ring)
    (by simp only [snd_add, snd_inl, snd_inr, map_add]; ring)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_mul]) ?_
    simp only [TrivSqZeroExt.snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
      zero_add, add_zero, smul_eq_mul, op_smul_eq_mul]
    rw [D_leibniz d a b]
    simp
    ring
where
  D_leibniz (d : Derivation ℤ K K) (a b : K) : d (a * b) = a * d b + b * d a := by
    rw [d.leibniz]; simp [smul_eq_mul]

@[simp] theorem dualOf_fst {K L : Type*} [CommRing K] [CommRing L] (e : K →+* L)
    (d : Derivation ℤ K K) (c : K) : (dualOf e d c).fst = e c := by simp [dualOf]

@[simp] theorem dualOf_snd {K L : Type*} [CommRing K] [CommRing L] (e : K →+* L)
    (d : Derivation ℤ K K) (c : K) : (dualOf e d c).snd = e (d c) := by simp [dualOf]

/-! ## Extending along a formally smooth algebra -/

/-- **Lifting along a formally smooth algebra.**  If `B` is formally smooth over `A`, `g : T → B`
is surjective with nilpotent kernel, and `φ : A → T` lifts `algebraMap A B`, then there is a
section `ψ : B → T` of `g` extending `φ`. -/
theorem exists_section_extending {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
    [Algebra A B] [Algebra.FormallySmooth A B] (g : T →+* B) (hg : Function.Surjective g)
    (hnil : IsNilpotent (RingHom.ker g)) (φ : A →+* T)
    (hφ : ∀ a, g (φ a) = algebraMap A B a) :
    ∃ ψ : B →+* T, (∀ b, g (ψ b) = b) ∧ ∀ a, ψ (algebraMap A B a) = φ a := by
  let _ : Algebra A T := φ.toAlgebra
  let g' : T →ₐ[A] B := { g with commutes' := fun a ↦ hφ a }
  let ψ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A B) g' hg hnil
  refine ⟨ψ.toRingHom, fun b ↦ ?_, fun a ↦ ?_⟩
  · exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A B) g' hg hnil b
  · exact ψ.commutes a

/-- **Derivations extend along formally smooth algebras.**  If `B` is formally smooth over `A` and
`φ : A → B[ε]` is a ring map with first component `algebraMap A B` (i.e. a derivation `A → B`),
then there is a derivation `D` of `B` with `(algebraMap a, D (algebraMap a)) = φ a`. -/
theorem exists_derivation_extending {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallySmooth A B] (φ : A →+* TrivSqZeroExt B B)
    (hφ : ∀ a, (φ a).fst = algebraMap A B a) :
    ∃ D : Derivation ℤ B B, ∀ a, D (algebraMap A B a) = (φ a).snd := by
  have hnil : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom B B B).toRingHom) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq B B⟩
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_section_extending (TrivSqZeroExt.fstHom B B B).toRingHom
    (fun b ↦ ⟨inl b, by simp⟩) hnil φ hφ
  exact ⟨derivOfDual ψ (fun b ↦ by simpa using hψ₁ b), fun a ↦ by simp [hψ₂]⟩


/-! ## Evaluating a polynomial by peeling off its first variable -/

theorem eval₂_cons_eq {K L : Type*} [CommRing K] [CommRing L] {m : ℕ} (e : K →+* L) (θ : L)
    (s : Fin m → L) (f : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial.eval₂ e (Fin.cons θ s) f =
      Polynomial.eval θ
        (Polynomial.map (MvPolynomial.eval₂Hom e s) (MvPolynomial.finSuccEquiv K m f)) := by
  have h : (MvPolynomial.eval₂Hom e (Fin.cons θ s : Fin (m + 1) → L)) =
      (Polynomial.evalRingHom θ).comp ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom e s)).comp
        (MvPolynomial.finSuccEquiv K m).toRingEquiv.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun h f

/-! ## One step: a differential extension solving every equation over `K` -/

section Step

variable (K : Type u) [Field K] [CharZero K]

/-- A *good* equation over `K`: a polynomial `p(x₀, …, xₘ)` of positive degree in its last
variable `xₘ`. -/
def GoodEq : Type u :=
  Σ m : ℕ, {p : MvPolynomial (Fin (m + 1)) K // 0 < p.degreeOf (Fin.last m)}

/-- The generic variables: `m` of them for each good equation of order `m`. -/
abbrev StepVars : Type u := Σ j : GoodEq K, Fin j.1

/-- The polynomial ring in the generic variables. -/
abbrev StepA : Type u := MvPolynomial (StepVars K) K

/-- The field in which all good equations over `K` get solved. -/
abbrev StepL : Type u := AlgebraicClosure (FractionRing (StepA K))

instance : Algebra.FormallySmooth (StepA K) (StepL K) := by
  have : Algebra.FormallySmooth (StepA K) (FractionRing (StepA K)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (FractionRing (StepA K)) (StepL K) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact .comp _ (FractionRing (StepA K)) _

omit [CharZero K] in
theorem stepι_injective : Function.Injective (algebraMap (StepA K) (StepL K)) := by
  rw [IsScalarTower.algebraMap_eq (StepA K) (FractionRing (StepA K)) (StepL K)]
  exact (algebraMap (FractionRing (StepA K)) (StepL K)).injective.comp
    (IsFractionRing.injective _ _)

variable {K}

/-- The embedding `K → StepL K`. -/
noncomputable def stepEmb : K →+* StepL K := (algebraMap (StepA K) (StepL K)).comp MvPolynomial.C

/-- The generic variables, inside `StepL K`. -/
noncomputable def stepY (s : StepVars K) : StepL K :=
  algebraMap (StepA K) (StepL K) (MvPolynomial.X s)

/-- The equation `j`, with its lower variables specialized to the generic ones, as a polynomial in
its top variable. -/
noncomputable def stepQ (j : GoodEq K) : Polynomial (StepL K) :=
  Polynomial.map (MvPolynomial.eval₂Hom stepEmb (fun k : Fin j.1 ↦ stepY ⟨j, k⟩))
    (MvPolynomial.finSuccEquiv K j.1 (MvPolynomial.rename Fin.rev j.2.val))

omit [CharZero K] in
theorem stepQ_natDegree_pos (j : GoodEq K) : 0 < (stepQ j).natDegree := by
  have hinj : Function.Injective
      (MvPolynomial.eval₂Hom stepEmb (fun k : Fin j.1 ↦ stepY ⟨j, k⟩)) := by
    have : MvPolynomial.eval₂Hom stepEmb (fun k : Fin j.1 ↦ stepY ⟨j, k⟩) =
        (algebraMap (StepA K) (StepL K)).comp (MvPolynomial.rename (Sigma.mk j)).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro _ <;> simp [stepEmb, stepY]
    rw [this]
    exact (stepι_injective K).comp (MvPolynomial.rename_injective _ sigma_mk_injective)
  rw [stepQ, Polynomial.natDegree_map_eq_of_injective hinj, MvPolynomial.natDegree_finSuccEquiv]
  have := MvPolynomial.degreeOf_rename_of_injective (p := j.2.val) Fin.rev_injective (Fin.last j.1)
  rw [Fin.rev_last] at this
  rw [this]
  exact j.2.property

omit [CharZero K] in
theorem stepQ_degree_ne_zero (j : GoodEq K) : (stepQ j).degree ≠ 0 :=
  (Polynomial.natDegree_pos_iff_degree_pos.mp (stepQ_natDegree_pos j)).ne'

/-- A root of `stepQ j`: the value of the top derivative of the generic solution of `j`. -/
noncomputable def stepθ (j : GoodEq K) : StepL K :=
  Classical.choose (IsAlgClosed.exists_root (stepQ j) (stepQ_degree_ne_zero j))

/-- The generic solution of `j` and its derivatives, top derivative first. -/
noncomputable def stepV (j : GoodEq K) : Fin (j.1 + 1) → StepL K :=
  Fin.cons (stepθ j) (fun k : Fin j.1 ↦ stepY ⟨j, k⟩)

omit [CharZero K] in
theorem stepV_succ (j : GoodEq K) (k : Fin j.1) : stepV j k.succ = stepY ⟨j, k⟩ := by
  simp [stepV]

omit [CharZero K] in
theorem stepV_eval (j : GoodEq K) :
    MvPolynomial.eval₂ stepEmb (stepV j) (MvPolynomial.rename Fin.rev j.2.val) = 0 := by
  rw [stepV, eval₂_cons_eq]
  exact Classical.choose_spec (IsAlgClosed.exists_root (stepQ j) (stepQ_degree_ne_zero j))

variable (d : Derivation ℤ K K)

/-- The derivation on the generic polynomial ring, valued in `StepL K`, as a map to dual numbers:
extend `d`, and send each generic variable to the next derivative. -/
noncomputable def stepφ : StepA K →+* TrivSqZeroExt (StepL K) (StepL K) :=
  MvPolynomial.eval₂Hom (dualOf stepEmb d)
    (fun s ↦ inl (stepY s) + inr (stepV s.1 s.2.castSucc))

omit [CharZero K] in
theorem stepφ_fst (a : StepA K) : (stepφ d a).fst = algebraMap (StepA K) (StepL K) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [stepφ, stepEmb]
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]
    congr 1
    simp [stepφ, stepY]

/-- The derivation of `StepL K`. -/
noncomputable def stepD : Derivation ℤ (StepL K) (StepL K) :=
  Classical.choose (exists_derivation_extending (stepφ d) (stepφ_fst d))

theorem stepD_algebraMap (a : StepA K) :
    stepD d (algebraMap (StepA K) (StepL K) a) = (stepφ d a).snd :=
  Classical.choose_spec (exists_derivation_extending (stepφ d) (stepφ_fst d)) a

theorem stepD_emb (c : K) : stepD d (stepEmb c) = stepEmb (d c) := by
  change stepD d (algebraMap (StepA K) (StepL K) (MvPolynomial.C c)) = _
  rw [stepD_algebraMap]
  simp [stepφ]

theorem stepD_y (s : StepVars K) : stepD d (stepY s) = stepV s.1 s.2.castSucc := by
  rw [stepY, stepD_algebraMap]
  simp [stepφ]

theorem stepD_iterate (j : GoodEq K) (i : ℕ) (hi : i ≤ j.1) :
    (stepD d)^[i] (stepV j (Fin.last j.1)) = stepV j ⟨j.1 - i, by omega⟩ := by
  induction i with
  | zero => simp; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h : (⟨j.1 - i, by omega⟩ : Fin (j.1 + 1)) = Fin.succ ⟨j.1 - i - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h, stepV_succ, stepD_y]
    congr 1

/-- **The one-step extension solves every good equation**, and with a nonzero solution when the
order is positive. -/
theorem step_solve (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K)
    (hp : 0 < p.degreeOf (Fin.last m)) :
    ∃ ξ : StepL K, MvPolynomial.eval (fun i : Fin (m + 1) ↦ (stepD d)^[(i : ℕ)] ξ)
      (MvPolynomial.map stepEmb p) = 0 ∧ (0 < m → ξ ≠ 0) := by
  let j : GoodEq K := ⟨m, p, hp⟩
  refine ⟨stepV j (Fin.last m), ?_, ?_⟩
  · have h : (fun i : Fin (m + 1) ↦ (stepD d)^[(i : ℕ)] (stepV j (Fin.last m))) =
        stepV j ∘ Fin.rev := by
      funext i
      rw [stepD_iterate d j i (by have := i.isLt; change (i : ℕ) ≤ m; omega)]
      simp only [Function.comp]
      congr 1
      ext
      simp [Fin.val_rev]
    rw [MvPolynomial.eval_map, h, ← MvPolynomial.eval₂_rename]
    exact stepV_eval j
  · intro hm h0
    have hk : Fin.last m = (⟨m - 1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
    rw [hk, stepV_succ, stepY] at h0
    exact MvPolynomial.X_ne_zero _ ((map_eq_zero_iff _ (stepι_injective K)).mp h0)

omit [CharZero K] in
theorem stepEmb_injective : Function.Injective (stepEmb : K →+* StepL K) :=
  RingHom.injective (stepEmb : K →+* StepL K)

instance : CharZero (StepL K) := charZero_of_injective_ringHom (stepEmb_injective (K := K))

end Step

/-! ## The tower `K₀ ⊆ K₁ ⊆ ⋯` and its union -/

/-- A differential field of characteristic `0`. -/
structure DField : Type (u + 1) where
  /-- The carrier. -/
  K : Type u
  [field : Field K]
  [charZero : CharZero K]
  /-- The derivation. -/
  d : Derivation ℤ K K

attribute [instance] DField.field DField.charZero

/-- The one-step extension of a differential field. -/
noncomputable def DField.step (X : DField.{u}) : DField.{u} where
  K := StepL X.K
  d := stepD X.d

instance : CharZero (ULift.{u} ℚ) :=
  charZero_of_injective_ringHom (f := (ULift.ringEquiv.symm : ℚ ≃+* ULift.{u} ℚ).toRingHom)
    (ULift.ringEquiv.symm : ℚ ≃+* ULift.{u} ℚ).injective

/-- The base of the tower: `ℚ` with the zero derivation. -/
noncomputable def DField.base : DField.{u} where
  K := ULift.{u} ℚ
  d := 0

/-- The tower. -/
noncomputable def tower : ℕ → DField.{u}
  | 0 => DField.base
  | n + 1 => (tower n).step

/-- The `n`-th field of the tower. -/
abbrev G (n : ℕ) : Type u := (tower.{u} n).K

/-- The embedding of each stage into the next. -/
noncomputable def towerE (n : ℕ) : G.{u} n →+* G.{u} (n + 1) :=
  (stepEmb : (tower.{u} n).K →+* StepL (tower.{u} n).K)

theorem towerD_succ (n : ℕ) :
    (tower.{u} (n + 1)).d = (stepD (tower.{u} n).d : Derivation ℤ (StepL _) (StepL _)) := rfl

theorem towerD_towerE (n : ℕ) (x : G.{u} n) :
    (tower.{u} (n + 1)).d (towerE n x) = towerE n ((tower.{u} n).d x) :=
  stepD_emb (tower.{u} n).d x

/-- The transition maps of the tower. -/
noncomputable def towerF (i j : ℕ) (h : i ≤ j) : G.{u} i →+* G.{u} j :=
  Nat.leRecOn h (fun {k} g ↦ (towerE k).comp g) (RingHom.id _)

theorem towerF_self (i : ℕ) (h : i ≤ i) : towerF.{u} i i h = RingHom.id _ := by
  simp [towerF, Nat.leRecOn_self]

theorem towerF_succ (i j : ℕ) (h : i ≤ j) (h' : i ≤ j + 1) :
    towerF.{u} i (j + 1) h' = (towerE j).comp (towerF i j h) := by
  simp only [towerF]
  rw [Nat.leRecOn_succ h]

theorem towerF_trans (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (x : G.{u} i) :
    towerF j k hjk (towerF i j hij x) = towerF i k (hij.trans hjk) x := by
  induction k, hjk using Nat.le_induction with
  | base => simp [towerF_self]
  | succ k hjk ih =>
    rw [towerF_succ j k hjk, towerF_succ i k (hij.trans hjk), RingHom.comp_apply,
      RingHom.comp_apply, ih]

instance : DirectedSystem G.{u} (fun i j h ↦ towerF.{u} i j h) where
  map_self i x := by simp [towerF_self]
  map_map k j i hij hjk x := towerF_trans i j k hij hjk x

theorem towerD_towerF (i j : ℕ) (h : i ≤ j) (x : G.{u} i) :
    (tower.{u} j).d (towerF i j h x) = towerF i j h ((tower.{u} i).d x) := by
  induction j, h using Nat.le_induction with
  | base => simp [towerF_self]
  | succ j hij ih =>
    rw [towerF_succ i j hij, RingHom.comp_apply, RingHom.comp_apply, towerD_towerE, ih]

/-- The union of the tower. -/
abbrev Lim : Type u := Ring.DirectLimit G.{u} (fun i j h ↦ towerF.{u} i j h)

noncomputable instance : Field Lim.{u} := Field.DirectLimit.field G.{u} (fun i j h ↦ towerF i j h)

/-- The inclusion of the `i`-th stage. -/
noncomputable abbrev ofL (i : ℕ) : G.{u} i →+* Lim.{u} :=
  Ring.DirectLimit.of G.{u} (fun i j h ↦ towerF.{u} i j h) i

theorem ofL_towerF (i j : ℕ) (h : i ≤ j) (x : G.{u} i) : ofL j (towerF i j h x) = ofL i x :=
  Ring.DirectLimit.of_f h x

theorem ofL_towerE (i : ℕ) (x : G.{u} i) : ofL (i + 1) (towerE i x) = ofL i x := by
  have := ofL_towerF i (i + 1) (Nat.le_succ i) x
  rwa [towerF_succ i i le_rfl, towerF_self, RingHom.comp_apply, RingHom.id_apply] at this

instance : CharZero Lim.{u} := charZero_of_injective_ringHom (ofL.{u} 0).injective

/-- The derivation of the union, as a map to dual numbers. -/
noncomputable def limDual : Lim.{u} →+* TrivSqZeroExt Lim.{u} Lim.{u} :=
  Ring.DirectLimit.lift G.{u} (fun i j h ↦ towerF.{u} i j h) _
    (fun i ↦ dualOf (ofL i) (tower i).d)
    (fun i j h x ↦ TrivSqZeroExt.ext (by simp) (by simp [towerD_towerF]))

theorem limDual_fst (z : Lim.{u}) : (limDual z).fst = z := by
  induction z using Ring.DirectLimit.induction_on with
  | ih i x => simp [limDual]

/-- The derivation of the union. -/
noncomputable def limD : Derivation ℤ Lim.{u} Lim.{u} := derivOfDual limDual limDual_fst

theorem limD_ofL (i : ℕ) (x : G.{u} i) : limD (ofL i x) = ofL i ((tower i).d x) := by
  simp [limD, limDual]

theorem limD_iterate_ofL (i : ℕ) (x : G.{u} i) (k : ℕ) :
    (⇑limD)^[k] (ofL i x) = ofL i ((⇑(tower i).d)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, limD_ofL, Function.iterate_succ_apply']

/-- Every polynomial over the union comes from some stage. -/
theorem exists_map_ofL {σ : Type*} (p : MvPolynomial σ Lim.{u}) :
    ∃ i, ∃ q : MvPolynomial σ (G.{u} i), MvPolynomial.map (ofL i) q = p := by
  have lift : ∀ i j (h : i ≤ j) (q : MvPolynomial σ (G.{u} i)),
      MvPolynomial.map (ofL j) (MvPolynomial.map (towerF i j h) q) = MvPolynomial.map (ofL i) q := by
    intro i j h q
    rw [MvPolynomial.map_map,
      show (ofL j).comp (towerF i j h) = ofL i from RingHom.ext (fun x ↦ ofL_towerF i j h x)]
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨i, x, rfl⟩ := Ring.DirectLimit.exists_of a
    exact ⟨i, MvPolynomial.C x, by simp⟩
  | add p q hp hq =>
    obtain ⟨i, p', rfl⟩ := hp
    obtain ⟨j, q', rfl⟩ := hq
    refine ⟨max i j, MvPolynomial.map (towerF i _ (le_max_left i j)) p' +
      MvPolynomial.map (towerF j _ (le_max_right i j)) q', ?_⟩
    rw [map_add, lift, lift]
  | mul_X p n hp =>
    obtain ⟨i, p', rfl⟩ := hp
    exact ⟨i, p' * MvPolynomial.X n, by simp⟩

theorem degreeOf_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (n : σ) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).degreeOf n = p.degreeOf n := by
  classical
  simp [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hf]

/-- **The union solves every good equation over itself**, with a nonzero solution when the order
is positive. -/
theorem lim_solve (m : ℕ) (p : MvPolynomial (Fin (m + 1)) Lim.{u})
    (hp : 0 < p.degreeOf (Fin.last m)) :
    ∃ ξ : Lim.{u}, MvPolynomial.eval (fun i : Fin (m + 1) ↦ (⇑limD)^[(i : ℕ)] ξ) p = 0 ∧
      (0 < m → ξ ≠ 0) := by
  obtain ⟨i, q, rfl⟩ := exists_map_ofL p
  rw [degreeOf_map_of_injective (ofL i).injective] at hp
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ : G.{u} (i + 1), MvPolynomial.eval
      (fun k : Fin (m + 1) ↦ (⇑(tower.{u} (i + 1)).d)^[(k : ℕ)] ξ)
      (MvPolynomial.map (towerE i) q) = 0 ∧ (0 < m → ξ ≠ 0) :=
    step_solve (tower.{u} i).d m q hp
  refine ⟨ofL (i + 1) ξ, ?_, fun hm h0 ↦ hξ0 hm ((map_eq_zero_iff _ (ofL (i + 1)).injective).mp h0)⟩
  have hq : MvPolynomial.map (ofL i) q =
      MvPolynomial.map (ofL (i + 1)) (MvPolynomial.map (towerE i) q) := by
    rw [MvPolynomial.map_map,
      show (ofL (i + 1)).comp (towerE i) = ofL i from RingHom.ext (fun x ↦ ofL_towerE i x)]
  simp only [limD_iterate_ofL]
  rw [hq, MvPolynomial.eval_map]
  have := MvPolynomial.hom_eval₂ (MvPolynomial.map (towerE i) q) (RingHom.id _) (ofL (i + 1))
    (fun k : Fin (m + 1) ↦ (⇑(tower.{u} (i + 1)).d)^[(k : ℕ)] ξ)
  rw [RingHom.comp_id] at this
  rw [← this]
  change ofL (i + 1) (MvPolynomial.eval _ _) = 0
  rw [hξ, map_zero]

/-! ## From nonconstant equations to good ones -/

theorem exists_rename_castSucc {R : Type*} [CommRing R] (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) (hd : ¬ 0 < p.degreeOf (Fin.last n)) :
    ∃ q : MvPolynomial (Fin n) R, MvPolynomial.rename Fin.castSucc q = p := by
  refine MvPolynomial.exists_rename_eq_of_vars_subset_range p _ (Fin.castSucc_injective n) ?_
  intro i hi
  have hi' : i ≠ Fin.last n := by
    rintro rfl
    exact hd (Nat.pos_of_ne_zero (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi))
  exact Fin.exists_castSucc_eq.mpr hi'

/-- A nonconstant polynomial in `x₀, …, xₙ` is a good polynomial of some order `m ≤ n` (positive
degree in `xₘ`), viewed in the first `m + 1` variables. -/
theorem exists_good_of_ne_C {R : Type*} [CommRing R] (n : ℕ) (p : MvPolynomial (Fin (n + 1)) R)
    (hp : ∀ c, p ≠ MvPolynomial.C c) :
    ∃ m, ∃ h : m ≤ n, ∃ p' : MvPolynomial (Fin (m + 1)) R, 0 < p'.degreeOf (Fin.last m) ∧
      MvPolynomial.rename (Fin.castLE (Nat.succ_le_succ h)) p' = p := by
  induction n with
  | zero =>
    by_cases hd : 0 < p.degreeOf (Fin.last 0)
    · refine ⟨0, le_rfl, p, hd, ?_⟩
      have : (Fin.castLE (Nat.succ_le_succ (le_refl 0)) : Fin 1 → Fin 1) = id :=
        funext fun i ↦ Fin.ext rfl
      rw [this, MvPolynomial.rename_id_apply]
    · obtain ⟨q, rfl⟩ := exists_rename_castSucc 0 p hd
      exfalso
      rw [MvPolynomial.eq_C_of_isEmpty q, MvPolynomial.rename_C] at hp
      exact hp _ rfl
  | succ k ih =>
    by_cases hd : 0 < p.degreeOf (Fin.last (k + 1))
    · refine ⟨k + 1, le_rfl, p, hd, ?_⟩
      have : (Fin.castLE (Nat.succ_le_succ (le_refl (k + 1))) : Fin (k + 2) → Fin (k + 2)) = id :=
        funext fun i ↦ Fin.ext rfl
      rw [this, MvPolynomial.rename_id_apply]
    · obtain ⟨q, rfl⟩ := exists_rename_castSucc (k + 1) p hd
      have hq : ∀ c, q ≠ MvPolynomial.C c := by
        rintro c rfl
        exact hp c (MvPolynomial.rename_C _ _)
      obtain ⟨m, hm, p', hgood, rfl⟩ := ih q hq
      refine ⟨m, hm.trans (Nat.le_succ k), p', hgood, ?_⟩
      rw [MvPolynomial.rename_rename]
      congr 1

/-! ## The union is a universal differential field -/

/-- **(U1)** Every nonconstant differential polynomial equation over `Lim` has a solution. -/
theorem lim_exists_root (n : ℕ) (p : MvPolynomial (Fin (n + 1)) Lim.{u})
    (hp : ∀ c, p ≠ MvPolynomial.C c) :
    ∃ ξ : Lim.{u}, MvPolynomial.eval (fun i : Fin (n + 1) ↦ (⇑limD)^[(i : ℕ)] ξ) p = 0 := by
  obtain ⟨m, hm, p', hgood, rfl⟩ := exists_good_of_ne_C n p hp
  obtain ⟨ξ, hξ, -⟩ := lim_solve m p' hgood
  refine ⟨ξ, ?_⟩
  rw [MvPolynomial.eval_rename]
  simpa [Function.comp_def] using hξ

/-- **(U2)** Every homogeneous linear differential equation of positive order over `Lim` has a
nonzero solution. -/
theorem lim_exists_ne_zero_linear_root (n : ℕ) (a : ℕ → Lim.{u}) (hn : 0 < n) (ha : a n ≠ 0) :
    ∃ ξ : Lim.{u}, ξ ≠ 0 ∧ ∑ i ∈ Finset.range (n + 1), a i * (⇑limD)^[i] ξ = 0 := by
  let p : MvPolynomial (Fin (n + 1)) Lim.{u} :=
    ∑ i : Fin (n + 1), MvPolynomial.C (a i) * MvPolynomial.X i
  have hmem : Finsupp.single (Fin.last n) 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_X, Finsupp.single_left_inj] using ha
  have hgood : 0 < p.degreeOf (Fin.last n) := by
    have := MvPolynomial.monomial_le_degreeOf (Fin.last n) hmem
    simp at this
    omega
  obtain ⟨ξ, hξ, hξ0⟩ := lim_solve n p hgood
  refine ⟨ξ, hξ0 hn, ?_⟩
  rw [← hξ]
  simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ a i * (⇑limD)^[i] ξ) (n + 1)).symm

end DiffClosed

end DartLean
