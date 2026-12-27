module

public import DartLean.Slop.RingTheorems.T_102411
public import DartLean.Slop.Socle.IsotypicSocleHelpers
public import DartLean.Slop.RingTheorems.T_100188.PISemiprimeNonsingular
public import DartLean.Slop.PI.PIMatrixRegev
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.Injectivity.RightSIHelpers
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Modules.FinitelyCogenerated
public import Mathlib.Data.List.OfFn
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

universe u

namespace DartLean
namespace T102390

variable {A : Type u} [Ring A]

/-! # `T_102390` — PI ∧ right simple-injective ∧ f.g. left socle ⟹ f.g. right socle

**Statement** (`T_102390/LOG.yaml`, side codes `0:51 ∧ 2:99 ∧ 3:107 ⟹ 3:99`): *a PI,
right simple-injective ring with finitely generated left socle has finitely generated right
socle*.

**Proof.**  Work in `A = Rᵐᵒᵖ`, where the hypotheses are `P_51 A` (symmetric PI),
`P_107.left A` (left simple-injective) and `(Ring.socle Aᵐᵒᵖ).FG`, and the goal is
`(Ring.socle A).FG`.

* `RightSIFgSocle.finite_isotypicComponents` gives that `isotypicComponents A A` is
  finite.
* For an isotypic component `T ≅ ι →₀ S` (with `S` simple), assume `ι` is infinite.  Take a
  Regev multilinear identity of degree `d` with coefficient `1` at the identity permutation
  (`P51.Regev.exists_perm_identity`) on the quotient of `Aᵐᵒᵖ` acting by right
  multiplication on `T`.  Choosing `d+1` distinct indices in `ι`, coordinate matrix units
  `E_{p,q}` on `ι →₀ S` satisfy `E_{p,q} E_{k,l} = δ_{q,k} E_{p,l}`.  Simple-injectivity
  extends the superdiagonal maps `E_{j,j+1}` (as maps `T → A` with simple image) to right
  multiplications, so they lie in the image of `Aᵐᵒᵖ → End_A(T)`.  The descent lemma
  `P51.prod_eq_zero_of_descent` then forces the ordered product
  `E_{0,1} E_{1,2} ⋯ E_{d-1,d}` to vanish, while on the vector supported at the last chosen
  index it evaluates to the nonzero vector supported at the first.  Hence `ι` is finite, and
  `T` is a finite direct sum of simple modules, so `T.FG`.
* Each isotypic component is finitely generated and there are finitely many, so
  `Ring.socle A = sSup (isotypicComponents A A)` is finitely generated.

No published source is known; the proof is this project's own. -/

/-! ## Coordinate matrix units on a free `ι`-indexed module -/

section CoordinateMatrixUnits

variable {M : Type u} [AddCommGroup M] [Module A M] {ι : Type u}

/-- The rank-one matrix unit `E_{p,q} : f ↦ single p (f q)` on `ι →₀ M`. -/
noncomputable def finsuppMatrixUnit (p q : ι) : (ι →₀ M) →ₗ[A] (ι →₀ M) :=
  (Finsupp.lsingle p : M →ₗ[A] (ι →₀ M)).comp (FunLike.evalLinearMap A (ι →₀ M) q : (ι →₀ M) →ₗ[A] M)

@[simp] lemma finsuppMatrixUnit_apply (p q : ι) (f : ι →₀ M) :
    finsuppMatrixUnit (A := A) (M := M) p q f = Finsupp.single p (f q) := rfl

lemma finsuppMatrixUnit_mul [DecidableEq ι] (p q k l : ι) :
    finsuppMatrixUnit (A := A) (M := M) p q * finsuppMatrixUnit k l =
      if q = k then finsuppMatrixUnit p l else 0 := by
  ext f
  by_cases h : q = k
  · subst h
    simp [finsuppMatrixUnit_apply]
  · simp [finsuppMatrixUnit_apply, h, Finsupp.single_apply]

lemma range_finsuppMatrixUnit (p q : ι) :
    LinearMap.range (finsuppMatrixUnit (A := A) (M := M) p q) =
      LinearMap.range (Finsupp.lsingle p : M →ₗ[A] (ι →₀ M)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x q, by simp [finsuppMatrixUnit_apply]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨Finsupp.single q s, ?_⟩
    simp [finsuppMatrixUnit_apply]

lemma isSimpleModule_range_lsingle (hM : IsSimpleModule A M) (p : ι) :
    IsSimpleModule A (LinearMap.range (Finsupp.lsingle p : M →ₗ[A] (ι →₀ M))) := by
  have hinj : Function.Injective (Finsupp.lsingle p : M →ₗ[A] (ι →₀ M)) :=
    fun x y h => Finsupp.single_injective p h
  let e := LinearEquiv.ofInjective (Finsupp.lsingle p : M →ₗ[A] (ι →₀ M)) hinj
  let : IsSimpleModule A M := hM
  exact IsSimpleModule.congr e.symm

/-- Conjugate the rank-one matrix units on `ι →₀ M` to a module `T` equipped with an
isomorphism `T ≃ₗ (ι →₀ M)`. -/
noncomputable def coordMap {T : Type u} [AddCommGroup T] [Module A T]
    (e : T ≃ₗ[A] (ι →₀ M)) (p q : ι) : Module.End A T :=
  e.symm.toLinearMap.comp ((finsuppMatrixUnit (A := A) (M := M) p q).comp e.toLinearMap)

@[simp] lemma coordMap_apply {T : Type u} [AddCommGroup T] [Module A T]
    (e : T ≃ₗ[A] (ι →₀ M)) (p q : ι) (x : T) :
    coordMap e p q x = e.symm (Finsupp.single p ((e x) q)) := rfl

lemma coordMap_mul [DecidableEq ι] {T : Type u} [AddCommGroup T] [Module A T]
    (e : T ≃ₗ[A] (ι →₀ M)) (p q k l : ι) :
    coordMap e p q * coordMap e k l =
      if q = k then coordMap e p l else 0 := by
  ext x
  rw [mul_apply_eq_comp]
  by_cases h : q = k
  · rw [h]
    simp [coordMap_apply]
  · simp [coordMap_apply, h]

lemma range_coordMap {T : Type u} [AddCommGroup T] [Module A T]
    (e : T ≃ₗ[A] (ι →₀ M)) (p q : ι) :
    LinearMap.range (coordMap e p q) =
      Submodule.map e.symm.toLinearMap
        (LinearMap.range (finsuppMatrixUnit (A := A) (M := M) p q)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨finsuppMatrixUnit p q (e x), ⟨e x, rfl⟩, by simp [coordMap_apply]⟩
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    exact ⟨e.symm w, by simp [coordMap_apply]⟩

lemma isSimpleModule_range_coordMap {T : Type u} [AddCommGroup T] [Module A T]
    (e : T ≃ₗ[A] (ι →₀ M)) (hM : IsSimpleModule A M) (p q : ι) :
    IsSimpleModule A (LinearMap.range (coordMap e p q)) := by
  rw [range_coordMap, range_finsuppMatrixUnit]
  have hsimple := isSimpleModule_range_lsingle (A := A) (M := M) hM p
  let f := e.symm.submoduleMap (LinearMap.range (Finsupp.lsingle p : M →ₗ[A] (ι →₀ M)))
  exact IsSimpleModule.congr f.symm

end CoordinateMatrixUnits

/-! ## Multiplicity bound from PI -/

/-- Right multiplication on a two-sided ideal `T` of `A`, as a ring hom `Aᵐᵒᵖ → End_A(T)`. -/
noncomputable def rightMulLin (T : Ideal A) [T.IsTwoSided] (c : Aᵐᵒᵖ) : Module.End A T where
  toFun := fun x : T => ⟨(x : A) * c.unop, T.mul_mem_right c.unop x.property⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    simp [add_mul]
  map_smul' := by
    intro a x
    apply Subtype.ext
    simp [smul_eq_mul, mul_assoc]

noncomputable def rightMulHom (T : Ideal A) [T.IsTwoSided] :
    Aᵐᵒᵖ →+* Module.End A T where
  toFun := rightMulLin T
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [rightMulLin]
  map_mul' := by
    intro c d
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [rightMulLin, mul_apply_eq_comp, MulOpposite.unop_mul, mul_assoc]
  map_add' := by
    intro c d
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [rightMulLin, mul_add]
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [rightMulLin]

/-- The product of the superdiagonal coordinate maps acts on the last basis vector by
moving it to the first basis vector. -/
lemma coordMap_prod_apply {M : Type u} [AddCommGroup M] [Module A M] {T : Type u}
    [AddCommGroup T] [Module A T] {ι : Type u} (e : T ≃ₗ[A] (ι →₀ M)) (d : ℕ)
    (idx : Fin (d + 1) → ι) (s0 : M) :
    (List.ofFn fun j : Fin d =>
      coordMap e (idx j.castSucc) (idx j.succ)).prod
        (e.symm (Finsupp.single (idx (Fin.last d)) s0)) =
      e.symm (Finsupp.single (idx 0) s0) := by
  induction d with
  | zero =>
      simp
  | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        mul_apply_eq_comp]
      let idx' : Fin (n + 1) → ι := fun k => idx k.castSucc
      have hfirst : (List.ofFn fun i : Fin n =>
          (fun j : Fin (n + 1) => coordMap e (idx j.castSucc) (idx j.succ)) i.castSucc) =
          (List.ofFn fun i : Fin n =>
            coordMap e (idx' i.castSucc) (idx' i.succ)) := by
        apply congrArg List.ofFn
        funext i
        simp only [idx']
        rw [Fin.succ_castSucc]
      have hlast : coordMap e (idx (Fin.last n).castSucc) (idx (Fin.last n).succ)
          (e.symm (Finsupp.single (idx (Fin.last (n + 1))) s0)) =
          e.symm (Finsupp.single (idx' (Fin.last n)) s0) := by
        rw [coordMap_apply]
        have hs : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
        have hfl : idx' (Fin.last n) = idx (Fin.last n).castSucc := rfl
        rw [hs, hfl]
        simp
      rw [hfirst, hlast]
      exact ih idx'

/-- **PI multiplicity bound**: if `A` satisfies a polynomial identity and is
left simple-injective, then an isotypic component `T ≅ ι →₀ S` with `S` simple has finite
multiplicity `ι`. -/
theorem finite_of_P_51_of_simple (hsi : P_107.left A) (hpi : P_51 A)
    {T S : Ideal A} [T.IsTwoSided] (hS : IsSimpleModule A S)
    {ι : Type u} (e : T ≃ₗ[A] (ι →₀ S)) : Finite ι := by
  classical
  by_contra hfin
  let : Infinite ι := not_finite_iff_infinite.mp hfin
  let ρ := rightMulHom T
  let Rng := ρ.range
  have hpiR : P_51 Rng := P51.P_51_of_surjective ρ.rangeRestrict
    (RingHom.rangeRestrict_surjective ρ) (P_51.symmetric hpi)
  obtain ⟨d, coeff, hc1, hid⟩ := P51.Regev.exists_perm_identity hpiR
  let ν : ℕ → ι := Infinite.natEmbedding ι
  have hν : Function.Injective ν := (Infinite.natEmbedding ι).injective
  let idx : Fin (d + 1) → ι := fun j => ν j.val
  have hidx : Function.Injective idx := by
    intro j k h
    exact Fin.ext (hν h)
  let : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s0, hs0⟩ := exists_ne (0 : S)
  have hpre : ∀ j : Fin d, ∃ c : A, ρ (MulOpposite.op c) =
      coordMap e (idx j.castSucc) (idx j.succ) := by
    intro j
    let E := coordMap e (idx j.castSucc) (idx j.succ)
    let f : T →ₗ[A] A := T.subtype.comp E
    have hfsimple : IsSimpleModule A (LinearMap.range f) := by
      have hE := isSimpleModule_range_coordMap (A := A) (M := S) e hS
        (idx j.castSucc) (idx j.succ)
      rw [show f = T.subtype.comp E from rfl, LinearMap.range_comp]
      let eqv := Submodule.equivMapOfInjective T.subtype T.subtype_injective (LinearMap.range E)
      exact IsSimpleModule.congr eqv.symm
    obtain ⟨c, hc⟩ := (P_107_left_iff A).mp hsi T f hfsimple
    refine ⟨c, ?_⟩
    ext x
    have hcx := hc x x.property
    change (x : A) * c = (E x : A)
    have hcx' : (E x : A) = (x : A) * c := by simpa [f] using hcx
    exact hcx'.symm
  choose c hc using hpre
  let V : Fin d → Rng := fun j =>
    ⟨coordMap e (idx j.castSucc) (idx j.succ), ⟨MulOpposite.op (c j), hc j⟩⟩
  have hdesc : ∀ j k : Fin d, k < j → V j * V k = 0 := by
    intro j k hkj
    apply Subtype.ext
    change coordMap e (idx j.castSucc) (idx j.succ) *
        coordMap e (idx k.castSucc) (idx k.succ) = 0
    rw [coordMap_mul]
    have hne : j.succ ≠ k.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    have hneIdx : idx j.succ ≠ idx k.castSucc := fun h => hne (hidx h)
    simp [hneIdx]
  have hprod0 : (List.ofFn V).prod = 0 :=
    P51.prod_eq_zero_of_descent hc1 hid hdesc
  have hprod0' :
      (List.ofFn fun j : Fin d =>
        coordMap e (idx j.castSucc) (idx j.succ)).prod = 0 := by
    have hval := congrArg (fun x : Rng => (x : Module.End A T)) hprod0
    simpa [V, Function.comp_def] using hval
  let v0 : T := e.symm (Finsupp.single (idx (Fin.last d)) s0)
  have hv0 : v0 ≠ 0 := by
    intro h0
    have hsingle : Finsupp.single (idx (Fin.last d)) s0 = 0 := by
      have h := congrArg e h0
      simpa [v0] using h
    exact (Finsupp.single_ne_zero.mpr hs0) hsingle
  have heval : (List.ofFn fun j : Fin d =>
      coordMap e (idx j.castSucc) (idx j.succ)).prod v0 =
      e.symm (Finsupp.single (idx 0) s0) :=
    coordMap_prod_apply e d idx s0
  rw [hprod0'] at heval
  have hne : e.symm (Finsupp.single (idx 0) s0) ≠ 0 := by
    intro h0
    have h := congrArg e h0
    have hsingle : Finsupp.single (idx 0) s0 = 0 := by simpa using h
    exact (Finsupp.single_ne_zero.mpr hs0) hsingle
  change (0 : Module.End A T) v0 = e.symm (Finsupp.single (idx 0) s0) at heval
  exact hne (by simpa using heval.symm)

theorem isotypicComponent_fg (hsi : P_107.left A) (hpi : P_51 A)
    (c : isotypicComponents A A) : c.val.FG := by
  classical
  obtain ⟨S, hS, hcS⟩ := c.property
  let T : Ideal A := c.val
  have htwo : T.IsTwoSided :=
    isFullyInvariant_iff_isTwoSided.mp
      (Submodule.IsFullyInvariant.of_mem_isotypicComponents c.property)
  let : T.IsTwoSided := htwo
  have hIso : IsIsotypicOfType A T S := by
    change IsIsotypicOfType A c.val S
    rw [hcS]
    exact IsIsotypicOfType.isotypicComponent A A S
  obtain ⟨ι, ⟨e⟩⟩ := hIso.linearEquiv_finsupp
  have hι : Finite ι := finite_of_P_51_of_simple hsi hpi hS e
  have : Module.Finite A S :=
    Module.Finite.iff_fg.mpr (fg_of_isSimpleModule S hS)
  have : Module.Finite A (ι →₀ S) := Module.Finite.finsupp
  have : Module.Finite A T := Module.Finite.equiv e.symm
  exact Module.Finite.iff_fg.mp this

theorem fg_socle (hsi : P_107.left A) (hpi : P_51 A)
    (hfg : (Ring.socle Aᵐᵒᵖ).FG) : (Ring.socle A).FG := by
  classical
  have hfin := RightSIFgSocle.finite_isotypicComponents hsi hfg
  exact IsotypicSocle.fg_socle_of_finite_isotypic hfin
    fun c => isotypicComponent_fg hsi hpi c

end T102390
end DartLean

namespace DartLean

variable {R : Type u} [Ring R]

/-- **T_102390** (matching `T_102390/LOG.yaml`, side codes `0:51 ∧ 2:99 ∧ 3:107 ⟹ 3:99`):
*PI ∧ finitely generated left socle ∧ right simple-injective ⟹ finitely generated right
socle.* -/
@[dart_ring_theorem]
theorem T_102390 : P_51 R ∧ P_99.left R ∧ P_107.right R → P_99.right R := by
  rintro ⟨h51, h99, h107⟩
  have h99' : (Ring.socle (Rᵐᵒᵖ)ᵐᵒᵖ).FG := P_99.well_defined (RingEquiv.opOp R) h99
  have h51' : P_51 Rᵐᵒᵖ := P_51.symmetric h51
  exact T102390.fg_socle (A := Rᵐᵒᵖ) h107 h51' h99'

end DartLean
