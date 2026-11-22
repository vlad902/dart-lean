module

public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

/-! # Construction facts, the trivial extension `R ⋉ R` (C1–C3)

General facts about `T = R ⋉ R = TrivSqZeroExt R R`.

* `ConstructionFacts4.TSq.mem_jacobson_iff`: `J(T) = J(R) ⋉ R`.
* **C3** `P_48_trivSqZeroExt_iff`: `R ⋉ R` is I₀ iff `R` is.
* **C2** `P_87_left_of_trivSqZeroExt`, `P_87_right_of_trivSqZeroExt`: if `R ⋉ R` is left (right)
  coherent, so is `R`.
* **C1** `P_79_left_of_trivSqZeroExt`, `P_79_right_of_trivSqZeroExt`: if `R ⋉ R` is left (right)
  FPF, so is `R`.
-/

namespace DartLean

namespace ConstructionFacts4

universe u

open TrivSqZeroExt MulOpposite

/-- The trivial extension `R ⋉ R`. -/
abbrev TSq (R : Type u) [Ring R] := TrivSqZeroExt R R

namespace TSq

variable {R : Type u} [Ring R]

@[simp] theorem fst_mul' (x y : TSq R) : (x * y).fst = x.fst * y.fst := fst_mul x y

@[simp] theorem snd_mul' (x y : TSq R) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [snd_mul, smul_eq_mul, op_smul_eq_mul]

/-- The projection `R ⋉ R → R` as a ring hom. -/
def fstHom' : TSq R →+* R where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

@[simp] theorem fstHom'_apply (x : TSq R) : fstHom' x = x.fst := rfl

/-- An element with zero first coordinate squares to zero. -/
theorem mul_self_eq_zero_of_fst {x : TSq R} (hx : x.fst = 0) : x * x = 0 := by
  ext <;> simp [hx]

/-- **The Jacobson radical of `R ⋉ R`** is `J(R) ⋉ R`. -/
theorem mem_jacobson_iff {x : TSq R} : x ∈ Ring.jacobson (TSq R) ↔ x.fst ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h y
    have := isUnit_iff_isUnit_fst.mp (h (inl y))
    simpa using this
  · intro h y
    rw [isUnit_iff_isUnit_fst]
    simpa using h y.fst

/-- The ring anti-isomorphism `(R ⋉ R)ᵐᵒᵖ ≃+* Rᵐᵒᵖ ⋉ Rᵐᵒᵖ`. -/
def opEquiv : (TSq R)ᵐᵒᵖ ≃+* TSq Rᵐᵒᵖ where
  toFun x := inl (op x.unop.fst) + inr (op x.unop.snd)
  invFun y := op (inl y.fst.unop + inr y.snd.unop)
  left_inv x := by
    apply unop_injective
    ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [add_comm]
  map_add' x y := by ext <;> simp [add_add_add_comm]

end TSq

/-! ### C3: I₀ -/

section C3

variable {R : Type u} [Ring R]

open TSq

/-- Lifting an idempotent through `R ⋉ R → R`: if `a.fst` is idempotent then `3a² - 2a³` is an
idempotent with the same first coordinate. -/
theorem isIdempotentElem_lift {a : TSq R} (ha : IsIdempotentElem a.fst) :
    IsIdempotentElem (3 * a * a - 2 * a * a * a) ∧ (3 * a * a - 2 * a * a * a).fst = a.fst := by
  have hn : (a * a - a) * (a * a - a) = 0 :=
    mul_self_eq_zero_of_fst (by simp [ha.eq])
  constructor
  · change _ * _ = _
    have key : (3 * a * a - 2 * a * a * a) * (3 * a * a - 2 * a * a * a) -
        (3 * a * a - 2 * a * a * a) = (a * a - a) * (a * a - a) * (4 * a * a - 4 * a - 3) := by
      noncomm_ring
    rw [hn, zero_mul, sub_eq_zero] at key
    exact key
  · have h3 : (3 : TSq R).fst = 3 := rfl
    have h2 : (2 : TSq R).fst = 2 := rfl
    simp only [fst_sub, fst_mul', h3, h2]
    have : a.fst * a.fst = a.fst := ha.eq
    simp only [mul_assoc, this]
    noncomm_ring

/-- **C3.** `R ⋉ R` has the I₀ property (`P_48`) iff `R` does. -/
theorem P_48_trivSqZeroExt_iff : P_48 (TSq R) ↔ P_48 R := by
  constructor
  · intro h I hI
    obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hI
    obtain ⟨x, hxK, hxi, hx0⟩ := h (Ideal.comap fstHom' I) (fun hle =>
      haJ (by simpa using mem_jacobson_iff.mp (hle (show inl a ∈ Ideal.comap fstHom' I by
        simpa using haI))))
    refine ⟨x.fst, hxK, show _ * _ = _ by simpa using congrArg fst hxi.eq, fun h0 => hx0 ?_⟩
    have hxx : x * x = 0 := mul_self_eq_zero_of_fst h0
    rw [← hxi.eq, hxx]
  · intro h K hK
    obtain ⟨b, hbK, hbJ⟩ := Set.not_subset.mp hK
    let I : Ideal R :=
      { carrier := fst '' (K : Set (TSq R))
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, K.add_mem hx hy, fst_add x y⟩
        zero_mem' := ⟨0, K.zero_mem, fst_zero⟩
        smul_mem' := by
          rintro r _ ⟨x, hx, rfl⟩
          exact ⟨inl r * x, K.smul_mem (inl r) hx, by simp⟩ }
    obtain ⟨e, ⟨a, haK, rfl⟩, hei, he0⟩ := h I (fun hle => hbJ (mem_jacobson_iff.mpr
      (hle ⟨b, hbK, rfl⟩)))
    obtain ⟨hfi, hff⟩ := isIdempotentElem_lift hei
    refine ⟨3 * a * a - 2 * a * a * a, ?_, hfi, fun h0 => he0 (by rw [← hff, h0, fst_zero])⟩
    have : 3 * a * a - 2 * a * a * a = (3 * a - 2 * a * a) * a := by noncomm_ring
    rw [this]
    exact K.smul_mem _ haK

end C3

/-! ### C2: coherence descends from `R ⋉ R` to `R` -/

section C2

variable {R : Type u} [Ring R]

open TSq

/-- Coordinatewise first projection `(Fin n → R ⋉ R) → (Fin n → R)`. -/
def fstVec {n : ℕ} (v : Fin n → TSq R) : Fin n → R := fun k => (v k).fst

@[simp] theorem fstVec_inl {n : ℕ} (v : Fin n → R) : fstVec (fun k => (inl (v k) : TSq R)) = v :=
  rfl

@[simp] theorem fstVec_zero {n : ℕ} : fstVec (0 : Fin n → TSq R) = 0 := rfl

/-- **C2 (left).** If `R ⋉ R` is left coherent, so is `R`. For a f.g. left ideal `I = Σ R sₖ`,
the syzygies of `(inl sₖ)` over `R ⋉ R` are f.g., and their first coordinates generate the
syzygies of `(sₖ)` over `R` (a syzygy `v` of `(sₖ)` gives the syzygy `inl ∘ v`). -/
theorem P_87_left_of_trivSqZeroExt (h : P_87.left (TSq R)) : P_87.left R := by
  intro I hI
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  set L := Fintype.linearCombination (TSq R) (fun k => (inl (s k) : TSq R)) with hL
  set L0 := Fintype.linearCombination R s with hL0
  have hLapply : ∀ x, (L x).fst = L0 (fstVec x) := by
    intro x
    simp [hL, hL0, Fintype.linearCombination_apply, fstVec, fst_sum]
  -- `range L` is a f.g. left ideal, hence finitely presented
  have hrange : LinearMap.range L = Ideal.span (Set.range fun k => (inl (s k) : TSq R)) := by
    rw [hL, Fintype.range_linearCombination]
  have hKfg : (LinearMap.range L).FG := by
    rw [hrange]; exact Submodule.fg_span (Set.finite_range _)
  have hfp : Module.FinitePresentation (TSq R) (LinearMap.range L) := h _ hKfg
  have := hfp
  have hkerfg : (LinearMap.ker L).FG := by
    have := Module.FinitePresentation.fg_ker (R := TSq R) (M := Fin n → TSq R)
      (N := LinearMap.range L) L.rangeRestrict L.surjective_rangeRestrict
    rwa [LinearMap.ker_rangeRestrict] at this
  obtain ⟨G, hG⟩ := hkerfg
  -- the syzygies of `s` are spanned by the first coordinates of `G`
  have hker0 : LinearMap.ker L0 = Submodule.span R (fstVec '' (G : Set (Fin n → TSq R))) := by
    apply le_antisymm
    · intro v hv
      have hmem : (fun k => (inl (v k) : TSq R)) ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker]
        ext
        · rw [hLapply, fstVec_inl]
          simpa using hv
        · simp [hL, Fintype.linearCombination_apply, snd_sum]
      rw [← hG] at hmem
      have key : ∀ x ∈ Submodule.span (TSq R) (G : Set (Fin n → TSq R)),
          fstVec x ∈ Submodule.span R (fstVec '' (G : Set (Fin n → TSq R))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => rw [fstVec_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy =>
          have : fstVec (x + y) = fstVec x + fstVec y := by ext; simp [fstVec]
          rw [this]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx =>
          have : fstVec (a • x) = a.fst • fstVec x := by ext; simp [fstVec]
          rw [this]; exact Submodule.smul_mem _ _ hx
      simpa using key _ hmem
    · rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have : g ∈ LinearMap.ker L := hG ▸ Submodule.subset_span hg
      rw [LinearMap.mem_ker] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hLapply, this, fst_zero]
  have hker0fg : (LinearMap.ker L0).FG := by
    rw [hker0]; exact Submodule.fg_span (G.finite_toSet.image _)
  have hfp0 : Module.FinitePresentation R (LinearMap.range L0) :=
    Module.finitePresentation_of_free_of_surjective L0.rangeRestrict L0.surjective_rangeRestrict
      (by rwa [LinearMap.ker_rangeRestrict])
  have hI' : LinearMap.range L0 = I := by rw [hL0, Fintype.range_linearCombination, hs]
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofEq _ _ hI')

/-- **C2 (right).** If `R ⋉ R` is right coherent, so is `R`. -/
theorem P_87_right_of_trivSqZeroExt (h : P_87.right (TSq R)) : P_87.right R :=
  P_87_left_of_trivSqZeroExt (R := Rᵐᵒᵖ) (P_87.well_defined opEquiv h)

end C2

/-! ### C1: FPF descends from `R ⋉ R` to `R` -/

section C1

variable {R : Type u} [Ring R]

open TSq

/-- `M ⊕ M`, to be made into an `R ⋉ R`-module by `(a, m)·(x, y) = (a x, a y + m x)`
(this is `(R ⋉ R) ⊗_R M`). -/
def Dbl (M : Type u) : Type u := M × M

namespace Dbl

variable {M : Type u}

/-- The two coordinates. -/
def mk (x y : M) : Dbl M := (x, y)

/-- First coordinate. -/
def p1 (v : Dbl M) : M := Prod.fst (α := M) (β := M) v

/-- Second coordinate. -/
def p2 (v : Dbl M) : M := Prod.snd (α := M) (β := M) v

@[simp] theorem p1_mk (x y : M) : p1 (mk x y) = x := rfl
@[simp] theorem p2_mk (x y : M) : p2 (mk x y) = y := rfl

@[ext] theorem ext {v w : Dbl M} (h1 : p1 v = p1 w) (h2 : p2 v = p2 w) : v = w :=
  Prod.ext h1 h2

variable [AddCommGroup M] [Module R M]

instance : AddCommGroup (Dbl M) := inferInstanceAs (AddCommGroup (M × M))

@[simp] theorem p1_add (v w : Dbl M) : p1 (v + w) = p1 v + p1 w := rfl
@[simp] theorem p2_add (v w : Dbl M) : p2 (v + w) = p2 v + p2 w := rfl
@[simp] theorem p1_zero : p1 (0 : Dbl M) = 0 := rfl
@[simp] theorem p2_zero : p2 (0 : Dbl M) = 0 := rfl

instance : SMul (TSq R) (Dbl M) where
  smul t v := mk (t.fst • p1 v) (t.fst • p2 v + t.snd • p1 v)

@[simp] theorem p1_smul (t : TSq R) (v : Dbl M) : p1 (t • v) = t.fst • p1 v := rfl
@[simp] theorem p2_smul (t : TSq R) (v : Dbl M) :
    p2 (t • v) = t.fst • p2 v + t.snd • p1 v := rfl

instance : Module (TSq R) (Dbl M) where
  one_smul v := by ext <;> simp
  mul_smul s t v := by
    ext
    · simp [mul_smul]
    · simp [mul_smul, add_smul, smul_add]; abel
  smul_zero t := by ext <;> simp
  smul_add t v w := by ext <;> simp [smul_add]; abel
  add_smul s t v := by ext <;> simp [add_smul]; abel
  zero_smul v := by ext <;> simp

end Dbl

open Dbl in
/-- **C1 (left).** If `R ⋉ R` is left FPF, so is `R`. A f.g. faithful `R`-module `M` gives the
f.g. faithful `R ⋉ R`-module `M ⊕ M`; a surjection `(M ⊕ M)ⁿ → R ⋉ R` restricted to the first
copies and followed by `fst` is a surjection `Mⁿ → R`. -/
theorem P_79_left_of_trivSqZeroExt (h : P_79.left (TSq R)) : P_79.left R := by
  intro M _ _ hfin hfaith
  -- finiteness
  obtain ⟨n0, p, hp⟩ := Module.Finite.exists_fin' R M
  let q : (Fin n0 → TSq R) →ₗ[TSq R] Dbl M :=
    { toFun := fun v => mk (p (fun k => (v k).fst)) (p (fun k => (v k).snd))
      map_add' := fun v w => by
        ext
        · simp only [p1_mk, p1_add]; rw [← map_add]; rfl
        · simp only [p2_mk, p2_add]; rw [← map_add]; rfl
      map_smul' := fun t v => by
        ext
        · simp only [p1_mk, p1_smul, RingHom.id_apply]; rw [← map_smul]; rfl
        · simp only [p2_mk, p2_smul, p1_mk, RingHom.id_apply]
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1 }
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨a, ha⟩ := hp (p1 v)
    obtain ⟨b, hb⟩ := hp (p2 v)
    refine ⟨fun k => inl (a k) + inr (b k), ?_⟩
    ext
    · change p (fun k => (inl (a k) + inr (b k) : TSq R).fst) = p1 v
      simpa using ha
    · change p (fun k => (inl (a k) + inr (b k) : TSq R).snd) = p2 v
      simpa using hb
  have hfinT : Module.Finite (TSq R) (Dbl M) := Module.Finite.of_surjective q hq
  have hfaithT : FaithfulSMul (TSq R) (Dbl M) := ⟨fun {t₁ t₂} ht => by
    have h1 : ∀ m : M, t₁.fst • m = t₂.fst • m := fun m => by
      simpa using congrArg p1 (ht (mk m 0))
    have h2 : ∀ m : M, t₁.snd • m = t₂.snd • m := fun m => by
      simpa using congrArg p2 (ht (mk m 0))
    exact TrivSqZeroExt.ext (hfaith.eq_of_smul_eq_smul h1) (hfaith.eq_of_smul_eq_smul h2)⟩
  obtain ⟨n, F, hF⟩ := h (Dbl M) hfinT hfaithT
  let g : (Fin n → M) →ₗ[R] R :=
    { toFun := fun x => (F (fun k => mk (x k) 0)).fst
      map_add' := fun x y => by
        rw [← fst_add, ← map_add]; congr 2; ext k <;> simp
      map_smul' := fun r x => by
        have : (fun k => mk ((r • x) k) (0 : M)) = (inl r : TSq R) • fun k => mk (x k) 0 := by
          ext k <;> simp
        rw [this, map_smul, smul_eq_mul, fst_mul', fst_inl, RingHom.id_apply, smul_eq_mul] }
  refine ⟨n, g, fun r => ?_⟩
  obtain ⟨w, hw⟩ := hF (inl r)
  refine ⟨fun k => p1 (w k), ?_⟩
  have hsplit : w = (fun k => mk (p1 (w k)) 0) + (inr 1 : TSq R) • fun k => mk (p2 (w k)) 0 := by
    ext k <;> simp
  have := congrArg fst hw
  rw [hsplit, map_add, map_smul, smul_eq_mul, fst_add, fst_mul', fst_inr, zero_mul, add_zero,
    fst_inl] at this
  exact this

/-- **C1 (right).** If `R ⋉ R` is right FPF, so is `R`. -/
theorem P_79_right_of_trivSqZeroExt (h : P_79.right (TSq R)) : P_79.right R :=
  P_79_left_of_trivSqZeroExt (R := Rᵐᵒᵖ) (P_79.well_defined opEquiv h)

end C1

end ConstructionFacts4

end DartLean
