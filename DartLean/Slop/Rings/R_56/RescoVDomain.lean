module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public noncomputable section

/-! # Resco: `D ⊗_k k(x)` is a V-domain with a unique simple module (the "if" direction)

R. Resco, *Division rings and V-domains*, Proc. Amer. Math. Soc. **99** (1987) 427–431,
**Theorem** ((ii) ⟹ (i)) and the **Lemma** before it.

Let `D` be a division algebra over a field `k` and `T = D ⊗_k k(x)`.  A square matrix `α` over `D`
is **totally transcendental** over `k` (Cohn) if `f(α)` is invertible for every nonzero
`f ∈ k[x]`; `D` has the **conjugacy property** if any two totally transcendental matrices of the
same size are conjugate.  Resco: if `T` is not a division ring and `D` has the conjugacy property,
then every simple (right) `T`-module is injective, and any two simple `T`-modules are isomorphic.

## Abstract setting

The argument only uses the following features of a ring `A` (for Resco's right `T`-modules take
`A = Tᵐᵒᵖ`, `E = Dᵐᵒᵖ`, see `DartLean/Slop/Rings/R_56/RescoTensor.lean`), packaged as `RescoData`:

* `E` a division ring acting on `A` on the left (`[Module E A] [IsScalarTower E A A]`), so every
  `A`-module is an `E`-vector space (`ιE e = e • 1`);
* a central element `x ∈ A`, with `k` central as well;
* `q(x)` is a unit for every nonzero `q ∈ k[x]`;
* every `a ∈ A` becomes a polynomial `p(x)`, `p ∈ E[x]`, after multiplying by some such `q(x)`.

Proof (Resco).
* **Lemma** (`finite_quotient`): for a nonzero left ideal `J`, `A ⧸ J` is finite-dimensional over
  `E`: `J` contains a monic `p(x)`, so the classes of `1, x, …, x^{d-1}` span an `E`-subspace `V`
  stable under `x`; the injective `E`-linear endomorphisms `q(x)` of `V` are then onto, so `V` is
  stable under `q(x)⁻¹`, hence under all of `A`.  In particular simple modules are
  finite-dimensional over `E` (`A` is not simple as a left module over itself).
* A finite-dimensional module `M` is, after a choice of basis, `(Eⁿ, φ)` with `φ` the (totally
  transcendental) action of `x`; the conjugacy property makes any two such modules of the same
  `E`-dimension isomorphic (`nonempty_linearEquiv_of_finrank_eq`: an `E`-linear map commuting with
  `x` is `A`-linear).
* Hence, for simple `M`, `N` of dimensions `m`, `n`: `Mⁿ ≅ Nᵐ`, so `M ≅ N`
  (`nonempty_linearEquiv_of_isSimpleModule`), and every finite-dimensional module `L` has
  `Lᵐ ≅ Mˡ` semisimple, so `L` is semisimple (`isSemisimpleModule_of_finite`).
* **Injectivity** (`baer_of_isSimpleModule`): given a left ideal `I` and `g : I → M`, the pushout
  `P = (M ⊕ A)/{(g i, -i)}` is an extension of `A ⧸ I` by `M`, finite-dimensional, hence
  semisimple, so `M` is a direct summand of `P`; the projection extends `g`.  (Resco uses the
  injective hull instead.)
-/

namespace DartLean

open Polynomial

section Defs

variable (k : Type*) {B : Type*} [Field k] [Ring B] [Algebra k B]

/-- **Totally transcendental** (Cohn; Resco Definition 1): `f(b)` is a unit for every nonzero
`f ∈ k[x]`. -/
def IsTotallyTranscendental (b : B) : Prop :=
  ∀ q : k[X], q ≠ 0 → IsUnit (aeval b q)

theorem IsTotallyTranscendental.map {B' : Type*} [Ring B'] [Algebra k B'] (σ : B ≃ₐ[k] B')
    {b : B} (hb : IsTotallyTranscendental k b) : IsTotallyTranscendental k (σ b) := by
  intro q hq
  rw [aeval_algEquiv, AlgHom.comp_apply]
  exact (hb q hq).map _

variable (D : Type*) [DivisionRing D] [Algebra k D]

/-- **The conjugacy property** (Resco Definition 2): any two totally transcendental `n × n`
matrices over `D` are conjugate.  (Resco assumes `k` is the centre of `D`; here `k` is any field
with `D` a `k`-algebra.) -/
def HasConjugacyProperty : Prop :=
  ∀ (n : ℕ) (α β : Matrix (Fin n) (Fin n) D), IsTotallyTranscendental k α →
    IsTotallyTranscendental k β → ∃ γ : Matrix (Fin n) (Fin n) D, IsUnit γ ∧ γ * α = β * γ

/-- The conjugacy property phrased for `D`-linear endomorphisms of the left `D`-module `Dⁿ`. -/
def HasEndConjugacy : Prop :=
  ∀ (n : ℕ) (φ ψ : Module.End D (Fin n → D)), IsTotallyTranscendental k φ →
    IsTotallyTranscendental k ψ →
      ∃ g : (Fin n → D) ≃ₗ[D] (Fin n → D), g.toLinearMap ∘ₗ φ = ψ ∘ₗ g.toLinearMap

end Defs

theorem finrank_fin_pi {E M : Type*} [DivisionRing E] [AddCommGroup M] [Module E M]
    [Module.Finite E M] (n : ℕ) : Module.finrank E (Fin n → M) = n * Module.finrank E M := by
  rw [Module.finrank_pi_fintype]
  simp

section Abstract

variable {k E A : Type*} [Field k] [DivisionRing E] [Algebra k E] [Ring A] [Module E A]
  [IsScalarTower E A A]

variable (A) in
/-- `E → A`, `e ↦ e • 1`. -/
def ιE : E →+* A where
  toFun e := e • (1 : A)
  map_one' := one_smul _ _
  map_mul' e e' := by rw [smul_mul_assoc, one_mul, mul_smul]
  map_zero' := zero_smul _ _
  map_add' e e' := add_smul _ _ _

theorem ιE_apply (e : E) : ιE A e = e • (1 : A) := rfl

theorem smul_eq_ιE_smul {M : Type*} [AddCommGroup M] [Module A M] [Module E M]
    [IsScalarTower E A M] (e : E) (m : M) : e • m = ιE A e • m := by
  rw [ιE_apply, smul_assoc, one_smul]

/-- `p ↦ p(x)` for `x` central. -/
def px (x : A) (hx : ∀ a : A, x * a = a * x) : E[X] →+* A :=
  eval₂RingHom' (ιE A) x fun _ => (hx _).symm

theorem px_monomial (x : A) (hx : ∀ a : A, x * a = a * x) (n : ℕ) (e : E) :
    px x hx (monomial n e) = ιE A e * x ^ n := eval₂_monomial _ _

theorem px_X (x : A) (hx : ∀ a : A, x * a = a * x) : px x hx (X : E[X]) = x := eval₂_X _ _

theorem px_C (x : A) (hx : ∀ a : A, x * a = a * x) (e : E) : px x hx (C e) = ιE A e :=
  eval₂_C _ _

/-- Left multiplication by an element commuting with `E`, as an `E`-linear map. -/
def lmulE {M : Type*} [AddCommGroup M] [Module A M] [Module E M] [IsScalarTower E A M] (a : A)
    (ha : ∀ e : E, a * ιE A e = ιE A e * a) : M →ₗ[E] M where
  toFun m := a • m
  map_add' := smul_add a
  map_smul' e m := by
    rw [RingHom.id_apply, smul_eq_ιE_smul (A := A) e m, smul_eq_ιE_smul (A := A) e (a • m), smul_smul,
      smul_smul, ha]

theorem lmulE_apply {M : Type*} [AddCommGroup M] [Module A M] [Module E M] [IsScalarTower E A M]
    (a : A) (ha : ∀ e : E, a * ιE A e = ιE A e * a) (m : M) : lmulE (M := M) a ha m = a • m := rfl

/-- Restricting scalars along `ιE` makes any `A`-module an `E`-module compatibly. -/
theorem isScalarTower_compHom (M : Type*) [AddCommGroup M] [Module A M] :
    letI : Module E M := Module.compHom M (ιE A)
    IsScalarTower E A M := by
  let : Module E M := Module.compHom M (ιE A)
  exact ⟨fun e a m => by
    change (e • a) • m = ιE A e • a • m
    rw [← mul_smul, ιE_apply, smul_mul_assoc, one_mul]⟩

variable (k E) in
/-- The data of Resco's argument, for `A` (read `Tᵐᵒᵖ`, `T = D ⊗_k k(x)`, `E = Dᵐᵒᵖ`). -/
structure RescoData (x : A) : Prop where
  comm : ∀ a : A, x * a = a * x
  central : ∀ (c : k) (a : A), ιE A (algebraMap k E c) * a = a * ιE A (algebraMap k E c)
  isUnit : ∀ q : k[X], q ≠ 0 → IsUnit (px x comm (q.map (algebraMap k E)))
  gen : ∀ a : A, ∃ q : k[X], q ≠ 0 ∧ ∃ p : E[X], a * px x comm (q.map (algebraMap k E)) = px x comm p

namespace RescoData

variable {x : A} (h : RescoData k E x)
include h

/-- `q(x)` for `q ∈ k[x]`. -/
def qx (q : k[X]) : A := px x h.comm (q.map (algebraMap k E))

theorem qx_central (q : k[X]) (a : A) : h.qx q * a = a * h.qx q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [qx, Polynomial.map_add, map_add, add_mul, mul_add] at *; rw [hp, hq]
  | monomial n c =>
    simp only [qx, Polynomial.map_monomial, px_monomial]
    rw [mul_assoc, ((Commute.pow_left (h.comm a).symm.symm n) : _), ← mul_assoc,
      h.central c a, mul_assoc]

theorem qx_add (p q : k[X]) : h.qx (p + q) = h.qx p + h.qx q := by
  simp [qx, Polynomial.map_add]

theorem qx_mul_X (q : k[X]) : h.qx (q * X) = h.qx q * x := by
  simp [qx, Polynomial.map_mul, px_X]

theorem qx_C (c : k) : h.qx (C c) = ιE A (algebraMap k E c) := by
  simp [qx, px_C]

theorem comm_ιE (e : E) : x * ιE A e = ιE A e * x := h.comm _

section Module

variable {M : Type*} [AddCommGroup M] [Module A M] [Module E M] [IsScalarTower E A M]

/-- The action of `x`, as an `E`-linear map. -/
def xEnd : Module.End E M := lmulE (E := E) x h.comm_ιE

theorem xEnd_apply (m : M) : h.xEnd m = x • m := rfl

theorem qx_comm_ιE (q : k[X]) (e : E) : h.qx q * ιE A e = ιE A e * h.qx q := h.qx_central q _

/-- An `E`-linear map commuting with `x` is `A`-linear. -/
theorem map_smul_of_comm_x {N : Type*} [AddCommGroup N] [Module A N] [Module E N]
    [IsScalarTower E A N] (G : M →ₗ[E] N) (hG : ∀ m, G (x • m) = x • G m) (a : A) (m : M) :
    G (a • m) = a • G m := by
  have hpow : ∀ (n : ℕ) (m : M), G (x ^ n • m) = x ^ n • G m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro m; rw [pow_succ', mul_smul, mul_smul, hG, ih]
  have hp : ∀ (p : E[X]) (m : M), G (px x h.comm p • m) = px x h.comm p • G m := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro m; rw [map_add, add_smul, add_smul, map_add, hp, hq]
    | monomial n e =>
      intro m
      rw [px_monomial, mul_smul, mul_smul, ← smul_eq_ιE_smul, ← smul_eq_ιE_smul, map_smul, hpow]
  obtain ⟨q, hq, p, hap⟩ := h.gen a
  obtain ⟨u, hu⟩ := h.isUnit q hq
  have hc : (u : A) * a = a * u := by rw [hu]; exact h.qx_central q a
  have key : (u : A) • G (a • m) = (u : A) • (a • G m) := by
    calc (u : A) • G (a • m) = G (((u : A) * a) • m) := by rw [hu, ← hp, mul_smul]
      _ = G (px x h.comm p • m) := by rw [hc, hu, hap]
      _ = (a * u) • G m := by rw [hp, hu, hap]
      _ = (u : A) • (a • G m) := by rw [← hc, mul_smul]
  have := congrArg (fun y => ((u⁻¹ : Aˣ) : A) • y) key
  simpa [smul_smul] using this

/-- **Resco's Lemma** (finite-length part): for a nonzero left ideal `J`, `A ⧸ J` is
finite-dimensional over `E`. -/
theorem finite_quotient {J : Ideal A} (hJ : J ≠ ⊥) : Module.Finite E (A ⧸ J) := by
  classical
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨q, hq, p, hap⟩ := h.gen a
  have hpJ : px x h.comm p ∈ J := by
    rw [← hap]
    change a * h.qx q ∈ J
    rw [← h.qx_central]
    exact J.mul_mem_left _ haJ
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hap
    obtain ⟨u, hu⟩ := h.isUnit q hq
    rw [← hu] at hap
    apply ha0
    simpa using congrArg (· * ((u⁻¹ : Aˣ) : A)) hap
  set c := p.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  set p' := C c⁻¹ * p with hp'
  have hmon : p'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc)
  have hp'J : px x h.comm p' ∈ J := by rw [hp', map_mul]; exact J.mul_mem_left _ hpJ
  set d := p'.natDegree
  let V : Submodule E (A ⧸ J) := Submodule.span E (Set.range fun i : Fin d => J.mkQ (x ^ (i : ℕ)))
  have hexp : px x h.comm p' = x ^ d + ∑ i ∈ Finset.range d, ιE A (p'.coeff i) * x ^ i := by
    conv_lhs => rw [hmon.as_sum]
    simp [map_add, map_sum, map_mul, map_pow, px_X, px_C]
    rfl
  have hpow : ∀ j, J.mkQ (x ^ j) ∈ V := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < d
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · push Not at hj
        have hterm : ∀ i, x ^ (j - d) * (ιE A (p'.coeff i) * x ^ i) =
            ιE A (p'.coeff i) * x ^ (j - d + i) := by
          intro i
          rw [← mul_assoc, (Commute.pow_left (h.comm_ιE (p'.coeff i)) _).eq, mul_assoc, ← pow_add]
        have heq : x ^ j = x ^ (j - d) * px x h.comm p' -
            ∑ i ∈ Finset.range d, ιE A (p'.coeff i) * x ^ (j - d + i) := by
          rw [hexp, mul_add, Finset.mul_sum, ← pow_add, Nat.sub_add_cancel hj]
          simp only [hterm]
          rw [add_sub_cancel_right]
        rw [heq, map_sub, map_sum, show J.mkQ (x ^ (j - d) * px x h.comm p') = 0 from
          (Submodule.Quotient.mk_eq_zero J).mpr (J.mul_mem_left _ hp'J), zero_sub]
        refine V.neg_mem (V.sum_mem fun i hi => ?_)
        rw [← smul_eq_mul, map_smul, ← smul_eq_ιE_smul]
        exact V.smul_mem _ (ih _ (by have := Finset.mem_range.mp hi; omega))
  have hx : ∀ v ∈ V, x • v ∈ V := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [← map_smul, smul_eq_mul, ← pow_succ']
      exact hpow _
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact V.add_mem hy hz
    | smul e y _ hy => rw [← h.xEnd_apply, map_smul, h.xEnd_apply]; exact V.smul_mem e hy
  have hpx : ∀ (p : E[X]) (v : A ⧸ J), v ∈ V → px x h.comm p • v ∈ V := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro v hv; rw [map_add, add_smul]; exact V.add_mem (hp v hv) (hq v hv)
    | monomial n e =>
      intro v hv
      rw [px_monomial, mul_smul, ← smul_eq_ιE_smul]
      refine V.smul_mem e ?_
      induction n with
      | zero => simpa using hv
      | succ n ih => rw [pow_succ', mul_smul]; exact hx _ ih
  have hfin : Module.Finite E V := Module.Finite.span_of_finite E (Set.finite_range _)
  have hinv : ∀ q : k[X], q ≠ 0 → ∀ v ∈ V, ∃ w ∈ V, h.qx q • w = v := by
    intro q hq v hv
    obtain ⟨u, hu⟩ := h.isUnit q hq
    have hu' : h.qx q = u := hu.symm
    let f : V →ₗ[E] V :=
      (lmulE (E := E) (h.qx q) (h.qx_comm_ιE q)).restrict (fun w hw => hpx _ w hw)
    have hinj : Function.Injective f := by
      intro w w' hww'
      have h1 : h.qx q • (w : A ⧸ J) = h.qx q • (w' : A ⧸ J) := congrArg Subtype.val hww'
      rw [hu'] at h1
      have h2 := congrArg (((u⁻¹ : Aˣ) : A) • ·) h1
      simp only [smul_smul, Units.inv_mul, one_smul] at h2
      exact Subtype.ext h2
    obtain ⟨w, hw⟩ := IsArtinian.surjective_of_injective_endomorphism f hinj ⟨v, hv⟩
    exact ⟨w, w.property, congrArg Subtype.val hw⟩
  have hall : ∀ (b : A) (v : A ⧸ J), v ∈ V → b • v ∈ V := by
    intro b v hv
    obtain ⟨q, hq, p, hbp⟩ := h.gen b
    obtain ⟨w, hw, hqw⟩ := hinv q hq v hv
    rw [← hqw, smul_smul]
    change (b * h.qx q) • w ∈ V
    rw [show b * h.qx q = px x h.comm p from hbp]
    exact hpx p w hw
  have htop : V = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨b, rfl⟩ := J.mkQ_surjective y
    have hb : J.mkQ b = b • J.mkQ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hb]
    exact hall b _ (by simpa using hpow 0)
  rw [Module.finite_def, ← htop]
  exact Submodule.fg_span (Set.finite_range _)

/-- Simple `A`-modules are finite-dimensional over `E` (Resco's Lemma), when `A` is not a
division ring. -/
theorem finite_of_isSimpleModule (hA : ¬ IsSimpleModule A A) [IsSimpleModule A M] :
    Module.Finite E M := by
  obtain ⟨I, _, ⟨σ⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A M)
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    exact hA (IsSimpleModule.congr ((Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans σ.symm))
  have := h.finite_quotient hI0
  exact Module.Finite.equiv (σ.symm.restrictScalars E)

omit [Module E M] [IsScalarTower E A M] in
theorem qx_smul_bijective (q : k[X]) (hq : q ≠ 0) :
    Function.Bijective (fun m : M => h.qx q • m) := by
  obtain ⟨u, hu⟩ := h.isUnit q hq
  have hu' : h.qx q = u := hu.symm
  rw [hu']
  exact MulAction.bijective u

/-- The action of `x` in the coordinates of a basis `b`. -/
def xCoord {n : ℕ} (b : Module.Basis (Fin n) E M) : Module.End E (Fin n → E) :=
  b.equivFun.toLinearMap ∘ₗ h.xEnd ∘ₗ b.equivFun.symm.toLinearMap

theorem xCoord_apply {n : ℕ} (b : Module.Basis (Fin n) E M) (m : M) :
    h.xCoord b (b.equivFun m) = b.equivFun (x • m) := by
  simp [xCoord, xEnd_apply]

theorem aeval_conj_xEnd {n : ℕ} (b : Module.Basis (Fin n) E M) (q : k[X]) (m : M) :
    aeval (h.xCoord b) q (b.equivFun m) = b.equivFun (h.qx q • m) := by
  induction q using Polynomial.induction_on generalizing m with
  | C c =>
    rw [aeval_C, h.qx_C, Module.algebraMap_end_apply, ← smul_eq_ιE_smul, map_smul, algebraMap_smul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, h.qx_add, add_smul, map_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, mul_apply_eq_comp, aeval_X, h.xCoord_apply, ih,
      h.qx_mul_X,
      mul_smul]

theorem isTT_conj_xEnd {n : ℕ} (b : Module.Basis (Fin n) E M) :
    IsTotallyTranscendental k (h.xCoord b) := by
  intro q hq
  rw [Module.End.isUnit_iff]
  have heq : ⇑(aeval (h.xCoord b) q) =
      b.equivFun ∘ (fun m : M => h.qx q • m) ∘ b.equivFun.symm := by
    funext v
    have := h.aeval_conj_xEnd b q (b.equivFun.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  rw [heq]
  exact b.equivFun.bijective.comp ((h.qx_smul_bijective q hq).comp b.equivFun.symm.bijective)

/-- **Conjugacy ⟹ finite-dimensional modules of the same `E`-dimension are isomorphic.** -/
theorem nonempty_linearEquiv_of_finrank_eq (hconj : HasEndConjugacy k E) {N : Type*}
    [AddCommGroup N] [Module A N] [Module E N] [IsScalarTower E A N] [Module.Finite E M]
    [Module.Finite E N] (hMN : Module.finrank E M = Module.finrank E N) :
    Nonempty (M ≃ₗ[A] N) := by
  set n := Module.finrank E M
  let bM : Module.Basis (Fin n) E M := Module.finBasis E M
  let bN : Module.Basis (Fin n) E N := (Module.finBasis E N).reindex (finCongr hMN.symm)
  obtain ⟨g, hg⟩ := hconj n _ _ (h.isTT_conj_xEnd bM) (h.isTT_conj_xEnd bN)
  let G : M ≃ₗ[E] N := bM.equivFun.trans (g.trans bN.equivFun.symm)
  have hG : ∀ m, G (x • m) = x • G m := by
    intro m
    have := LinearMap.congr_fun hg (bM.equivFun m)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, xCoord_apply] at this
    simp only [G, LinearEquiv.trans_apply, this]
    rw [← bN.equivFun.apply_symm_apply (g (bM.equivFun m)), xCoord_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact ⟨{ G with map_smul' := fun a m => h.map_smul_of_comm_x G.toLinearMap hG a m }⟩

/-- **Uniqueness of the simple module.** -/
theorem nonempty_linearEquiv_of_isSimpleModule (hconj : HasEndConjugacy k E)
    (hA : ¬ IsSimpleModule A A) {N : Type*} [AddCommGroup N] [Module A N] [Module E N]
    [IsScalarTower E A N] [IsSimpleModule A M] [IsSimpleModule A N] : Nonempty (M ≃ₗ[A] N) := by
  have := h.finite_of_isSimpleModule (M := M) hA
  have := h.finite_of_isSimpleModule (M := N) hA
  have : Nontrivial M := IsSimpleModule.nontrivial A M
  have : Nontrivial N := IsSimpleModule.nontrivial A N
  set m := Module.finrank E M
  set n := Module.finrank E N
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨σ⟩ := h.nonempty_linearEquiv_of_finrank_eq hconj (M := Fin n → M) (N := Fin m → N)
    (by rw [finrank_fin_pi, finrank_fin_pi, mul_comm])
  obtain ⟨m0, hm0⟩ := exists_ne (0 : M)
  let i0 : Fin n := ⟨0, hn⟩
  have hv : σ (Pi.single i0 m0) ≠ 0 := by
    rw [ne_eq, LinearEquiv.map_eq_zero_iff]
    simpa using hm0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  let f : M →ₗ[A] N := LinearMap.proj j ∘ₗ σ.toLinearMap ∘ₗ LinearMap.single A (fun _ => M) i0
  have hf : f ≠ 0 := fun hf0 => hj (by simpa [f] using LinearMap.congr_fun hf0 m0)
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)⟩

/-- **Finite-dimensional modules are semisimple** (given one simple module `S`). -/
theorem isSemisimpleModule_of_finite (hconj : HasEndConjugacy k E) {S : Type*} [AddCommGroup S]
    [Module A S] [Module E S] [IsScalarTower E A S] [IsSimpleModule A S] [Module.Finite E S]
    [Module.Finite E M] : IsSemisimpleModule A M := by
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  set s := Module.finrank E S
  set l := Module.finrank E M
  have hs : 0 < s := Module.finrank_pos
  obtain ⟨σ⟩ := h.nonempty_linearEquiv_of_finrank_eq hconj (M := Fin s → M) (N := Fin l → S)
    (by rw [finrank_fin_pi, finrank_fin_pi, mul_comm])
  exact IsSemisimpleModule.of_injective (σ.toLinearMap ∘ₗ LinearMap.single A (fun _ => M) ⟨0, hs⟩)
    (σ.injective.comp fun a b hab => by simpa using congrFun hab ⟨0, hs⟩)

/-- **Simple modules are injective** (Baer's criterion, via a pushout). -/
theorem baer_of_isSimpleModule (hconj : HasEndConjugacy k E) (hA : ¬ IsSimpleModule A A)
    [IsSimpleModule A M] : Module.Baer A M := by
  classical
  have hMfin := h.finite_of_isSimpleModule (M := M) hA
  intro I g
  by_cases hI : I = ⊥
  · subst hI
    refine ⟨0, fun y hy => ?_⟩
    rw [Submodule.mem_bot] at hy
    subst hy
    rw [show (⟨0, hy⟩ : (⊥ : Ideal A)) = 0 from rfl, map_zero, map_zero]
  let N : Submodule A (M × A) := LinearMap.range (g.prod (-I.subtype))
  let inl' : M →ₗ[A] (M × A) ⧸ N := N.mkQ ∘ₗ LinearMap.inl A M A
  let inr' : A →ₗ[A] (M × A) ⧸ N := N.mkQ ∘ₗ LinearMap.inr A M A
  have hkey : ∀ i : I, inr' i = inl' (g i) := by
    intro i
    simp only [inl', inr', LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨-i, by ext <;> simp⟩
  have hinj : Function.Injective inl' := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker] at hm
    simp only [inl', LinearMap.comp_apply, LinearMap.inl_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨i, hi⟩ := hm
    have hi0 : i = 0 := Subtype.ext (by simpa using congrArg Prod.snd hi)
    have := congrArg Prod.fst hi
    simp [hi0] at this
    simp [← this]
  let π : (M × A) ⧸ N →ₗ[A] A ⧸ I := N.liftQ (I.mkQ ∘ₗ LinearMap.snd A M A) (by
    rintro _ ⟨i, rfl⟩
    simp [Submodule.Quotient.mk_eq_zero])
  have hexact : LinearMap.range (inl'.restrictScalars E) =
      LinearMap.ker (π.restrictScalars E) := by
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      simp [π, inl']
    · intro hy
      obtain ⟨⟨m, a⟩, rfl⟩ := N.mkQ_surjective y
      have ha : a ∈ I := by
        simpa [π, Submodule.Quotient.mk_eq_zero] using hy
      refine ⟨m + g ⟨a, ha⟩, ?_⟩
      simp only [inl', LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.inl_apply,
        Submodule.mkQ_apply]
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨a, ha⟩, by ext <;> simp⟩
  have : Module.Finite E (A ⧸ I) := h.finite_quotient hI
  have : IsNoetherian E ((M × A) ⧸ N) :=
    isNoetherian_of_range_eq_ker (inl'.restrictScalars E) (π.restrictScalars E) hexact
  have : IsSemisimpleModule A ((M × A) ⧸ N) := h.isSemisimpleModule_of_finite hconj (S := M)
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range inl')
  let e := LinearEquiv.ofInjective inl' hinj
  refine ⟨e.symm.toLinearMap ∘ₗ Submodule.projectionOnto _ _ hC ∘ₗ inr', fun y hy => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [hkey ⟨y, hy⟩, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq]
  exact Submodule.projectionOnto_apply_left hC ⟨_, ⟨_, rfl⟩⟩

end Module

/-- **Resco's Theorem, (ii) ⟹ (i)**, abstract form: under `RescoData`, if `A` is not a division
ring (not simple as a left module over itself) and `E` has the conjugacy property, then every simple
`A`-module is injective (Baer), and any two simple `A`-modules are isomorphic. -/
theorem baer_and_unique (hconj : HasEndConjugacy k E) (hA : ¬ IsSimpleModule A A) :
    (∀ (M : Type*) [AddCommGroup M] [Module A M], IsSimpleModule A M → Module.Baer A M) ∧
      ∀ (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
        IsSimpleModule A M → IsSimpleModule A N → Nonempty (M ≃ₗ[A] N) := by
  refine ⟨fun M _ _ hM => ?_, fun M N _ _ _ _ hM hN => ?_⟩
  · let : Module E M := Module.compHom M (ιE A)
    have := isScalarTower_compHom (E := E) (A := A) M
    exact h.baer_of_isSimpleModule hconj hA
  · let : Module E M := Module.compHom M (ιE A)
    let : Module E N := Module.compHom N (ιE A)
    have := isScalarTower_compHom (E := E) (A := A) M
    have := isScalarTower_compHom (E := E) (A := A) N
    exact h.nonempty_linearEquiv_of_isSimpleModule hconj hA

end RescoData

end Abstract

section Bridge

/-! ### Matrices over `D` versus endomorphisms of the left `Dᵐᵒᵖ`-module `(Dᵐᵒᵖ)ⁿ`

A right `D`-module structure on column vectors `Dⁿ` is a left `Dᵐᵒᵖ`-module structure, and its
endomorphisms are exactly the left multiplications by `n × n` matrices over `D` (Resco's
`(Dⁿ, α)`).  `matEndAlgEquiv` records this as a `k`-algebra isomorphism, which transports the
conjugacy property. -/

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D] {n : ℕ}

open MulOpposite

/-- Left multiplication by `α` on the columns `Dⁿ`, a `Dᵐᵒᵖ`-linear endomorphism. -/
def matEnd (α : Matrix (Fin n) (Fin n) D) : Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) where
  toFun v i := op (∑ j, α i j * unop (v j))
  map_add' v w := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' e v := by
    funext i
    apply unop_injective
    simp [Finset.sum_mul, mul_assoc]

theorem matEnd_apply (α : Matrix (Fin n) (Fin n) D) (v : Fin n → Dᵐᵒᵖ) (i : Fin n) :
    matEnd α v i = op (∑ j, α i j * unop (v j)) := rfl

theorem matEnd_single (α : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    matEnd α (Pi.single j 1) i = op (α i j) := by
  classical
  rw [matEnd_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · simp

variable (k D n) in
/-- `α ↦ (v ↦ α v)` as a `k`-algebra hom. -/
def matEndAlgHom : Matrix (Fin n) (Fin n) D →ₐ[k] Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) where
  toFun := matEnd
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    apply unop_injective
    simp [matEnd_apply, Matrix.one_apply]
  map_mul' α β := by
    refine LinearMap.ext fun v => funext fun i => ?_
    apply unop_injective
    simp only [matEnd_apply, mul_apply_eq_comp, unop_op, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  map_zero' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    apply unop_injective
    simp [matEnd_apply]
  map_add' α β := by
    refine LinearMap.ext fun v => funext fun i => ?_
    apply unop_injective
    simp [matEnd_apply, add_mul, Finset.sum_add_distrib]
  commutes' c := by
    refine LinearMap.ext fun v => funext fun i => ?_
    apply unop_injective
    simp [matEnd_apply, Matrix.algebraMap_matrix_apply, Algebra.smul_def, Algebra.commutes]

theorem matEnd_bijective : Function.Bijective (matEndAlgHom k D n) := by
  classical
  refine ⟨fun α β hαβ => ?_, fun f => ?_⟩
  · ext i j
    have := congrFun (LinearMap.congr_fun hαβ (Pi.single j 1)) i
    change matEnd α (Pi.single j 1) i = matEnd β (Pi.single j 1) i at this
    rw [matEnd_single, matEnd_single] at this
    exact op_injective this
  · refine ⟨Matrix.of fun i j => unop (f (Pi.single j 1) i), ?_⟩
    change matEnd _ = f
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    funext i
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    rw [matEnd_single, Matrix.of_apply, op_unop]

variable (k D n) in
/-- `Mₙ(D) ≅ End_{Dᵐᵒᵖ}((Dᵐᵒᵖ)ⁿ)` as `k`-algebras. -/
def matEndAlgEquiv : Matrix (Fin n) (Fin n) D ≃ₐ[k] Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) :=
  AlgEquiv.ofBijective (matEndAlgHom k D n) matEnd_bijective

/-- The conjugacy property of `D` (matrices) gives it for endomorphisms of `(Dᵐᵒᵖ)ⁿ`, i.e. for
Resco's right `D`-modules `(Dⁿ, α)`. -/
theorem HasConjugacyProperty.hasEndConjugacy_op (hD : HasConjugacyProperty k D) :
    HasEndConjugacy k Dᵐᵒᵖ := by
  intro n φ ψ hφ hψ
  let Φ := matEndAlgEquiv k D n
  obtain ⟨γ, hγ, hγαβ⟩ := hD n (Φ.symm φ) (Φ.symm ψ) (hφ.map k Φ.symm) (hψ.map k Φ.symm)
  have hbij := (Module.End.isUnit_iff _).mp (hγ.map Φ)
  refine ⟨LinearEquiv.ofBijective (Φ γ) hbij, ?_⟩
  have := congrArg Φ hγαβ
  rw [map_mul, map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply] at this
  exact LinearMap.ext fun v => LinearMap.congr_fun this v

end Bridge

end DartLean
