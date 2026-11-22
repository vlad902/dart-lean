module

public import DartLean.Slop.SkewMonoidField.Basic
public import DartLean.Slop.SkewMonoidField.Modules
public import DartLean.Slop.SkewMonoidField.Seed
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

/-! # The relative generic extension

**Statement.** Let `F` be an `M`-field and `N` a left `R(F)`-module containing `F` (an
`R(F)`-linear `ι : Can F M → N` (the canonical module) with `ι 1 ≠ 0`). Then there is an `M`-field extension `F ⊆ F'`
(`σ : F →+* F'`, `M`-equivariant) and an additive map `φ : N → F'` which is `R(F)`-linear for the
restricted action (`φ (r • n) = σ_*(r) ⬝ φ n`), is `σ` on `F`, and whose kernel is
`t(N) = {n | m₀ n = 0}` for any fixed `m₀ ∈ S₀` (by (M2) all `m ∈ S₀` have the same kernel).
In particular `φ` is injective when `t(N) = 0`.

**Construction**. Extend `{ι 1}` to an `F`-basis `B` of `N`; `A = F[X_b : b ∈ B]`;
`ℓ : N → A` the `F`-linear embedding sending `ι 1 ↦ 1` and the other basis vectors to variables.
For `m ∈ M`, `act m : A → A` is the ring map that is `m` on `F` and `X_b ↦ ℓ(m · b)`. Then
`act m ∘ ℓ = ℓ ∘ (m ·)` and `act (m₁ m₂) = act m₁ ∘ act m₂`. The kernel `𝔮` of `act m₀` is the
kernel of every `act m`, `m ∈ S₀` (M2); it is prime and `act m` induces injective ring
endomorphisms of `A/𝔮` (`S₀` is an ideal). `F' = Frac(A/𝔮)`.

(The variable `X_{ι 1}` is a dummy: `act m (X_{ι 1}) = 1`, so `act 1 ≠ id` on `A`, but
`act 1 p - p ∈ 𝔮`, so `M` does act on `A/𝔮`.)

Only (M1) `S0Ideal` and (M2) `LeftSimpleS0` are used; no countability.
-/

open SkewMonoidAlgebra MvPolynomial

namespace DartLean

namespace SkewMonoidField

namespace GenericExtension

universe u v

variable {F : Type u} [Field F] {M : Type v} [Monoid M] [MulSemiringAction M F]
  {N : Type u} [AddCommGroup N] [Module F N] [Module (SkewMonoidAlgebra F M) N]

section Basis

variable (ι : Can F M →ₗ[SkewMonoidAlgebra F M] N) (hι : ι (Can.equiv F M 1) ≠ 0)

include hι in
theorem linIndep_e : LinearIndepOn F id ({ι (Can.equiv F M 1)} : Set N) := (linearIndepOn_singleton_iff F).mpr hι

/-- The index set of an `F`-basis of `N` containing `ι (Can.equiv F M 1)`. -/
abbrev Idx : Type u := ↥((linIndep_e ι hι).extend (Set.subset_univ _))

/-- An `F`-basis of `N` containing `ι (Can.equiv F M 1)`. -/
noncomputable def basis : Module.Basis (Idx ι hι) F N := Module.Basis.extend (linIndep_e ι hι)

theorem basis_apply (b : Idx ι hι) : basis ι hι b = b := Module.Basis.extend_apply_self _ b

/-- The basis index of `ι (Can.equiv F M 1)`. -/
def eI : Idx ι hι := ⟨ι (Can.equiv F M 1), Module.Basis.subset_extend (linIndep_e ι hι) (Set.mem_singleton _)⟩

/-- The polynomial ring `A = F[X_b]`. -/
abbrev A : Type u := MvPolynomial (Idx ι hι) F

open Classical in
/-- The images of basis vectors: `1` for `ι (Can.equiv F M 1)`, `X_b` otherwise. -/
noncomputable def Y (b : Idx ι hι) : A ι hι := if b = eI ι hι then 1 else X b

theorem Y_linearIndependent : LinearIndependent F (Y ι hι) := by
  classical
  let d : Idx ι hι → (Idx ι hι →₀ ℕ) := fun b => if b = eI ι hι then 0 else Finsupp.single b 1
  have hd : Function.Injective d := by
    intro b b' h
    simp only [d] at h
    by_cases hb : b = eI ι hι <;> by_cases hb' : b' = eI ι hι
    · rw [hb, hb']
    · simp only [hb, hb', ↓reduceIte] at h
      exact absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp only [hb, hb', ↓reduceIte] at h
      exact absurd h (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp only [hb, hb', ↓reduceIte] at h
      exact (Finsupp.single_left_injective one_ne_zero) h
  have : Y ι hι = (MvPolynomial.basisMonomials (Idx ι hι) F) ∘ d := by
    funext b
    simp only [Y, d, Function.comp_apply, MvPolynomial.coe_basisMonomials]
    split_ifs
    · rfl
    · rfl
  rw [this]
  exact (MvPolynomial.basisMonomials _ F).linearIndependent.comp d hd

/-- The `F`-linear embedding `ℓ : N → A`. -/
noncomputable def ell : N →ₗ[F] A ι hι :=
  Finsupp.linearCombination F (Y ι hι) ∘ₗ (basis ι hι).repr.toLinearMap

theorem ell_basis (b : Idx ι hι) : ell ι hι (b : N) = Y ι hι b := by
  rw [← basis_apply ι hι b]
  simp [ell]

theorem ell_injective : Function.Injective (ell ι hι) := by
  change Function.Injective (Finsupp.linearCombination F (Y ι hι) ∘ (basis ι hι).repr)
  exact Function.Injective.comp (Y_linearIndependent ι hι) (basis ι hι).repr.injective

theorem ell_smul (f : F) (n : N) : ell ι hι (f • n) = C f * ell ι hι n := by
  rw [map_smul, MvPolynomial.smul_eq_C_mul]

theorem ell_e : ell ι hι (ι (Can.equiv F M 1)) = 1 := by
  have : (ι (Can.equiv F M 1) : N) = ((eI ι hι : Idx ι hι) : N) := rfl
  rw [this, ell_basis]
  simp [Y]

end Basis

section Action

variable (hF : ∀ (f : F) (n : N), (single 1 f : SkewMonoidAlgebra F M) • n = f • n)
  (ι : Can F M →ₗ[SkewMonoidAlgebra F M] N) (hι : ι (Can.equiv F M 1) ≠ 0)

include hF in
theorem ι_apply (f : F) : ι (Can.equiv F M f) = f • ι (Can.equiv F M 1) := by
  have : (single 1 f : SkewMonoidAlgebra F M) • Can.equiv F M 1 = Can.equiv F M f := by
    rw [Can.smul_equiv]; simp
  rw [← hF, ← map_smul, this]

include hF in
theorem ell_ι (f : F) : ell ι hι (ι (Can.equiv F M f)) = C f := by
  rw [ι_apply hF ι f, ell_smul, ell_e, mul_one]

/-- The ring endomorphism `m′` of `A`: `m` on `F`, `X_b ↦ ℓ(m · b)`. -/
noncomputable def act (m : M) : A ι hι →+* A ι hι :=
  eval₂Hom ((C).comp (MulSemiringAction.toRingHom M F m))
    (fun b => ell ι hι ((single m 1 : SkewMonoidAlgebra F M) • (b : N)))

theorem act_C (m : M) (f : F) : act ι hι m (C f) = C (m • f) := by
  simp [act]

theorem act_X (m : M) (b : Idx ι hι) :
    act ι hι m (X b) = ell ι hι ((single m 1 : SkewMonoidAlgebra F M) • (b : N)) := by
  simp [act]

omit [Module F N] in
theorem single_smul_ι_one (m : M) :
    (single m 1 : SkewMonoidAlgebra F M) • ι (Can.equiv F M 1) = ι (Can.equiv F M 1) := by
  rw [← map_smul, Can.smul_equiv]
  congr 2
  simp

include hF in
theorem single_smul_smul (m : M) (f : F) (n : N) :
    (single m 1 : SkewMonoidAlgebra F M) • (f • n) =
      (m • f) • (single m 1 : SkewMonoidAlgebra F M) • n := by
  rw [← hF, ← hF, smul_smul, smul_smul, single_mul_single, single_mul_single]
  simp

include hF in
/-- **`m′ ∘ ℓ = ℓ ∘ m`**. -/
theorem act_ell (m : M) (n : N) :
    act ι hι m (ell ι hι n) = ell ι hι ((single m 1 : SkewMonoidAlgebra F M) • n) := by
  classical
  have hn : n ∈ Submodule.span F (Set.range (basis ι hι)) := by
    rw [(basis ι hι).span_eq]; trivial
  induction hn using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [basis_apply, ell_basis]
    by_cases hb : b = eI ι hι
    · subst hb
      simp only [Y, ↓reduceIte, map_one]
      change (1 : A ι hι) = ell ι hι ((single m 1 : SkewMonoidAlgebra F M) • ι (Can.equiv F M 1))
      rw [single_smul_ι_one, ell_e]
    · simp only [Y, hb, ↓reduceIte, act_X]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add, map_add]
  | smul f x _ hx =>
    rw [ell_smul, map_mul, act_C, hx, single_smul_smul hF, ell_smul]

include hF in
theorem act_mul (m₁ m₂ : M) : act ι hι (m₁ * m₂) = (act ι hι m₁).comp (act ι hι m₂) := by
  refine MvPolynomial.ringHom_ext (fun f => ?_) (fun b => ?_)
  · simp [act_C, mul_smul]
  · rw [RingHom.comp_apply, act_X, act_X, act_ell hF, smul_smul, single_mul_single]
    simp

variable [S0Ideal M] [LeftSimpleS0 M] (m₀ : M) (hm₀ : m₀ ≠ 1)

/-- `𝔮 = ker m₀′`. -/
noncomputable def q : Ideal (A ι hι) := RingHom.ker (act ι hι m₀)

omit [S0Ideal M] in
include hF in
theorem ker_le {m m' : M} (hm : m ≠ 1) (hm' : m' ≠ 1) :
    RingHom.ker (act ι hι m) ≤ RingHom.ker (act ι hι m') := by
  obtain ⟨n, hn⟩ := LeftSimpleS0.exists_mul_eq hm hm'
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  rw [← hn, act_mul hF, RingHom.comp_apply, hp, map_zero]

omit [S0Ideal M] in
include hF hm₀ in
/-- **One kernel** (via (M2)). -/
theorem ker_eq {m : M} (hm : m ≠ 1) : RingHom.ker (act ι hι m) = q ι hι m₀ :=
  le_antisymm (ker_le hF ι hι hm hm₀) (ker_le hF ι hι hm₀ hm)

instance q_isPrime : (q ι hι m₀).IsPrime := RingHom.ker_isPrime _

include hF hm₀ in
theorem mem_q_iff_act (m : M) (p : A ι hι) :
    act ι hι m p ∈ q ι hι m₀ ↔ p ∈ q ι hι m₀ := by
  have hmm : m₀ * m ≠ 1 := mul_ne_one_of_left m hm₀
  rw [q, RingHom.mem_ker, ← RingHom.comp_apply, ← act_mul hF, ← RingHom.mem_ker,
    ker_eq hF ι hι m₀ hm₀ hmm]
  rfl

omit [S0Ideal M] [LeftSimpleS0 M] in
include hF in
theorem act_one_sub_mem (p : A ι hι) : act ι hι 1 p - p ∈ q ι hι m₀ := by
  rw [q, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, ← act_mul hF, mul_one, sub_self]

/-- The domain `A ⧸ 𝔮`. -/
abbrev Q : Type u := A ι hι ⧸ q ι hι m₀

/-- The induced endomorphism of `A ⧸ 𝔮`. -/
noncomputable def qAct (m : M) : Q ι hι m₀ →+* Q ι hι m₀ :=
  Ideal.quotientMap (q ι hι m₀) (act ι hι m) (fun p hp => (mem_q_iff_act hF ι hι m₀ hm₀ m p).mpr hp)

theorem qAct_mk (m : M) (p : A ι hι) :
    qAct hF ι hι m₀ hm₀ m (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (act ι hι m p) :=
  Ideal.quotientMap_mk

/-- `M` acts on `A ⧸ 𝔮` by ring endomorphisms. -/
@[instance_reducible]
noncomputable def qAction : MulSemiringAction M (Q ι hι m₀) where
  smul m x := qAct hF ι hι m₀ hm₀ m x
  one_smul x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change qAct hF ι hι m₀ hm₀ 1 _ = _
    rw [qAct_mk, Ideal.Quotient.eq]
    exact act_one_sub_mem hF ι hι m₀ p
  mul_smul m₁ m₂ x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change qAct hF ι hι m₀ hm₀ (m₁ * m₂) _ =
      qAct hF ι hι m₀ hm₀ m₁ (qAct hF ι hι m₀ hm₀ m₂ _)
    rw [qAct_mk, qAct_mk, qAct_mk, act_mul hF, RingHom.comp_apply]
  smul_zero m := map_zero (qAct hF ι hι m₀ hm₀ m)
  smul_add m := map_add (qAct hF ι hι m₀ hm₀ m)
  smul_one m := map_one (qAct hF ι hι m₀ hm₀ m)
  smul_mul m := map_mul (qAct hF ι hι m₀ hm₀ m)

theorem qAction_injective (m : M) :
    letI := qAction hF ι hι m₀ hm₀
    Function.Injective (m • · : Q ι hι m₀ → Q ι hι m₀) := by
  let := qAction hF ι hι m₀ hm₀
  change Function.Injective (qAct hF ι hι m₀ hm₀ m)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [qAct_mk, Ideal.Quotient.eq_zero_iff_mem, mem_q_iff_act hF ι hι m₀ hm₀] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- **The generic extension field** `F' = Frac(A ⧸ 𝔮)`. -/
def Ext : Type u := FractionRing (Q ι hι m₀)

noncomputable instance : Field (Ext ι hι m₀) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (Q ι hι m₀) (Ext ι hι m₀) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (Q ι hι m₀) (Ext ι hι m₀) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

/-- The `M`-action on `F'`. -/
@[instance_reducible]
noncomputable def extAction : MulSemiringAction M (Ext ι hι m₀) :=
  letI := qAction hF ι hι m₀ hm₀
  fractionRingAction M (Q ι hι m₀) (qAction_injective hF ι hι m₀ hm₀)

theorem extAction_smul_algebraMap (m : M) (x : Q ι hι m₀) :
    (letI := extAction hF ι hι m₀ hm₀; m • algebraMap (Q ι hι m₀) (Ext ι hι m₀) x) =
      algebraMap (Q ι hι m₀) (Ext ι hι m₀) (qAct hF ι hι m₀ hm₀ m x) :=
  letI := qAction hF ι hι m₀ hm₀
  fractionRingAction_smul_algebraMap M (Q ι hι m₀) (qAction_injective hF ι hι m₀ hm₀) m x

/-- The embedding `σ : F → F'`. -/
noncomputable def sigma : F →+* Ext ι hι m₀ :=
  (algebraMap (Q ι hι m₀) (Ext ι hι m₀)).comp ((Ideal.Quotient.mk _).comp C)

/-- The map `φ : N → F'`. -/
noncomputable def phi : N →+ Ext ι hι m₀ :=
  ((algebraMap (Q ι hι m₀) (Ext ι hι m₀)).toAddMonoidHom.comp
    (Ideal.Quotient.mk (q ι hι m₀)).toAddMonoidHom).comp (ell ι hι).toAddMonoidHom

omit [S0Ideal M] [LeftSimpleS0 M] in
theorem phi_apply (n : N) :
    phi ι hι m₀ n = algebraMap (Q ι hι m₀) _ (Ideal.Quotient.mk _ (ell ι hι n)) := rfl

theorem sigma_smul (m : M) (f : F) :
    (letI := extAction hF ι hι m₀ hm₀; sigma ι hι m₀ (m • f) = m • sigma ι hι m₀ f) := by
  let := extAction hF ι hι m₀ hm₀
  simp only [sigma, RingHom.comp_apply]
  rw [extAction_smul_algebraMap, qAct_mk, act_C]

omit [S0Ideal M] [LeftSimpleS0 M] in
include hF in
theorem phi_ι (f : F) : phi ι hι m₀ (ι (Can.equiv F M f)) = sigma ι hι m₀ f := by
  rw [phi_apply, ell_ι hF]; rfl

omit [S0Ideal M] [LeftSimpleS0 M] in
include hF in
theorem phi_single_one_smul (f : F) (n : N) :
    phi ι hι m₀ ((single 1 f : SkewMonoidAlgebra F M) • n) = sigma ι hι m₀ f * phi ι hι m₀ n := by
  rw [hF, phi_apply, phi_apply, ell_smul, map_mul, map_mul]; rfl

include hF in
theorem phi_single_smul (m : M) (n : N) :
    (letI := extAction hF ι hι m₀ hm₀;
      phi ι hι m₀ ((single m 1 : SkewMonoidAlgebra F M) • n) = m • phi ι hι m₀ n) := by
  let := extAction hF ι hι m₀ hm₀
  rw [phi_apply, phi_apply, extAction_smul_algebraMap, qAct_mk, act_ell hF]

include hF in
/-- **`φ` is `R(F)`-linear** for the action restricted along `R(F) → R(F')`. -/
theorem phi_smul (r : SkewMonoidAlgebra F M) (n : N) :
    (letI := extAction hF ι hι m₀ hm₀;
      phi ι hι m₀ (r • n) = rAct (mapRingHom (sigma ι hι m₀) (sigma_smul hF ι hι m₀ hm₀) r)
        (phi ι hι m₀ n)) := by
  let := extAction hF ι hι m₀ hm₀
  induction r using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single m a =>
    have : (single m a : SkewMonoidAlgebra F M) = single 1 a * single m 1 := by
      rw [single_mul_single]; simp
    rw [mapRingHom_single, rAct_single, this, mul_smul, phi_single_one_smul hF,
      phi_single_smul hF]
  | add x y hx hy => rw [add_smul, map_add, hx, hy, map_add, rAct_add]

omit [S0Ideal M] [LeftSimpleS0 M] in
include hF in
/-- **`ker φ = t(N)`**: `φ n = 0 ↔ m₀ n = 0` (`N ∩ 𝔮 = t(N)`). -/
theorem phi_eq_zero_iff (n : N) :
    phi ι hι m₀ n = 0 ↔ (single m₀ 1 : SkewMonoidAlgebra F M) • n = 0 := by
  rw [phi_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, q,
    RingHom.mem_ker, act_ell hF, ← map_zero (ell ι hι)]
  exact (ell_injective ι hι).eq_iff

omit [Module F N] [S0Ideal M] in
include hm₀ in
/-- All `m ∈ S₀` have the same kernel on `N` (via (M2)). -/
theorem single_smul_eq_zero_iff {m : M} (hm : m ≠ 1) (n : N) :
    (single m 1 : SkewMonoidAlgebra F M) • n = 0 ↔
      (single m₀ 1 : SkewMonoidAlgebra F M) • n = 0 := by
  have key : ∀ {a b : M}, a ≠ 1 → b ≠ 1 → (single a 1 : SkewMonoidAlgebra F M) • n = 0 →
      (single b 1 : SkewMonoidAlgebra F M) • n = 0 := by
    intro a b ha hb h
    obtain ⟨c, hc⟩ := LeftSimpleS0.exists_mul_eq ha hb
    have : (single b 1 : SkewMonoidAlgebra F M) = single c 1 * single a 1 := by
      rw [single_mul_single, hc]; simp
    rw [this, mul_smul, h, smul_zero]
  exact ⟨key hm hm₀, key hm₀ hm⟩

end Action

end GenericExtension

end SkewMonoidField

end DartLean
