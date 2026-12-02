module

public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.CommutativeAlgebra.KrullValuationFamily
public import DartLean.Slop.RingTheorems.T_101045
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_101522` — a normal universally Japanese Mori domain is a Krull domain

**Statement** (`T_101522/LOG.yaml`): *Mori domain ∧ integrally closed domain ∧ universally
Japanese ⟹ Krull domain* (`0:122 ∧ 0:127 ∧ 0:139 ⟹ 0:130`).  None of the hypotheses can be dropped:
without `P_127`, `ℚ[t², t³]` is a universally Japanese Mori domain that is not Krull;
without `P_139` there are integrally closed Mori domains that are not Krull
(Barucci, *Mori domains*, §2); without `P_122`, universally Japanese normal domains need not be
Krull.

**Citation.**  No published source is known: the classical characterisation *Krull ⟺ completely
integrally closed Mori* (Barucci, *Mori domains*, in *Non-Noetherian Commutative Ring Theory*,
Kluwer 2000, §1) does not mention Japanese rings.

**Proof.**  Let `A` be such a domain, `K = Frac A`, and for `S ⊆ A` let
`(A : S) = {x ∈ K | x S ⊆ A}` (`dual`).

1. *Japanese step* (`dual_fg`).  Let `J = (a₀, a_j : j ∈ s)` with `a₀ ≠ 0`.  In
   `P = K[U, X_j]` put `Y = (U² − ∑ a_j² X_j) / a₀²` and `B = A[Y, X_j] ⊆ P`, a finitely
   generated domain over `A`, hence Japanese.  `Frac P = Frac(B)(U)` with `U² ∈ B`, a finite
   extension, so the integral closure `C` of `B` in `Frac P` is a finite `B`-module; it lies in
   the UFD `P`.  For `x ∈ (A : J)`, `xU ∈ C` since `(xU)² = (x a₀)² Y + ∑ (x a_j)² X_j`.
   Conversely let `Φ(p)` be the `U`-coefficient of `p ∈ C`.  The specialisation `U ↦ a_i W`,
   `X_i ↦ W²`, other `X_j ↦ 0` maps `B` into `A[W]` (it sends `Y` to `W²` or `0`), so maps `p`
   to an element of `K[W]` integral over `A[W]`, whose coefficients are integral over `A`
   (`IsIntegral.coeff`), hence in `A`; its `W`-coefficient is `a_i Φ(p)`.  So `Φ(C) = (A : J)`.
   Since elements of `B` have no `U`-term and constant term in `A`, `Φ(βp) = β(0) Φ(p)`, so
   `Φ` carries `B`-generators of `C` to `A`-generators of `(A : J)`: it is finitely generated.
2. *Local principality* (`exists_local_generator`).  Let `P` be a maximal divisorial ideal (a
   prime).  Mori gives a finitely generated `J ⊆ P ⊆ J_v`, so `(A : P) = (A : J)` is finitely
   generated.  If `x P ⊆ P` for every `x ∈ (A : P)`, then `(A : P)` is a finitely generated
   faithful module stable under each such `x`, so `x` is integral, hence in `A`; then
   `(A : P) = A` and divisoriality of `P` gives `1 ∈ P`.  So some `x ∈ (A : P)`, `q ∈ P` have
   `c = x q ∈ A ∖ P`, and `c r = q (x r)` with `x r ∈ A` for every `r ∈ P`: `P A_P = q A_P`.
3. *Krull* (`isKrullDomainPred_of_dual_fg`).  `⋂ₙ qⁿ A_P = 0`: for `x ≠ 0` the divisorial chain
   `(xA : qⁿ)` stabilises at `N`, and `t x ∈ q^(N+1) A` with `t ∉ P` would force `t ∈ qA ⊆ P`.
   Hence `v_P(x) = max {n | t x ∈ qⁿ A for some t ∉ P}` is a discrete valuation on `A`.  These
   valuations have finite character (a nonzero element lies in finitely many maximal divisorial
   ideals, Barucci, Thm 3.3 (b), reproved as `finite_isMaxDiv_mem`) and define `A`: if `b ∤ a`,
   the proper divisorial ideal `(bA : a)` lies in a maximal divisorial `P`, where
   `v_P(b) > v_P(a)`.  `KrullFam.isKrullDomainPred` concludes.
-/

namespace NormalJapaneseMori

open MvPolynomial
open scoped IntermediateField

section Spec

variable {K : Type*} [Field K] {τ : Type*}

/-- The specialization `U ↦ α W`, `X_j ↦ c_j W²` from `K[U, X_j]` to `K[W]`. -/
noncomputable def spec (α : K) (c : τ → K) : MvPolynomial (Option τ) K →ₐ[K] Polynomial K :=
  aeval fun v => match v with
    | none => Polynomial.C α * Polynomial.X
    | some j => Polynomial.C (c j) * Polynomial.X ^ 2

theorem spec_coeff (α : K) (c : τ → K) (p : MvPolynomial (Option τ) K) :
    (spec α c p).coeff 0 = p.coeff 0 ∧
      (spec α c p).coeff 1 = α * p.coeff (Finsupp.single none 1) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [spec, MvPolynomial.coeff_C, Polynomial.coeff_C, h]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp.1, hp.2, hq.1, hq.2]
    exact ⟨by simp, by simp [mul_add]⟩
  | mul_X p v hp =>
    rw [map_mul, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
    rcases v with _ | j
    · simp only [spec, aeval_X] at hp ⊢
      refine ⟨by simp, ?_⟩
      rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      rw [hp.1, ite_eq_left (by simp), tsub_self, mul_comm]
    · simp only [spec, aeval_X] at hp ⊢
      refine ⟨by simp, ?_⟩
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow']
      simp

end Spec


theorem coeff_single_one_mul {K : Type*} [CommRing K] {τ : Type*} (v : τ)
    (p q : MvPolynomial τ K) :
    (p * q).coeff (Finsupp.single v 1) =
      p.coeff 0 * q.coeff (Finsupp.single v 1) + p.coeff (Finsupp.single v 1) * q.coeff 0 := by
  classical
  rw [MvPolynomial.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

section Dual

variable {A : Type u} [CommRing A] [IsDomain A]

/-- The dual `(A : S) = {x ∈ K | x S ⊆ A}` of a subset `S ⊆ A`, inside `K = FractionRing A`. -/
def dual (S : Set A) : Submodule A (FractionRing A) where
  carrier := {x | ∀ s ∈ S, x * algebraMap A (FractionRing A) s ∈
    (algebraMap A (FractionRing A)).range}
  add_mem' := by
    intro x y hx hy s hs
    obtain ⟨a, ha⟩ := hx s hs
    obtain ⟨b, hb⟩ := hy s hs
    exact ⟨a + b, by rw [map_add, ha, hb, add_mul]⟩
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  smul_mem' := by
    intro r x hx s hs
    obtain ⟨a, ha⟩ := hx s hs
    exact ⟨r * a, by rw [map_mul, ha, Algebra.smul_def, mul_assoc]⟩

omit [IsDomain A] in
theorem mem_dual {S : Set A} {x : FractionRing A} :
    x ∈ dual S ↔ ∀ s ∈ S, x * algebraMap A (FractionRing A) s ∈
      (algebraMap A (FractionRing A)).range := Iff.rfl

variable (a₀ : A) (s : Finset A)

/-- The polynomial ring `K[U, X_j : j ∈ s]`, with `U = X none`. -/
abbrev Pol := MvPolynomial (Option s) (FractionRing A)

/-- `Y = (U² - ∑ⱼ j² Xⱼ) / a₀²`, so that `U² = a₀² Y + ∑ⱼ j² Xⱼ`. -/
noncomputable def Ygen : Pol s :=
  C ((algebraMap A (FractionRing A) a₀)⁻¹ ^ 2) *
    (X none ^ 2 - ∑ j : s, C (algebraMap A (FractionRing A) j ^ 2) * X (some j))

/-- The base ring `A[Y, X_j]`, a finitely generated `A`-subalgebra of `K[U, X_j]`. -/
noncomputable def base : Subalgebra A (Pol s) :=
  Algebra.adjoin A (insert (Ygen a₀ s) (Set.range fun j : s => (X (some j) : Pol s)))

/-- `a₀` for `none`, `j` for `some j`. -/
def optVal : Option s → A
  | none => a₀
  | some j => j

open scoped Classical in
/-- The specialization attached to the generator `optVal a₀ s i`. -/
noncomputable def specAt (i : Option s) : Pol s →ₐ[FractionRing A] Polynomial (FractionRing A) :=
  spec (algebraMap A (FractionRing A) (optVal a₀ s i)) fun j => if some j = i then 1 else 0

theorem specAt_Ygen (ha₀ : a₀ ≠ 0) (i : Option s) :
    specAt a₀ s i (Ygen a₀ s) = if i = none then Polynomial.X ^ 2 else 0 := by
  classical
  have h0 : algebraMap A (FractionRing A) a₀ ≠ 0 :=
    (IsFractionRing.injective A (FractionRing A)).ne_iff' (map_zero _) |>.mpr ha₀
  rcases i with _ | k
  · simp only [specAt, spec, Ygen, optVal, map_mul, map_sub, map_pow, map_sum, aeval_X, aeval_C,
      reduceCtorEq, ite_false, map_zero, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero,
      ite_true, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_pow, ← mul_assoc, ← mul_pow, ← map_mul, inv_mul_cancel₀ h0, map_one, one_pow, one_mul]
  · have hk : (some k = (none : Option s)) = False := by simp
    simp only [specAt, spec, Ygen, optVal, map_mul, map_sub, map_pow, map_sum, aeval_X, aeval_C,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hk, ite_false]
    rw [Finset.sum_eq_single k]
    · simp only [ite_true, Polynomial.C_1, one_mul]
      ring
    · intro j _ hj
      simp [hj]
    · simp

/-- Elements of the base: their specializations have coefficients in `A`, and they have no `U`
term. -/
theorem base_good {β : Pol s} (ha₀ : a₀ ≠ 0) (hβ : β ∈ base a₀ s) :
    (∀ i, specAt a₀ s i β ∈ (Polynomial.mapAlg A (FractionRing A)).range) ∧
      β.coeff (Finsupp.single none 1) = 0 := by
  classical
  have hX2 : Polynomial.X ^ 2 ∈ (Polynomial.mapAlg A (FractionRing A)).range :=
    ⟨Polynomial.X ^ 2, by simp [Polynomial.mapAlg_eq_map]⟩
  induction hβ using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · refine ⟨fun i => ?_, ?_⟩
      · rw [specAt_Ygen a₀ s ha₀]
        split_ifs
        · exact hX2
        · exact Subalgebra.zero_mem _
      · have hX : ∀ j : s, (X (some j) : Pol s).coeff (Finsupp.single none 1) = 0 := fun j => by
          rw [MvPolynomial.coeff_X]; simp [Finsupp.single_eq_single_iff]
        have hU : (X none ^ 2 : Pol s).coeff (Finsupp.single none 1) = 0 := by
          rw [MvPolynomial.coeff_X_pow]; simp [Finsupp.single_eq_single_iff]
        simp [Ygen, MvPolynomial.coeff_C_mul, hU, ← map_pow, hX]
    · refine ⟨fun i => ?_, ?_⟩
      · simp only [specAt, spec, aeval_X]
        split_ifs
        · simpa using hX2
        · simp
      · simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
  | algebraMap r =>
    refine ⟨fun i => ⟨Polynomial.C r, ?_⟩, ?_⟩
    · simp [specAt, MvPolynomial.algebraMap_apply, Polynomial.mapAlg_eq_map]
    · have h : (0 : Option s →₀ ℕ) ≠ Finsupp.single none 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp [MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C, h]
  | add x y _ _ hx hy =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_add]; exact Subalgebra.add_mem _ (hx.1 i) (hy.1 i)
    · simp [hx.2, hy.2]
  | mul x y _ _ hx hy =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_mul]; exact Subalgebra.mul_mem _ (hx.1 i) (hy.1 i)
    · rw [coeff_single_one_mul, hx.2, hy.2, mul_zero, zero_mul, add_zero]

theorem coeff_zero_mem_of_mem_base {β : Pol s} (ha₀ : a₀ ≠ 0) (hβ : β ∈ base a₀ s) :
    β.coeff 0 ∈ (algebraMap A (FractionRing A)).range := by
  obtain ⟨f, hf⟩ := (base_good a₀ s ha₀ hβ).1 none
  refine ⟨f.coeff 0, ?_⟩
  rw [← (spec_coeff _ _ β).1, ← specAt, ← hf]
  simp [Polynomial.mapAlg_eq_map]

variable [IsIntegrallyClosed A]

attribute [local instance] Polynomial.algebra in
/-- The `U`-coefficient of an element integral over the base lies in the dual of `s ∪ {a₀}`. -/
theorem mul_coeff_mem_of_isIntegral (ha₀ : a₀ ≠ 0) {p : Pol s} (hp : IsIntegral (base a₀ s) p)
    (i : Option s) :
    algebraMap A (FractionRing A) (optVal a₀ s i) * p.coeff (Finsupp.single none 1) ∈
      (algebraMap A (FractionRing A)).range := by
  let T := (Polynomial.mapAlg A (FractionRing A)).range
  have hinj : Function.Injective (Polynomial.mapAlg A (FractionRing A)) := by
    intro f g hfg
    simpa using Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A)) hfg
  let e := AlgEquiv.ofInjective _ hinj
  let ψA := ((specAt a₀ s i).restrictScalars A).comp (base a₀ s).val
  let φ' : base a₀ s →ₐ[A] T := ψA.codRestrict T fun b => (base_good a₀ s ha₀ b.property).1 i
  let φ : base a₀ s →+* Polynomial A := (e.symm.toAlgHom.comp φ').toRingHom
  have hcomm : (algebraMap (Polynomial A) (Polynomial (FractionRing A))).comp φ =
      (specAt a₀ s i).toRingHom.comp (algebraMap (base a₀ s) (Pol s)) := by
    refine RingHom.ext fun b => ?_
    have h1 : (e (e.symm (φ' b)) : Polynomial (FractionRing A)) = φ' b := by
      rw [AlgEquiv.apply_symm_apply]
    simp only [RingHom.comp_apply]
    rw [Polynomial.algebraMap_def]
    exact h1
  have hint := (IsIntegral.map_of_comp_eq φ (specAt a₀ s i).toRingHom hcomm hp).coeff 1
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨c, ?_⟩
  rw [hc]
  exact (spec_coeff _ _ p).2

omit [IsIntegrallyClosed A] in
/-- `(x U)² = (x a₀)² Y + ∑ⱼ (x j)² Xⱼ`. -/
theorem sq_C_mul_U (ha₀ : a₀ ≠ 0) (x : FractionRing A) (c₀ : A)
    (hc₀ : algebraMap A (FractionRing A) c₀ = x * algebraMap A (FractionRing A) a₀) (c : s → A)
    (hc : ∀ j : s, algebraMap A (FractionRing A) (c j) = x * algebraMap A (FractionRing A) j) :
    (C x * X none : Pol s) ^ 2 = algebraMap A (Pol s) (c₀ ^ 2) * Ygen a₀ s +
      ∑ j : s, algebraMap A (Pol s) (c j ^ 2) * X (some j) := by
  have h0 : algebraMap A (FractionRing A) a₀ ≠ 0 :=
    (IsFractionRing.injective A (FractionRing A)).ne_iff' (map_zero _) |>.mpr ha₀
  simp only [MvPolynomial.algebraMap_apply, map_pow, hc₀, hc, Ygen]
  have hsum : ∑ j : s, C (x * algebraMap A (FractionRing A) j) ^ 2 * (X (some j) : Pol s) =
      C x ^ 2 * ∑ j : s, C (algebraMap A (FractionRing A) j) ^ 2 * X (some j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  have ht : (C (algebraMap A (FractionRing A) a₀) : Pol s) *
      C (algebraMap A (FractionRing A) a₀)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  rw [hsum]
  generalize (∑ j : s, C (algebraMap A (FractionRing A) j) ^ 2 * (X (some j) : Pol s)) = S
  rw [map_mul]
  linear_combination (-(C x ^ 2 * (X none ^ 2 - S) *
    (C (algebraMap A (FractionRing A) a₀) * C (algebraMap A (FractionRing A) a₀)⁻¹ + 1))) * ht

omit [IsIntegrallyClosed A] in
theorem isIntegral_C_mul_U (ha₀ : a₀ ≠ 0) (ha₀s : a₀ ∈ s) {x : FractionRing A}
    (hx : x ∈ dual (s : Set A)) : IsIntegral (base a₀ s) (C x * X none : Pol s) := by
  obtain ⟨c₀, hc₀⟩ := hx a₀ ha₀s
  choose c hc using fun j : s => hx j j.property
  have hw : algebraMap A (Pol s) (c₀ ^ 2) * Ygen a₀ s +
      ∑ j : s, algebraMap A (Pol s) (c j ^ 2) * X (some j) ∈ base a₀ s := by
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_insert _ _))) (Subalgebra.sum_mem _ fun j _ => ?_)
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, hw⟩, Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sq_C_mul_U a₀ s ha₀ x c₀ hc₀ c hc, sub_eq_zero]
  rfl

/-- **The Japanese step.**  If every finitely generated domain over the integrally closed domain
`A` is Japanese, the dual `(A : J) = {x ∈ K | x J ⊆ A}` of a finitely generated ideal `J ≠ 0`
is a finitely generated `A`-module. -/
theorem dual_fg
    (hJ : ∀ (B : Type u) [CommRing B] [Algebra A B], Algebra.FiniteType A B → IsDomain B →
      P138.IsJapanese B)
    (ha₀s : a₀ ∈ s) (ha₀ : a₀ ≠ 0) : (dual (s : Set A)).FG := by
  classical
  let B := base a₀ s
  let L := FractionRing (Pol s)
  have hfinS : (insert (Ygen a₀ s) (Set.range fun j : s => (X (some j) : Pol s))).Finite :=
    (Set.finite_range _).insert _
  have := hfinS.to_subtype
  have hFT : Algebra.FiniteType A B := Algebra.FiniteType.instSubtypeMemSubalgebraAdjoinOfFiniteElem
  have hPL : Function.Injective (algebraMap (Pol s) L) := IsFractionRing.injective _ _
  have hBL : ∀ b : B, algebraMap B L b = algebraMap (Pol s) L (b : Pol s) := fun b =>
    IsScalarTower.algebraMap_apply B (Pol s) L b
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr fun b b' h => by
    rw [hBL, hBL] at h
    exact Subtype.ext (hPL h)
  let _ : Algebra (FractionRing B) L := FractionRing.liftAlgebra B L
  have _ := FractionRing.isScalarTower_liftAlgebra B L
  let F := FractionRing B
  let u : L := algebraMap (Pol s) L (X none)
  -- `u² ∈ B`, so `u` is integral over `F`.
  have hw : algebraMap A (Pol s) (a₀ ^ 2) * Ygen a₀ s +
      ∑ j : s, algebraMap A (Pol s) ((j : A) ^ 2) * X (some j) ∈ B := by
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_insert _ _))) (Subalgebra.sum_mem _ fun j _ => ?_)
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  have hU2 := sq_C_mul_U a₀ s ha₀ 1 a₀ (one_mul _).symm (fun j => j) fun j => (one_mul _).symm
  rw [map_one, one_mul] at hU2
  have hFL : ∀ b : B, algebraMap F L (algebraMap B F b) = algebraMap (Pol s) L (b : Pol s) :=
    fun b => by rw [← IsScalarTower.algebraMap_apply, hBL]
  have hUint : IsIntegral F u := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap B F ⟨_, hw⟩),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hFL, sub_eq_zero]
    change algebraMap (Pol s) L (X none) ^ 2 = _
    rw [← map_pow, hU2]
  have hBmem : ∀ b : B, algebraMap (Pol s) L (b : Pol s) ∈ F⟮u⟯ := fun b => by
    rw [← hFL]; exact IntermediateField.algebraMap_mem _ _
  have hall : ∀ p : Pol s, algebraMap (Pol s) L p ∈ F⟮u⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C k =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) k
      have hb' : algebraMap A (FractionRing A) b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      have hCb : algebraMap (Pol s) L (C (algebraMap A (FractionRing A) b)) ≠ 0 := by
        rw [Ne, ← map_zero (algebraMap (Pol s) L), hPL.eq_iff, MvPolynomial.C_eq_zero]
        exact hb'
      have hdiv : algebraMap (Pol s) L (C (algebraMap A (FractionRing A) a /
          algebraMap A (FractionRing A) b)) =
          algebraMap (Pol s) L (C (algebraMap A (FractionRing A) a)) /
            algebraMap (Pol s) L (C (algebraMap A (FractionRing A) b)) := by
        rw [eq_div_iff hCb, ← map_mul, ← map_mul, div_mul_cancel₀ _ hb']
      rw [hdiv]
      refine IntermediateField.div_mem _ ?_ ?_
      · exact hBmem ⟨_, Subalgebra.algebraMap_mem B a⟩
      · exact hBmem ⟨_, Subalgebra.algebraMap_mem B b⟩
    | add p q hp hq => rw [map_add]; exact IntermediateField.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine IntermediateField.mul_mem _ hp ?_
      rcases v with _ | j
      · exact IntermediateField.mem_adjoin_simple_self F u
      · exact hBmem ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)⟩
  have htop : F⟮u⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Pol s) z
    exact IntermediateField.div_mem _ (hall p) (hall q)
  have hfd : FiniteDimensional F F⟮u⟯ := IntermediateField.adjoin.finiteDimensional hUint
  rw [htop] at hfd
  have hLfin : Module.Finite F L :=
    (IntermediateField.topEquiv (F := F) (E := L)).toLinearEquiv.finiteDimensional
  have hfin : Module.Finite B (integralClosure B L) := hJ B hFT inferInstance L hLfin
  -- Every element of the integral closure comes from `Pol s`, which is integrally closed.
  let g := IsScalarTower.toAlgHom B (Pol s) L
  have hg : ∀ q, g q = algebraMap (Pol s) L q := fun q => rfl
  have hginj : Function.Injective g := hPL
  have hpre : ∀ z : integralClosure B L, ∃ q : Pol s, g q = z := by
    intro z
    have hz : IsIntegral (Pol s) (z : L) := z.property.tower_top
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    exact ⟨q, hq⟩
  choose pre hpre using hpre
  obtain ⟨t, ht⟩ := Module.finite_def.mp hfin
  let Φ : Pol s → FractionRing A := fun p => p.coeff (Finsupp.single none 1)
  let N : Submodule A (FractionRing A) := Submodule.span A (Set.range fun k : t => Φ (pre k))
  have hint : ∀ k, IsIntegral B (pre k) := fun k =>
    (isIntegral_algHom_iff g hginj).mp (by rw [hpre]; exact k.property)
  have hN : N ≤ dual (s : Set A) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩ j hj
    have := mul_coeff_mem_of_isIntegral a₀ s ha₀ (hint k) (some ⟨j, hj⟩)
    rwa [mul_comm] at this
  have hΦ : ∀ q : Pol s, IsIntegral B q → Φ q ∈ N := by
    intro q hq
    have hz' : IsIntegral B (g q) := (isIntegral_algHom_iff g hginj).mpr hq
    have hz : g q ∈ integralClosure B L := hz'
    have hmem : (⟨g q, hz⟩ : integralClosure B L) ∈ Submodule.span B (t : Set _) := by
      rw [ht]; exact Submodule.mem_top
    suffices H : ∀ z ∈ Submodule.span B (t : Set (integralClosure B L)),
        ∀ q : Pol s, g q = z → Φ q ∈ N from H _ hmem q rfl
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hzt =>
      intro q hq
      have : q = pre z := hginj (by rw [hq, hpre])
      rw [this]
      exact Submodule.subset_span ⟨⟨z, hzt⟩, rfl⟩
    | zero =>
      intro q hq
      have : q = 0 := hginj (by rw [hq]; simp)
      simp [this, Φ]
    | add z₁ z₂ _ _ h₁ h₂ =>
      intro q hq
      have : q = pre z₁ + pre z₂ := hginj (by rw [hq, map_add, hpre, hpre]; rfl)
      rw [this]
      simpa [Φ] using N.add_mem (h₁ _ (hpre z₁)) (h₂ _ (hpre z₂))
    | smul b z _ h =>
      intro q hq
      have : q = (b : Pol s) * pre z := hginj (by
        rw [hq, map_mul, hpre]
        rw [SetLike.val_smul, Algebra.smul_def, hBL]
        rfl)
      rw [this]
      obtain ⟨r, hr⟩ := coeff_zero_mem_of_mem_base a₀ s ha₀ b.property
      have hΦb := (base_good a₀ s ha₀ b.property).2
      have : Φ ((b : Pol s) * pre z) = r • Φ (pre z) := by
        simp only [Φ, coeff_single_one_mul, hΦb, zero_mul, add_zero, Algebra.smul_def, hr]
      rw [this]
      exact N.smul_mem r (h _ (hpre z))
  have heq : dual (s : Set A) = N := by
    refine le_antisymm (fun x hx => ?_) hN
    have := hΦ _ (isIntegral_C_mul_U a₀ s ha₀ ha₀s hx)
    have hc : Φ (C x * X none) = x := by
      simp only [Φ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_true, mul_one]
    rwa [hc] at this
  rw [heq]
  exact Submodule.fg_span (Set.finite_range _)

end Dual

section Krull

open GoldmanMori

variable {A : Type u} [CommRing A] [IsDomain A]

theorem mem_dual_iff_dvd {S : Set A} {n d : A} (hd : d ≠ 0) :
    algebraMap A (FractionRing A) n / algebraMap A (FractionRing A) d ∈ dual S ↔
      ∀ t ∈ S, d ∣ n * t := by
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hd' : algebraMap A (FractionRing A) d ≠ 0 := hinj.ne_iff' (map_zero _) |>.mpr hd
  refine forall₂_congr fun t _ => ⟨fun ⟨e, he⟩ => ⟨e, hinj ?_⟩, fun ⟨e, he⟩ => ⟨e, ?_⟩⟩
  · rw [map_mul, map_mul, he]
    field_simp
  · rw [div_mul_eq_mul_div, ← map_mul, he, map_mul, mul_div_cancel_left₀ _ hd']

/-- The divisorial closure `J_v` of an ideal, spelled as in `IsDivisorialIdeal`. -/
def vclos (J : Ideal A) : Ideal A where
  carrier := {x | ∀ a b : A, b ≠ 0 → (∀ i ∈ J, b ∣ a * i) → b ∣ x * a}
  add_mem' := fun hx hy a b hb h => by rw [add_mul]; exact dvd_add (hx a b hb h) (hy a b hb h)
  zero_mem' := fun a b _ _ => by simp
  smul_mem' := fun r x hx a b hb h => by
    rw [smul_eq_mul, mul_assoc]; exact Dvd.dvd.mul_left (hx a b hb h) r

omit [IsDomain A] in
theorem le_vclos (J : Ideal A) : J ≤ vclos J := fun x hx a b _ h => by
  rw [mul_comm]; exact h x hx

omit [IsDomain A] in
theorem vclos_mono {J J' : Ideal A} (h : J ≤ J') : vclos J ≤ vclos J' :=
  fun _ hx a b hb hab => hx a b hb fun i hi => hab i (h hi)

omit [IsDomain A] in
theorem isDivisorialIdeal_vclos (J : Ideal A) : IsDivisorialIdeal (vclos J) :=
  fun x hx a b hb hab => hx a b hb fun i hi => by
    rw [mul_comm]; exact hi a b hb hab

omit [IsDomain A] in
theorem vclos_le {J P : Ideal A} (hP : IsDivisorialIdeal P) (h : J ≤ P) : vclos J ≤ P :=
  fun x hx => hP x fun a b hb hab => hx a b hb fun i hi => hab i (h hi)

omit [IsDomain A] in
/-- In a Mori domain, every nonzero ideal `P` satisfies `J ⊆ P ⊆ J_v` for a finitely generated
`J ≠ 0` (so `P = J_v` when `P` is divisorial). -/
theorem exists_fg_vclos (hwf : WellFoundedGT {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    {P : Ideal A} (hP0 : P ≠ ⊥) :
    ∃ J : Ideal A, J.FG ∧ J ≠ ⊥ ∧ J ≤ P ∧ P ≤ vclos J := by
  have hne : ∀ J : Ideal A, J ≠ ⊥ → vclos J ≠ ⊥ := fun J hJ h =>
    hJ (le_bot_iff.mp (h ▸ le_vclos J))
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨M, ⟨J, hJfg, hJ0, hJP, hMJ⟩, hmax⟩ := hwf.has_min
    {I : {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I} |
      ∃ J : Ideal A, J.FG ∧ J ≠ ⊥ ∧ J ≤ P ∧ I.val = vclos J}
    ⟨⟨vclos (Ideal.span {p}), hne _ (by simpa using hp0), isDivisorialIdeal_vclos _⟩,
      Ideal.span {p}, Submodule.fg_span_singleton p, by simpa using hp0,
      (Ideal.span_singleton_le_iff_mem _).mpr hpP, rfl⟩
  refine ⟨J, hJfg, hJ0, hJP, fun y hy => ?_⟩
  by_contra hyJ
  let J₁ := J ⊔ Ideal.span {y}
  have hJ₁0 : J₁ ≠ ⊥ := fun h => hJ0 (le_bot_iff.mp (h ▸ le_sup_left))
  refine hmax ⟨vclos J₁, hne _ hJ₁0, isDivisorialIdeal_vclos _⟩
    ⟨J₁, Submodule.FG.sup hJfg (Submodule.fg_span_singleton y), hJ₁0,
      sup_le hJP ((Ideal.span_singleton_le_iff_mem _).mpr hy), rfl⟩ ?_
  change M.val < vclos J₁
  rw [hMJ]
  refine lt_of_le_of_ne (vclos_mono le_sup_left) fun h => hyJ ?_
  rw [h]
  exact le_vclos _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y))

/-- The dual of a divisorial `P = J_v` equals that of a finite generating set of `J`. -/
theorem dual_eq_of_le_vclos {P J : Ideal A} {s : Finset A} (hs : Ideal.span (s : Set A) = J)
    (hJP : J ≤ P) (hPJ : P ≤ vclos J) : dual (P : Set A) = dual (s : Set A) := by
  refine le_antisymm (fun x hx t ht => hx t (hJP (hs ▸ Ideal.subset_span ht))) fun x hx => ?_
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  rw [mem_dual_iff_dvd hd0] at hx ⊢
  have hJ : ∀ i ∈ J, d ∣ n * i := by
    intro i hi
    rw [← hs] at hi
    induction hi using Submodule.span_induction with
    | mem i hi => exact hx i hi
    | zero => simp
    | add i j _ _ hi hj => rw [mul_add]; exact dvd_add hi hj
    | smul r i _ hi => rw [smul_eq_mul, mul_left_comm]; exact Dvd.dvd.mul_left hi r
  intro q hq
  rw [mul_comm]
  exact hPJ hq n d hd0 hJ

variable [IsIntegrallyClosed A]

/-- **Local principality.**  If duals of finitely generated ideals are finitely generated, then
at a maximal divisorial ideal `P` of an integrally closed Mori domain there are `q ∈ P` and
`c ∉ P` with `c P ⊆ q A`, i.e. `P A_P = q A_P`. -/
theorem exists_local_generator
    (hwf : WellFoundedGT {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    (hfg : ∀ (s : Finset A) (a₀ : A), a₀ ∈ s → a₀ ≠ 0 → (dual (s : Set A)).FG)
    {P : Ideal A} (hP : IsMaxDiv P) :
    ∃ q ∈ P, ∃ c ∉ P, ∀ r ∈ P, ∃ e, c * r = q * e := by
  obtain ⟨hP0, hPtop, hPdiv, -⟩ := hP
  obtain ⟨J, hJfg, hJ0, hJP, hPJ⟩ := exists_fg_vclos hwf hP0
  obtain ⟨s, hs⟩ := hJfg
  have ha : ∃ a₀ ∈ s, a₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ0
    rw [← hs, Ideal.span_eq_bot]
    exact h
  obtain ⟨a₀, ha₀s, ha₀⟩ := ha
  have hD := dual_eq_of_le_vclos hs hJP hPJ
  have hDfg : (dual (P : Set A)).FG := hD ▸ hfg s a₀ ha₀s ha₀
  let ι := algebraMap A (FractionRing A)
  have hinj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  by_cases hcase : ∀ x ∈ dual (P : Set A), ∀ q ∈ P, ∃ p ∈ P, ι p = x * ι q
  · exfalso
    apply hPtop
    have h1 : (1 : FractionRing A) ∈ dual (P : Set A) := fun t _ => ⟨t, by simp⟩
    have hint : ∀ x ∈ dual (P : Set A), x ∈ ι.range := by
      intro x hx
      have hxi : IsIntegral A x := isIntegral_of_smul_mem_submodule (dual (P : Set A))
        (fun h => one_ne_zero (by rw [h] at h1; exact (Submodule.mem_bot A).mp h1)) hDfg x
        fun y hy t ht => by
          obtain ⟨p, hp, hpx⟩ := hcase x hx t ht
          obtain ⟨e, he⟩ := hy p hp
          exact ⟨e, by rw [he, hpx, smul_eq_mul]; ring⟩
      exact IsIntegrallyClosed.isIntegral_iff.mp hxi
    rw [Ideal.eq_top_iff_one]
    refine hPdiv 1 fun a b hb hab => ?_
    have hx : ι a / ι b ∈ dual (P : Set A) := (mem_dual_iff_dvd hb).mpr hab
    obtain ⟨r, hr⟩ := hint _ hx
    have hb' : ι b ≠ 0 := hinj.ne_iff' (map_zero _) |>.mpr hb
    refine ⟨r, hinj ?_⟩
    rw [one_mul, map_mul, hr, mul_div_cancel₀ _ hb']
  · push Not at hcase
    obtain ⟨x, hx, q, hq, hne⟩ := hcase
    obtain ⟨c, hc⟩ := hx q hq
    refine ⟨q, hq, c, fun hcP => hne c hcP hc, fun r hr => ?_⟩
    obtain ⟨e, he⟩ := hx r hr
    refine ⟨e, hinj ?_⟩
    rw [map_mul, map_mul, hc, he]
    ring

omit [IsIntegrallyClosed A] in
/-- Finitely many maximal divisorial ideals contain a given `u ≠ 0` (Barucci, Thm 3.3 (b)). -/
theorem finite_isMaxDiv_mem (hwf : WellFoundedGT {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    {u : A} (hu : u ≠ 0) : {P : Ideal A | IsMaxDiv P ∧ u ∈ P}.Finite := by
  classical
  have hT := wellFoundedLT_of_mem hu hwf
  have hgood : ∀ s : Finset (Ideal A), (∀ P ∈ s, IsMaxDiv P ∧ u ∈ P) →
      u ∈ s.inf id ∧ IsDivisorialIdeal (s.inf id) := fun s hs =>
    Finset.inf_induction (p := fun I : Ideal A => u ∈ I ∧ IsDivisorialIdeal I)
      ⟨Submodule.mem_top, isDivisorialIdeal_top⟩
      (fun _ h₁ _ h₂ => ⟨Ideal.mem_inf.mpr ⟨h₁.1, h₂.1⟩, isDivisorialIdeal_inf h₁.2 h₂.2⟩)
      fun P hPs => ⟨(hs P hPs).2, (hs P hPs).1.2.2.1⟩
  obtain ⟨I₀, ⟨s₀, hs₀, hI₀⟩, hmin⟩ := hT.has_min
    {I : {I : Ideal A // u ∈ I ∧ IsDivisorialIdeal I} |
      ∃ s : Finset (Ideal A), (∀ P ∈ s, IsMaxDiv P ∧ u ∈ P) ∧ I.val = s.inf id}
    ⟨⟨⊤, Submodule.mem_top, isDivisorialIdeal_top⟩, ∅, by simp, by simp⟩
  refine (s₀ : Set (Ideal A)).toFinite.subset fun P ⟨hPm, huP⟩ => ?_
  have hs' : ∀ Q ∈ insert P s₀, IsMaxDiv Q ∧ u ∈ Q := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact ⟨hPm, huP⟩
    · exact hs₀ Q hQ
  have hI₀P : I₀.val ≤ P := by
    by_contra hnot
    refine hmin ⟨(insert P s₀).inf id, hgood _ hs'⟩ ⟨insert P s₀, hs', rfl⟩ ?_
    change (insert P s₀).inf id < I₀.val
    rw [Finset.inf_insert, hI₀]
    refine lt_of_le_of_ne inf_le_right fun h => hnot ?_
    rw [hI₀, ← h]
    exact inf_le_left
  rw [hI₀] at hI₀P
  obtain ⟨Q, hQ, hQP⟩ := (hPm.isPrime.inf_le' (f := id)).mp hI₀P
  have := (hs₀ Q hQ).1.2.2.2 P hPm.2.2.1 hPm.2.1 hQP
  rw [Finset.mem_coe, this]
  exact hQ

/-- **Normal Mori domains whose finitely generated ideals have finitely generated duals are
Krull.** -/
theorem isKrullDomainPred_of_dual_fg
    (hwf : WellFoundedGT {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    (hfg : ∀ (s : Finset A) (a₀ : A), a₀ ∈ s → a₀ ≠ 0 → (dual (s : Set A)).FG) :
    IsKrullDomainPred A := by
  classical
  let ι := {P : Ideal A // IsMaxDiv P}
  have hgen : ∀ P : ι, ∃ q ∈ P.val, ∃ c ∉ P.val, ∀ r ∈ P.val, ∃ e, c * r = q * e :=
    fun P => exists_local_generator hwf hfg P.property
  choose q hqP c hcP hcq using hgen
  have hprime : ∀ P : ι, P.val.IsPrime := fun P => P.property.isPrime
  have hq0 : ∀ P : ι, q P ≠ 0 := by
    intro P h
    apply P.property.1
    rw [eq_bot_iff]
    intro r hr
    obtain ⟨e, he⟩ := hcq P r hr
    rw [h, zero_mul] at he
    have hc0 : c P ≠ 0 := fun h0 => hcP P (h0 ▸ P.val.zero_mem)
    exact (Submodule.mem_bot A).mpr ((mul_eq_zero.mp he).resolve_left hc0)
  -- Bounded divisibility by powers of the local generator.
  have hbound : ∀ (P : ι) {x : A}, x ≠ 0 → ∃ n, ¬ ∃ t ∉ P.val, q P ^ (n + 1) ∣ t * x := by
    intro P x hx
    let f : ℕ →o {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I} :=
      ⟨fun n => ⟨(Ideal.span {x}).colon {q P ^ n}, fun h => hx (by
          have : x ∈ (Ideal.span {x}).colon {q P ^ n} := by
            rw [Submodule.mem_colon_singleton, smul_eq_mul]
            exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)
          rwa [h, Ideal.mem_bot] at this),
        isDivisorialIdeal_colon (isDivisorialIdeal_span_singleton hx) _⟩,
      fun m n hmn r hr => by
        change r ∈ (Ideal.span {x}).colon {q P ^ m} at hr
        change r ∈ (Ideal.span {x}).colon {q P ^ n}
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
        rw [← Nat.add_sub_cancel' hmn, pow_add, ← mul_assoc]
        exact Ideal.mul_mem_right _ _ hr⟩
    obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hwf f
    refine ⟨N, fun ⟨t, ht, e, he⟩ => ht ?_⟩
    have hmem : e ∈ (Ideal.span {x}).colon {q P ^ (N + 1)} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
      exact ⟨t, by rw [mul_comm, ← he, mul_comm]⟩
    have heq := congrArg Subtype.val (hN (N + 1) (Nat.le_succ N))
    change (Ideal.span {x}).colon {q P ^ N} = (Ideal.span {x}).colon {q P ^ (N + 1)} at heq
    rw [← heq, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    have : t * x = q P * d * x := by
      rw [he, pow_succ]; linear_combination q P * hd
    rw [mul_right_cancel₀ hx this]
    exact P.val.mul_mem_right _ (hqP P)
  let v : ι → A → ℕ := fun P x =>
    if h : ∃ n, ¬ ∃ t ∉ P.val, q P ^ (n + 1) ∣ t * x then Nat.find h else 0
  have hv1 : ∀ P {x}, x ≠ 0 → ∃ t ∉ P.val, q P ^ v P x ∣ t * x := by
    intro P x hx
    have h := hbound P hx
    simp only [v]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rcases hk : Nat.find h with _ | k
    · exact ⟨1, fun h1 => P.property.2.1 ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
    · have := Nat.find_min h (show k < Nat.find h by omega)
      push Not at this
      exact this
  have hv2 : ∀ P {x}, x ≠ 0 → ¬ ∃ t ∉ P.val, q P ^ (v P x + 1) ∣ t * x := by
    intro P x hx
    have h := hbound P hx
    simp only [v]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Nat.find_spec h
  have hv3 : ∀ P {x n t}, x ≠ 0 → t ∉ P.val → q P ^ n ∣ t * x → n ≤ v P x := by
    intro P x n t hx ht hdvd
    by_contra hlt
    exact hv2 P hx ⟨t, ht, (pow_dvd_pow _ (by omega)).trans hdvd⟩
  have hv4 : ∀ P {x}, x ≠ 0 → ∃ t ∉ P.val, ∃ w ∉ P.val, t * x = q P ^ v P x * w := by
    intro P x hx
    obtain ⟨t, ht, w, hw⟩ := hv1 P hx
    refine ⟨t, ht, w, fun hwP => hv2 P hx ⟨c P * t, fun h => ?_, ?_⟩, hw⟩
    · rcases (hprime P).mem_or_mem h with h | h
      · exact hcP P h
      · exact ht h
    · obtain ⟨e, he⟩ := hcq P w hwP
      exact ⟨e, by rw [mul_assoc, hw, mul_left_comm, he, pow_succ]; ring⟩
  have hK : KrullFam.IsKrullFamily v := by
    refine ⟨fun P x y hx hy => ?_, fun P x y hx hy hxy => ?_, fun {a} ha => ?_,
      fun {a b} ha hb hab => ?_⟩
    · -- multiplicativity
      obtain ⟨t, ht, w, hw, he⟩ := hv4 P hx
      obtain ⟨t', ht', w', hw', he'⟩ := hv4 P hy
      have hprod : t * t' * (x * y) = q P ^ (v P x + v P y) * (w * w') := by
        rw [pow_add]; linear_combination (t' * y) * he + (q P ^ v P x * w) * he'
      have htt : t * t' ∉ P.val := fun h => ((hprime P).mem_or_mem h).elim ht ht'
      refine le_antisymm ?_ (hv3 P (mul_ne_zero hx hy) htt ⟨_, hprod⟩)
      by_contra hlt
      push Not at hlt
      obtain ⟨t'', ht'', hd⟩ := hv1 P (mul_ne_zero hx hy)
      have hd' : q P ^ (v P x + v P y) * q P ∣ q P ^ (v P x + v P y) * (t'' * (w * w')) := by
        rw [← pow_succ]
        refine (pow_dvd_pow _ hlt).trans ((hd.mul_left (t * t')).trans ⟨1, ?_⟩)
        linear_combination (-t'') * hprod
      have hdq := (mul_dvd_mul_iff_left (pow_ne_zero _ (hq0 P))).mp hd'
      have hmem := P.val.mem_of_dvd hdq (hqP P)
      rcases (hprime P).mem_or_mem hmem with h | h
      · exact ht'' h
      · exact ((hprime P).mem_or_mem h).elim hw hw'
    · -- ultrametric inequality
      obtain ⟨t, ht, e, he⟩ := hv1 P hx
      obtain ⟨t', ht', e', he'⟩ := hv1 P hy
      have htt : t * t' ∉ P.val := fun h => ((hprime P).mem_or_mem h).elim ht ht'
      refine hv3 P hxy htt ?_
      have h1 : q P ^ min (v P x) (v P y) ∣ t * x := (pow_dvd_pow _ (min_le_left _ _)).trans ⟨e, he⟩
      have h2 : q P ^ min (v P x) (v P y) ∣ t' * y :=
        (pow_dvd_pow _ (min_le_right _ _)).trans ⟨e', he'⟩
      have : t * t' * (x + y) = t' * (t * x) + t * (t' * y) := by ring
      rw [this]
      exact dvd_add (h1.mul_left _) (h2.mul_left _)
    · -- finite character
      refine ((finite_isMaxDiv_mem hwf ha).preimage Subtype.val_injective.injOn).subset ?_
      intro P hP
      refine ⟨P.property, ?_⟩
      obtain ⟨t, ht, hd⟩ := hv1 P ha
      have hpos : q P ∣ t * a := (dvd_pow_self _ hP).trans hd
      exact ((hprime P).mem_or_mem (P.val.mem_of_dvd hpos (hqP P))).resolve_left ht
    · -- the family defines `A`
      by_contra hba
      let I := (Ideal.span {b}).colon {a}
      have hI0 : I ≠ ⊥ := fun h => hb (by
        have : b ∈ I := by
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b)
        rwa [h, Ideal.mem_bot] at this)
      have hItop : I ≠ ⊤ := fun h => hba (by
        have : (1 : A) ∈ I := h ▸ Submodule.mem_top
        rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul,
          Ideal.mem_span_singleton] at this
        exact this)
      obtain ⟨P, hPm, hIP⟩ := exists_isMaxDiv hwf hI0 hItop
        (isDivisorialIdeal_colon (isDivisorialIdeal_span_singleton hb) a)
      let P' : ι := ⟨P, hPm⟩
      obtain ⟨t, ht, w, hw, he⟩ := hv4 P' hb
      obtain ⟨t', ht', e, he'⟩ := hv1 P' ha
      have hle := hab P'
      have hmem : w * t' ∈ I := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
        refine ⟨q P' ^ (v P' a - v P' b) * e * t, ?_⟩
        have hsplit : q P' ^ v P' a = q P' ^ v P' b * q P' ^ (v P' a - v P' b) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        calc w * t' * a = w * (t' * a) := by ring
          _ = w * (q P' ^ v P' a * e) := by rw [he']
          _ = q P' ^ (v P' a - v P' b) * e * (q P' ^ v P' b * w) := by rw [hsplit]; ring
          _ = q P' ^ (v P' a - v P' b) * e * (t * b) := by rw [he]
          _ = b * (q P' ^ (v P' a - v P' b) * e * t) := by ring
      rcases hPm.isPrime.mem_or_mem (hIP hmem) with h | h
      · exact hw h
      · exact ht' h
  exact KrullFam.isKrullDomainPred hK

end Krull

end NormalJapaneseMori

variable {R : Type u} [Ring R]

/-- **T_101522** (matching `T_101522/LOG.yaml`, `0:122 ∧ 0:127 ∧ 0:139 ⟹ 0:130`): *a normal
universally Japanese Mori domain is a Krull domain.* -/
@[dart_ring_theorem]
theorem T_101522 : P_122 R ∧ P_127 R ∧ P_139 R → P_130 R := by
  rintro ⟨⟨hc, hd, hwf⟩, ⟨_, _, hic⟩, ⟨_, hJ⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  have : IsIntegrallyClosed R := hic
  exact ⟨hc, hd, NormalJapaneseMori.isKrullDomainPred_of_dual_fg hwf
    fun s a₀ ha₀s ha₀ => NormalJapaneseMori.dual_fg a₀ s hJ ha₀s ha₀⟩

end DartLean
