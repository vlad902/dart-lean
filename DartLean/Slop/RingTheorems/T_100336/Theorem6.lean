module

public import DartLean.Slop.RingTheorems.T_100336.SmoothFibre
public import DartLean.Slop.Valuation.PruferIntegralClosure
public import DartLean.Slop.Valuation.IntegralClosure
public import DartLean.Slop.Valuation.Gauss
public import DartLean.Slop.RingTheorems.T_100336.NaiveDualizing
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

@[expose] public section

/-!
# Lyu's Theorem 6 for absolutely integrally closed Prüfer domains

Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, Theorem 6 (§3.3).  The local data at `𝔪P`, the
special fibres and the spreading
argument come first; the theorem is at the end of the file.
-/

/-!
## The local data at `𝔪P` (Lyu Theorem 6)

`P = D[x₁,…,xₙ]`, `L ⊇ K = Frac P` finite, `𝔭 = 𝔪P` for a prime `𝔪` of `D`, `O = P_𝔭`.  For a
`P`-subalgebra `B ⊆ L`, `locSub 𝔭 B = {x ∈ L | ∃ t ∉ 𝔭, t x ∈ B}` is `B_𝔭` as an `O`-subalgebra of
`L` (`isLocalization_locSub`).  `RRed 𝔪 B` is the elementwise statement "`𝔪B_𝔭` is radical", which
is equivalent to `κ(O) ⊗_O B_𝔭` being reduced (`isReduced_iff_rRed`).
-/

open IsLocalRing TensorProduct MvPolynomial

universe u

namespace DartLean

namespace T100336

namespace Theorem6

variable {D : Type u} [CommRing D] {n : ℕ}

section LocSub

variable {L : Type u} [Field L] [Algebra (MvPolynomial (Fin n) D) L] (𝔭 : Ideal (MvPolynomial (Fin n) D)) [𝔭.IsPrime]
  [Algebra (Localization.AtPrime 𝔭) L] [IsScalarTower (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) L]

theorem one_notMem_prime : (1 : (MvPolynomial (Fin n) D)) ∉ 𝔭 := fun h => ‹𝔭.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr h)

/-- `B_𝔭 = {x ∈ L | ∃ t ∉ 𝔭, t x ∈ B}` as an `O`-subalgebra of `L`. -/
def locSub (B : Subalgebra (MvPolynomial (Fin n) D) L) : Subalgebra (Localization.AtPrime 𝔭) L where
  carrier := {x | ∃ t ∉ 𝔭, algebraMap (MvPolynomial (Fin n) D) L t * x ∈ B}
  mul_mem' := by
    rintro x y ⟨t, ht, hx⟩ ⟨t', ht', hy⟩
    refine ⟨t * t', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht ht', ?_⟩
    have : algebraMap (MvPolynomial (Fin n) D) L (t * t') * (x * y) =
        (algebraMap (MvPolynomial (Fin n) D) L t * x) * (algebraMap (MvPolynomial (Fin n) D) L t' * y) := by rw [map_mul]; ring
    rw [this]; exact B.mul_mem hx hy
  one_mem' := ⟨1, one_notMem_prime 𝔭, by simp⟩
  add_mem' := by
    rintro x y ⟨t, ht, hx⟩ ⟨t', ht', hy⟩
    refine ⟨t * t', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht ht', ?_⟩
    have : algebraMap (MvPolynomial (Fin n) D) L (t * t') * (x + y) = algebraMap (MvPolynomial (Fin n) D) L t' * (algebraMap (MvPolynomial (Fin n) D) L t * x) +
        algebraMap (MvPolynomial (Fin n) D) L t * (algebraMap (MvPolynomial (Fin n) D) L t' * y) := by rw [map_mul]; ring
    rw [this]
    exact B.add_mem (B.mul_mem (B.algebraMap_mem t') hx) (B.mul_mem (B.algebraMap_mem t) hy)
  zero_mem' := ⟨1, one_notMem_prime 𝔭, by simp⟩
  algebraMap_mem' := by
    intro o
    obtain ⟨⟨p, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl o
    refine ⟨t, ht, ?_⟩
    have h := IsLocalization.mk'_spec' (Localization.AtPrime 𝔭) p (⟨t, ht⟩ : 𝔭.primeCompl)
    have : algebraMap (MvPolynomial (Fin n) D) L t * algebraMap (Localization.AtPrime 𝔭) L
        (IsLocalization.mk' (Localization.AtPrime 𝔭) p ⟨t, ht⟩) =
          algebraMap (MvPolynomial (Fin n) D) L p := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) L t,
        ← map_mul]
      exact (congrArg (algebraMap _ L) h).trans
        (IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) L p).symm
    rw [this]; exact B.algebraMap_mem p

theorem mem_locSub_iff (B : Subalgebra (MvPolynomial (Fin n) D) L) (x : L) :
    x ∈ locSub 𝔭 B ↔ ∃ t ∉ 𝔭, algebraMap (MvPolynomial (Fin n) D) L t * x ∈ B := Iff.rfl

theorem le_locSub (B : Subalgebra (MvPolynomial (Fin n) D) L) : B ≤ (locSub 𝔭 B).restrictScalars (MvPolynomial (Fin n) D) :=
  fun b hb => ⟨1, one_notMem_prime 𝔭, by simp [hb]⟩

/-- The inclusion `B → B_𝔭`. -/
noncomputable def locSubι (B : Subalgebra (MvPolynomial (Fin n) D) L) : B →+* locSub 𝔭 B :=
  (Subalgebra.inclusion (le_locSub 𝔭 B)).toRingHom

@[simp]
theorem coe_locSubι (B : Subalgebra (MvPolynomial (Fin n) D) L) (b : B) :
    (locSubι 𝔭 B b : L) = b := rfl

theorem locSubι_injective (B : Subalgebra (MvPolynomial (Fin n) D) L) :
    Function.Injective (locSubι 𝔭 B) := fun b b' h =>
  Subtype.ext (by simpa using congrArg (fun z : locSub 𝔭 B => (z : L)) h)

theorem isLocalization_locSub (B : Subalgebra (MvPolynomial (Fin n) D) L) :
    letI := (locSubι 𝔭 B).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl) (locSub 𝔭 B) := by
  let := (locSubι 𝔭 B).toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩⟩
    have : algebraMap B (locSub 𝔭 B) (algebraMap (MvPolynomial (Fin n) D) B t) =
        algebraMap (Localization.AtPrime 𝔭) (locSub 𝔭 B) (algebraMap (MvPolynomial (Fin n) D) _ t) := by
      apply Subtype.ext
      simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact (IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨t, ht⟩ : 𝔭.primeCompl)).map _
  · rintro ⟨x, ⟨t, ht, hx⟩⟩
    refine ⟨(⟨_, hx⟩, ⟨algebraMap (MvPolynomial (Fin n) D) B t, t, ht, rfl⟩), Subtype.ext ?_⟩
    simp [RingHom.algebraMap_toAlgebra, mul_comm]
  · intro b b' h
    exact ⟨1, by simpa using locSubι_injective 𝔭 B h⟩

end LocSub

section RRed

variable {L : Type u} [Field L] [Algebra (MvPolynomial (Fin n) D) L] [Algebra D L] [IsScalarTower D (MvPolynomial (Fin n) D) L]

/-- "`𝔪 B_{𝔪P}` is radical", elementwise. -/
def RRed (𝔪 : Ideal D) (B : Subalgebra (MvPolynomial (Fin n) D) L) : Prop :=
  ∀ z : B, (∃ N : ℕ, z ^ N ∈ 𝔪.map (algebraMap D B)) →
    ∃ t ∉ gaussIdeal (Fin n) 𝔪, algebraMap (MvPolynomial (Fin n) D) B t * z ∈ 𝔪.map (algebraMap D B)

variable (𝔪 : Ideal D) [𝔪.IsPrime]
  [Algebra (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) L]
  [IsScalarTower (MvPolynomial (Fin n) D) (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) L]

theorem map_maximalIdeal_locSub (B : Subalgebra (MvPolynomial (Fin n) D) L) :
    letI := (locSubι (gaussIdeal (Fin n) 𝔪) B).toAlgebra
    (maximalIdeal (Localization.AtPrime (gaussIdeal (Fin n) 𝔪))).map
        (algebraMap _ (locSub (gaussIdeal (Fin n) 𝔪) B)) =
      (𝔪.map (algebraMap D B)).map (algebraMap B (locSub (gaussIdeal (Fin n) 𝔪) B)) := by
  let := (locSubι (gaussIdeal (Fin n) 𝔪) B).toAlgebra
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  change ((𝔪.map (C : D →+* MvPolynomial (Fin n) D)).map (algebraMap _ _)).map _ = _
  rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
  congr 1
  refine RingHom.ext fun d => Subtype.ext ?_
  simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, coe_locSubι,
    Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply D (MvPolynomial (Fin n) D) L, MvPolynomial.algebraMap_eq]

theorem isReduced_iff_rRed (B : Subalgebra (MvPolynomial (Fin n) D) L) :
    IsReduced (ResidueField (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) ⊗[Localization.AtPrime
      (gaussIdeal (Fin n) 𝔪)] locSub (gaussIdeal (Fin n) 𝔪) B) ↔ RRed 𝔪 B := by
  let := (locSubι (gaussIdeal (Fin n) 𝔪) B).toAlgebra
  have := isLocalization_locSub (gaussIdeal (Fin n) 𝔪) B
  refine (isReduced_residueField_tensor_iff_isRadical
    (O := Localization.AtPrime (gaussIdeal (Fin n) 𝔪))
    (S := locSub (gaussIdeal (Fin n) 𝔪) B)).trans ?_
  rw [map_maximalIdeal_locSub]
  rw [isRadical_map_iff (Algebra.algebraMapSubmonoid B (gaussIdeal (Fin n) 𝔪).primeCompl)
    (𝔪.map (algebraMap D B)) (S := locSub (gaussIdeal (Fin n) 𝔪) B)]
  unfold RRed
  refine forall_congr' fun z => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨_, ⟨t, ht, rfl⟩, h⟩

end RRed

end Theorem6

end T100336

/-!
## The special fibres at `𝔪P` (Lyu Theorem 6)

`P = D[x₁,…,xₙ]` with `D` Prüfer, `L ⊇ K = Frac P` finite, `𝔪 ⊆ D` maximal, `O = P_{𝔪P}`
(`≅ D_𝔪(x)`, a valuation ring).

* `exists_finset_integral` — if `O` is N-2, finitely many `P`-integral `g ∈ L` generate a
  `P`-algebra `B` with `B_{𝔪P} = ` the integral closure of `O` in `L`.
* `rRed_of_integral` — for such `B`, `𝔪B_{𝔪P}` is radical (`isReduced_of_finite_integralClosure`:
  `𝔪_O` is idempotent since
  `Frac D` is algebraically closed).
* `integral_mem_of_rRed` — conversely, if `𝔪B_{𝔪P}` is radical and `B` is finite over `P` and
  spans `L`, then every `P`-integral `y ∈ L` has `t y ∈ B` for some `t ∉ 𝔪P`
  (`integralClosure_le_of_isReduced`, the
  reduced-fibre criterion).
-/

namespace T100336

namespace Theorem6

variable {D : Type u} [CommRing D] [IsDomain D] {n : ℕ}

section Setup

variable (K : Type u) [Field K] [Algebra (MvPolynomial (Fin n) D) K]
  [IsFractionRing (MvPolynomial (Fin n) D) K]

/-- `P_𝔭 → K = Frac P`. -/
@[instance_reducible]
noncomputable def algK (𝔭 : Ideal (MvPolynomial (Fin n) D)) [𝔭.IsPrime] :
    Algebra (Localization.AtPrime 𝔭) K :=
  (IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap (MvPolynomial (Fin n) D) K)
    fun t => IsLocalization.map_units K (⟨t.val, mem_nonZeroDivisors_of_ne_zero fun h =>
      t.property (h ▸ 𝔭.zero_mem)⟩ : nonZeroDivisors (MvPolynomial (Fin n) D))).toAlgebra

theorem isScalarTower_algK (𝔭 : Ideal (MvPolynomial (Fin n) D)) [𝔭.IsPrime] :
    letI := algK K 𝔭
    IsScalarTower (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) K := by
  let := algK K 𝔭
  exact .of_algebraMap_eq fun p => (IsLocalization.lift_eq (M := 𝔭.primeCompl) _ p).symm

end Setup

/-- `D[x]_{𝔪P} ≅ D_𝔪(x)` is a valuation ring. -/
theorem valuationRing_atGauss (hpr : IsPrufer D) (𝔪 : Ideal D) [𝔪.IsPrime] :
    ValuationRing (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_gaussLoc_localization D 𝔪 n
  have := valuationRing_localization_atPrime hpr 𝔪
  exact Function.Surjective.valuationRing e.symm.toRingHom e.symm.surjective

/-- Square roots: a prime of `D` with `Frac D` algebraically closed is idempotent. -/
theorem le_mul_self_of_isAlgClosed (hpr : IsPrufer D) [IsAlgClosed (FractionRing D)]
    (𝔪 : Ideal D) [𝔪.IsPrime] : 𝔪 ≤ 𝔪 * 𝔪 := fun a ha => by
  have := isIntegrallyClosed_of_isPrufer hpr
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap D (FractionRing D) a) two_pos
  have hint : IsIntegral D z := ⟨Polynomial.X ^ 2 - Polynomial.C a,
    Polynomial.monic_X_pow_sub_C a two_ne_zero, by simp [hz]⟩
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hc : c * c = a := IsFractionRing.injective D (FractionRing D) (by rw [map_mul, ← hz, sq])
  have hcI : c ∈ 𝔪 := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› (hc.symm ▸ ha : c * c ∈ 𝔪) with h | h <;> exact h
  exact hc ▸ Ideal.mul_mem_mul hcI hcI

/-- The maximal ideal of `D[x]_{𝔪P}` is idempotent. -/
theorem isIdempotentElem_maximalIdeal_atGauss (hpr : IsPrufer D) [IsAlgClosed (FractionRing D)]
    (𝔪 : Ideal D) [𝔪.IsPrime] :
    IsIdempotentElem (maximalIdeal (Localization.AtPrime (gaussIdeal (Fin n) 𝔪))) := by
  have h : maximalIdeal (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) =
      𝔪.map ((algebraMap _ _).comp (C : D →+* MvPolynomial (Fin n) D)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_map]; rfl
  unfold IsIdempotentElem
  rw [h, ← Ideal.map_mul]
  exact le_antisymm (Ideal.map_mono Ideal.mul_le_right)
    (Ideal.map_mono (le_mul_self_of_isAlgClosed hpr 𝔪))

/-- A finite free `O`-subalgebra of `L` spanning `L` over `K = Frac O` has rank `[L : K]`. -/
theorem finrank_subalgebra_eq {O : Type*} (K : Type*) {L : Type*} [CommRing O] [IsDomain O]
    [Field K] [Field L] [Algebra O K] [IsFractionRing O K] [Algebra O L] [Algebra K L]
    [IsScalarTower O K L] (S : Subalgebra O L) [Module.Free O S] [Module.Finite O S]
    (hspan : Submodule.span K (S : Set L) = ⊤) :
    Module.finrank O S = Module.finrank K L := by
  let b := Module.Free.chooseBasis O S
  have hli : LinearIndependent O (fun i => (b i : L)) :=
    b.linearIndependent.map' (Subalgebra.toSubmodule S).subtype (Submodule.ker_subtype _)
  have hliK : LinearIndependent K (fun i => (b i : L)) :=
    (LinearIndependent.iff_fractionRing O K).mp hli
  have hspK : Submodule.span K (Set.range fun i => (b i : L)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro x hx
    have h1 := Submodule.apply_mem_span_image_of_mem_span (Subalgebra.toSubmodule S).subtype
      (b.mem_span (⟨x, hx⟩ : S))
    rw [← Set.range_comp] at h1
    exact Submodule.span_le_restrictScalars O K _ h1
  rw [Module.finrank_eq_card_chooseBasisIndex,
    Module.finrank_eq_card_basis (Module.Basis.mk hliK hspK.ge)]

/-- The residue field of an integrally closed local domain with algebraically closed fraction field is
algebraically closed.  (Same as `isAlgClosed_residueField` in
`KuhlmannStability/RankReduction/Composite.lean`.) -/
theorem isAlgClosed_residueField' {V : Type u} [CommRing V] [IsDomain V] [IsLocalRing V]
    [IsIntegrallyClosed V]
    [IsAlgClosed (FractionRing V)] : IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hqp, hdeg, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.lifts_iff_coeff_lifts _ |>.2 fun n => residue_surjective _) hp
  have hq0 : (q.map (algebraMap V (FractionRing V))).degree ≠ 0 := by
    rw [hq.degree_map, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hq0
  have hint : IsIntegral V z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map,
    ← Polynomial.aeval_def] at hz⟩
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue V c, ?_⟩
  have : q.eval c = 0 := by
    apply IsFractionRing.injective V (FractionRing V)
    rw [map_zero, ← Polynomial.eval_map_apply, ← Polynomial.IsRoot.def.1 hz]
  rw [← hqp, Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]

section Main

variable {K L : Type u} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) D) K]
  [IsFractionRing (MvPolynomial (Fin n) D) K] [Algebra (MvPolynomial (Fin n) D) L] [Algebra K L]
  [IsScalarTower (MvPolynomial (Fin n) D) K L]

/-- The standard algebra structures around `O = P_𝔭`. -/
theorem exists_locStructure (𝔭 : Ideal (MvPolynomial (Fin n) D)) [𝔭.IsPrime] :
    ∃ (_ : Algebra (Localization.AtPrime 𝔭) K) (_ : Algebra (Localization.AtPrime 𝔭) L),
      IsScalarTower (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) K ∧
      IsScalarTower (Localization.AtPrime 𝔭) K L ∧
      IsScalarTower (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) L ∧
      IsFractionRing (Localization.AtPrime 𝔭) K := by
  let := algK K 𝔭
  let : Algebra (Localization.AtPrime 𝔭) L :=
    ((algebraMap K L).comp (algebraMap (Localization.AtPrime 𝔭) K)).toAlgebra
  have h1 := isScalarTower_algK K 𝔭
  have h2 : IsScalarTower (Localization.AtPrime 𝔭) K L := .of_algebraMap_eq' rfl
  have h3 : IsScalarTower (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) L :=
    .of_algebraMap_eq fun p => by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) K,
        ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) K L]
  exact ⟨_, _, h1, h2, h3,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔭.primeCompl _ K⟩

omit [IsDomain D] in
variable (L) in
theorem isIntegral_of_mul (𝔭 : Ideal (MvPolynomial (Fin n) D)) [𝔭.IsPrime]
    [Algebra (Localization.AtPrime 𝔭) L] [IsScalarTower (MvPolynomial (Fin n) D)
      (Localization.AtPrime 𝔭) L] {t : MvPolynomial (Fin n) D} (ht : t ∉ 𝔭) {x : L}
    (h : IsIntegral (Localization.AtPrime 𝔭) (algebraMap (MvPolynomial (Fin n) D) L t * x)) :
    IsIntegral (Localization.AtPrime 𝔭) x := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨t, ht⟩ : 𝔭.primeCompl)
  have : x = algebraMap (Localization.AtPrime 𝔭) L (↑(u⁻¹) : Localization.AtPrime 𝔭) *
      (algebraMap (MvPolynomial (Fin n) D) L t * x) := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (Localization.AtPrime 𝔭) L t,
      ← mul_assoc, ← map_mul]
    change x = algebraMap _ L ((↑(u⁻¹) : Localization.AtPrime 𝔭) *
      algebraMap _ _ (⟨t, ht⟩ : 𝔭.primeCompl).val) * x
    rw [← hu, Units.inv_mul, map_one, one_mul]
  rw [this]
  exact isIntegral_algebraMap.mul h

/-- **Generators of `B'_{𝔪P}`.** -/
theorem exists_finset_integral [FiniteDimensional K L] (𝔭 : Ideal (MvPolynomial (Fin n) D))
    [𝔭.IsPrime] (hN2 : IsN2 (Localization.AtPrime 𝔭)) :
    ∃ G : Finset L, (∀ g ∈ G, IsIntegral (MvPolynomial (Fin n) D) g) ∧
      ∀ x : L, (∃ t ∉ 𝔭, IsIntegral (MvPolynomial (Fin n) D)
          (algebraMap (MvPolynomial (Fin n) D) L t * x)) →
        ∃ t ∉ 𝔭, algebraMap (MvPolynomial (Fin n) D) L t * x ∈
          Algebra.adjoin (MvPolynomial (Fin n) D) (G : Set L) := by
  classical
  obtain ⟨_, _, _, _, _, _⟩ := exists_locStructure (K := K) (L := L) 𝔭
  have hfin : Module.Finite (Localization.AtPrime 𝔭)
      (integralClosure (Localization.AtPrime 𝔭) L) := hN2 K L inferInstance
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hm : ∀ z : integralClosure (Localization.AtPrime 𝔭) L, ∃ m : 𝔭.primeCompl,
      IsIntegral (MvPolynomial (Fin n) D) (m • (z : L)) := fun z =>
    IsIntegral.exists_multiple_integral_of_isLocalization 𝔭.primeCompl (z : L) z.property
  choose m hm using hm
  refine ⟨s.image fun z => algebraMap (MvPolynomial (Fin n) D) L (m z) * z, ?_, ?_⟩
  · intro g hg
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hg
    simpa [Submonoid.smul_def, Algebra.smul_def] using hm z
  · rintro x ⟨t, ht, hx⟩
    let A := Algebra.adjoin (MvPolynomial (Fin n) D)
      ((s.image fun z => algebraMap (MvPolynomial (Fin n) D) L (m z) * z : Finset L) : Set L)
    have hxO : IsIntegral (Localization.AtPrime 𝔭) x :=
      isIntegral_of_mul L 𝔭 ht hx.tower_top
    have hz : ∀ z ∈ s, (z : L) ∈ locSub 𝔭 A := fun z hz =>
      ⟨m z, (m z).property, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))⟩
    have hmem : (⟨x, hxO⟩ : integralClosure (Localization.AtPrime 𝔭) L) ∈
        Submodule.span (Localization.AtPrime 𝔭) (s : Set _) := hs ▸ Submodule.mem_top
    have key : ∀ y ∈ Submodule.span (Localization.AtPrime 𝔭) (s : Set _),
        ((y : integralClosure (Localization.AtPrime 𝔭) L) : L) ∈ locSub 𝔭 A := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hz y hy
      | zero => exact (locSub 𝔭 A).zero_mem
      | add y y' _ _ h h' => exact (locSub 𝔭 A).add_mem h h'
      | smul o y _ h => exact (locSub 𝔭 A).smul_mem h o
    exact key _ hmem

variable [Algebra D L] [IsScalarTower D (MvPolynomial (Fin n) D) L]

/-- **The special fibre at `𝔪P` is reduced** (`isReduced_of_finite_integralClosure`). -/
theorem rRed_of_integral (hpr : IsPrufer D) [IsAlgClosed (FractionRing D)] [FiniteDimensional K L]
    (𝔪 : Ideal D) [𝔪.IsPrime] (hN2 : IsN2 (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)))
    (B : Subalgebra (MvPolynomial (Fin n) D) L)
    (hBint : ∀ b ∈ B, IsIntegral (MvPolynomial (Fin n) D) b)
    (hB : ∀ x : L, (∃ t ∉ gaussIdeal (Fin n) 𝔪, IsIntegral (MvPolynomial (Fin n) D)
          (algebraMap (MvPolynomial (Fin n) D) L t * x)) →
        ∃ t ∉ gaussIdeal (Fin n) 𝔪, algebraMap (MvPolynomial (Fin n) D) L t * x ∈ B) :
    RRed 𝔪 B := by
  obtain ⟨_, _, _, _, _, _⟩ := exists_locStructure (K := K) (L := L) (gaussIdeal (Fin n) 𝔪)
  have := valuationRing_atGauss (n := n) hpr 𝔪
  have hfin : Module.Finite (Localization.AtPrime (gaussIdeal (Fin n) 𝔪))
      (integralClosure (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) L) := hN2 K L inferInstance
  have hred := isReduced_of_finite_integralClosure (K := K) (L := L)
    (isIdempotentElem_maximalIdeal_atGauss (n := n) hpr 𝔪)
  have heq : locSub (gaussIdeal (Fin n) 𝔪) B =
      integralClosure (Localization.AtPrime (gaussIdeal (Fin n) 𝔪)) L := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      exact isIntegral_of_mul L _ ht (hBint _ hx).tower_top
    · intro hx
      obtain ⟨⟨m, hm⟩, hmx⟩ :=
        IsIntegral.exists_multiple_integral_of_isLocalization (gaussIdeal (Fin n) 𝔪).primeCompl x hx
      obtain ⟨t, ht, htx⟩ := hB x ⟨m, hm, by simpa [Submonoid.smul_def, Algebra.smul_def] using hmx⟩
      exact ⟨t, ht, htx⟩
  rw [← heq] at hred
  exact (isReduced_iff_rRed 𝔪 B).mp hred

/-- **The reduced-fibre criterion at `𝔪P`** (`integralClosure_le_of_isReduced`). -/
theorem integral_mem_of_rRed (hpr : IsPrufer D) [FiniteDimensional K L]
    (𝔪 : Ideal D) [𝔪.IsPrime] (B : Subalgebra (MvPolynomial (Fin n) D) L)
    (hBfin : (Subalgebra.toSubmodule B).FG)
    (hspan : Submodule.span K (B : Set L) = ⊤) (hred : RRed 𝔪 B) :
    ∀ y : L, IsIntegral (MvPolynomial (Fin n) D) y →
      ∃ t ∉ gaussIdeal (Fin n) 𝔪, algebraMap (MvPolynomial (Fin n) D) L t * y ∈ B := by
  obtain ⟨_, _, _, _, _, _⟩ := exists_locStructure (K := K) (L := L) (gaussIdeal (Fin n) 𝔪)
  have := valuationRing_atGauss (n := n) hpr 𝔪
  set O := Localization.AtPrime (gaussIdeal (Fin n) 𝔪)
  set S := locSub (gaussIdeal (Fin n) 𝔪) B
  have hinjO : Function.Injective (algebraMap O L) := by
    rw [IsScalarTower.algebraMap_eq O K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective O K)
  -- finiteness
  obtain ⟨s, hs⟩ := hBfin
  have hSspan : Subalgebra.toSubmodule S = Submodule.span O (s : Set L) := by
    refine le_antisymm (fun x ⟨t, ht, hx⟩ => ?_) (Submodule.span_le.mpr fun x hx =>
      le_locSub (gaussIdeal (Fin n) 𝔪) B
      (show x ∈ Subalgebra.toSubmodule B from hs ▸ Submodule.subset_span hx))
    have hx' : algebraMap (MvPolynomial (Fin n) D) L t * x ∈ Submodule.span O (s : Set L) :=
      Submodule.span_le_restrictScalars (MvPolynomial (Fin n) D) O (s : Set L)
        (hs ▸ hx : _ ∈ Submodule.span (MvPolynomial (Fin n) D) (s : Set L))
    obtain ⟨u, hu⟩ := IsLocalization.map_units O (⟨t, ht⟩ : (gaussIdeal (Fin n) 𝔪).primeCompl)
    have : x = (↑(u⁻¹) : O) • (algebraMap (MvPolynomial (Fin n) D) L t * x) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) O L t,
        ← mul_assoc, ← map_mul]
      change x = algebraMap O L ((↑(u⁻¹) : O) *
        algebraMap _ _ (⟨t, ht⟩ : (gaussIdeal (Fin n) 𝔪).primeCompl).val) * x
      rw [← hu, Units.inv_mul, map_one, one_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hx'
  have hSfin : Module.Finite O S :=
    (Module.Finite.iff_fg (N := Subalgebra.toSubmodule S)).mpr (hSspan ▸ Submodule.fg_span s.finite_toSet)
  have : Module.IsTorsionFree O ↥S :=
    (Module.isTorsionFree_iff_smul_eq_zero (R := O) (M := ↥S)).mpr fun r x h => by
    have h' : algebraMap O L r * (x : L) = 0 := by
      have := congrArg Subtype.val h
      simpa [Algebra.smul_def] using this
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl (hinjO (by simpa using h0))
    · exact Or.inr (Subtype.ext h0)
  have hSfree : Module.Free O S := free_of_isTorsionFree_of_valuationRing S
  -- rank
  have hrank : Module.finrank O S = Module.finrank K L := by
    refine finrank_subalgebra_eq K S ?_
    rw [eq_top_iff, ← hspan]
    exact Submodule.span_mono fun x hx => le_locSub (gaussIdeal (Fin n) 𝔪) B hx
  have hredS : IsReduced (ResidueField O ⊗[O] S) := (isReduced_iff_rRed 𝔪 B).mpr hred
  have hle := integralClosure_le_of_isReduced (K := K) S hrank hredS
  intro y hy
  exact hle (hy.tower_top : IsIntegral O y)

end Main

end Theorem6

end T100336

/-!
## Spreading normality from `𝔪P` to a neighbourhood (Lyu Theorem 6)

The "`C_f`-trick" (a `D_𝔪(x)`-basis of `B'_{𝔪P}` spans a ring `C_f` finite free over `P_f`, hence
finitely presented over `D`), with `B = P[g₁,…,g_r]` itself in place of `C_f`:
`B` is finite and `D`-torsion-free over `P = D[x]`, hence finitely presented over `P` (053G over
a Prüfer base, `finitePresentation_of_forall_smul_eq_zero`) and flat over `D`.  At every prime `q`
of `B` over `𝔪P` the fibre `B_q/𝔪B_q` is
the field `κ(q)` (`isReduced_of_finite_integralClosure` + incomparability), separable over the
algebraically closed `κ(𝔪)`, so
`D → B` is smooth at `q` (`isSmoothAt_of_forall_mem`).  The image in `Spec P` of the closed
non-smooth locus is closed (finite map) and misses `𝔪P`, so some `h ∉ 𝔪P` has `D(h)` inside the
complement; over `𝔪'P ∈ D(h)` the fibres are reduced (TauCeti `isReduced_of_smooth`) and the
reduced-fibre criterion `integralClosure_le_of_isReduced` applies.
-/

namespace T100336

namespace Theorem6

variable {D : Type u} [CommRing D] [IsDomain D] {n : ℕ}

omit [IsDomain D] in
theorem comap_C_gaussIdeal (𝔪 : Ideal D) :
    (gaussIdeal (Fin n) 𝔪).comap (C : D →+* MvPolynomial (Fin n) D) = 𝔪 := by
  ext a
  rw [Ideal.mem_comap, mem_gaussIdeal_iff]
  refine ⟨fun h => by simpa using h 0, fun h d => ?_⟩
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact h
  · exact 𝔪.zero_mem

variable {K L : Type u} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) D) K]
  [IsFractionRing (MvPolynomial (Fin n) D) K] [Algebra (MvPolynomial (Fin n) D) L] [Algebra K L]
  [IsScalarTower (MvPolynomial (Fin n) D) K L] [Algebra D L]
  [IsScalarTower D (MvPolynomial (Fin n) D) L]

omit [IsDomain D] in
theorem gaussIdeal_le_comap_map (B : Subalgebra (MvPolynomial (Fin n) D) L) (𝔪 : Ideal D) :
    gaussIdeal (Fin n) 𝔪 ≤
      (𝔪.map (algebraMap D B)).comap (algebraMap (MvPolynomial (Fin n) D) B) := by
  rw [gaussIdeal, Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have : (algebraMap (MvPolynomial (Fin n) D) B).comp C = algebraMap D B := by
    rw [IsScalarTower.algebraMap_eq D (MvPolynomial (Fin n) D) B, MvPolynomial.algebraMap_eq]
  rw [this]
  exact Ideal.le_comap_map

/-- **Lyu Theorem 6, the local step.**  For a maximal `𝔪` with `D[x]_{𝔪P}` N-2 there are finitely
many `P`-integral `g ∈ L` and `h ∉ 𝔪P` such that for every maximal `𝔪'` with `h ∉ 𝔪'P`, every
`P`-integral `y ∈ L` has `t y ∈ P[g]` for some `t ∉ 𝔪'P`. -/
theorem exists_local (hpr : IsPrufer D) [IsAlgClosed (FractionRing D)] [FiniteDimensional K L]
    (𝔪 : Ideal D) [𝔪.IsMaximal] (hN2 : IsN2 (Localization.AtPrime (gaussIdeal (Fin n) 𝔪))) :
    ∃ G : Finset L, (∀ g ∈ G, IsIntegral (MvPolynomial (Fin n) D) g) ∧
      ∃ h : MvPolynomial (Fin n) D, h ∉ gaussIdeal (Fin n) 𝔪 ∧
        ∀ 𝔪' : Ideal D, 𝔪'.IsMaximal → h ∉ gaussIdeal (Fin n) 𝔪' →
          ∀ y : L, IsIntegral (MvPolynomial (Fin n) D) y → ∃ t ∉ gaussIdeal (Fin n) 𝔪',
            algebraMap (MvPolynomial (Fin n) D) L t * y ∈
              Algebra.adjoin (MvPolynomial (Fin n) D) (G : Set L) := by
  classical
  obtain ⟨G, hGint, hG⟩ := exists_finset_integral (K := K) (L := L) _ hN2
  refine ⟨G, hGint, ?_⟩
  set B := Algebra.adjoin (MvPolynomial (Fin n) D) (G : Set L)
  set 𝔭 := gaussIdeal (Fin n) 𝔪
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) D) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) D) K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  have hBint : ∀ b ∈ B, IsIntegral (MvPolynomial (Fin n) D) b := fun b hb =>
    (Algebra.adjoin_le (S := integralClosure (MvPolynomial (Fin n) D) L)
      fun g hg => hGint g hg) hb
  have hBfin : Module.Finite (MvPolynomial (Fin n) D) B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral G.finite_toSet fun g hg => hGint g hg
  have hBfg : (Subalgebra.toSubmodule B).FG := Module.Finite.iff_fg.mp hBfin
  have hred : RRed 𝔪 B := rRed_of_integral (K := K) hpr 𝔪 hN2 B hBint hG
  -- `B` spans `L`
  have hspan : Submodule.span K (B : Set L) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hxK : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors (MvPolynomial (Fin n) D)) x hxK
    obtain ⟨t, ht, htx⟩ := hG (m • x) ⟨1, one_notMem_prime _, by simpa using hmx⟩
    have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
    have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ 𝔭.zero_mem)
    have hu : algebraMap (MvPolynomial (Fin n) D) K (t * m) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr (mul_ne_zero ht0 hm0)
    have : x = (algebraMap (MvPolynomial (Fin n) D) K (t * m))⁻¹ •
        (algebraMap (MvPolynomial (Fin n) D) L t * (m • x)) := by
      rw [Algebra.smul_def m x, ← mul_assoc, ← map_mul,
        IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) K L, Algebra.smul_def, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span htx)
  -- `B` is finitely presented and flat over `D`
  have hBfp : Module.FinitePresentation (MvPolynomial (Fin n) D) B :=
    finitePresentation_of_forall_smul_eq_zero hpr n B fun d hd x hx => by
      have h1 : algebraMap (MvPolynomial (Fin n) D) L (C d) * (x : L) = 0 := by
        simpa [Algebra.smul_def] using congrArg Subtype.val hx
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact absurd ((map_eq_zero_iff _ hinj).mp h0) (by simpa using hd)
      · exact Subtype.ext h0
  have : Algebra.FinitePresentation D B := Algebra.FinitePresentation.trans D (MvPolynomial (Fin n) D) B
  have hinjD : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D (MvPolynomial (Fin n) D) L, MvPolynomial.algebraMap_eq]
    exact hinj.comp (MvPolynomial.C_injective _ _)
  have : Module.IsTorsionFree D B :=
    (Module.isTorsionFree_iff_smul_eq_zero (R := D) (M := ↥B)).mpr fun r x hx => by
      have h1 : algebraMap D L r * (x : L) = 0 := by
        simpa [Algebra.smul_def] using congrArg Subtype.val hx
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact Or.inl ((map_eq_zero_iff _ hinjD).mp h0)
      · exact Or.inr (Subtype.ext h0)
  have : Module.Flat D B := flat_of_isTorsionFree_of_isPrufer hpr B
  -- smooth at every prime over `𝔪P`
  have hsm : ∀ (q : Ideal B) [q.IsPrime],
      q.comap (algebraMap (MvPolynomial (Fin n) D) B) = 𝔭 → Algebra.IsSmoothAt D q := by
    intro q _ hq
    have hJq : 𝔪.map (algebraMap D B) ≤ q := by
      rw [Ideal.map_le_iff_le_comap, IsScalarTower.algebraMap_eq D (MvPolynomial (Fin n) D) B,
        ← Ideal.comap_comap, hq, MvPolynomial.algebraMap_eq, comap_C_gaussIdeal]
    have : q.LiesOver 𝔪 := ⟨by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mp hJq) ?_
      change q.comap (algebraMap D B) ≤ 𝔪
      rw [IsScalarTower.algebraMap_eq D (MvPolynomial (Fin n) D) B, ← Ideal.comap_comap, hq,
        MvPolynomial.algebraMap_eq, comap_C_gaussIdeal]⟩
    have := valuationRing_localization_atPrime hpr 𝔪
    have : IsIntegrallyClosed (Localization.AtPrime 𝔪) :=
      isIntegrallyClosed_of_isPrufer (isPrufer_of_valuationRing _)
    have : IsAlgClosed (FractionRing (Localization.AtPrime 𝔪)) :=
      isAlgClosed_fractionRing_localization 𝔪.primeCompl 𝔪.primeCompl_le_nonZeroDivisors
    have : IsAlgClosed (ResidueField (Localization.AtPrime 𝔪)) := isAlgClosed_residueField'
    exact isSmoothAt_of_forall_mem 𝔪 q (exists_mul_mem_of_forall_pow_mem 𝔭 _ q hq hJq
      (gaussIdeal_le_comap_map B 𝔪) hred)
  -- the image of the non-smooth locus
  let Z : Set (PrimeSpectrum B) := (Algebra.smoothLocus D B)ᶜ
  have hZ : IsClosed Z := Algebra.isOpen_smoothLocus.isClosed_compl
  have hint : (algebraMap (MvPolynomial (Fin n) D) B).IsIntegral :=
    (Algebra.IsIntegral.of_finite (MvPolynomial (Fin n) D) B).isIntegral
  let W := PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin n) D) B) '' Z
  have hW : IsClosed W := PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hint Z hZ
  have hnotW : ∀ 𝔮 : Ideal (MvPolynomial (Fin n) D), ∀ h𝔮 : 𝔮.IsPrime,
      (∀ (q : Ideal B) [q.IsPrime], q.comap (algebraMap (MvPolynomial (Fin n) D) B) = 𝔮 →
        Algebra.IsSmoothAt D q) → (⟨𝔮, h𝔮⟩ : PrimeSpectrum _) ∉ W := by
    rintro 𝔮 h𝔮 H ⟨Q, hQ, hQ𝔮⟩
    exact hQ (H Q.asIdeal (congrArg PrimeSpectrum.asIdeal hQ𝔮))
  obtain ⟨_, ⟨h, rfl⟩, hpt, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (hnotW 𝔭 inferInstance hsm) hW.isOpen_compl
  refine ⟨h, hpt, fun 𝔪' h𝔪' hh y hy => ?_⟩
  have hsm' : ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap (MvPolynomial (Fin n) D) B) = gaussIdeal (Fin n) 𝔪' →
        Algebra.IsSmoothAt D Q := by
    intro Q _ hQ
    by_contra hns
    exact hsub (show (⟨gaussIdeal (Fin n) 𝔪', inferInstance⟩ : PrimeSpectrum _) ∈
      PrimeSpectrum.basicOpen h from hh) ⟨⟨Q, ‹_›⟩, hns, PrimeSpectrum.ext hQ⟩
  have hred' : RRed 𝔪' B := forall_pow_mem_of_isSmoothAt 𝔪' (gaussIdeal (Fin n) 𝔪')
    (gaussIdeal_le_comap_map B 𝔪') hsm'
  exact integral_mem_of_rRed (K := K) hpr 𝔪' B hBfg hspan hred' y hy

end Theorem6

end T100336

/-!
## Lyu Theorem 6 for absolutely integrally closed Prüfer domains

Reference: Lyu 2025 §3.3 (Theorem 6), reorganized so that EGA IV 11.3.13 (Lemma 13) is not
needed:

Let `B ⊇ P = D[x]` be finite.  For `𝔪 ∈ Max D`, `P_{𝔪P} = D_𝔪(x)` is N-2 (hypothesis), so
`B'_{𝔪P}` is finite free over `D_𝔪(x)` with basis `b₁,…,bᵣ ∈ B'`; for some `f ∉ 𝔪P` the module
`E = ⊕ P_f bᵢ` is a ring, finite free over `P_f`, hence finitely presented over `D`.  Every prime
`q` of `E` over `𝔪P` has `E_q` a valuation ring with `𝔪E_q = qE_q` (divisible value group) and
`κ(q)/κ(𝔪)` separable (`κ(𝔪)` algebraically closed), so the fibre `E ⊗ κ(𝔪)` is smooth at `q`
(Mathlib `Algebra.IsSmoothAt.of_formallySmooth_fiber`, localized) and `D → E` is smooth at `q`;
smoothness spreads to the primes of `E` over `D(f')` for some `f' ∉ 𝔪P`; there the fibres are
reduced, so by the reduced-fibre criterion `E_{𝔪'P}` is normal for all `𝔪'P ∈ D(ff')`.
Lemma 26 (`isCompact_gaussIdeal_maximal`) gives finitely many `𝔪ᵢ`; adjoining all `bᵢ` gives `B̃`
finite with `B̃_{𝔪P}`
normal for all `𝔪`; Cor 24 (`isN1_of_forall_isIntegrallyClosed_gauss`) concludes.

Formalization (this file, with the generic fibre lemmas in `DartLean/Slop/RingTheorems/T_100336/SmoothFibre.lean`): instead of the
basis module
`E = ⊕ P_f bᵢ` we use `B = P[g₁,…,g_r]` (generators of `B'_{𝔪P}` scaled into `B'`), which is
finitely presented over `P` by 053G over a Prüfer base (`finitePresentation_of_forall_smul_eq_zero`)
and flat over `D` (torsion-free); `Theorem6.exists_local` is the local step, and the main theorem
covers `Max D` by finitely many `D(h_𝔪)` (quasi-compactness) and feeds the field-level core of
Cor 24 (`fg_integralClosure_of_dual`).
-/

namespace T100336

/-- **Lyu Theorem 6, absolutely integrally closed case.** Let `D` be a Prüfer domain with
algebraically closed fraction field.  If `D[x₁,…,xₙ]_{𝔪P}` is N-2 for every maximal `𝔪`, then
`D[x₁,…,xₙ]` is N-2. -/
theorem isN2_mvPolynomial_of_isAlgClosed {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) [IsAlgClosed (FractionRing D)] (n : ℕ)
    (hN2 : ∀ (m : Ideal D) [m.IsMaximal], IsN2 (Localization.AtPrime (gaussIdeal (Fin n) m))) :
    IsN2 (MvPolynomial (Fin n) D) := by
  classical
  intro K _ _ _ L _ _ _ _ hfin
  have : FiniteDimensional K L := hfin
  let : Algebra D L := ((algebraMap (MvPolynomial (Fin n) D) L).comp
    (algebraMap D (MvPolynomial (Fin n) D))).toAlgebra
  have : IsScalarTower D (MvPolynomial (Fin n) D) L := .of_algebraMap_eq' rfl
  have key : ∀ 𝔪 : {𝔪 : Ideal D // 𝔪.IsMaximal}, ∃ G : Finset L,
      (∀ g ∈ G, IsIntegral (MvPolynomial (Fin n) D) g) ∧
      ∃ h : MvPolynomial (Fin n) D, h ∉ gaussIdeal (Fin n) 𝔪.val ∧
        ∀ 𝔪' : Ideal D, 𝔪'.IsMaximal → h ∉ gaussIdeal (Fin n) 𝔪' →
          ∀ y : L, IsIntegral (MvPolynomial (Fin n) D) y → ∃ t ∉ gaussIdeal (Fin n) 𝔪',
            algebraMap (MvPolynomial (Fin n) D) L t * y ∈
              Algebra.adjoin (MvPolynomial (Fin n) D) (G : Set L) := fun 𝔪 => by
    have := 𝔪.property
    exact Theorem6.exists_local (K := K) hpr 𝔪.val (hN2 𝔪.val)
  choose G hGint h hh hloc using key
  -- quasi-compactness of `Max D`
  let U : {𝔪 : Ideal D // 𝔪.IsMaximal} → Set (PrimeSpectrum D) := fun 𝔪 =>
    gaussSpec D n ⁻¹' (PrimeSpectrum.basicOpen (h 𝔪) : Set _)
  have hU : ∀ 𝔪, IsOpen (U 𝔪) := fun 𝔪 =>
    (PrimeSpectrum.basicOpen (h 𝔪)).isOpen.preimage (continuous_gaussSpec D n)
  have hcov : {p : PrimeSpectrum D | p.asIdeal.IsMaximal} ⊆ ⋃ 𝔪, U 𝔪 := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p.asIdeal, hp⟩, hh ⟨p.asIdeal, hp⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_setOf_isMaximal D).elim_finite_subcover U hU hcov
  let S₀ : Finset L := t.biUnion G
  let B₀ := Algebra.adjoin (MvPolynomial (Fin n) D) (S₀ : Set L)
  have hB₀ : (Subalgebra.toSubmodule B₀).FG := Module.Finite.iff_fg.mp
    (Algebra.finite_adjoin_of_finite_of_isIntegral S₀.finite_toSet fun g hg => by
      obtain ⟨i, -, hgi⟩ := Finset.mem_biUnion.mp hg
      exact hGint i g hgi)
  obtain ⟨B₁, hB₀B₁, hB₁, hT⟩ := exists_fg_subalgebra_isIntegral_smul_mem hfin B₀ hB₀
  have hinjK := IsFractionRing.injective (MvPolynomial (Fin n) D) K
  have hFB₁ : Submodule.span K (B₁ : Set L) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hxK : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors (MvPolynomial (Fin n) D)) x hxK
    obtain ⟨d, hd, hdx⟩ := hT (m • x) hmx
    have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
    have hu : algebraMap (MvPolynomial (Fin n) D) K (MvPolynomial.C d * m) ≠ 0 :=
      (map_ne_zero_iff _ hinjK).mpr (mul_ne_zero (by simpa using hd) hm0)
    have : x = (algebraMap (MvPolynomial (Fin n) D) K (MvPolynomial.C d * m))⁻¹ •
        (algebraMap (MvPolynomial (Fin n) D) L (MvPolynomial.C d) * (m • x)) := by
      rw [Algebra.smul_def m x, ← mul_assoc, ← map_mul,
        IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) K L, Algebra.smul_def, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hdx)
  have hS : ∀ m : Ideal D, m.IsMaximal → ∀ y : L, IsIntegral (MvPolynomial (Fin n) D) y →
      ∃ p : MvPolynomial (Fin n) D, p ∉ gaussIdeal (Fin n) m ∧
        algebraMap (MvPolynomial (Fin n) D) L p * y ∈ B₁ := by
    intro m hm y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion₂.mp (ht (show (⟨m, hm.isPrime⟩ : PrimeSpectrum D) ∈
      {p : PrimeSpectrum D | p.asIdeal.IsMaximal} from hm))
    obtain ⟨hit, hmi⟩ := hi
    obtain ⟨p, hp, hpy⟩ := hloc i m hm hmi y hy
    refine ⟨p, hp, hB₀B₁ ?_⟩
    exact Algebra.adjoin_mono (fun g hg => Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨i, hit, Finset.mem_coe.mp hg⟩)) hpy
  obtain ⟨τ, hτ⟩ : ∃ τ : L →ₗ[K] K, τ ≠ 0 := by
    let b := Module.Free.chooseBasis K L
    obtain ⟨i⟩ := b.index_nonempty
    refine ⟨b.coord i, fun h => ?_⟩
    have := LinearMap.congr_fun h (b i)
    simp at this
  exact (Module.Finite.iff_fg (N := Subalgebra.toSubmodule
    (integralClosure (MvPolynomial (Fin n) D) L))).mpr
    (fg_integralClosure_of_dual hpr B₁ hB₁ hFB₁ τ hτ hT hS)

end T100336

end DartLean
