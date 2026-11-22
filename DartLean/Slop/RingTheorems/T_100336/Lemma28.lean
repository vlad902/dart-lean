module

public import DartLean.Slop.Valuation.IntegralClosure
public import DartLean.Slop.Valuation.PruferIntegralClosure
public import Mathlib.Algebra.Polynomial.Eval.Irreducible

@[expose] public section

/-!
# Lyu's Lemma 28: quotients of N-2 Prüfer domains are N-2

Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, Lemma 28.  The valuation-ring core comes first.
-/

/-!
## Valuation-ring core of Lyu Lemma 28

Let `V` be a valuation ring, `F ∈ V[X]` monic with `F` irreducible over `K = Frac V`, and
`L₀ = K[X]/F`.  If the reduction of `F` is realised by an element `β` of a field `ℓ` over the
residue field (i.e. `1, β, …, β^{n-1}` are independent over `κ`), then the integral closure of `V`
in `L₀` is `V[X]/F` and it maps onto `V[β]`.
-/

universe u

namespace DartLean

namespace T100336

open IsLocalRing TensorProduct Polynomial

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
  {K : Type u} [Field K] [Algebra V K] [IsFractionRing V K]

theorem exists_algHom_integralClosure_adjoinRoot (F : V[X]) (hF : F.Monic)
    [Fact (Irreducible (F.map (algebraMap V K)))]
    {ℓ : Type u} [Field ℓ] [Algebra V ℓ] [Algebra (ResidueField V) ℓ]
    [IsScalarTower V (ResidueField V) ℓ]
    (β : ℓ) (hβ : aeval β F = 0)
    (hind : LinearIndependent (ResidueField V) (fun i : Fin F.natDegree => β ^ (i : ℕ))) :
    ∃ ψ : integralClosure V (AdjoinRoot (F.map (algebraMap V K))) →ₐ[V] ℓ,
      (∀ s, ψ s ∈ Algebra.adjoin V {β}) ∧ ∀ y ∈ Algebra.adjoin V {β}, ∃ s, ψ s = y := by
  have : IsIntegrallyClosed V := (ValuationRing.integers V K).isIntegrallyClosed
  set L₀ := AdjoinRoot (F.map (algebraMap V K)) with hL₀
  set r : L₀ := AdjoinRoot.root (F.map (algebraMap V K)) with hr
  have hFK : (F.map (algebraMap V K)).Monic := hF.map _
  have hrK : aeval r (F.map (algebraMap V K)) = 0 := by
    rw [aeval_def, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root _
  have hrF : aeval r F = 0 := by rw [← aeval_map_algebraMap K, hrK]
  have hrint : IsIntegral V r := ⟨F, hF, by rwa [← aeval_def]⟩
  have hminK : minpoly K r = F.map (algebraMap V K) := by
    rw [hr, AdjoinRoot.minpoly_root hFK.ne_zero, hFK.leadingCoeff]
    simp
  have hmin : minpoly V r = F := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions' K hrint
    rw [hminK] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective V K) this).symm
  have hinj : Function.Injective (algebraMap V L₀) :=
    (algebraMap K L₀).injective.comp (IsFractionRing.injective V K)
  have : FaithfulSMul V L₀ := (faithfulSMul_iff_algebraMap_injective V L₀).2 hinj
  set S₀ : Subalgebra V L₀ := Algebra.adjoin V {r} with hS₀
  let pb := Algebra.adjoin.powerBasis' hrint
  have hdim : pb.dim = F.natDegree := by
    rw [Algebra.adjoin.powerBasis'_dim, hmin]
  let eqv := minpoly.equivAdjoin hrint
  have hβ' : (minpoly V r).eval₂ (Algebra.ofId V ℓ : V →+* ℓ) β = 0 := by
    rw [hmin]; exact hβ
  let ψ₀ : S₀ →ₐ[V] ℓ :=
    (AdjoinRoot.liftAlgHom (minpoly V r) (Algebra.ofId V ℓ) β hβ').comp
      (eqv.symm : S₀ →ₐ[V] _)
  have hψ₀gen : ψ₀ pb.gen = β := by
    have : eqv.symm pb.gen = AdjoinRoot.root (minpoly V r) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [pb, eqv, Algebra.adjoin.powerBasis'_gen]
    have h2 : ψ₀ pb.gen = AdjoinRoot.liftAlgHom (minpoly V r) (Algebra.ofId V ℓ) β hβ'
        (eqv.symm pb.gen) := rfl
    rw [h2, this, AdjoinRoot.liftAlgHom_root]
  have hpbfree : Module.Free V S₀ := Module.Free.of_basis pb.basis
  have hpbfin : Module.Finite V S₀ := Module.Finite.of_basis pb.basis
  have hfinK : FiniteDimensional K L₀ := (AdjoinRoot.powerBasis hFK.ne_zero).finite
  have hrank : Module.finrank V S₀ = Module.finrank K L₀ := by
    rw [pb.finrank, hdim, (AdjoinRoot.powerBasis hFK.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, hF.natDegree_map]
  have hind' : LinearIndependent (ResidueField V) (fun i : Fin pb.dim => β ^ (i : ℕ)) := by
    have := hind.comp (Fin.cast hdim) (Fin.cast_injective hdim)
    simpa [Function.comp_def] using this
  have hred : IsReduced (ResidueField V ⊗[V] S₀) := by
    let χ : ResidueField V ⊗[V] S₀ →ₐ[V] ℓ :=
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom V (ResidueField V) ℓ) ψ₀
        (fun _ _ => Commute.all _ _)
    let bk := Algebra.TensorProduct.basis (ResidueField V) pb.basis
    have hterm : ∀ (c : ResidueField V) (i : Fin pb.dim),
        χ (c • bk i) = algebraMap (ResidueField V) ℓ c * β ^ (i : ℕ) := by
      intro c i
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp [χ, Algebra.TensorProduct.lift_tmul, PowerBasis.coe_basis, hψ₀gen]
    have hχ : Function.Injective χ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hsum := bk.sum_repr z
      have h0 : ∑ i, bk.repr z i • β ^ (i : ℕ) = 0 := by
        have : χ z = ∑ i, algebraMap (ResidueField V) ℓ (bk.repr z i) * β ^ (i : ℕ) := by
          conv_lhs => rw [← hsum]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => hterm _ _
        rw [hz] at this
        simp_rw [Algebra.smul_def]
        exact this.symm
      have := Fintype.linearIndependent_iff.1 hind' _ h0
      have hz0 : bk.repr z = 0 := Finsupp.ext this
      simpa using hz0
    exact isReduced_of_injective χ hχ
  have hle := integralClosure_le_of_isReduced (O := V) (K := K) (L := L₀) S₀ hrank hred
  have hle' : integralClosure V L₀ ≤ S₀ := fun x hx => hle hx
  have hSle : S₀ ≤ integralClosure V L₀ := adjoin_le_integralClosure hrint
  have hψ₀ : ∀ q : V[X], ψ₀ (eqv (AdjoinRoot.mk (minpoly V r) q)) = aeval β q := by
    intro q
    have h2 : ψ₀ (eqv (AdjoinRoot.mk (minpoly V r) q)) = AdjoinRoot.liftAlgHom (minpoly V r)
        (Algebra.ofId V ℓ) β hβ' (eqv.symm (eqv (AdjoinRoot.mk (minpoly V r) q))) := rfl
    rw [h2, AlgEquiv.symm_apply_apply, AdjoinRoot.liftAlgHom_mk]
    rfl
  refine ⟨ψ₀.comp (Subalgebra.inclusion hle'), ?_, ?_⟩
  · intro t
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (eqv.symm (Subalgebra.inclusion hle' t))
    have : Subalgebra.inclusion hle' t = eqv (AdjoinRoot.mk (minpoly V r) q) := by
      rw [hq]; simp
    change ψ₀ (Subalgebra.inclusion hle' t) ∈ _
    rw [this, hψ₀]
    exact aeval_mem_adjoin_singleton V β
  · intro y hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    let t0 := eqv (AdjoinRoot.mk (minpoly V r) q)
    refine ⟨⟨t0.val, hSle t0.property⟩, ?_⟩
    change ψ₀ (Subalgebra.inclusion hle' ⟨t0.val, hSle t0.property⟩) = _
    have : Subalgebra.inclusion hle' ⟨t0.val, hSle t0.property⟩ = t0 := rfl
    rw [this, hψ₀]; rfl

end T100336

/-!
## Lyu Lemma 28: quotients of N-2 Prüfer domains are N-2

Reference: Lyu 2025 Lemma 28 (the `D/𝔭` half; the `D_𝔭` half is `IsN2.localization`).

Proof sketch: a finite extension `M/κ(𝔭)` is realized, one generator at a time, by `L/K` of the
same degree: lift the monic irreducible `F̄ ∈ κ(𝔭)[T]` to a monic `F ∈ D_𝔭[T]`; `F` is irreducible
(over a valuation ring a monic polynomial with irreducible reduction is irreducible), `D_𝔭` has a
unique extension to `L = K[T]/F` with residue field `κ(𝔭)[T]/F̄`.  The integral closure `E` of `D`
in `L` is Prüfer and finite over `D`; its image in `M` is the integral closure of `D/(𝔮)` in `M`
because `E/(𝔮)` is Prüfer (`isPrufer_quotient`), hence normal (`isIntegrallyClosed_of_isPrufer`).
-/

namespace T100336

open Polynomial IsLocalRing

/-- **One step of Lyu Lemma 28.** -/
theorem exists_lemma28_step {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (hJ : IsN2 D) (𝔭 : Ideal D) [𝔭.IsPrime]
    (K : Type u) [Field K] [Algebra (D ⧸ 𝔭) K] [IsFractionRing (D ⧸ 𝔭) K]
    (L : Type u) [Field L] [Algebra (D ⧸ 𝔭) L] [Algebra K L] [IsScalarTower (D ⧸ 𝔭) K L]
    (α : L) (hα : IsIntegral (D ⧸ 𝔭) α) :
    ∃ (E : Type u) (_ : CommRing E) (_ : IsDomain E) (_ : Algebra D E) (θ : E →+* L),
      IsPrufer E ∧ Module.Finite D E ∧ Function.Injective (algebraMap D E) ∧
      (∀ d, θ (algebraMap D E d) = algebraMap (D ⧸ 𝔭) L (Ideal.Quotient.mk 𝔭 d)) ∧
      (∀ e, θ e ∈ IntermediateField.adjoin K {α}) ∧
      (∀ x ∈ IntermediateField.adjoin K {α}, ∃ e e', θ e' ≠ 0 ∧ x * θ e' = θ e) := by
  have hprA : IsPrufer (D ⧸ 𝔭) := isPrufer_quotient hpr 𝔭
  have : IsIntegrallyClosed D := isIntegrallyClosed_of_isPrufer hpr
  have : IsIntegrallyClosed (D ⧸ 𝔭) := isIntegrallyClosed_of_isPrufer hprA
  set A := D ⧸ 𝔭 with hA
  have hKL : IsIntegral K α := hα.tower_top
  -- lift the minimal polynomial
  have hpmin : minpoly K α = (minpoly A α).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hα
  have hpirr : Irreducible (minpoly A α) := by
    rw [(minpoly.monic hα).irreducible_iff_irreducible_map_fraction_map (K := K), ← hpmin]
    exact minpoly.irreducible hKL
  obtain ⟨F, hFp, hFdeg, hFmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := Ideal.Quotient.mk 𝔭) (p := minpoly A α)
    (by obtain ⟨q, hq⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective (minpoly A α)
        exact ⟨q, hq⟩) (minpoly.monic hα)
  have hFirr : Irreducible F := Polynomial.Monic.irreducible_of_irreducible_map (Ideal.Quotient.mk 𝔭) F hFmonic
    (by rw [hFp]; exact hpirr)
  -- the valuation ring `D_𝔭` and `K₀ = Frac D`
  have hdomV : IsDomain (Localization.AtPrime 𝔭) :=
    IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have hvalV : ValuationRing (Localization.AtPrime 𝔭) := valuationRing_localization_atPrime hpr 𝔭
  let : Algebra (Localization.AtPrime 𝔭) (FractionRing D) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime 𝔭) (FractionRing D)
      𝔭.primeCompl (nonZeroDivisors D) 𝔭.primeCompl_le_nonZeroDivisors
  have : IsScalarTower D (Localization.AtPrime 𝔭) (FractionRing D) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _
  have : IsFractionRing (Localization.AtPrime 𝔭) (FractionRing D) :=
    IsFractionRing.isFractionRing_of_isLocalization 𝔭.primeCompl (Localization.AtPrime 𝔭)
      (FractionRing D) 𝔭.primeCompl_le_nonZeroDivisors
  have hFK : Irreducible (F.map (algebraMap D (FractionRing D))) :=
    (hFmonic.irreducible_iff_irreducible_map_fraction_map (K := FractionRing D)).1 hFirr
  have hmapeq : (F.map (algebraMap D (Localization.AtPrime 𝔭))).map
      (algebraMap (Localization.AtPrime 𝔭) (FractionRing D)) =
      F.map (algebraMap D (FractionRing D)) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have : Fact (Irreducible ((F.map (algebraMap D (Localization.AtPrime 𝔭))).map
      (algebraMap (Localization.AtPrime 𝔭) (FractionRing D)))) := ⟨hmapeq ▸ hFK⟩
  let L₀ := AdjoinRoot ((F.map (algebraMap D (Localization.AtPrime 𝔭))).map
      (algebraMap (Localization.AtPrime 𝔭) (FractionRing D)))
  have hmonV : ((F.map (algebraMap D (Localization.AtPrime 𝔭))).map
      (algebraMap (Localization.AtPrime 𝔭) (FractionRing D))).Monic := (hFmonic.map _).map _
  have hfinK0 : Module.Finite (FractionRing D) L₀ := (AdjoinRoot.powerBasis hmonV.ne_zero).finite
  have : IsScalarTower D (Localization.AtPrime 𝔭) L₀ := inferInstance
  have hinj0 : Function.Injective (algebraMap D L₀) :=
    (algebraMap (FractionRing D) L₀).injective.comp (IsFractionRing.injective D (FractionRing D))
  have : Algebra.IsAlgebraic (FractionRing D) L₀ := Algebra.IsAlgebraic.of_finite _ _
  have hPE : IsPrufer (integralClosure D L₀) := isPrufer_integralClosure hpr L₀ hinj0
  have hfinE : Module.Finite D (integralClosure D L₀) := hJ (FractionRing D) L₀ hfinK0
  -- the residue map `D_𝔭 → L`
  have hinjAL : Function.Injective (algebraMap A L) :=
    by rw [IsScalarTower.algebraMap_eq A K L]
       exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let g : D →+* L := (algebraMap A L).comp (Ideal.Quotient.mk 𝔭)
  have hgzero : ∀ d, g d = 0 ↔ d ∈ 𝔭 := fun d => by
    simp only [g, RingHom.comp_apply, map_eq_zero_iff _ hinjAL]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hg : ∀ y : 𝔭.primeCompl, IsUnit (g y) := fun y =>
    isUnit_iff_ne_zero.2 fun h => y.property ((hgzero _).1 h)
  let φ : Localization.AtPrime 𝔭 →+* L := IsLocalization.lift hg
  have hφ : ∀ d, φ (algebraMap D (Localization.AtPrime 𝔭) d) = g d := fun d =>
    IsLocalization.lift_eq hg d
  have hφmk : ∀ (a : D) (s : 𝔭.primeCompl),
      φ (IsLocalization.mk' (Localization.AtPrime 𝔭) a s) * g s = g a := fun a s => by
    rw [← hφ, ← hφ, ← map_mul, IsLocalization.mk'_spec]
  have : IsLocalHom φ := by
    refine ⟨fun v hv => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl v
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro ha
    have h1 := hφmk a s
    rw [(hgzero a).2 ha] at h1
    have hs : g s ≠ 0 := (hg s).ne_zero
    have h2 : φ (IsLocalization.mk' (Localization.AtPrime 𝔭) a s) = 0 :=
      (mul_eq_zero.1 h1).resolve_right hs
    exact hv.ne_zero h2
  have hφK : ∀ v, ∃ κ : K, φ v = algebraMap K L κ := by
    intro v
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl v
    refine ⟨algebraMap A K (Ideal.Quotient.mk 𝔭 a) / algebraMap A K (Ideal.Quotient.mk 𝔭 s), ?_⟩
    rw [map_div₀, ← IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply A K L]
    exact eq_div_of_mul_eq (hg s).ne_zero (hφmk a s)
  have hφsurj : ∀ κ : K, ∃ v, φ v = algebraMap K L κ := by
    intro κ
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) κ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hb : b ∈ 𝔭.primeCompl := fun h => nonZeroDivisors.ne_zero hy
      (Ideal.Quotient.eq_zero_iff_mem.2 h)
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔭) a ⟨b, hb⟩, ?_⟩
    rw [map_div₀, ← IsScalarTower.algebraMap_apply A K L, ← IsScalarTower.algebraMap_apply A K L]
    exact eq_div_of_mul_eq (hg ⟨b, hb⟩).ne_zero (hφmk a ⟨b, hb⟩)
  let φ' : ResidueField (Localization.AtPrime 𝔭) →+* L := ResidueField.lift φ
  let _ : Algebra (Localization.AtPrime 𝔭) L := φ.toAlgebra
  let _ : Algebra (ResidueField (Localization.AtPrime 𝔭)) L := φ'.toAlgebra
  have : IsScalarTower (Localization.AtPrime 𝔭) (ResidueField (Localization.AtPrime 𝔭)) L :=
    .of_algebraMap_eq fun x => rfl
  have hn1 : (minpoly K α).natDegree = F.natDegree := by
    rw [hpmin, (minpoly.monic hα).natDegree_map, ← hFdeg]
  have hn2 : (F.map (algebraMap D (Localization.AtPrime 𝔭))).natDegree = F.natDegree :=
    hFmonic.natDegree_map _
  have hind0 : LinearIndependent K (fun i : Fin F.natDegree => α ^ (i : ℕ)) := by
    have := (linearIndependent_pow (K := K) α).comp (Fin.cast hn1.symm) (Fin.cast_injective _)
    simpa [Function.comp_def] using this
  have hindk : LinearIndependent (ResidueField (Localization.AtPrime 𝔭))
      (fun i : Fin F.natDegree => α ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose v hv using fun i => Ideal.Quotient.mk_surjective (c i)
    choose κ hκ using fun i => hφK (v i)
    have h0 := Fintype.linearIndependent_iff.1 hind0 κ (by
      have : ∑ i, c i • α ^ (i : ℕ) = ∑ i, κ i • α ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, ← hκ i, ← hv i]
        rfl
      rw [← this]; exact hc)
    intro i
    have h1 : φ' (c i) = 0 := by
      rw [← hv i]
      change φ (v i) = 0
      rw [hκ i, h0 i, map_zero]
    exact (map_eq_zero_iff _ φ'.injective).1 h1
  have hind : LinearIndependent (ResidueField (Localization.AtPrime 𝔭))
      (fun i : Fin (F.map (algebraMap D (Localization.AtPrime 𝔭))).natDegree => α ^ (i : ℕ)) := by
    have := hindk.comp (Fin.cast hn2) (Fin.cast_injective _)
    simpa [Function.comp_def] using this
  have hβ : aeval α (F.map (algebraMap D (Localization.AtPrime 𝔭))) = 0 := by
    rw [aeval_def, eval₂_map]
    have h1 : (algebraMap (Localization.AtPrime 𝔭) L).comp
        (algebraMap D (Localization.AtPrime 𝔭)) = g := RingHom.ext hφ
    rw [h1]
    have h2 : F.eval₂ g α = (F.map (Ideal.Quotient.mk 𝔭)).eval₂ (algebraMap A L) α := by
      rw [eval₂_map]
    rw [h2, hFp]
    exact minpoly.aeval A α
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_algHom_integralClosure_adjoinRoot (V := Localization.AtPrime 𝔭)
    (K := FractionRing D) (F.map (algebraMap D (Localization.AtPrime 𝔭))) (hFmonic.map _) α hβ hind
  have hadj1 : ∀ y ∈ Algebra.adjoin (Localization.AtPrime 𝔭) {α},
      y ∈ IntermediateField.adjoin K {α} := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact IntermediateField.mem_adjoin_simple_self K α
    · intro v
      obtain ⟨κ, hκ⟩ := hφK v
      change φ v ∈ _
      rw [hκ]
      exact IntermediateField.algebraMap_mem _ κ
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x y _ _ hx hy
      exact mul_mem hx hy
  have hadj2 : ∀ x ∈ IntermediateField.adjoin K {α},
      x ∈ Algebra.adjoin (Localization.AtPrime 𝔭) {α} := by
    intro x hx
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hKL.isAlgebraic] at hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro x hx
      exact Algebra.subset_adjoin hx
    · intro κ
      obtain ⟨v, hv⟩ := hφsurj κ
      rw [← hv]
      exact Subalgebra.algebraMap_mem _ v
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x y _ _ hx hy
      exact mul_mem hx hy
  let ι : integralClosure D L₀ →+* integralClosure (Localization.AtPrime 𝔭) L₀ :=
    (algebraMap (integralClosure D L₀) L₀).codRestrict
      (integralClosure (Localization.AtPrime 𝔭) L₀).toSubring (fun x => by
        have : IsIntegral (Localization.AtPrime 𝔭) (x : L₀) := x.property.tower_top
        exact this)
  have hι : ∀ d : D, ι (algebraMap D (integralClosure D L₀) d) =
      algebraMap (Localization.AtPrime 𝔭) (integralClosure (Localization.AtPrime 𝔭) L₀)
        (algebraMap D (Localization.AtPrime 𝔭) d) := fun d => by
    apply Subtype.ext
    change algebraMap D L₀ d = algebraMap (Localization.AtPrime 𝔭) L₀ _
    rw [← IsScalarTower.algebraMap_apply]
  let θ : integralClosure D L₀ →+* L := (ψ : _ →+* L).comp ι
  have hθD : ∀ d, θ (algebraMap D (integralClosure D L₀) d) = g d := fun d => by
    change ψ (ι _) = _
    rw [hι, AlgHom.commutes]
    exact hφ d
  refine ⟨integralClosure D L₀, inferInstance, inferInstance, inferInstance, θ, hPE, hfinE,
    fun a b h => hinj0 (congrArg Subtype.val h), hθD, ?_, ?_⟩
  · intro e
    exact hadj1 _ (hψ1 (ι e))
  · intro x hx
    obtain ⟨t, ht⟩ := hψ2 x (hadj2 x hx)
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (M := 𝔭.primeCompl) (Rₘ := Localization.AtPrime 𝔭) (t : L₀) t.property
    refine ⟨⟨_, hm⟩, algebraMap D _ m, ?_, ?_⟩
    · rw [hθD]; exact (hg m).ne_zero
    · rw [hθD]
      have h1 : ι ⟨m • (t : L₀), hm⟩ =
          algebraMap (Localization.AtPrime 𝔭) (integralClosure (Localization.AtPrime 𝔭) L₀)
            (algebraMap D (Localization.AtPrime 𝔭) m) * t := by
        apply Subtype.ext
        change m • (t : L₀) = algebraMap (Localization.AtPrime 𝔭) L₀ _ * (t : L₀)
        rw [← IsScalarTower.algebraMap_apply, Submonoid.smul_def, Algebra.smul_def]
      change x * g m = ψ (ι ⟨m • (t : L₀), hm⟩)
      rw [h1, map_mul, AlgHom.commutes, ht, mul_comm]
      exact congrArg (· * x) (hφ m).symm

/-- Finiteness of the integral closure transfers along a module-finite extension of the base. -/
theorem finite_integralClosure_of_finite_of_finite {A Q L : Type*} [CommRing A] [CommRing Q]
    [CommRing L] [Algebra A Q] [Algebra Q L] [Algebra A L] [IsScalarTower A Q L]
    [Module.Finite A Q] [Module.Finite Q (integralClosure Q L)] :
    Module.Finite A (integralClosure A L) := by
  have hint : Algebra.IsIntegral A Q := Algebra.IsIntegral.of_finite A Q
  have : Module.Finite A (integralClosure Q L) := Module.Finite.trans Q _
  let g : integralClosure Q L →ₗ[A] integralClosure A L :=
    { toFun := fun x => ⟨x.val, isIntegral_trans (R := A) (A := Q) _ x.property⟩
      map_add' := fun x y => rfl
      map_smul' := fun a x => rfl }
  refine Module.Finite.of_surjective g fun y => ?_
  exact ⟨⟨y.val, y.property.tower_top⟩, rfl⟩

/-- The statement proved by induction on the degree. -/
def KeyStmt (n : ℕ) : Prop :=
  ∀ (D : Type u) [CommRing D] [IsDomain D], IsPrufer D → IsN2 D → ∀ (𝔭 : Ideal D) [𝔭.IsPrime]
    (K : Type u) [Field K] [Algebra (D ⧸ 𝔭) K] [IsFractionRing (D ⧸ 𝔭) K]
    (L : Type u) [Field L] [Algebra (D ⧸ 𝔭) L] [Algebra K L] [IsScalarTower (D ⧸ 𝔭) K L],
    Module.Finite K L → Module.finrank K L ≤ n →
      Module.Finite (D ⧸ 𝔭) (integralClosure (D ⧸ 𝔭) L)

theorem finite_of_step {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (hJ : IsN2 D) (𝔭 : Ideal D) [𝔭.IsPrime]
    (K : Type u) [Field K] [Algebra (D ⧸ 𝔭) K] [IsFractionRing (D ⧸ 𝔭) K]
    (L : Type u) [Field L] [Algebra (D ⧸ 𝔭) L] [Algebra K L] [IsScalarTower (D ⧸ 𝔭) K L]
    [Module.Finite K L] (α : L) (hα : IsIntegral (D ⧸ 𝔭) α)
    (h : IntermediateField.adjoin K {α} = ⊤ ∨
      KeyStmt.{u} (Module.finrank (IntermediateField.adjoin K {α}) L)) :
    Module.Finite (D ⧸ 𝔭) (integralClosure (D ⧸ 𝔭) L) := by
  obtain ⟨E, _, _, _, θ, hPE, hfinE, hinjE, hθD, hθ1, hθ2⟩ := exists_lemma28_step hpr hJ 𝔭 K L α hα
  set M₁ := IntermediateField.adjoin K {α} with hM₁
  let θ₁ : E →+* M₁ := θ.codRestrict M₁ hθ1
  have hθ₁ : ∀ e, ((θ₁ e : M₁) : L) = θ e := fun e => rfl
  let 𝔮 : Ideal E := RingHom.ker θ₁
  have h𝔮 : 𝔮.IsPrime := RingHom.ker_isPrime θ₁
  let ι₁ : E ⧸ 𝔮 →+* M₁ := RingHom.kerLift θ₁
  have hι₁ : Function.Injective ι₁ := RingHom.kerLift_injective θ₁
  have hι₁mk : ∀ e, ι₁ (Ideal.Quotient.mk 𝔮 e) = θ₁ e := fun e => rfl
  let _ : Algebra (E ⧸ 𝔮) M₁ := ι₁.toAlgebra
  have hQprufer : IsPrufer (E ⧸ 𝔮) := isPrufer_quotient hPE 𝔮
  have hQic : IsIntegrallyClosed (E ⧸ 𝔮) := isIntegrallyClosed_of_isPrufer hQprufer
  have hfrac : IsFractionRing (E ⧸ 𝔮) M₁ := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · exact isUnit_iff_ne_zero.2 fun h0 => nonZeroDivisors.ne_zero y.property (hι₁ (by rw [map_zero]; exact h0))
    · obtain ⟨e, e', he', hee⟩ := hθ2 z.val z.property
      refine ⟨(Ideal.Quotient.mk 𝔮 e, ⟨Ideal.Quotient.mk 𝔮 e', ?_⟩), ?_⟩
      · refine mem_nonZeroDivisors_of_ne_zero fun h0 => he' ?_
        have : θ₁ e' = 0 := by rw [← hι₁mk, h0, map_zero]
        rw [← hθ₁, this]; rfl
      · apply Subtype.ext
        change z.val * θ e' = θ e
        exact hee
    · exact ⟨1, by simp [hι₁ hxy]⟩
  let _ : Algebra (E ⧸ 𝔮) L := ((algebraMap M₁ L).comp ι₁).toAlgebra
  have : IsScalarTower (E ⧸ 𝔮) M₁ L := .of_algebraMap_eq fun x => rfl
  have hker : ∀ d ∈ 𝔭, Ideal.Quotient.mk 𝔮 (algebraMap D E d) = 0 := fun d hd => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change θ₁ _ = 0
    apply Subtype.ext
    rw [hθ₁, hθD]
    change algebraMap _ L (Ideal.Quotient.mk 𝔭 d) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hd, map_zero]
  let ιA : D ⧸ 𝔭 →+* E ⧸ 𝔮 := Ideal.Quotient.lift 𝔭
    ((Ideal.Quotient.mk 𝔮).comp (algebraMap D E)) hker
  let _ : Algebra (D ⧸ 𝔭) (E ⧸ 𝔮) := ιA.toAlgebra
  have hιA : ∀ d, algebraMap (D ⧸ 𝔭) (E ⧸ 𝔮) (Ideal.Quotient.mk 𝔭 d) =
      Ideal.Quotient.mk 𝔮 (algebraMap D E d) := fun d => rfl
  have : IsScalarTower (D ⧸ 𝔭) (E ⧸ 𝔮) L := by
    refine .of_algebraMap_eq fun a => ?_
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hιA]
    change _ = θ (algebraMap D E d)
    rw [hθD]
  have : IsScalarTower D (D ⧸ 𝔭) (E ⧸ 𝔮) := .of_algebraMap_eq fun d => rfl
  have : Module.Finite D (E ⧸ 𝔮) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ D 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (D ⧸ 𝔭) (E ⧸ 𝔮) := Module.Finite.of_restrictScalars_finite D _ _
  have hQfin : Module.Finite (E ⧸ 𝔮) (integralClosure (E ⧸ 𝔮) L) := by
    rcases h with h | h
    · let g : E ⧸ 𝔮 →ₗ[E ⧸ 𝔮] integralClosure (E ⧸ 𝔮) L :=
        (Algebra.ofId (E ⧸ 𝔮) (integralClosure (E ⧸ 𝔮) L)).toLinearMap
      refine Module.Finite.of_surjective g fun y => ?_
      let z : M₁ := ⟨y.val, h ▸ IntermediateField.mem_top⟩
      have hy : IsIntegral (E ⧸ 𝔮) (algebraMap M₁ L z) := y.property
      have hz : IsIntegral (E ⧸ 𝔮) z := (isIntegral_algebraMap_iff (A := M₁) (B := L)).1 hy
      obtain ⟨q, hq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
      refine ⟨q, Subtype.ext ?_⟩
      change algebraMap M₁ L (algebraMap (E ⧸ 𝔮) M₁ q) = y.val
      rw [hq]
      rfl
    · have : FaithfulSMul D E := (faithfulSMul_iff_algebraMap_injective D E).2 hinjE
      have hN2E : IsN2 E := IsN2.of_moduleFinite hJ
      have := h𝔮
      exact h E hPE hN2E 𝔮 M₁ L inferInstance le_rfl
  exact finite_integralClosure_of_finite_of_finite (A := D ⧸ 𝔭) (Q := E ⧸ 𝔮) (L := L)

/-- An algebraic element can be rescaled by a nonzero element of `A` to an integral one without
changing the field it generates. -/
theorem exists_integral_gen {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] (α : L)
    (hα : IsIntegral K α) :
    ∃ β : L, IsIntegral A β ∧
      IntermediateField.adjoin K {β} = IntermediateField.adjoin K {α} := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (M := nonZeroDivisors A) (Rₘ := K) α hα
  have hmβ : (m : A) • α = (algebraMap A K m) • α := by
    rw [algebraMap_smul]
  have hm0 : algebraMap A K m ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 ?_
    exact nonZeroDivisors.coe_ne_zero m
  refine ⟨m • α, hm, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_simple_le_iff]
    rw [Submonoid.smul_def, hmβ, Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self K α)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have : α = (algebraMap A K m)⁻¹ • ((m : A) • α) := by
      rw [hmβ, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    have key : (algebraMap A K m)⁻¹ • ((m : A) • α) ∈ IntermediateField.adjoin K {(m : A) • α} := by
      rw [Algebra.smul_def ((algebraMap A K m)⁻¹) ((m : A) • α)]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self K ((m : A) • α))
    rw [← this] at key
    exact key

theorem key (n : ℕ) : KeyStmt.{u} n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D _ _ hpr hJ 𝔭 _ K _ _ _ L _ _ _ _ hfin hle
  have hint : ∀ α : L, IsIntegral K α := fun α => (Algebra.IsIntegral.of_finite K L).isIntegral α
  by_cases hsimple : ∃ α : L, IntermediateField.adjoin K {α} = ⊤
  · obtain ⟨α, hα⟩ := hsimple
    obtain ⟨β, hβint, hβ⟩ := exists_integral_gen (A := D ⧸ 𝔭) (K := K) α (hint α)
    exact finite_of_step hpr hJ 𝔭 K L β hβint (Or.inl (hβ.trans hα))
  · push Not at hsimple
    have : ∃ α₀ : L, IntermediateField.adjoin K {α₀} ≠ ⊥ := by
      by_contra hcon
      push Not at hcon
      apply hsimple 0
      rw [hcon 0]
      refine eq_top_iff.2 fun x _ => ?_
      have := IntermediateField.mem_adjoin_simple_self K x
      rwa [hcon x] at this
    obtain ⟨α₀, hα₀⟩ := this
    obtain ⟨β, hβint, hβ⟩ := exists_integral_gen (A := D ⧸ 𝔭) (K := K) α₀ (hint α₀)
    have hne : IntermediateField.adjoin K {β} ≠ ⊥ := by rw [hβ]; exact hα₀
    have h1 : Module.finrank K (IntermediateField.adjoin K {β}) ≠ 1 := fun h =>
      hne (IntermediateField.finrank_eq_one_iff.1 h)
    have h2 : 0 < Module.finrank K (IntermediateField.adjoin K {β}) := Module.finrank_pos
    have h3 := Module.finrank_mul_finrank K (IntermediateField.adjoin K {β}) L
    have h4 : 0 < Module.finrank (IntermediateField.adjoin K {β}) L := Module.finrank_pos
    have hlt : Module.finrank (IntermediateField.adjoin K {β}) L < n := by
      have : 2 ≤ Module.finrank K (IntermediateField.adjoin K {β}) := by omega
      nlinarith
    exact finite_of_step hpr hJ 𝔭 K L β hβint (Or.inr (ih _ hlt))

/-- **Lyu Lemma 28, §3.1.** If `D` is an N-2 Prüfer domain and `𝔭` a prime, `D/𝔭` is N-2.

Proof: induction on `[M : κ(𝔭)]` (`key`); each step (`finite_of_step`) realizes `κ(𝔭)⟮α⟯` as the
residue field of the integral closure `E` of `D` in `K[T]/F` (`exists_lemma28_step`, via the valuation-ring
core `exists_algHom_integralClosure_adjoinRoot`), and passes to the Prüfer N-2 domain `E`. -/
theorem isJapanese_quotient {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (hJ : P138.IsJapanese D) (𝔭 : Ideal D) [𝔭.IsPrime] : P138.IsJapanese (D ⧸ 𝔭) := by
  intro M _ _ _ _ hfin
  exact key _ D hpr (IsN2.of_isJapanese hJ) 𝔭 (FractionRing (D ⧸ 𝔭)) M hfin le_rfl

end T100336

end DartLean
