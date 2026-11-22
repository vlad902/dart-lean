module

public import DartLean.Slop.Valuation.PruferIntegralClosure
public import DartLean.Slop.Excellence.UniversallyJapanese
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

/-!
# Lyu Lemma 29: reduction to polynomial algebras

Reference: [Lyu] S. Lyu, *The Japanese and universally Japanese properties for valuation rings and
Prüfer domains*, J. Algebra (2025), arXiv:2502.12357v3, Lemma 29 (§3.1, "if" direction, the
injective case); Stacks 032H (N-1 is local), 00QK (Algebra Lemma 10.125.9), 00QB (ZMT, Mathlib
`Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective`).

Proof, at a maximal ideal `M` of `S` with `𝔭 = M ∩ D`, `k = κ(𝔭)`:
* **Noether normalization of the whole fibre** `k ⊗_D S` (Mathlib `exists_finite_inj_algHom_of_fg`),
  with the variables rescaled by units of `k` so that they are `1 ⊗ sᵢ`, `sᵢ ∈ S`.  This replaces
  Lyu's use of 00QE: no local fibre dimension is needed, because we never localize the fibre.
* **Injectivity of `P = D[t₁,…,tₙ] → S`, `tᵢ ↦ sᵢ`** (the argument of 00QK): a kernel element,
  divided by a coefficient of minimal `D_𝔭`-valuation, has a coefficient `∉ 𝔭`, so it would give a
  nonzero kernel element of `k[t] → k ⊗_D S` (`exists_mul_eq_mul_coeff_notMem`,
  `injective_aeval_of_fiber`).
* **Quasi-finiteness at `M`**: the fibre `κ(q') ⊗_P S`, `q' = M ∩ P`, is spanned over `κ(q')` by the
  images of `k[t]`-module generators of `k ⊗_D S` (the map `k ⊗_D S → κ(q') ⊗_P S` sends `k[t]` into
  `κ(q')`); then `Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField`.
* **ZMT** gives a module-finite `P`-subalgebra `B ⊆ S` and `r ∈ B ∖ M` with `B_r ≅ S_r`; `B` is
  N-2 (`IsN2.of_moduleFinite`), hence so are `B_r` (`IsN2.localization`) and `S_r`.
* **032H** (`isN1_of_forall_isMaximal_exists_away`, via `Module.Finite.of_localizationSpan`).
-/

universe u

namespace DartLean

namespace T100336

/-! ### Stacks 032H: N-1 is local -/

/-- If `R_g` is N-1, then the localization at `g` of the integral closure of `R` in its fraction
field `K` is a finite `R_g`-module (it is the integral closure of `R_g` in `K`). -/
theorem finite_localizedModule_integralClosure {R : Type u} [CommRing R] [IsDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (g : R) (hg : g ≠ 0)
    (h : IsN1 (Localization.Away g)) :
    Module.Finite (Localization.Away g)
      (LocalizedModule (Submonoid.powers g) (integralClosure R K)) := by
  set S := Submonoid.powers g
  have hS : S ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hg
  have hinjS : Function.Injective (algebraMap R (Localization S)) := IsLocalization.injective _ hS
  have hu : ∀ s : S, IsUnit (algebraMap R K s) := fun s =>
    IsLocalization.map_units K (⟨s.val, hS s.property⟩ : nonZeroDivisors R)
  let _ : Algebra (Localization S) K := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower R (Localization S) K :=
    .of_algebraMap_eq (fun x => (IsLocalization.lift_eq hu x).symm)
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  have : IsFractionRing (Localization S) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (Localization S) K
  have hfin : Module.Finite (Localization S) (integralClosure (Localization S) K) := h K
  have : IsLocalization (Algebra.algebraMapSubmonoid K S) K := by
    refine IsLocalization.of_le_isUnit (S := Algebra.algebraMapSubmonoid K S) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hu ⟨s, hs⟩
  let _ : Algebra (integralClosure R K) (integralClosure (Localization S) K) :=
    ((algebraMap (integralClosure R K) K).codRestrict
      (integralClosure (Localization S) K).toSubring (fun x => by
        have : IsIntegral (Localization S) (x : K) := x.property.tower_top (R := R)
        exact this)).toAlgebra
  have : IsScalarTower (integralClosure R K) (integralClosure (Localization S) K) K :=
    .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (integralClosure R K) (integralClosure (Localization S) K) :=
    .of_algebraMap_eq (fun x => Subtype.ext rfl)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R K) S)
      (integralClosure (Localization S) K) := by
    apply IsLocalization.integralClosure (S := K) (Rf := Localization S) (Sf := K)
  let e := IsLocalizedModule.iso S
    (IsScalarTower.toAlgHom R (integralClosure R K) (integralClosure (Localization S) K)).toLinearMap
  exact Module.Finite.equiv (e.extendScalarsOfIsLocalization S (Localization S)).symm

/-- **Stacks 032H** (N-1 is local): a domain `R` is N-1 as soon as every maximal ideal `M`
avoids some `r` with `R_r` N-1.  No Noetherian hypothesis. -/
@[stacks 032H]
theorem isN1_of_forall_isMaximal_exists_away {R : Type u} [CommRing R] [IsDomain R]
    (H : ∀ M : Ideal R, M.IsMaximal → ∃ r ∉ M, IsN1 (Localization.Away r)) : IsN1 R := by
  intro K _ _ _
  set t : Set R := {r | r ≠ 0 ∧ IsN1 (Localization.Away r)}
  have ht : Ideal.span t = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r, hrM, hr⟩ := H M hM
    have hr0 : r ≠ 0 := fun h0 => hrM (h0 ▸ M.zero_mem)
    exact hrM (hle (Ideal.subset_span ⟨hr0, hr⟩))
  exact Module.Finite.of_localizationSpan t ht fun g =>
    finite_localizedModule_integralClosure K g.val g.property.1 g.property.2

/-! ### The local step -/

open MvPolynomial in
/-- **Normalizing a polynomial by a coefficient of minimal valuation** (proof of Stacks 00QK):
if `D_𝔭` is a valuation ring and `h ≠ 0`, then `u • h = a • h'` with `a ≠ 0`, `u ∉ 𝔭` and some
coefficient of `h'` not in `𝔭`. -/
theorem exists_mul_eq_mul_coeff_notMem {D σ : Type*} [CommRing D] [IsDomain D] (p : Ideal D)
    [p.IsPrime] (hV : ∀ x y : Localization.AtPrime p, x ∣ y ∨ y ∣ x)
    (h : MvPolynomial σ D) (hh : h ≠ 0) :
    ∃ a : D, a ≠ 0 ∧ ∃ u ∉ p, ∃ h' : MvPolynomial σ D, C u * h = C a * h' ∧
      ∃ m, h'.coeff m ∉ p := by
  classical
  set L := Localization.AtPrime p
  -- a coefficient of minimal valuation
  have hmin : ∀ s : Finset D, s.Nonempty → ∃ x ∈ s, ∀ y ∈ s,
      algebraMap D L x ∣ algebraMap D L y := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, by simp, by simp⟩
    | cons a s ha hs ih =>
      obtain ⟨x, hx, hxy⟩ := ih
      rcases hV (algebraMap D L a) (algebraMap D L x) with hax | hxa
      · refine ⟨a, by simp, ?_⟩
        intro y hy
        rcases Finset.mem_cons.mp hy with rfl | hy
        · exact dvd_rfl
        · exact hax.trans (hxy y hy)
      · refine ⟨x, by simp [hx], ?_⟩
        intro y hy
        rcases Finset.mem_cons.mp hy with rfl | hy
        · exact hxa
        · exact hxy y hy
  have hne : (h.support.image h.coeff).Nonempty := by
    simpa using (MvPolynomial.support_nonempty.mpr hh)
  obtain ⟨a, ha, hadvd⟩ := hmin _ hne
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp ha
  have ha0 : h.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  have hdiv : ∀ m, ∃ u ∉ p, ∃ e, u * h.coeff m = h.coeff m₀ * e := by
    intro m
    by_cases hm : m ∈ h.support
    · obtain ⟨v, hv⟩ := hadvd _ (Finset.mem_image_of_mem _ hm)
      obtain ⟨e, ⟨w, hw⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl v
      have hv' : algebraMap D L (h.coeff m * w) = algebraMap D L (h.coeff m₀ * e) := by
        rw [map_mul, hv, mul_assoc, IsLocalization.mk'_spec_mk, map_mul]
      obtain ⟨⟨c, hc⟩, hce⟩ := (IsLocalization.eq_iff_exists p.primeCompl L).mp hv'
      refine ⟨c * w, p.primeCompl.mul_mem hc hw, c * e, ?_⟩
      simp only at hce
      linear_combination hce
    · exact ⟨1, p.primeCompl.one_mem, 0, by simp [MvPolynomial.notMem_support_iff.mp hm]⟩
  choose U hU E hE using hdiv
  set s := h.support
  have hUs : ∀ t : Finset (σ →₀ ℕ), ∏ m ∈ t, U m ∈ p.primeCompl := fun t =>
    Submonoid.prod_mem _ fun m _ => hU m
  set h' : MvPolynomial σ D := ∑ m ∈ s, monomial m (E m * ∏ m' ∈ s.erase m, U m')
  have hcoeff : ∀ n, h'.coeff n = if n ∈ s then E n * ∏ m' ∈ s.erase n, U m' else 0 := by
    intro n
    simp only [h', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨h.coeff m₀, ha0, ∏ m ∈ s, U m, hUs s, h', ?_, m₀, ?_⟩
  · ext n
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, hcoeff]
    split_ifs with hn
    · rw [← Finset.mul_prod_erase s U hn]
      linear_combination (∏ m' ∈ s.erase n, U m') * hE n
    · simp [MvPolynomial.notMem_support_iff.mp hn]
  · have hEU : E m₀ = U m₀ := mul_left_cancel₀ ha0 (by linear_combination -(hE m₀))
    rw [hcoeff]
    simp only [hm₀, ↓reduceIte]
    rw [hEU, Finset.mul_prod_erase s U hm₀]
    exact hUs s

open MvPolynomial in
/-- **Stacks 00QK, the injectivity step.**  If `D_𝔭` is a valuation ring, `D ⊆ S` is a domain, and
`k[t] → κ(𝔭) ⊗_D S`, `tᵢ ↦ 1 ⊗ sᵢ`, is injective, then so is `D[t] → S`, `tᵢ ↦ sᵢ`. -/
theorem injective_aeval_of_fiber {D S : Type*} [CommRing D] [IsDomain D] [CommRing S] [IsDomain S]
    [Algebra D S] (hinj : Function.Injective (algebraMap D S)) (p : Ideal D) [p.IsPrime]
    (hV : ∀ x y : Localization.AtPrime p, x ∣ y ∨ y ∣ x) {n : ℕ} (s : Fin n → S)
    (hfib : ∀ f : MvPolynomial (Fin n) D, (1 : p.ResidueField) ⊗ₜ[D] aeval s f = 0 →
      MvPolynomial.map (algebraMap D p.ResidueField) f = 0) :
    Function.Injective (aeval (R := D) s) := by
  rw [injective_iff_map_eq_zero]
  intro h hh0
  by_contra hh
  obtain ⟨a, ha, u, hu, h', heq, m, hm⟩ := exists_mul_eq_mul_coeff_notMem p hV h hh
  have h1 : aeval s h' = 0 := by
    have : aeval s (C a * h') = 0 := by rw [← heq, map_mul, hh0, mul_zero]
    rw [map_mul, aeval_C] at this
    exact (mul_eq_zero.mp this).resolve_left ((map_ne_zero_iff _ hinj).mpr ha)
  have h2 := congrArg (fun q : MvPolynomial (Fin n) p.ResidueField => q.coeff m) (hfib h' (by rw [h1, TensorProduct.tmul_zero]))
  simp only [MvPolynomial.coeff_map] at h2
  exact hm (by simpa using h2)

/-- If `B ⊆ S` is N-2 and `B_r → S_r` is bijective, then `S_r` is N-2. (Stated for a subalgebra so
that the `Localization` instances match those of Mathlib's ZMT.) -/
theorem isN2_away_of_bijective {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (B : Subalgebra R S) (r : B) (hr : (r : S) ≠ 0) (hB : IsN2 B)
    (h : Function.Bijective (Localization.awayMap B.val.toRingHom r)) :
    IsN2 (Localization.Away (r : S)) := by
  have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0]; rfl)
  have : IsDomain (Localization.Away r) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hr0)
  have : IsDomain (Localization.Away (r : S)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  exact (IsN2.localization hB _ (powers_le_nonZeroDivisors_of_noZeroDivisors hr0)).of_ringEquiv
    (RingEquiv.ofBijective (Localization.awayMap B.val.toRingHom r) h)

open MvPolynomial TensorProduct in
/-- **The local step of [Lyu] Lemma 29.**  Every maximal ideal `M` of `S` avoids some `r` with
`S_r` N-2: `S_r` is a localization of a module-finite extension of a polynomial ring `D[t₁,…,tₙ]`. -/
theorem exists_notMem_isN2_away {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (hP : ∀ n : ℕ, IsN2 (MvPolynomial (Fin n) D)) (S : Type u) [CommRing S]
    [IsDomain S] [Algebra D S] (hft : Algebra.FiniteType D S)
    (hinj : Function.Injective (algebraMap D S)) (M : Ideal S) [hM : M.IsMaximal] :
    ∃ r ∉ M, IsN2 (Localization.Away r) := by
  classical
  set p := M.comap (algebraMap D S)
  have hV : ∀ x y : Localization.AtPrime p, x ∣ y ∨ y ∣ x := by
    have := valuationRing_localization_atPrime hpr p
    exact ValuationRing.dvd_total
  set k := p.ResidueField
  set A := p.Fiber S
  set Q₀ := PrimeSpectrum.preimageEquivFiber D S ⟨p, inferInstance⟩ ⟨⟨M, hM.isPrime⟩, rfl⟩
  have : Nontrivial A := ⟨⟨0, 1, fun h => Q₀.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ Q₀.asIdeal.zero_mem))⟩⟩
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨n, g, ginj, gfin⟩ := exists_finite_inj_algHom_of_fg k A
  choose d hd s hs using fun i => Ideal.Fiber.exists_smul_eq_one_tmul (S := S) _ (g (X i))
  have hdk : ∀ i, algebraMap D k (d i) ≠ 0 := fun i h =>
    hd i (Ideal.algebraMap_residueField_eq_zero.mp h)
  -- rescale the variables so that they map to `1 ⊗ sᵢ`
  set σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    aeval fun i => C (algebraMap D k (d i)) * X i
  set σ' : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    aeval fun i => C (algebraMap D k (d i))⁻¹ * X i
  have hσσ' : σ'.comp σ = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [σ, σ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
      MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hdk i), C_1, one_mul]
  have hσinj : Function.Injective σ := Function.LeftInverse.injective (g := σ') fun x => by
    rw [← AlgHom.comp_apply, hσσ', AlgHom.id_apply]
  have hgσ : ∀ i, g (σ (X i)) = 1 ⊗ₜ[D] s i := by
    intro i
    rw [← hs i, Algebra.smul_def, IsScalarTower.algebraMap_apply D k A]
    simp [σ]
  have hcomp : (g.comp σ).toRingHom.comp (MvPolynomial.map (algebraMap D k)) =
      (Algebra.TensorProduct.includeRight (R := D) (A := k) (B := S)).toRingHom.comp
        (aeval (R := D) s).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [σ, AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
        Function.comp_apply, map_C, AlgHom.comp_apply, aeval_C, AlgHom.commutes,
        MvPolynomial.algebraMap_eq]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.algebraMap_apply]
    · simpa using hgσ i
  have hφinj : Function.Injective (aeval (R := D) s) := by
    refine injective_aeval_of_fiber hinj p hV s fun f hf => ?_
    refine (ginj.comp hσinj) ?_
    have := congrArg (fun φ => φ f) hcomp
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    simpa using this.trans hf
  -- `S` as an algebra over `P = D[t₁,…,tₙ]`
  set P := MvPolynomial (Fin n) D
  let φ : P →ₐ[D] S := aeval s
  let _ : Algebra P S := φ.toRingHom.toAlgebra
  have : IsScalarTower D P S := .of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Algebra.FiniteType P S := Algebra.FiniteType.of_restrictScalars_finiteType D P S
  set q' := M.comap (algebraMap P S)
  have hpq : p = q'.comap (Algebra.ofId D P).toRingHom := by
    simp only [p, q', Ideal.comap_comap]; congr 1; exact IsScalarTower.algebraMap_eq D P S
  set κ := q'.ResidueField
  set C := q'.Fiber S
  let ψ : A →ₐ[D] C := Algebra.TensorProduct.lift
    ((IsScalarTower.toAlgHom D κ C).comp (Ideal.ResidueField.mapₐ p q' (Algebra.ofId D P) hpq))
    ((Algebra.TensorProduct.includeRight (R := P) (A := κ) (B := S)).restrictScalars D)
    (fun _ _ => .all _ _)
  have hψ1 : ∀ y : S, ψ (1 ⊗ₜ y) = 1 ⊗ₜ y := fun y => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hψk : ∀ c : k, ∃ c' : κ, ψ (c ⊗ₜ 1) = algebraMap κ C c' := fun c =>
    ⟨Ideal.ResidueField.mapₐ p q' (Algebra.ofId D P) hpq c, by
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl⟩
  have hψg : ∀ f, ∃ c : κ, ψ (g f) = algebraMap κ C c := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      exact hψk a
    | add f₁ f₂ h₁ h₂ =>
      obtain ⟨c₁, hc₁⟩ := h₁
      obtain ⟨c₂, hc₂⟩ := h₂
      exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂, map_add]⟩
    | mul_X f i h =>
      obtain ⟨c, hc⟩ := h
      have hdκ : algebraMap D κ (d i) ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply D P κ]
        intro h0
        rw [Ideal.algebraMap_residueField_eq_zero] at h0
        exact hd i (by rw [hpq]; exact h0)
      have hX : algebraMap D C (d i) * ψ (g (X i)) = algebraMap κ C (algebraMap P κ (X i)) := by
        rw [← Algebra.smul_def, ← map_smul, hs i, hψ1, ← IsScalarTower.algebraMap_apply,
          ← Algebra.TensorProduct.includeRight_apply,
          show s i = algebraMap P S (X i) from (aeval_X s i).symm, AlgHom.commutes]
      refine ⟨c * ((algebraMap D κ (d i))⁻¹ * algebraMap P κ (X i)), ?_⟩
      rw [map_mul, map_mul, hc, map_mul, map_mul, ← hX, IsScalarTower.algebraMap_apply D κ C,
        ← mul_assoc (algebraMap κ C _⁻¹), ← map_mul, inv_mul_cancel₀ hdκ,
        map_one, one_mul]
  -- the fibre of `P → S` at `q'` is finite over `κ(q')`
  have hCfin : Module.Finite κ C := by
    let _ : Algebra (MvPolynomial (Fin n) k) A := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin n) k) A := gfin
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) k) (M := A)
    refine ⟨⟨T.image ψ, ?_⟩⟩
    rw [Finset.coe_image, eq_top_iff]
    have h1 : ∀ y : S, (1 : κ) ⊗ₜ[P] y ∈ Submodule.span κ (ψ '' T) := by
      intro y
      have hy : (1 : k) ⊗ₜ[D] y ∈ Submodule.span (MvPolynomial (Fin n) k) (T : Set A) :=
        hT ▸ Submodule.mem_top
      obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).mp hy
      rw [← hψ1, ← hf, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨c, hc⟩ := hψg (f a)
      rw [Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra]
      change ψ (g (f a)) * ψ a ∈ _
      rw [hc, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    intro x _
    induction x using TensorProduct.inductionOn with
    | tmul c y =>
      have : c ⊗ₜ[P] y = c • ((1 : κ) ⊗ₜ[P] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (h1 y)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  -- quasi-finiteness at `M`, then Zariski's main theorem
  let Q := PrimeSpectrum.preimageEquivFiber P S ⟨q', inferInstance⟩ ⟨⟨M, hM.isPrime⟩, rfl⟩
  have hQ : Q.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom = M :=
    congrArg (fun z => z.val.asIdeal)
      ((PrimeSpectrum.preimageEquivFiber P S ⟨q', inferInstance⟩).symm_apply_apply
        ⟨⟨M, hM.isPrime⟩, rfl⟩)
  have : M.LiesOver q' := ⟨rfl⟩
  have : Algebra.QuasiFiniteAt P M := .of_quasiFiniteAt_residueField q' M Q.asIdeal hQ
  obtain ⟨B, hBfg, r, hrM, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := P) M
  have : Module.Finite P B := ⟨(Submodule.fg_top _).mpr hBfg⟩
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).mpr fun x y hxy =>
    hφinj (congrArg Subtype.val hxy)
  have hBN2 : IsN2 B := (hP n).of_moduleFinite
  have hrS0 : (r : S) ≠ 0 := fun h => hrM (by rw [h]; exact M.zero_mem)
  exact ⟨r, hrM, isN2_away_of_bijective B r hrS0 hBN2 hbij⟩

/-- **Lyu Lemma 29, injective case.** Let `D` be Prüfer with all `D[x₁,…,xₙ]` N-2.  Then
every finite type `D`-algebra `S` which is a domain containing `D` is N-1. -/
theorem isN1_of_finiteType_of_forall_isN2 {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (hP : ∀ n : ℕ, IsN2 (MvPolynomial (Fin n) D)) (S : Type u) [CommRing S]
    [IsDomain S] [Algebra D S] (hft : Algebra.FiniteType D S)
    (hinj : Function.Injective (algebraMap D S)) : IsN1 S :=
  isN1_of_forall_isMaximal_exists_away fun M _ => by
    obtain ⟨r, hr, h⟩ := exists_notMem_isN2_away hpr hP S hft hinj M
    exact ⟨r, hr, fun F _ _ _ => h.finite_integralClosure F⟩

end T100336

end DartLean
