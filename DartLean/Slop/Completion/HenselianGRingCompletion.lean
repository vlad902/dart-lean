module

public import DartLean.Slop.CommutativeAlgebra.AnalyticallyUnramified
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-!
# The completion of a Henselian local G-domain is a domain

* `HenselianUC.exists_section_of_isStandardEtale`, `HenselianUC.exists_section_of_etale`: a
  Henselian local ring `D` (simple roots lift) has `D`-algebra sections of étale algebras at primes
  over `𝔪_D` with trivial residue extension.
* `HenselianUC.isLocalRing_of_finite_of_henselianLocalRing`: a domain finite over a Henselian
  local ring is local (from the above and Mathlib's Stacks 00UJ,
  `Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq`).
* `HenselianUC.isLocalRing_tensor`: `Â ⊗_A E` is local for `E` finite local over `A`.
* `HenselianUC.isRegularRing_fibre_tensor`: fibres of `E → E ⊗_A Â` are formal fibres of `A`
  base-changed to finite extensions, hence regular.
* `HenselianUC.isDomain_localCompletion`: a Henselian Noetherian local domain with geometrically
  regular formal fibres has a domain completion (via its normalization `D'`, finite by Rees, and
  the normality of `D' ⊗_D D̂`, Stacks 0C22).
-/

universe u

namespace DartLean

namespace HenselianUC

open IsLocalRing
open scoped TensorProduct

section Tensor

variable {D : Type u} [CommRing D] [IsLocalRing D]

/-- Every element of `Â` is congruent to an element of `A` modulo the maximal ideal of `Â`. -/
theorem exists_sub_mem_maximalIdeal (x : localCompletion D) :
    ∃ a : D, x - algebraMap D (localCompletion D) a ∈ maximalIdeal (localCompletion D) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (maximalIdeal D) x)
  refine ⟨a, IsLocalRing.le_maximalIdeal (J := RingHom.ker
    (AdicCompletion.evalOneₐ (maximalIdeal D) (R := D)).toRingHom) ?_ ?_⟩
  · intro h
    have h1 : (1 : localCompletion D) ∈ RingHom.ker
        (AdicCompletion.evalOneₐ (maximalIdeal D) (R := D)).toRingHom := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    have : Nontrivial (D ⧸ maximalIdeal D) :=
      Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal D).ne_top
    exact one_ne_zero h1
  · rw [RingHom.mem_ker]
    simp [ha]

variable {E : Type u} [CommRing E] [IsLocalRing E] [Algebra D E] [Module.Finite D E]

/-- **`Â ⊗_A E` is local** for a finite local `A`-algebra `E` (with `A` Noetherian local).

Every maximal ideal `M` of `B = Â ⊗_A E` lies over the maximal ideal of `Â` (`B` is finite over
`Â`) and hence over the maximal ideal of `A`; its trace on `E` is then a prime over `𝔪_A`, which
is maximal since `E` is integral over `A`, i.e. `𝔪_E`.  So the ideal `J = 𝔪_Â B + 𝔪_E B` lies in
the Jacobson radical.  Every element of `B` is `1 ⊗ e` modulo `𝔪_Â B` (`Â = A + 𝔪_Â`), so a
non-unit lies in `J`: the non-units form an ideal. -/
theorem isLocalRing_tensor [IsNoetherianRing D] [Nontrivial (localCompletion D ⊗[D] E)] :
    IsLocalRing (localCompletion D ⊗[D] E) := by
  set Â := localCompletion D
  set B := Â ⊗[D] E
  let ι : E →ₐ[D] B := Algebra.TensorProduct.includeRight
  have hint : Algebra.IsIntegral Â B := Algebra.IsIntegral.of_finite Â B
  -- every maximal ideal contains `𝔪_Â B` and `𝔪_E B`
  have hmax : ∀ M : Ideal B, M.IsMaximal →
      (maximalIdeal Â).map (algebraMap Â B) ≤ M ∧ (maximalIdeal E).map (ι : E →+* B) ≤ M := by
    intro M hM
    have h1 : M.comap (algebraMap Â B) = maximalIdeal Â :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap Â B) (fun x => Algebra.IsIntegral.isIntegral x) M)
    refine ⟨Ideal.map_le_iff_le_comap.mpr h1.ge, Ideal.map_le_iff_le_comap.mpr ?_⟩
    have hP : (M.comap (ι : E →+* B)).IsPrime :=
      Ideal.comap_isPrime M (ι : E →+* B)
    have hD : (M.comap (ι : E →+* B)).comap (algebraMap D E) = maximalIdeal D := by
      rw [Ideal.comap_comap]
      have : (ι : E →+* B).comp (algebraMap D E) = (algebraMap Â B).comp (algebraMap D Â) := by
        ext d
        change (1 : Â) ⊗ₜ[D] algebraMap D E d = algebraMap D Â d ⊗ₜ[D] (1 : E)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
      rw [this, ← Ideal.comap_comap, h1]
      exact IsLocalRing.maximalIdeal_comap (algebraMap D Â)
    have : (M.comap (ι : E →+* B)).IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap D E)
        (fun x => Algebra.IsIntegral.isIntegral x) _ ?_
      rw [hD]; exact maximalIdeal.isMaximal D
    exact (IsLocalRing.eq_maximalIdeal this).ge
  set J : Ideal B := (maximalIdeal Â).map (algebraMap Â B) ⊔ (maximalIdeal E).map (ι : E →+* B)
  have hJ : J ≤ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot]
    refine le_sInf fun M ⟨_, hM⟩ => ?_
    exact sup_le (hmax M hM).1 (hmax M hM).2
  -- every element is `ι e` modulo `𝔪_Â B`
  have happrox : ∀ y : B, ∃ e : E, y - ι e ∈ (maximalIdeal Â).map (algebraMap Â B) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul x e' =>
      obtain ⟨a, ha⟩ := exists_sub_mem_maximalIdeal x
      refine ⟨a • e', ?_⟩
      have : x ⊗ₜ[D] e' - ι (a • e') =
          algebraMap Â B (x - algebraMap D Â a) * (1 ⊗ₜ[D] e') := by
        change x ⊗ₜ[D] e' - (1 : Â) ⊗ₜ[D] (a • e') = _
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.sub_tmul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    | add y z hy hz =>
      obtain ⟨e1, h1⟩ := hy
      obtain ⟨e2, h2⟩ := hz
      refine ⟨e1 + e2, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ h1 h2
  have hnonunit : ∀ y : B, ¬IsUnit y → y ∈ J := by
    intro y hy
    obtain ⟨e, he⟩ := happrox y
    by_cases heu : IsUnit e
    · exfalso
      apply hy
      have hu : IsUnit (ι e) := heu.map ι
      obtain ⟨u, hu⟩ := hu
      have hj : y - ι e ∈ Ring.jacobson B := hJ (Ideal.mem_sup_left he)
      have := (Ring.mem_jacobson_iff.mp hj) (↑u⁻¹ : B)
      have heq : y = ↑u * ((y - ι e) * ↑u⁻¹ + 1) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (u : B), mul_assoc, Units.mul_inv, mul_one, hu]
        ring
      rw [heq]
      exact u.isUnit.mul this
    · have : ι e ∈ J := Ideal.mem_sup_right (Ideal.mem_map_of_mem _
        ((IsLocalRing.mem_maximalIdeal e).mpr heu))
      have := Ideal.add_mem J (Ideal.mem_sup_left he) this
      simpa using this
  have hJne : ∀ y ∈ J, ¬IsUnit y := by
    intro y hy hu
    obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
    have hyM : y ∈ M := sup_le (hmax M hM).1 (hmax M hM).2 hy
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hyM hu)
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  exact hJne _ (Ideal.add_mem J (hnonunit a ha) (hnonunit b hb))

end Tensor

section Henselian

open Polynomial

variable {D : Type u} [CommRing D] [HenselianLocalRing D]

/-- **Henselian sections of standard étale algebras.**  Let `S` be a standard étale `D`-algebra
and `Q` a prime of `S` lying over `𝔪_D` with trivial residue extension (every element of `S` is
congruent mod `Q` to an element of `D`).  Then there is a `D`-algebra section `σ : S → D` with
`σ⁻¹(𝔪_D) = Q`.  (Root lifting for the monic `f` of a presentation `S ≅ D[X]_g/(f)`.) -/
theorem exists_section_of_isStandardEtale {S : Type*} [CommRing S] [Algebra D S]
    [Algebra.IsStandardEtale D S] (Q : Ideal S) [Q.IsPrime]
    (hQ : Q.comap (algebraMap D S) = maximalIdeal D)
    (hres : ∀ s : S, ∃ d : D, s - algebraMap D S d ∈ Q) :
    ∃ σ : S →ₐ[D] D, (maximalIdeal D).comap (σ : S →+* D) = Q := by
  obtain ⟨Pr⟩ := (inferInstance : Nonempty (StandardEtalePresentation D S))
  have hmemQ : ∀ d : D, algebraMap D S d ∈ Q ↔ d ∈ maximalIdeal D := fun d => by
    rw [← hQ, Ideal.mem_comap]
  -- the residue of `x`
  obtain ⟨d, hd⟩ := hres Pr.x
  have hcong : ∀ p : D[X], aeval Pr.x p - algebraMap D S (p.eval d) ∈ Q := by
    intro p
    have : aeval Pr.x p - aeval (algebraMap D S d) p ∈ Q := by
      have h := Polynomial.sub_dvd_eval_sub (Pr.x) (algebraMap D S d) (p.map (algebraMap D S))
      rw [eval_map_algebraMap, eval_map_algebraMap] at h
      obtain ⟨c, hc⟩ := h
      rw [hc]; exact Q.mul_mem_right _ hd
    rw [aeval_algebraMap_apply] at this
    simpa [Polynomial.coe_aeval_eq_eval] using this
  have hfd : Pr.f.eval d ∈ maximalIdeal D := by
    rw [← hmemQ]
    have := hcong Pr.f
    rw [Pr.hasMap.1, zero_sub, neg_mem_iff] at this
    exact this
  have hunit_of : ∀ p : D[X], IsUnit (aeval Pr.x p) → IsUnit (p.eval d) := by
    intro p hp
    by_contra hnu
    have h1 : algebraMap D S (p.eval d) ∈ Q := (hmemQ _).mpr ((mem_maximalIdeal _).mpr hnu)
    have h2 : aeval Pr.x p ∈ Q := by
      have := Q.add_mem (hcong p) h1
      rwa [sub_add_cancel] at this
    exact (Ideal.IsPrime.ne_top ‹_›) (Ideal.eq_top_of_isUnit_mem _ h2 hp)
  have hf'd : IsUnit (Pr.f.derivative.eval d) := hunit_of _ Pr.hasMap.isUnit_derivative_f
  obtain ⟨a, ha, had⟩ := HenselianLocalRing.is_henselian Pr.f Pr.monic_f d hfd hf'd
  have hga : IsUnit (aeval a Pr.g) := by
    have hgd := hunit_of _ Pr.hasMap.2
    rw [Polynomial.coe_aeval_eq_eval]
    by_contra hnu
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub a d Pr.g
    have h1 : Pr.g.eval a - Pr.g.eval d ∈ maximalIdeal D := by
      rw [hc]; exact (maximalIdeal D).mul_mem_right _ had
    have h2 : Pr.g.eval d ∈ maximalIdeal D := by
      have := (maximalIdeal D).sub_mem ((mem_maximalIdeal _).mpr hnu) h1
      rwa [sub_sub_cancel] at this
    exact (mem_maximalIdeal _).mp h2 hgd
  have hmap : Pr.HasMap a := ⟨by
    rw [Polynomial.coe_aeval_eq_eval]; exact ha, hga⟩
  let σ : S →ₐ[D] D := (Pr.lift a hmap).comp Pr.equivRing.toAlgHom
  have hσx : σ Pr.x = a := by
    simp [σ, StandardEtalePresentation.equivRing_x]
  -- the residue map `S → S ⧸ Q ≅ D ⧸ 𝔪`
  have hle : maximalIdeal D ≤ Q.comap (Algebra.ofId D S : D →+* S) := by
    rw [← hQ]; exact le_rfl
  let ψ : D ⧸ maximalIdeal D →ₐ[D] S ⧸ Q :=
    Ideal.quotientMapₐ Q (Algebra.ofId D S) hle
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      have : algebraMap D S x - algebraMap D S y ∈ Q := by
        rw [← Ideal.Quotient.eq]; exact hxy
      rw [← map_sub, hmemQ] at this
      exact Ideal.Quotient.eq.mpr this
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨d', hd'⟩ := hres z
      exact ⟨Ideal.Quotient.mk _ d', (Ideal.Quotient.eq.mpr hd').symm⟩
  let e := AlgEquiv.ofBijective ψ hψ
  let ρ : S →ₐ[D] D ⧸ maximalIdeal D := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ D Q)
  let τ : S →ₐ[D] D ⧸ maximalIdeal D := (Ideal.Quotient.mkₐ D (maximalIdeal D)).comp σ
  have hρx : ρ Pr.x = Ideal.Quotient.mk _ d := by
    apply e.injective
    simp only [ρ, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_eq_mk, e, AlgEquiv.ofBijective_apply]
    exact Ideal.Quotient.eq.mpr hd
  have hτρ : τ = ρ := by
    have : τ.comp Pr.equivRing.symm.toAlgHom = ρ.comp Pr.equivRing.symm.toAlgHom := by
      apply StandardEtalePair.hom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
        StandardEtalePresentation.equivRing_symm_X]
      rw [hρx]
      simp only [τ, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hσx]
      exact Ideal.Quotient.eq.mpr had
    ext s
    have := congrArg (fun φ => φ (Pr.equivRing s)) this
    simpa using this
  refine ⟨σ, ?_⟩
  ext s
  rw [Ideal.mem_comap]
  change σ s ∈ maximalIdeal D ↔ s ∈ Q
  rw [← Ideal.Quotient.eq_zero_iff_mem (I := maximalIdeal D)]
  change τ s = 0 ↔ _
  rw [hτρ]
  simp only [ρ, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- **Henselian sections of étale algebras.**  If `R'` is an étale `D`-algebra and `P` a prime of
`R'` over `𝔪_D` with `κ(𝔪_D) ≅ κ(P)`, there is a `D`-algebra section `σ : R' → D` with
`σ⁻¹(𝔪_D) = P`.  Localize at some `f ∉ P` to make `R'` standard étale
(`Algebra.IsEtaleAt.exists_isStandardEtale`, Stacks 00UE) and apply
`exists_section_of_isStandardEtale`. -/
theorem exists_section_of_etale {R' : Type u} [CommRing R'] [Algebra D R'] [Algebra.Etale D R']
    (P : Ideal R') [P.IsPrime] [P.LiesOver (maximalIdeal D)]
    (H : Function.Bijective (Ideal.ResidueField.mapₐ (maximalIdeal D) P (Algebra.ofId _ _)
      (P.over_def (maximalIdeal D)))) :
    ∃ σ : R' →ₐ[D] D, (maximalIdeal D).comap (σ : R' →+* D) = P := by
  have hPD : P.comap (algebraMap D R') = maximalIdeal D := (P.over_def (maximalIdeal D)).symm
  -- residues of `R'` at `P` come from `D`
  have hresP : ∀ r : R', ∃ d : D, r - algebraMap D R' d ∈ P := by
    intro r
    obtain ⟨y, hy⟩ := H.2 (algebraMap R' P.ResidueField r)
    obtain ⟨d, rfl⟩ := (maximalIdeal D).algebraMap_residueField_surjective y
    refine ⟨d, ?_⟩
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, ← hy, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply, sub_self]
  have : Algebra.IsEtaleAt D P := inferInstance
  obtain ⟨f, hfP, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := D) P
  set S := Localization.Away f
  have hdisj : Disjoint (Submonoid.powers f : Set R') P := by
    rwa [Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)]
  set Q := P.map (algebraMap R' S)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) S P ‹_› hdisj
  have hQP : Q.comap (algebraMap R' S) = P :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) S ‹_› hdisj
  have hQD : Q.comap (algebraMap D S) = maximalIdeal D := by
    rw [IsScalarTower.algebraMap_eq D R' S, ← Ideal.comap_comap, hQP, hPD]
  have hres : ∀ s : S, ∃ d : D, s - algebraMap D S d ∈ Q := by
    intro s
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) s
    obtain ⟨d0, hd0⟩ := hresP f
    obtain ⟨d1, hd1⟩ := hresP r
    have hd0u : IsUnit d0 := by
      by_contra hnu
      have : algebraMap D R' d0 ∈ P := by
        rw [← Ideal.mem_comap, hPD]; exact (mem_maximalIdeal _).mpr hnu
      exact hfP (by simpa using P.add_mem hd0 this)
    obtain ⟨u, rfl⟩ := hd0u
    refine ⟨d1 * ↑(u⁻¹ ^ n), ?_⟩
    have hfn : algebraMap R' S (f ^ n) ∉ Q := by
      rw [← Ideal.mem_comap, hQP]; exact fun h => hfP (‹P.IsPrime›.mem_of_pow_mem n h)
    refine (‹Q.IsPrime›.mem_or_mem ?_).resolve_right hfn
    have hmk : IsLocalization.mk' S r (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) *
        algebraMap R' S (f ^ n) = algebraMap R' S r := IsLocalization.mk'_spec S r _
    rw [sub_mul, hmk, IsScalarTower.algebraMap_apply D R' S, ← map_mul, ← map_sub]
    apply Ideal.mem_map_of_mem
    -- `r - d₁ u⁻ⁿ fⁿ ≡ d₁ - d₁ u⁻ⁿ uⁿ = 0 (mod P)`
    have hfn' : f ^ n - algebraMap D R' (↑u ^ n) ∈ P := by
      rw [map_pow]
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow f (algebraMap D R' ↑u) n
      rw [hc]; exact P.mul_mem_right _ hd0
    have : r - algebraMap D R' (d1 * ↑(u⁻¹ ^ n)) * f ^ n =
        (r - algebraMap D R' d1) - algebraMap D R' (d1 * ↑(u⁻¹ ^ n)) *
          (f ^ n - algebraMap D R' (↑u ^ n)) := by
      have hu : (↑(u⁻¹ ^ n) : D) * ↑u ^ n = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
      rw [mul_sub, ← map_mul, mul_assoc, hu, mul_one]
      ring
    rw [this]
    exact P.sub_mem hd1 (P.mul_mem_left _ hfn')
  obtain ⟨σS, hσS⟩ := exists_section_of_isStandardEtale Q hQD hres
  refine ⟨σS.comp (IsScalarTower.toAlgHom D R' S), ?_⟩
  rw [AlgHom.comp_toRingHom, ← Ideal.comap_comap, hσS]
  exact hQP

/-- **A domain finite over a Henselian local ring is local.**

Given two maximal ideals `q₁, q₂` of `E` (both over `𝔪_D`, `E` being integral over `D`), Mathlib's
étale splitting of the fibre (`Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq`, Stacks
00UJ) gives an étale `R'` with a prime `P` over `𝔪_D`, `κ(P) = κ(𝔪_D)`, and an idempotent `e` of
`R' ⊗_D E` avoiding exactly one prime over `P`, which lies over `q₁`.  Henselianity gives a section
`σ : R' → D` with `σ⁻¹(𝔪_D) = P` (`exists_section_of_etale`); pushing `e` along
`σ ⊗ id : R' ⊗_D E → E` gives an idempotent of the domain `E`, which must be `1` (it avoids `q₁`),
so the pullback of `q₂` also avoids `e` and hence equals the pullback of `q₁`. -/
theorem isLocalRing_of_finite_of_henselianLocalRing (D : Type u) [CommRing D]
    [HenselianLocalRing D] (E : Type u) [CommRing E] [IsDomain E] [Algebra D E]
    [Module.Finite D E] : IsLocalRing E := by
  have hover : ∀ q : Ideal E, q.IsMaximal → q.comap (algebraMap D E) = maximalIdeal D :=
    fun q _ => IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap D E) (fun x => Algebra.IsIntegral.isIntegral x) q)
  have key : ∀ q1 q2 : Ideal E, q1.IsMaximal → q2.IsMaximal → q1 = q2 := by
    intro q1 q2 h1 h2
    have : q1.LiesOver (maximalIdeal D) := ⟨(hover q1 h1).symm⟩
    obtain ⟨R', _, _, _, P, _, _, e, he, P', _, _, hP'q, heP', hbij, -, huniq⟩ :=
      Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (maximalIdeal D) q1
    obtain ⟨σ, hσ⟩ := exists_section_of_etale P hbij
    let Φ : R' ⊗[D] E →ₐ[D] E := Algebra.TensorProduct.lift ((Algebra.ofId D E).comp σ)
      (AlgHom.id D E) (fun _ _ => Commute.all _ _)
    have hΦr : ∀ x : E, Φ (1 ⊗ₜ x) = x := by simp [Φ]
    have hΦl : ∀ r : R', Φ (r ⊗ₜ 1) = algebraMap D E (σ r) := by simp [Φ]
    have hlies : ∀ q : Ideal E, q.IsMaximal → (q.comap (Φ : R' ⊗[D] E →+* E)).LiesOver P := by
      intro q hq
      refine ⟨?_⟩
      ext r
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap]
      change r ∈ P ↔ Φ (r ⊗ₜ 1) ∈ q
      rw [hΦl, ← Ideal.mem_comap, hover q hq, ← hσ, Ideal.mem_comap]
      rfl
    have hcomap : ∀ q : Ideal E, (q.comap (Φ : R' ⊗[D] E →+* E)).comap
        (Algebra.TensorProduct.includeRight (R := D) (A := R') (B := E)).toRingHom = q := by
      intro q; ext x
      simp only [Ideal.mem_comap]
      change Φ (1 ⊗ₜ x) ∈ q ↔ _
      rw [hΦr]
    have : (q1.comap (Φ : R' ⊗[D] E →+* E)).LiesOver P := hlies q1 h1
    have : (q2.comap (Φ : R' ⊗[D] E →+* E)).LiesOver P := hlies q2 h2
    have hQ1 : q1.comap (Φ : R' ⊗[D] E →+* E) = P' :=
      Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hbij _ _ (by rw [hcomap, hP'q])
    have hε : Φ e = 1 := by
      rcases (IsIdempotentElem.iff_eq_zero_or_one.mp (he.map Φ)) with h0 | h1'
      · exfalso; apply heP'
        rw [← hQ1, Ideal.mem_comap]
        change Φ e ∈ q1
        rw [h0]; exact q1.zero_mem
      · exact h1'
    have hQ2 : q2.comap (Φ : R' ⊗[D] E →+* E) = P' := by
      refine huniq _ inferInstance ‹_› ?_
      rw [Ideal.mem_comap]
      change Φ e ∉ q2
      rw [hε]; exact (Ideal.ne_top_iff_one _).mp h2.ne_top
    rw [← hcomap q1, ← hcomap q2, hQ1, hQ2]
  obtain ⟨M, hM⟩ := Ideal.exists_maximal E
  exact IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => key N M hN hM⟩

end Henselian

section Fibre

variable {D : Type u} [CommRing D] [IsLocalRing D] {E : Type u} [CommRing E] [Algebra D E]
  [Module.Finite D E]

/-- **Formal fibres of a finite extension.**  If `E` is a finite `D`-algebra and `D` has
geometrically regular formal fibres, then every fibre `κ(q) ⊗_E (E ⊗_D Â)` of `E → E ⊗_D Â` is a
regular ring: it is `κ(q) ⊗_D Â`, and `κ(q)` is a finite extension of `κ(q ∩ D)`. -/
theorem isRegularRing_fibre_tensor (h : HasGeometricallyRegularFormalFibers D) (q : Ideal E)
    [q.IsPrime] : IsRegularRing (q.ResidueField ⊗[E] (E ⊗[D] localCompletion D)) := by
  set q0 := q.comap (algebraMap D E)
  have : q.LiesOver q0 := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver q0 q
  have hfin : Module.Finite q0.ResidueField q.ResidueField := inferInstance
  have h2 := h q0 q.ResidueField hfin
  have key : ((algebraMap q0.ResidueField q.ResidueField).comp
      (algebraMap D q0.ResidueField)).toAlgebra = (inferInstance : Algebra D q.ResidueField) := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    change algebraMap q0.ResidueField q.ResidueField (algebraMap D q0.ResidueField r) = _
    rw [← IsScalarTower.algebraMap_apply]
  rw [key] at h2
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange D E E q.ResidueField
      (localCompletion D)).symm.toRingEquiv

end Fibre

section Assembly

variable (D : Type u) [CommRing D] [HenselianLocalRing D] [IsNoetherianRing D] [IsDomain D]

/-- **The completion of a Henselian local G-domain is a domain** (analytic irreducibility).

`Â` is reduced (the generic formal fibre is regular), so the normalization `D'` of `D` is finite
(Rees, `finite_integralClosure_of_isReduced_localCompletion`), hence local (`D` Henselian,
`isLocalRing_of_finite_of_henselianLocalRing`).  `B = D' ⊗_D Â` is flat over the normal ring `D'`
with fibres `κ(q) ⊗_{D'} B = κ(q) ⊗_D Â`, regular by geometric regularity of the formal fibres of
`D` (`κ(q)` is finite over `κ(q ∩ D)`), so `B` is normal (Stacks 0C22); it is local
(`isLocalRing_tensor`), hence a domain, and `Â ↪ B` by flatness. -/
theorem isDomain_localCompletion (h : HasGeometricallyRegularFormalFibers D) :
    IsDomain (localCompletion D) := by
  set Â := localCompletion D
  have hred : IsReduced Â := isReduced_localCompletion h
  let K := FractionRing D
  let D' := integralClosure D K
  have : Module.Finite D D' := finite_integralClosure_of_isReduced_localCompletion hred K
  have : IsLocalRing D' := isLocalRing_of_finite_of_henselianLocalRing D D'
  have : IsNoetherianRing D' := Algebra.FiniteType.isNoetherianRing D D'
  have : IsIntegrallyClosed D' := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have hnormD' : IsNormalRing D' := isNormalRing_of_isIntegrallyClosed D'
  have : Module.FaithfullyFlat D Â := Module.FaithfullyFlat.of_flat_of_isLocalHom
  -- `Â ↪ D' ⊗_D Â`
  have hDD' : Function.Injective (algebraMap D D') := by
    intro a b hab
    apply IsFractionRing.injective D K
    have := congrArg (fun x : D' => (x : K)) hab
    simpa using this
  let ι : Â →ₐ[D] D' ⊗[D] Â := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := Â)
      (Algebra.linearMap D D') hDD'
    have : (ι : Â → D' ⊗[D] Â) =
        (LinearMap.rTensor Â (Algebra.linearMap D D')) ∘ (TensorProduct.lid D Â).symm := by
      funext x
      simp [ι]
    rw [this]
    exact h1.comp (TensorProduct.lid D Â).symm.injective
  have : Nontrivial (D' ⊗[D] Â) := hι.nontrivial
  -- the comparison isomorphism with `Â ⊗_D D'`
  let e := (Algebra.TensorProduct.comm D D' Â).toRingEquiv
  have : Nontrivial (Â ⊗[D] D') := e.injective.nontrivial
  have : IsNoetherianRing (Â ⊗[D] D') := Algebra.FiniteType.isNoetherianRing Â _
  have : IsNoetherianRing (D' ⊗[D] Â) := isNoetherianRing_of_ringEquiv _ e.symm
  have hloc2 : IsLocalRing (Â ⊗[D] D') := isLocalRing_tensor
  have : IsLocalRing (D' ⊗[D] Â) :=
    IsLocalRing.of_surjective' e.symm.toRingHom (fun y => ⟨e y, e.symm_apply_apply y⟩)
  -- normality of `D' ⊗_D Â`
  have hnorm : IsNormalRing (D' ⊗[D] Â) := by
    refine IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing hnormD' fun q hq => ?_
    have := isRegularRing_fibre_tensor h q
    exact IsRegularRing.isNormalRing _
  have : IsDomain (D' ⊗[D] Â) := IsNormalRing.isDomain_of_isLocalRing hnorm
  exact hι.isDomain ι.toRingHom

end Assembly

end HenselianUC

end DartLean
