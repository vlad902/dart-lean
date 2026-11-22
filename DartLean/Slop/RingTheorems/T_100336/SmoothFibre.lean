module

public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.Field
public import TauCeti.RingTheory.Smooth.GeometricallyReduced

@[expose] public section

/-!
# Pointwise smoothness and reduced fibres

A pointwise fibre criterion for smoothness (`isSmoothAt_of_forall_mem`) and elementwise
reducedness lemmas for fibres of integral extensions.
-/

/-!
## A pointwise fibre criterion for smoothness

Mathlib's `Algebra.IsSmoothAt.of_formallySmooth_fiber` (Stacks 00TF) asks for the *whole* fibre
`κ(p) ⊗ S` to be formally smooth.  Here we only ask that `qS_q = pS_q` (the local ring of the fibre
at `q` is the field `κ(q)`) and that `κ(p)` is perfect: then `κ(p) ⊗_{R_p} S_q = κ(q)` is
essentially of finite type over the perfect field `κ(p)`, hence formally smooth, and the local
flatness criterion `Algebra.FormallySmooth.of_formallySmooth_residueField_tensor` applies.  The
proof follows Mathlib's proof of `IsSmoothAt.of_formallySmooth_fiber`.
-/

open TensorProduct IsLocalRing

namespace DartLean

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Pointwise fibre criterion (Stacks 00TF, the case of a separable residue field at a generic
point of the fibre).**  Let `S` be flat and finitely presented over `R`, `q` a prime of `S` over
`p` with `κ(p)` perfect, and suppose `qS_q = pS_q`, i.e. every `x ∈ q` has `u x ∈ pS` for some
`u ∉ q`.  Then `S` is smooth over `R` at `q`. -/
@[stacks 00TF "pointwise variant at a point with field fibre"]
theorem isSmoothAt_of_forall_mem [Algebra.FinitePresentation R S] [Module.Flat R S]
    (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [PerfectField (ResidueField (Localization.AtPrime p))]
    (hq : ∀ x ∈ q, ∃ u ∉ q, u * x ∈ p.map (algebraMap R S)) :
    Algebra.IsSmoothAt R q := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
        (M := Algebra.algebraMapSubmonoid S p.primeCompl)
        (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
        by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  -- `pS_q` is the maximal ideal of `S_q`.
  have hmax : (maximalIdeal Rp).map (algebraMap Rp Sq) = maximalIdeal Sq := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun r hr => ?_) ?_
    · exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        (IsLocalRing.mem_maximalIdeal _).mp hr (isUnit_of_map_unit _ _ hu)
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q), Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨u, hu, hux⟩ := hq x hx
      have hmem : algebraMap S Sq (u * x) ∈ (maximalIdeal Rp).map (algebraMap Rp Sq) := by
        have h1 : algebraMap S Sq (u * x) ∈
            (p.map (algebraMap R S)).map (algebraMap S Sq) := Ideal.mem_map_of_mem _ hux
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R Rp Sq,
          ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal] at h1
        exact h1
      have hu' : IsUnit (algebraMap S Sq u) :=
        IsLocalization.map_units (M := q.primeCompl) Sq ⟨u, hu⟩
      rw [map_mul] at hmem
      obtain ⟨v, hv⟩ := hu'
      have : algebraMap S Sq x = ↑v⁻¹ * (algebraMap S Sq u * algebraMap S Sq x) := by
        rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
      rw [Ideal.mem_comap, this]
      exact Ideal.mul_mem_left _ _ hmem
  have : Algebra.EssFiniteType R Sq := Algebra.EssFiniteType.comp R S Sq
  have : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  have : Algebra.FormallySmooth (ResidueField Rp) (ResidueField Rp ⊗[Rp] Sq) := by
    have hF : IsField (ResidueField Rp ⊗[Rp] Sq) := by
      have : IsField (Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq)) := by
        rw [hmax]
        exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance
      have e : (Sq ⧸ (maximalIdeal Rp).map (algebraMap Rp Sq)) ≃+*
          ResidueField Rp ⊗[Rp] Sq :=
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Sq (maximalIdeal Rp)).toRingEquiv
      exact MulEquiv.isField this e.symm.toMulEquiv
    let := hF.toField
    exact Algebra.FormallySmooth.of_perfectField
  have := Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)
  exact .comp R Rp Sq

end

/-!
## Elementwise reducedness lemmas

* `isRadical_map_iff` — `I·S` is radical in a localization `S = M⁻¹B` iff every `z` with a power
  in `I` has `s z ∈ I` for some `s ∈ M`.
* `isReduced_residueField_tensor_iff_isRadical` — `κ ⊗_O S` is reduced iff `𝔪_O S` is radical.
* `exists_mul_mem_of_forall_pow_mem` — zero-dimensionality of a reduced special fibre at a prime
  `q` of an integral extension: `qB_q = JB_q`.
* `exists_mul_mem_of_isSmoothAt` / `forall_pow_mem_of_isSmoothAt` — fibres are reduced at smooth
  points (TauCeti `isReduced_of_smooth`).
-/

/-- `I·S` is radical in a localization `S = M⁻¹B` iff every `z` with a power in `I` has
`s z ∈ I` for some `s ∈ M`. -/
theorem isRadical_map_iff {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    (M : Submonoid B) [IsLocalization M S] (I : Ideal B) :
    (I.map (algebraMap B S)).IsRadical ↔
      ∀ z : B, (∃ N : ℕ, z ^ N ∈ I) → ∃ s ∈ M, s * z ∈ I := by
  constructor
  · rintro hrad z ⟨N, hN⟩
    have h1 : algebraMap B S z ∈ I.map (algebraMap B S) :=
      hrad ⟨N, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hN⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp h1
    simp only at h
    rw [← map_mul] at h
    obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists M S).mp h
    simp only at hc'
    refine ⟨c * s, M.mul_mem hc hs, ?_⟩
    have : c * s * z = c * a := by rw [← hc']; ring
    rw [this]
    exact I.mul_mem_left _ ha
  · intro H w ⟨N, hN⟩
    obtain ⟨⟨z, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M w
    cases N with
    | zero =>
      rw [pow_zero] at hN
      exact (Ideal.eq_top_of_isUnit_mem _ hN isUnit_one).symm ▸ Submodule.mem_top
    | succ N =>
    simp only at hN
    have hzN : algebraMap B S (z ^ (N + 1)) ∈ I.map (algebraMap B S) := by
      have : algebraMap B S (z ^ (N + 1)) =
          IsLocalization.mk' S z ⟨t, ht⟩ ^ (N + 1) * algebraMap B S (t ^ (N + 1)) := by
        rw [map_pow, map_pow, ← mul_pow, IsLocalization.mk'_spec]
      rw [this]
      exact Ideal.mul_mem_right _ _ hN
    obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hzN
    simp only at h
    rw [← map_mul] at h
    obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists M S).mp h
    simp only at hc'
    obtain ⟨s', hs', hs'z⟩ := H (c * s * z) ⟨N + 1, by
      have : (c * s * z) ^ (N + 1) = (c * s) ^ N * (c * (z ^ (N + 1) * s)) := by
        ring
      rw [this, hc']
      exact I.mul_mem_left _ (I.mul_mem_left _ ha)⟩
    have hu : IsUnit (algebraMap B S (s' * (c * s))) :=
      IsLocalization.map_units S ⟨_, M.mul_mem hs' (M.mul_mem hc hs)⟩
    have hz : algebraMap B S z ∈ I.map (algebraMap B S) := by
      rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ (by rw [mul_assoc s']; exact hs'z)
    change IsLocalization.mk' S z ⟨t, ht⟩ ∈ _
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ hz

/-- `κ ⊗_O S` is reduced iff `𝔪_O S` is a radical ideal. -/
theorem isReduced_residueField_tensor_iff_isRadical {O S : Type*} [CommRing O] [IsLocalRing O]
    [CommRing S] [Algebra O S] :
    IsReduced (ResidueField O ⊗[O] S) ↔ ((maximalIdeal O).map (algebraMap O S)).IsRadical := by
  rw [Ideal.isRadical_iff_quotient_reduced]
  let e : (S ⧸ (maximalIdeal O).map (algebraMap O S)) ≃+* ResidueField O ⊗[O] S :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (maximalIdeal O)).toRingEquiv
  exact ⟨fun _ => isReduced_of_injective e.toRingHom e.injective,
    fun _ => isReduced_of_injective e.symm.toRingHom e.symm.injective⟩

/-- **Zero-dimensionality of a reduced fibre.**  Let `B` be integral over `A`, `q` a prime of `B`
over `𝔭`, and `J ⊆ q` an ideal with `𝔭 ⊆ J ∩ A` such that `J B_𝔭` is radical (elementwise).  Then
`q B_q = J B_q`. -/
theorem exists_mul_mem_of_forall_pow_mem {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (𝔭 : Ideal A) [𝔭.IsPrime] (J q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = 𝔭) (hJq : J ≤ q) (hJ : 𝔭 ≤ J.comap (algebraMap A B))
    (hred : ∀ z : B, (∃ N : ℕ, z ^ N ∈ J) → ∃ s ∉ 𝔭, algebraMap A B s * z ∈ J) :
    ∀ x ∈ q, ∃ u ∉ q, u * x ∈ J := by
  intro x hx
  -- first: some `u x^N ∈ J` with `u ∉ q`
  have hpow : ∃ u ∉ q, ∃ N : ℕ, u * x ^ N ∈ J := by
    by_contra hcon
    push Not at hcon
    let M : Submonoid B := q.primeCompl ⊔ Submonoid.powers x
    have hdisj : Disjoint (J : Set B) M := by
      refine Set.disjoint_left.mpr fun y hyJ hyM => ?_
      obtain ⟨u, hu, w, ⟨N, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hyM
      exact hcon u hu N hyJ
    obtain ⟨Q, hQ, hJQ, hQM⟩ := Ideal.exists_le_prime_disjoint J M hdisj
    have hQq : Q ≤ q := fun y hy => by
      by_contra hyq
      exact Set.disjoint_left.mp hQM hy (Submonoid.mem_sup_left (show y ∈ q.primeCompl from hyq))
    have hxQ : x ∉ Q := fun h =>
      Set.disjoint_left.mp hQM h (Submonoid.mem_sup_right (Submonoid.mem_powers x))
    have hcomap : Q.comap (algebraMap A B) = q.comap (algebraMap A B) := by
      refine le_antisymm (Ideal.comap_mono hQq) ?_
      rw [hq]
      exact hJ.trans (Ideal.comap_mono hJQ)
    rcases hQq.lt_or_eq with hlt | heq
    · exact (Ideal.IsIntegral.under_lt_under (R := A) hlt).ne hcomap
    · exact hxQ (heq ▸ hx)
  obtain ⟨u, hu, N, hN⟩ := hpow
  cases N with
  | zero => exact absurd (hJq (by simpa using hN)) hu
  | succ N =>
  obtain ⟨s, hs, hsJ⟩ := hred (u * x) ⟨N + 1, by
    have : (u * x) ^ (N + 1) = u ^ N * (u * x ^ (N + 1)) := by
      ring
    rw [this]
    exact J.mul_mem_left _ hN⟩
  refine ⟨algebraMap A B s * u, fun h => ?_, by rw [mul_assoc]; exact hsJ⟩
  rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
  · exact hs (hq ▸ (Ideal.mem_comap.mpr h))
  · exact hu h

/-- **Fibres are reduced at smooth points.** -/
theorem exists_mul_mem_of_isSmoothAt {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] (𝔪 : Ideal R) [𝔪.IsMaximal] (q : Ideal B) [q.IsPrime]
    [Algebra.IsSmoothAt R q] (z : B) (N : ℕ) (hz : z ^ N ∈ 𝔪.map (algebraMap R B)) :
    ∃ g ∉ q, g * z ∈ 𝔪.map (algebraMap R B) := by
  obtain ⟨g, hg, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R q
  have : IsReduced ((R ⧸ 𝔪) ⊗[R] Localization.Away g) :=
    TauCeti.isReduced_of_smooth (R ⧸ 𝔪) _
  have hrad : (𝔪.map (algebraMap R (Localization.Away g))).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Localization.Away g) 𝔪).toRingEquiv
    exact isReduced_of_injective e.toRingHom e.injective
  rw [IsScalarTower.algebraMap_eq R B (Localization.Away g), ← Ideal.map_map,
    isRadical_map_iff (Submonoid.powers g)] at hrad
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hrad z ⟨N, hz⟩
  exact ⟨g ^ k, fun h => hg (Ideal.IsPrime.mem_of_pow_mem ‹_› k h), hk⟩

/-- **Reduced fibres over the smooth locus.**  If `B` is smooth over `R` at every prime over
`𝔭 ⊆ A` (where `R → A → B`, `𝔪 ⊆ R` maximal, `𝔭 ⊆ 𝔪B ∩ A`), then `𝔪B_𝔭` is radical
(elementwise). -/
theorem forall_pow_mem_of_isSmoothAt {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] [Algebra A B] [Algebra.FinitePresentation R B] (𝔪 : Ideal R) [𝔪.IsMaximal]
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭 : 𝔭 ≤ (𝔪.map (algebraMap R B)).comap (algebraMap A B))
    (hsm : ∀ (Q : Ideal B) [Q.IsPrime], Q.comap (algebraMap A B) = 𝔭 → Algebra.IsSmoothAt R Q) :
    ∀ z : B, (∃ N : ℕ, z ^ N ∈ 𝔪.map (algebraMap R B)) →
      ∃ s ∉ 𝔭, algebraMap A B s * z ∈ 𝔪.map (algebraMap R B) := by
  rintro z ⟨N, hN⟩
  by_contra hcon
  push Not at hcon
  set J := 𝔪.map (algebraMap R B)
  let I' : Ideal B :=
    { carrier := {y | y * z ∈ J}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, add_mul] at *; exact J.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *; exact J.mul_mem_left c hy }
  have hmemI' : ∀ y, y ∈ I' ↔ y * z ∈ J := fun y => Iff.rfl
  have hdisj : Disjoint (I' : Set B) (Algebra.algebraMapSubmonoid B 𝔭.primeCompl) := by
    refine Set.disjoint_left.mpr fun y hy hyM => ?_
    obtain ⟨s, hs, rfl⟩ := hyM
    exact hcon s hs ((hmemI' _).mp hy)
  obtain ⟨Q, hQ, hIQ, hQM⟩ := Ideal.exists_le_prime_disjoint I' _ hdisj
  have hJI : J ≤ I' := fun y hy => (hmemI' y).mpr (J.mul_mem_right _ hy)
  have hcomap : Q.comap (algebraMap A B) = 𝔭 := by
    refine le_antisymm (fun a ha => ?_) (h𝔭.trans (Ideal.comap_mono (hJI.trans hIQ)))
    by_contra ha'
    exact Set.disjoint_left.mp hQM ha ⟨a, ha', rfl⟩
  have := hsm Q hcomap
  obtain ⟨g, hg, hgz⟩ := exists_mul_mem_of_isSmoothAt 𝔪 Q z N hN
  exact hg (hIQ ((hmemI' g).mpr hgz))

end DartLean
