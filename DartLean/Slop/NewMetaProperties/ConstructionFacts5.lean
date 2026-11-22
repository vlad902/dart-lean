module

public import DartLean.Slop.NewMetaProperties.ConstructionFacts4c
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_129.Meta
public import DartLean.Slop.RingProperties.P_129.Def

@[expose] public section

/-! # Construction facts: uniform dimension and complete intersections (C1–C3)

General construction facts.

* **C1** `not_P_85_left_polynomial`, `not_P_85_right_polynomial`, `not_P_85_left_powerSeries`,
  `not_P_85_right_powerSeries`: if `R` has infinite uniform dimension on a side, so do `R[X]` and
  `R⟦X⟧` (an independent family `Iₙ` of nonzero left ideals gives the independent family
  `Iₙ[X]` / `Iₙ⟦X⟧`).
* **C2** `not_P_85_left_trivSqZeroExt`, `not_P_85_right_trivSqZeroExt`: same for `R ⋉ R`
  (via the left ideals `0 ⋉ Iₙ`).
* **C3** `P_129_trivSqZeroExt`, `P_129_powerSeries`: a local complete intersection stays one
  under `R ↦ R ⋉ R` and `R ↦ R⟦X⟧`.  The first goes through `R ⋉ R ≅ R⟦X⟧ ⧸ (X²)` and the
  general fact `isCompleteIntersectionLocalRing_quotient_of_mem_sq` (a quotient of a complete
  intersection by a nonzerodivisor `x ∈ 𝔪²` is a complete intersection).
-/

namespace DartLean

namespace ConstructionFacts4

universe u

open Polynomial PowerSeries TrivSqZeroExt MulOpposite

/-! ### A transfer principle for `P_85` -/

/-- **Transfer of infinite uniform dimension.**  A map of left-ideal lattices that is monotone,
sends `⊥` to `⊥`, nonzero ideals to nonzero ideals, and satisfies `Φ a ⊓ Φ b ≤ Φ (a ⊓ b)`
carries an infinite independent family of nonzero left ideals of `R` to one of `S`. -/
theorem not_P_85_of_transfer {R S : Type u} [Ring R] [Ring S]
    (Φ : Submodule R R → Submodule S S) (hmono : Monotone Φ)
    (hinf : ∀ a b, Φ a ⊓ Φ b ≤ Φ (a ⊓ b)) (hbot : Φ ⊥ = ⊥) (hne : ∀ I, I ≠ ⊥ → Φ I ≠ ⊥)
    (h : ¬ P_85.left R) : ¬ P_85.left S := by
  intro hS
  apply h
  rintro ⟨f, hf, hind⟩
  refine hS ⟨fun n => Φ (f n), fun n => hne _ (hf n), fun i => ?_⟩
  rw [disjoint_iff, eq_bot_iff]
  calc Φ (f i) ⊓ ⨆ (j) (_ : j ≠ i), Φ (f j)
      ≤ Φ (f i) ⊓ Φ (⨆ (j) (_ : j ≠ i), f j) :=
        inf_le_inf_left _ (iSup₂_le fun j hj => hmono (le_iSup₂ (f := fun j _ => f j) j hj))
    _ ≤ Φ (f i ⊓ ⨆ (j) (_ : j ≠ i), f j) := hinf _ _
    _ = ⊥ := by rw [(hind i).eq_bot, hbot]

/-! ### C1: polynomials and power series -/

section Poly

variable {R : Type u} [Ring R]

/-- `I[X]`: polynomials with all coefficients in the left ideal `I`. -/
noncomputable def polyIdeal (I : Submodule R R) : Submodule R[X] R[X] where
  carrier := {p | ∀ n, p.coeff n ∈ I}
  add_mem' {p q} hp hq n := by rw [coeff_add]; exact I.add_mem (hp n) (hq n)
  zero_mem' n := by rw [coeff_zero]; exact I.zero_mem
  smul_mem' c p hp n := by
    rw [smul_eq_mul, Polynomial.coeff_mul]
    exact Submodule.sum_mem _ fun x _ => Ideal.mul_mem_left I _ (hp _)

theorem not_P_85_left_polynomial (h : ¬ P_85.left R) : ¬ P_85.left R[X] := by
  refine not_P_85_of_transfer (R := R) (S := R[X]) polyIdeal (fun a b hab p hp n => hab (hp n))
    (fun a b p hp n => ⟨hp.1 n, hp.2 n⟩) ?_ ?_ h
  · ext p
    simp only [Submodule.mem_bot]
    refine ⟨fun hp => AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_, fun hp n => by simp [hp]⟩
    simpa using hp n
  · intro I hI hΦ
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hmem : Polynomial.C a ∈ polyIdeal I := fun n => by
      rw [Polynomial.coeff_C]; split_ifs
      · exact ha
      · exact I.zero_mem
    rw [hΦ, Submodule.mem_bot, Polynomial.C_eq_zero] at hmem
    exact ha0 hmem

theorem not_P_85_right_polynomial (h : ¬ P_85.right R) : ¬ P_85.right R[X] := fun hR =>
  not_P_85_left_polynomial (R := Rᵐᵒᵖ) h (P_85.well_defined (Polynomial.opRingEquiv R) hR)

/-- `I⟦X⟧`: power series with all coefficients in the left ideal `I`. -/
noncomputable def powerSeriesIdeal (I : Submodule R R) : Submodule R⟦X⟧ R⟦X⟧ where
  carrier := {p | ∀ n, coeff n p ∈ I}
  add_mem' {p q} hp hq n := by rw [map_add]; exact I.add_mem (hp n) (hq n)
  zero_mem' n := by rw [map_zero]; exact I.zero_mem
  smul_mem' c p hp n := by
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    exact Submodule.sum_mem _ fun x _ => Ideal.mul_mem_left I _ (hp _)

theorem not_P_85_left_powerSeries (h : ¬ P_85.left R) : ¬ P_85.left R⟦X⟧ := by
  refine not_P_85_of_transfer (R := R) (S := R⟦X⟧) powerSeriesIdeal (fun a b hab p hp n => hab (hp n))
    (fun a b p hp n => ⟨hp.1 n, hp.2 n⟩) ?_ ?_ h
  · ext p
    simp only [Submodule.mem_bot]
    refine ⟨fun hp => PowerSeries.ext fun n => ?_, fun hp n => by simp [hp]⟩
    simpa using hp n
  · intro I hI hΦ
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hmem : PowerSeries.C a ∈ powerSeriesIdeal I := fun n => by
      rw [PowerSeries.coeff_C]; split_ifs
      · exact ha
      · exact I.zero_mem
    rw [hΦ, Submodule.mem_bot] at hmem
    exact ha0 (by simpa using congrArg PowerSeries.constantCoeff hmem)

theorem not_P_85_right_powerSeries (h : ¬ P_85.right R) : ¬ P_85.right R⟦X⟧ := fun hR =>
  not_P_85_left_powerSeries (R := Rᵐᵒᵖ) h (P_85.well_defined (powerSeriesOpRingEquiv R) hR)

end Poly

/-! ### C2: the trivial extension `R ⋉ R` -/

section TSq

variable {R : Type u} [Ring R]

theorem not_P_85_left_trivSqZeroExt (h : ¬ P_85.left R) : ¬ P_85.left (TSq R) := by
  refine not_P_85_of_transfer TSq.phi (fun a b hab => TSq.phi_mono hab)
    (fun a b x hx => TSq.mem_phi.2 ⟨(TSq.mem_phi.1 hx.1).1, (TSq.mem_phi.1 hx.1).2,
      (TSq.mem_phi.1 hx.2).2⟩) TSq.phi_bot ?_ h
  intro I hI hΦ
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hmem : (inr a : TSq R) ∈ TSq.phi I := TSq.mem_phi.2 ⟨by simp, by simpa using ha⟩
  rw [hΦ, Submodule.mem_bot] at hmem
  exact ha0 (by simpa using congrArg TrivSqZeroExt.snd hmem)

theorem not_P_85_right_trivSqZeroExt (h : ¬ P_85.right R) : ¬ P_85.right (TSq R) := fun hR =>
  not_P_85_left_trivSqZeroExt (R := Rᵐᵒᵖ) h (P_85.well_defined TSq.opEquiv hR)

end TSq

/-! ### C3: complete intersections -/

section LCI

open IsLocalRing

/-- `μ(𝔪_{R/xR}) = μ(𝔪_R)` for `x ∈ 𝔪²`. -/
theorem spanFinrank_maximalIdeal_quotient_of_mem_sq {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = (maximalIdeal R).spanFinrank := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {x})
  have hmap : (maximalIdeal R).map mk = maximalIdeal (R ⧸ Ideal.span {x}) :=
    map_maximalIdeal_of_surjective mk Ideal.Quotient.mk_surjective
  apply le_antisymm
  · rw [← hmap]
    exact Ideal.spanFinrank_map_le_of_fg mk (maximalIdeal R).fg_of_isNoetherianRing
  · set M' := maximalIdeal (R ⧸ Ideal.span {x})
    have hfg : M'.FG := M'.fg_of_isNoetherianRing
    set G := M'.generators
    have hGfin : G.Finite := Submodule.FG.finite_generators hfg
    have hlift : ∀ y : R ⧸ Ideal.span {x}, ∃ a : R, mk a = y := fun y =>
      Ideal.Quotient.mk_surjective y
    choose lift hlift using hlift
    set L := lift '' G
    have hLfin : L.Finite := hGfin.image _
    have hcomap : M'.comap mk = maximalIdeal R :=
      ((local_hom_tfae mk).out 1 5).mp
        (IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective)
    have hLm : Ideal.span L ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rw [← hcomap]
      change mk (lift y) ∈ M'
      rw [hlift]
      exact M'.span_generators ▸ Ideal.subset_span hy
    have hmapL : (Ideal.span L).map mk = M' := by
      rw [Ideal.map_span, ← Set.image_comp]
      conv_rhs => rw [← M'.span_generators]
      congr 1
      simp only [Function.comp_def, hlift, Set.image_id']
      rfl
    have hle : maximalIdeal R ≤ Ideal.span L ⊔ maximalIdeal R • maximalIdeal R := by
      intro z hz
      have hz' : mk z ∈ (Ideal.span L).map mk := by
        rw [hmapL, ← hcomap] at *; exact hz
      obtain ⟨n, hn, hnz⟩ :=
        (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).1 hz'
      have hdiff : z - n ∈ Ideal.span {x} := by
        rw [← Ideal.Quotient.eq]; exact hnz.symm
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hdiff
      have hx' : x ∈ maximalIdeal R • maximalIdeal R := by
        rw [smul_eq_mul, ← pow_two]; exact hx
      have : z = n + c * x := by rw [hc]; ring
      rw [this]
      exact Submodule.add_mem_sup hn (Ideal.mul_mem_left _ c hx')
    have hNak : maximalIdeal R ≤ Ideal.span L :=
      Submodule.le_of_le_smul_of_le_jacobson (maximalIdeal R).fg_of_isNoetherianRing
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge hle
    have heq : maximalIdeal R = Ideal.span L := le_antisymm hNak hLm
    calc (maximalIdeal R).spanFinrank = (Ideal.span L).spanFinrank := by rw [← heq]
      _ ≤ L.ncard := Submodule.spanFinrank_span_le_ncard_of_finite hLfin
      _ ≤ G.ncard := Set.ncard_image_le hGfin
      _ = M'.spanFinrank := Submodule.FG.generators_ncard hfg

/-- `μ(I ⊔ sS) ≤ μ(I) + 1` for a finitely generated ideal `I`. -/
theorem spanFinrank_sup_span_singleton_le {S : Type u} [CommRing S] (I : Ideal S) (hI : I.FG)
    (s : S) : (I ⊔ Ideal.span {s}).spanFinrank ≤ I.spanFinrank + 1 := by
  classical
  have hG : I.generators.Finite := Submodule.FG.finite_generators hI
  have heq : I ⊔ Ideal.span {s} = Ideal.span (insert s I.generators) := by
    rw [Set.insert_eq, Ideal.span_union, sup_comm]
    congr 1
    exact I.span_generators.symm
  rw [heq]
  calc (Ideal.span (insert s I.generators)).spanFinrank
      ≤ (insert s I.generators).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (hG.insert s)
    _ ≤ I.generators.ncard + 1 := Set.ncard_insert_le _ _
    _ = I.spanFinrank + 1 := by rw [Submodule.FG.generators_ncard hI]

/-- **The core inequality, for a quotient of a regular local ring.**  If `S` is regular local,
`f : S ↠ C` and `y ∈ C` (with `C/yC` local), then `ε₁(C/yC) + μ(𝔪_C) ≤ ε₁(C) + 1 + μ(𝔪_{C/yC})`. -/
theorem epsilon1_quotient_le_of_surjective {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {C : Type u} [CommRing C] [IsLocalRing C] [IsNoetherianRing C] (f : S →+* C)
    (hf : Function.Surjective f) (y : C)
    [IsLocalRing (C ⧸ Ideal.span {y})] :
    epsilon1 (C ⧸ Ideal.span {y}) + (maximalIdeal C).spanFinrank ≤
      epsilon1 C + 1 + (maximalIdeal (C ⧸ Ideal.span {y})).spanFinrank := by
  obtain ⟨s, hs⟩ := hf y
  set I := RingHom.ker f
  set K := Ideal.span {s}
  let g : S →+* C ⧸ Ideal.span {y} := (Ideal.Quotient.mk _).comp f
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hmapK : K.map f = Ideal.span {y} := by
    rw [Ideal.map_span, Set.image_singleton, hs]
  have hker : RingHom.ker g = I ⊔ K := by
    have h1 : RingHom.ker g = (Ideal.span {y}).comap f := by
      rw [← RingHom.comap_ker, Ideal.mk_ker]
    rw [h1, ← hmapK, Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_comm]
  have e1 := epsilon1_add_ringKrullDim_eq_spanFinrank_add_spanFinrank_of_surjective S C f hf
  have e2 := epsilon1_add_ringKrullDim_eq_spanFinrank_add_spanFinrank_of_surjective S
    (C ⧸ Ideal.span {y}) g hg
  rw [hker] at e2
  have e3 : (I ⊔ K).spanFinrank ≤ I.spanFinrank + 1 :=
    spanFinrank_sup_span_singleton_le I I.fg_of_isNoetherianRing s
  rw [← (isRegularLocalRing_iff S).mp ‹_›] at e1 e2
  have e1' : epsilon1 C + (maximalIdeal S).spanFinrank =
      I.spanFinrank + (maximalIdeal C).spanFinrank := by exact_mod_cast e1
  have e2' : epsilon1 (C ⧸ Ideal.span {y}) + (maximalIdeal S).spanFinrank =
      (I ⊔ K).spanFinrank + (maximalIdeal (C ⧸ Ideal.span {y})).spanFinrank := by
    exact_mod_cast e2
  omega

/-- **Quotients of complete intersections by a nonzerodivisor in `𝔪²`.**  If `R` is a local
complete intersection and `x ∈ 𝔪²` is a nonzerodivisor, then `R ⧸ xR` is a complete
intersection.  (`ε₁` rises by at most one, `dim` drops by exactly one, `μ(𝔪)` is unchanged.) -/
theorem isCompleteIntersectionLocalRing_quotient_of_mem_sq {R : Type u} [CommRing R]
    [hR : IsCompleteIntersectionLocalRing R] {x : R} (hx2 : x ∈ maximalIdeal R ^ 2)
    (hreg : x ∈ nonZeroDivisors R) :
    IsCompleteIntersectionLocalRing (R ⧸ Ideal.span {x}) := by
  classical
  have hxm : x ∈ maximalIdeal R := Ideal.pow_le_self two_ne_zero hx2
  set I : Ideal R := Ideal.span {x}
  have hne : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).1 hxm
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  set C := AdicCompletion (maximalIdeal R) R
  set y := algebraMap R C x
  have hyCm : y ∈ maximalIdeal C := by
    rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ hxm
  have hyC2 : y ∈ maximalIdeal C ^ 2 := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx2
  set J : Ideal C := I.map (algebraMap R C)
  have hJ : J = Ideal.span {y} := by
    rw [show J = (Ideal.span {x}).map (algebraMap R C) from rfl, Ideal.map_span,
      Set.image_singleton]
  have hneY : Ideal.span {y} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal _).1 hyCm
  have hneJ : J ≠ ⊤ := hJ ▸ hneY
  have : Nontrivial (C ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hneJ
  have : IsLocalRing (C ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Nontrivial (C ⧸ Ideal.span {y}) := Ideal.Quotient.nontrivial_iff.mpr hneY
  have : IsLocalRing (C ⧸ Ideal.span {y}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  -- the core inequality in the completion
  obtain ⟨S, _, _, f, hf, -⟩ := exist_isRegularLocalRing_surjective_adicCompletion_ker_le R
  have hcore : epsilon1 (C ⧸ Ideal.span {y}) + (maximalIdeal C).spanFinrank ≤
      epsilon1 C + 1 + (maximalIdeal (C ⧸ Ideal.span {y})).spanFinrank :=
    epsilon1_quotient_le_of_surjective f hf y
  let eJ : (C ⧸ J) ≃+* (C ⧸ Ideal.span {y}) := Ideal.quotEquivOfEq hJ
  -- flat comparison `R/xR → C/xC`
  have hflat : (algebraMap (R ⧸ I) (C ⧸ J)).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).toLinearEquiv
  have hcomp : (algebraMap (R ⧸ I) (C ⧸ J)).comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk J).comp (algebraMap R C) := RingHom.ext fun r => rfl
  have hmax : maximalIdeal (C ⧸ J) =
      (maximalIdeal (R ⧸ I)).map (algebraMap (R ⧸ I) (C ⧸ J)) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      Ideal.map_map, hcomp, ← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  have hμR : (maximalIdeal (R ⧸ I)).spanFinrank = (maximalIdeal R).spanFinrank :=
    spanFinrank_maximalIdeal_quotient_of_mem_sq hx2
  have hμC : (maximalIdeal (C ⧸ Ideal.span {y})).spanFinrank = (maximalIdeal C).spanFinrank :=
    spanFinrank_maximalIdeal_quotient_of_mem_sq hyC2
  have hμCJ : (maximalIdeal (C ⧸ J)).spanFinrank =
      (maximalIdeal (C ⧸ Ideal.span {y})).spanFinrank := by
    rw [← map_ringEquiv_maximalIdeal eJ, Ideal.spanFinrank_map_eq_of_ringEquiv]
  have hμRC : (maximalIdeal C).spanFinrank = (maximalIdeal R).spanFinrank :=
    AdicCompletion.spanFinrank_maximalIdeal_eq
  have hμ : (maximalIdeal (C ⧸ J)).spanFinrank = (maximalIdeal (R ⧸ I)).spanFinrank := by
    omega
  have hε : epsilon1 (C ⧸ J) = epsilon1 (R ⧸ I) := epsilon1_eq_of_flat _ _ _ hflat hmax hμ
  have hεJ : epsilon1 (C ⧸ J) = epsilon1 (C ⧸ Ideal.span {y}) := epsilon1_eq_of_ringEquiv eJ
  have hεC : epsilon1 C = epsilon1 R := AdicCompletion.epsilon1_eq R
  have hle : epsilon1 (R ⧸ I) ≤ epsilon1 R + 1 := by omega
  -- dimensions
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hreg) hxm
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ I) = d := by
    generalize hn : ringKrullDim (R ⧸ I) = n
    induction n with
    | bot => exact absurd hn ringKrullDim_ne_bot
    | coe n =>
        induction n with
        | top => exact absurd hn ringKrullDim_ne_top
        | coe n => exact ⟨n, rfl⟩
  have hci' := (isCompleteIntersectionLocalRing_def R).mp hR
  rw [← hdim, hd] at hci'
  have hci'' : epsilon1 R + (d + 1) = (maximalIdeal R).spanFinrank := by exact_mod_cast hci'
  have hge := epsilon1_add_ringKrullDim_ge (R ⧸ I)
  rw [hd] at hge
  have hge' : (maximalIdeal (R ⧸ I)).spanFinrank ≤ epsilon1 (R ⧸ I) + d := by exact_mod_cast hge
  rw [isCompleteIntersectionLocalRing_def, hd]
  have : epsilon1 (R ⧸ I) + d = (maximalIdeal (R ⧸ I)).spanFinrank := by omega
  exact_mod_cast this

end LCI

/-! ### `R ⋉ R ≅ R⟦X⟧ ⧸ (X²)` -/

section TSqPowerSeries

variable {R : Type u} [CommRing R]

/-- Truncation `R⟦X⟧ → R ⋉ R`, `f ↦ (f₀, f₁)`. -/
noncomputable def truncTSq : R⟦X⟧ →+* TSq R where
  toFun f := inl (coeff 0 f) + inr (coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp [PowerSeries.coeff_mul]
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp [add_add_add_comm]

theorem truncTSq_surjective : Function.Surjective (truncTSq (R := R)) := by
  intro t
  refine ⟨PowerSeries.mk fun n => if n = 0 then t.fst else if n = 1 then t.snd else 0, ?_⟩
  ext <;> simp [truncTSq]

theorem ker_truncTSq : RingHom.ker (truncTSq (R := R)) = Ideal.span {(X : R⟦X⟧) ^ 2} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h m hm
    have h0 := congrArg TrivSqZeroExt.fst h
    have h1 := congrArg TrivSqZeroExt.snd h
    simp only [truncTSq, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl,
      fst_inr, add_zero, fst_zero, snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h0 h1
    interval_cases m
    · exact h0
    · exact h1
  · intro h
    ext
    · simpa [truncTSq] using h 0 (by norm_num)
    · simp [truncTSq, h 1 (by norm_num)]

/-- `R⟦X⟧ ⧸ (X²) ≃+* R ⋉ R`. -/
noncomputable def powerSeriesQuotEquiv : R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ 2} ≃+* TSq R :=
  (Ideal.quotEquivOfEq ker_truncTSq.symm).trans
    (RingHom.quotientKerEquivOfSurjective truncTSq_surjective)

end TSqPowerSeries

open IsLocalRing in
/-- **C3 (`R ⋉ R`).**  If `R` is a local complete intersection, so is `R ⋉ R`. -/
theorem isCompleteIntersectionLocalRing_trivSqZeroExt (R : Type u) [CommRing R]
    [IsCompleteIntersectionLocalRing R] : IsCompleteIntersectionLocalRing (TSq R) := by
  have hci : IsCompleteIntersectionLocalRing R⟦X⟧ := isCompleteIntersectionLocalRing_powerSeries R
  have hXm : (X : R⟦X⟧) ∈ maximalIdeal R⟦X⟧ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hX2 : (X : R⟦X⟧) ^ 2 ∈ maximalIdeal R⟦X⟧ ^ 2 := Ideal.pow_mem_pow hXm 2
  have hreg : (X : R⟦X⟧) ^ 2 ∈ nonZeroDivisors R⟦X⟧ := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    rw [pow_two, ← mul_assoc] at hz
    have h1 : z * PowerSeries.X = 0 := PowerSeries.mul_X_inj.1 (by rw [hz, zero_mul])
    exact PowerSeries.mul_X_inj.1 (by rw [h1, zero_mul])
  exact P_129_transfer powerSeriesQuotEquiv
    (isCompleteIntersectionLocalRing_quotient_of_mem_sq hX2 hreg)

/-- **C3 (`R ⋉ R`), as `P_129`.** -/
theorem P_129_trivSqZeroExt {R : Type u} [CommRing R] (h : P_129 R) : P_129 (TSq R) := by
  obtain ⟨_, hci⟩ := h
  have _ : IsCompleteIntersectionLocalRing R := hci
  exact ⟨⟨⟨mul_comm⟩⟩, isCompleteIntersectionLocalRing_trivSqZeroExt R⟩

/-- **C3 (`R⟦X⟧`), as `P_129`** (already `MP_14_P_129`). -/
theorem P_129_powerSeries {R : Type u} [CommRing R] (h : P_129 R) : P_129 R⟦X⟧ :=
  MP_14_P_129 h

end ConstructionFacts4

end DartLean
