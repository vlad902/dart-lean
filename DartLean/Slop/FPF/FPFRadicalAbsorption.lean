module

public import DartLean.Slop.FPF.FPFKaschHelpers
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.RingTheorems.T_101449.InjectiveEndQuotient
public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.PI.PIRules

@[expose] public section

/-! # Regular lifts and radical absorption in Noetherian FPF rings

Three tools for one-sided Noetherian FPF rings, used by the semilocal and PI FPF symmetry
theorems. First, the trace of a faithful module with finitely many cyclic relations: if right
multiplication by `c` is injective, the values satisfying `c • eᵢ = bᵢ • e₀` generate the unit
ideal. Second, an automorphism of the injective hull can send the embedded ring and any one
specified element into the embedded ring; clearing denominators in the semisimple endomorphism
quotient proves the regularity assertion of Faticoni, *Localization in finite-dimensional FPF
rings*, Corollary 3.3(b), in the Noetherian case. Third, the products of a regular lift with an
ideal in the radical generate the whole ideal. -/

universe u

/-! ## Trace of a faithful module with finitely many cyclic relations -/

namespace DartLean.FPFRelationTrace

variable {R : Type u} [Ring R]

/-- In a left FPF ring, the values satisfying the relations
`c • eᵢ = bᵢ • e₀` generate the unit ideal if right multiplication by `c` is injective.
The presented module is faithful because the first free summand embeds. -/
theorem eq_top_of_relationValues (hf : P_79.{u}.left R) {c : R}
    (hc : ∀ a : R, a * c = 0 → a = 0) {n : ℕ} (b : Fin n → R) (I : Ideal R)
    (hI : ∀ (v : R) (u : Fin n → R), (∀ i, c * u i = b i * v) →
      v ∈ I ∧ ∀ i, u i ∈ I) : I = ⊤ := by
  classical
  let V := R × (Fin n → R)
  let a : (Fin n → R) →ₗ[R] R :=
    ∑ i, (LinearMap.proj i : (Fin n → R) →ₗ[R] R).smulRight (b i)
  let d : (Fin n → R) →ₗ[R] (Fin n → R) :=
    LinearMap.pi fun i => (LinearMap.proj i : (Fin n → R) →ₗ[R] R).smulRight c
  let t : (Fin n → R) →ₗ[R] V := (-a).prod d
  let K := LinearMap.range t
  let M := V ⧸ K
  let q : V →ₗ[R] M := K.mkQ
  let j : R →ₗ[R] M := q ∘ₗ LinearMap.inl R R (Fin n → R)
  let k : (Fin n → R) →ₗ[R] M := q ∘ₗ LinearMap.inr R R (Fin n → R)
  have ht (x : Fin n → R) : t x = (-(∑ i, x i * b i), fun i => x i * c) := by
    ext
    · change -(a x) = _
      simp [a, LinearMap.smulRight_apply, smul_eq_mul, LinearMap.sum_apply]
    · change d x _ = _
      simp [d, LinearMap.smulRight_apply, smul_eq_mul]
  have hfaith : FaithfulSMul R M := by
    refine ⟨fun {x y} hxy => sub_eq_zero.mp ?_⟩
    have hz : j (x - y) = 0 := by
      have hh := hxy (j 1)
      rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hh
      rw [map_sub, hh, sub_self]
    change q (x - y, 0) = 0 at hz
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero K).mp hz
    have hzz : z = 0 := by
      funext i
      apply hc
      simpa only [ht, Pi.zero_apply] using congrFun (congrArg Prod.snd hz) i
    rw [hzz, map_zero] at hz
    exact (congrArg Prod.fst hz).symm
  have he (i : Fin n) : c • k (Pi.single i 1) = b i • j 1 := by
    have h : q ((-(b i)), Pi.single i c) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero K).mpr
      refine ⟨Pi.single i 1, ?_⟩
      rw [ht]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl
          simp [Pi.single_eq_of_ne hl]
        · simp
      · funext l
        by_cases hl : l = i
        · subst l; simp
        · simp [Pi.single_eq_of_ne hl]
    have hpair : c • ((0, Pi.single i 1) : V) - b i • ((1, 0) : V) =
        (-(b i), Pi.single i c) := by
      ext l
      · simp [smul_eq_mul]
      · by_cases hl : l = i
        · subst l; simp [smul_eq_mul]
        · simp [Pi.single_eq_of_ne hl, smul_eq_mul]
    rw [← hpair, map_sub, map_smul, map_smul, sub_eq_zero] at h
    exact h
  have hfin : Module.Finite R M := inferInstance
  refine I.eq_top_of_isUnit_mem (FPFKasch.one_mem_of_trace (N := M) hf I fun f x => ?_) isUnit_one
  let v := f (j 1)
  let u := fun i : Fin n => f (k (Pi.single i 1))
  have hrel (i) : c * u i = b i * v := by
    simpa only [v, u, map_smul, smul_eq_mul] using congrArg f (he i)
  obtain ⟨hv, hu⟩ := hI v u hrel
  obtain ⟨⟨r, w⟩, rfl⟩ := Submodule.mkQ_surjective K x
  have hwq : q (r, w) = r • j 1 + ∑ i, w i • k (Pi.single i 1) := by
    have hrw : (r, w) = r • ((1, 0) : V) + (0, ∑ i, w i • Pi.single i 1) := by
      ext l
      · simp [smul_eq_mul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
        have hsingle (i : Fin n) : w i • Pi.single i (1 : R) = Pi.single i (w i) := by
          funext t
          by_cases ht : t = i
          · subst t; simp [smul_eq_mul]
          · simp [Pi.single_eq_of_ne ht]
        simp only [hsingle, Finset.univ_sum_single]
    rw [hrw, map_add, map_smul]
    change _ + k (∑ i, w i • Pi.single i 1) = _
    simp only [map_sum, map_smul]
    rfl
  change f (q (r, w)) ∈ I
  rw [hwq, map_add, map_smul, map_sum]
  exact I.add_mem (I.smul_mem r hv) (I.sum_mem fun i _ => by
    rw [map_smul]
    exact I.smul_mem _ (hu i))

end DartLean.FPFRelationTrace

/-! ## Lifting regularity past the singular ideal in FPF rings

An automorphism of the injective hull can send the embedded ring and any one specified element
into the embedded ring. This clears denominators in the semisimple endomorphism quotient and
proves the regularity assertion of Faticoni, *Localization in finite-dimensional FPF rings*,
Corollary 3.3(b), in the Noetherian case. -/

namespace DartLean.FPFRegularLift

open HullSemisimpleRep

variable {R : Type u} [Ring R]
variable {E : Type u} [AddCommGroup E] [Module R E]

/-- An automorphism of the hull moves both the ring and a specified element into the ring. -/
theorem exists_unit_maps_to_ring (hf : P_79.{u}.left R) (hdim : P_85.left R)
    {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (x : E) :
    ∃ γ : Module.End R E, IsUnit γ ∧ (∀ r : R, γ (ι r) ∈ LinearMap.range ι) ∧
      γ x ∈ LinearMap.range ι := by
  let M := LinearMap.range ι ⊔ Submodule.span R {x}
  have : Module.Finite R M := by
    refine Module.Finite.iff_fg.mpr (Submodule.FG.sup ?_ (Submodule.fg_span_singleton x))
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := R)).map ι
  have hEM := FPFDeltaStar.hasFiniteUniformDimension_of_isEssential hdim
    hι.injective_map hι.essential_range
  have hM : HasFiniteUniformDimension R M := PIRules.hasFiniteUniformDimension_of_injective
    M.subtype Subtype.val_injective hEM
  obtain ⟨θ, hθ⟩ := FPFDeltaStar.deltaStar hf
    (FPFDeltaStar.hasUniformFaithfulData_of_P_85 hdim) hι.injective_module hι.injective_map
    hι.essential_range hM (h := M.subtype) Subtype.val_injective
  obtain ⟨γ, hγ⟩ := hι.injective_module.out M.subtype Subtype.val_injective (ι ∘ₗ θ)
  have hγinj : Function.Injective γ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hk
    apply hι.essential_range _ hk
    rw [eq_bot_iff]
    rintro y ⟨⟨r, rfl⟩, hyr : ι r ∈ LinearMap.ker γ⟩
    let a : M := ⟨ι r, Submodule.mem_sup_left ⟨r, rfl⟩⟩
    have hz : (ι ∘ₗ θ) a = 0 := (hγ a).symm.trans hyr
    have hz' : a = 0 := (ι.map_eq_zero_iff hι.injective_map).mp hz |> (θ.map_eq_zero_iff hθ).mp
    exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hz')
  have hγsurj : Function.Surjective γ := by
    have hcomp := exists_isCompl_of_injective
      (injective_of_linearEquiv (LinearEquiv.ofInjective γ hγinj) hι.injective_module)
    obtain ⟨K, hK⟩ := hcomp
    exact LinearMap.range_eq_top.mp (eq_top_of_isCompl_of_isEssential hK
      (GoldieQuotientHelpers.isEssential_range_of_injective hEM hγinj))
  refine ⟨γ, (Module.End.isUnit_iff γ).mpr ⟨hγinj, hγsurj⟩, ?_, ?_⟩
  · intro r
    let a : M := ⟨ι r, Submodule.mem_sup_left ⟨r, rfl⟩⟩
    exact ⟨θ a, (hγ a).symm⟩
  · let a : M := ⟨x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)⟩
    exact ⟨θ a, (hγ a).symm⟩

/-- Left regularity lifts from a semiprime quotient by a nilpotent ideal of a left Noetherian
left FPF ring. -/
theorem eq_zero_of_mul_eq_zero [IsNoetherianRing R] (hf : P_79.{u}.left R)
    (N : Ideal R) [N.IsTwoSided] {n : ℕ} (hN : N ^ n = ⊥)
    (hsp : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N)
    (c : R) (hc : ∀ x : R, c * x ∈ N → x ∈ N) :
    ∀ x : R, x * c = 0 → x = 0 := by
  classical
  have hdim : P_85.left R := hasFiniteUniformDimension_of_wellFoundedGT wellFounded_gt
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let A := Module.End R E
  let Δ := QCNonIBN.singularIdeal R E
  let Q := A ⧸ Δ
  let p : A →+* Q := Ideal.Quotient.mk Δ
  have : IsSemisimpleRing Q := HullSemisimpleRep.isSemisimpleRing hι hdim
  let f : A := HullSemisimpleRep.ext hι c
  have hker (q : Q) (hq : q * p f = 0) : q = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := Δ) q
    obtain ⟨γ, hγ, -, hγx⟩ := exists_unit_maps_to_ring hf hdim hι (g (ι 1))
    obtain ⟨a, ha⟩ := hγx
    have he (r : R) : (γ * g) (ι r) = ι (r * a) := by
      have hr : ι r = r • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      calc (γ * g) (ι r) = (γ * g) (r • ι 1) := congrArg _ hr
        _ = ι (r * a) := by rw [map_smul, mul_apply_eq_comp, ← ha, ← map_smul]; rfl
    have hca : HullSemisimpleRep.rep hι (c * a) = 0 := by
      have heq : p (γ * g * f) = p (HullSemisimpleRep.ext hι (c * a)) := by
        apply Ideal.Quotient.eq.mpr
        exact QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
          fun r => by
            rw [LinearMap.sub_apply, mul_apply_eq_comp, HullSemisimpleRep.ext_apply, he,
              HullSemisimpleRep.ext_apply, mul_assoc, sub_self]
      have hzero : p (γ * g * f) = 0 := by rw [mul_assoc, map_mul, map_mul, hq, mul_zero]
      exact congrArg MulOpposite.op (heq.symm.trans hzero)
    have haN := hc a (FPFNoeth.mem_of_isEssential hsp
      (DartLean.mem_singularIdeal.mp (HullSemisimpleRep.mem_singularIdeal_of_rep_eq_zero hι hca)))
    have hγg : γ * g ∈ Δ := QCNonIBN.mem_singularIdeal_of_comp hι.injective_map hι.essential_range
      (ρ := LinearMap.mulRight R a) he
      ((FPFNoeth.isEssential_of_mem hf hN haN).mono fun _ hz =>
        mem_leftAnnihilator_singleton.mp hz)
    exact (hγ.map p).mul_left_cancel (by
      rw [mul_zero, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hγg)
  have hinj : Function.Injective (LinearMap.mulRight Q (p f)) := by
    intro x y heq
    apply sub_eq_zero.mp
    apply hker
    rwa [sub_mul, sub_eq_zero]
  have hsurj := IsArtinian.surjective_of_injective_endomorphism _ hinj
  obtain ⟨g, hg⟩ := hsurj 1
  change g * p f = 1 at hg
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective (I := Δ) g
  have hgf : g' * f - 1 ∈ Δ := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, map_mul, map_one, hg, sub_self])
  have hgfu : IsUnit (g' * f) := by
    have hu := InjectiveStablyFinite.isUnit_one_add_of_isEssential_ker hι.injective_module hgf
    simpa only [add_comm (1 : A), sub_add_cancel] using hu
  intro x hx
  have hfx : f (ι x) = 0 := by rw [HullSemisimpleRep.ext_apply, hx, map_zero]
  apply hι.injective_map
  apply ((Module.End.isUnit_iff (g' * f)).mp hgfu).1
  change g' (f (ι x)) = g' (f (ι 0))
  simp only [hfx, map_zero]

end DartLean.FPFRegularLift

/-! ## Absorption of a nilpotent ideal by lifts of regular elements

A finite set of generators of an ideal in the radical supplies a single faithful presentation.
The trace of that presentation shows that the products of a regular lift with the ideal generate
the whole ideal. This is the left-handed form used for the semilocal and PI FPF cases. -/

namespace DartLean.FPFRadicalAbsorption

variable {R : Type u} [Ring R]

/-- Every element of `N` is a sum of left multiples of elements of `c * N` under the two
regularity hypotheses. -/
theorem eq_span_mul_of_regular [IsNoetherianRing R] (hf : P_79.{u}.left R)
    (N : Ideal R) [N.IsTwoSided] (hJ : N ≤ Ring.jacobson R) (c : R)
    (hc : ∀ a : R, a * c = 0 → a = 0) (hcN : ∀ a : R, c * a ∈ N → a ∈ N) :
    N = Ideal.span ((fun a => c * a) '' (N : Set R)) := by
  classical
  let L : Ideal R := Ideal.span ((fun a => c * a) '' (N : Set R))
  have hL : L ≤ N := Ideal.span_le.mpr (by rintro _ ⟨a, ha, rfl⟩; exact N.mul_mem_left c ha)
  have hL2 : L.IsTwoSided := ⟨fun r hx => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      exact Ideal.subset_span ⟨a * r, N.mul_mem_right r ha, (mul_assoc _ _ _).symm⟩
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]; exact L.add_mem ha hb
    · intro b a _ ha
      rw [smul_eq_mul, mul_assoc]; exact L.mul_mem_left b ha⟩
  let I : Ideal R :=
    { carrier := {v | ∀ a ∈ N, a * v ∈ L}
      zero_mem' := fun a _ => by rw [mul_zero]; exact L.zero_mem
      add_mem' := fun {v w} hv hw a ha => by
        rw [mul_add]; exact L.add_mem (hv a ha) (hw a ha)
      smul_mem' := fun r v hv a ha => by
        rw [smul_eq_mul, ← mul_assoc]; exact hv (a * r) (N.mul_mem_right r ha) }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian N : N.FG)
  let e := Fintype.equivFin ↥s
  let b : Fin (Fintype.card ↥s) → R := fun i => (e.symm i).val
  have hb (i) : b i ∈ N := hs ▸ Submodule.subset_span (e.symm i).property
  have hspan : Submodule.span R (Set.range b) = N := by
    rw [← hs]
    congr 1
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).property,
      fun hx => ⟨e ⟨x, hx⟩, by simp [b]⟩⟩
  have htop : I ⊔ N = ⊤ := by
    apply FPFRelationTrace.eq_top_of_relationValues hf hc b
    intro v u h
    have hu (i) : u i ∈ N := hcN _ ((h i).symm ▸ N.mul_mem_right v (hb i))
    have hv : v ∈ I := by
      intro a ha
      rw [← hspan] at ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, rfl⟩
        rw [← h i]
        exact Ideal.subset_span ⟨u i, hu i, rfl⟩
      · rw [zero_mul]; exact L.zero_mem
      · intro x y _ _ hx hy
        rw [add_mul]
        exact L.add_mem hx hy
      · intro r x _ hx
        rw [smul_eq_mul, mul_assoc]
        exact L.mul_mem_left r hx
    exact ⟨Submodule.mem_sup_left hv, fun i => Submodule.mem_sup_right (hu i)⟩
  obtain ⟨v, hv, a, ha, h⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  have hvu : IsUnit v := by
    have hy := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hJ ha) (-1)
    have hv' : (1 : R) - a = v := sub_eq_iff_eq_add.mpr h.symm
    simpa [sub_eq_add_neg, ← hv'] using hy
  have hI : I = ⊤ := I.eq_top_of_isUnit_mem hv hvu
  apply le_antisymm ?_ hL
  intro a ha
  have h1 : (1 : R) ∈ I := (Ideal.eq_top_iff_one _).mp hI
  simpa only [mul_one] using (show ∀ x ∈ N, x * 1 ∈ L from h1) a ha

/-- If `R/N` is semiprime and `N` nilpotent, one-sided FPF and Noetherianity make
regular lifts absorb `N`. -/
theorem eq_span_mul_of_nilpotent [IsNoetherianRing R] (hf : P_79.{u}.left R)
    (N : Ideal R) [N.IsTwoSided] {n : ℕ} (hn : N ^ n = ⊥)
    (hsp : ∀ a : R, (∀ r : R, a * r * a ∈ N) → a ∈ N)
    (c : R) (hc : ∀ a : R, c * a ∈ N → a ∈ N) :
    N = Ideal.span ((fun a => c * a) '' (N : Set R)) :=
  eq_span_mul_of_regular hf N
    (CenterTopRegular.le_jacobson_of_forall_isNilpotent fun _ hx => FPFNoeth.isNilpotent_of_mem hn hx) c
    (FPFRegularLift.eq_zero_of_mul_eq_zero hf N hn hsp c hc) hc

end DartLean.FPFRadicalAbsorption
