module

public import DartLean.Slop.Completion.AdicCompletionFGC
public import DartLean.Slop.Completion.AdicCompletionQF
public import DartLean.Slop.Valuation.ValuationSelfInjective
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingTheorems.T_100118
public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingTheorems.T_414
public import DartLean.Slop.RingTheorems.T_539
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Completion.AlmostMaximalDomain

@[expose] public section

universe u

namespace DartLean

/-! # FGC / maximal-ring helpers (T_100577, T_100579)

Shared engines for

* `T_100577` — Bézout ∧ almost maximal ring ⟹ FGC;
* co-Hopfian ∧ FGC ⟹ maximal ring;
* `T_100579` — commutative ∧ serial ∧ self-injective ⟹ maximal ring.

All three reduce to a finite product of local pieces:

* `motive_of_completeOrthogonalIdempotents`: a property of commutative rings that is stable under
  binary products and isomorphisms and holds for the trivial ring holds for `R` once it holds for
  every `R ⧸ (1 - eᵢ)`, `(eᵢ)` complete orthogonal idempotents (`R ≅ ∏ R ⧸ (1 - eᵢ)`);
* `isLocalRing_quotient_of_isLocalIdempotent`: for a local idempotent `e` of a commutative ring,
  `R ⧸ (1 - e) ≅ e R` is local — with linear compactness ⟹ semiperfect
  (`p25_of_isLinearlyCompact`) this is **Zelinsky's theorem** (Brandal LNM 723, Thm 1.6): a
  maximal ring is a finite product of local maximal rings;
* `isFGCRing_of_isLinearlyCompact_of_isBezout`: a maximal Bézout ring is FGC (each local factor is
  a maximal valuation ring);
* `isLinearlyCompact_of_isFGCRing_of_P_83`: a co-Hopfian FGC ring is maximal (Brandal's Main
  Theorem 9.1 via `IsFGCRing.factor_induction`);
* `isLinearlyCompact_of_P_77_of_injective`: a commutative serial self-injective ring is maximal
  (Klatt–Levy Thm 2.3 on each valuation-ring factor).
-/

namespace FGCHelpers

open IsLocalRing

/-! ### Splitting along complete orthogonal idempotents -/

/-- A property of commutative rings that holds for the trivial ring and is stable under binary
products and ring isomorphisms holds for `R` as soon as it holds for each factor `R ⧸ (1 - eᵢ)` of
a complete family of orthogonal idempotents. -/
theorem motive_of_completeOrthogonalIdempotents {motive : ∀ (A : Type u) [CommRing A], Prop}
    (htriv : ∀ (A : Type u) [CommRing A], Subsingleton A → motive A)
    (hprod : ∀ (A B : Type u) [CommRing A] [CommRing B], motive A → motive B → motive (A × B))
    (hequiv : ∀ (A B : Type u) [CommRing A] [CommRing B], (A ≃+* B) → motive A → motive B)
    {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e)
    (hfac : ∀ i, motive (R ⧸ Ideal.span {1 - e i})) : motive R :=
  hequiv _ _ (RingEquiv.ofBijective _ he.bijective_pi).symm
    (motive_pi (motive := motive) htriv hprod hequiv ι
      (fun i ↦ R ⧸ Ideal.span {1 - e i}) hfac)

/-- For a local idempotent `e` of a commutative ring, `R ⧸ (1 - e)` (`≅ e R`) is a local ring. -/
theorem isLocalRing_quotient_of_isLocalIdempotent {R : Type u} [CommRing R] {e : R}
    (he : IsLocalIdempotent e) : IsLocalRing (R ⧸ Ideal.span {1 - e}) := by
  set π := Ideal.Quotient.mk (Ideal.span {1 - e})
  have hidem : e * e = e := he.isIdempotentElem.eq
  have hπe : π e = 1 := by
    have h0 : π (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  have : Nontrivial (R ⧸ Ideal.span {1 - e}) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ he.ne_zero ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp htop)
    have : e = r * (1 - e) * e := by rw [hr, one_mul]
    rw [this, mul_assoc, sub_mul, one_mul, hidem, sub_self, mul_zero]
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  set a := e * x with ha
  have hea : e * a = a := by rw [ha, ← mul_assoc, hidem]
  have hae : a * e = a := by rw [ha, mul_comm e x, mul_assoc, hidem, mul_comm]
  have hπa : π a = π x := by rw [ha, map_mul, hπe, one_mul]
  rcases he.mem_jacobson_or_isUnit a hea hae with hJ | ⟨b, -, -, hab, -⟩
  · obtain ⟨b, -, -, hb, -⟩ := exists_corner_inv_sub_of_mem_jacobson he.isIdempotentElem hea hae hJ
    right
    have := congrArg π hb
    rw [map_mul, map_sub, hπe, hπa] at this
    exact isUnit_iff_exists_inv.mpr ⟨π b, this⟩
  · left
    have := congrArg π hab
    rw [map_mul, hπe, hπa] at this
    exact isUnit_iff_exists_inv.mpr ⟨π b, this⟩

/-! ### Maximal Bézout rings are FGC -/

/-- A local Bézout ring that is linearly compact is an almost maximal valuation ring (indeed a
maximal one): its ideals form a chain (`T_414`), and a linearly compact chain ring solves every
pairwise solvable system of congruences, in every quotient. -/
theorem isAlmostMaximalValuation_of_isLocalRing_of_isBezout {A : Type u} [CommRing A]
    [IsLocalRing A] [IsBezout A] (h : IsLinearlyCompact A A) : IsAlmostMaximalValuation A := by
  have htot : P_76.left A := T_414.mp ⟨(inferInstance : IsBezout A), (inferInstance : IsLocalRing A)⟩
  exact ⟨htot, fun I _ ↦ congruenceSolvable_of_linearlyCompact (ideal_total_quotient htot I)
    ((p170_left_iff_isLinearlyCompact _).mpr (h.quotient I))⟩

/-- The trivial ring is FGC. -/
theorem isFGCRing_of_subsingleton {A : Type u} [CommRing A] [Subsingleton A] : IsFGCRing A := by
  rcases IsFGCFactor.of_subsingleton (A := A) inferInstance with h | ⟨hd, -⟩ | h
  · exact Kaplansky.isFGCRing_of_isAlmostMaximalValuation h
  · exact absurd hd.toNontrivial (not_nontrivial A)
  · exact absurd h.nontrivial (not_nontrivial A)

/-- **A maximal Bézout ring is FGC.**  By Zelinsky (Brandal LNM 723, Thm 1.6; here: linearly
compact ⟹ semiperfect, and the local idempotents of a commutative semiperfect ring split it) `R`
is a finite product of local maximal rings; each is a local Bézout ring, hence a maximal valuation
ring, hence FGC (Brandal 4.2); and FGC is closed under finite products (Brandal 4.1). -/
theorem isFGCRing_of_isLinearlyCompact_of_isBezout {R : Type u} [CommRing R] [IsBezout R]
    (h : IsLinearlyCompact R R) : IsFGCRing R := by
  obtain ⟨n, ε, hc, hloc⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (p25_of_isLinearlyCompact h)
  have hc' : CompleteOrthogonalIdempotents (ε ∘ (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)) :=
    (CompleteOrthogonalIdempotents.equiv _).mpr hc
  refine motive_of_completeOrthogonalIdempotents (motive := fun A _ ↦ IsFGCRing A)
    (fun A _ _ ↦ isFGCRing_of_subsingleton)
    (fun _ _ _ _ hA hB ↦ hA.prod hB)
    (fun _ _ _ _ e hA ↦ AdicFGC.isFGCRing_of_surjective' e.toRingHom e.surjective hA) hc' fun i ↦ ?_
  change IsFGCRing (R ⧸ Ideal.span {1 - ε i.down})
  have := isLocalRing_quotient_of_isLocalIdempotent (hloc i.down)
  have : IsBezout (R ⧸ Ideal.span {1 - ε i.down}) :=
    Function.Surjective.isBezout _ Ideal.Quotient.mk_surjective
  exact Kaplansky.isFGCRing_of_isAlmostMaximalValuation
    (isAlmostMaximalValuation_of_isLocalRing_of_isBezout (h.quotient _))

/-! ### Co-Hopfian FGC rings are maximal -/

/-- A co-Hopfian domain is a field, hence linearly compact. -/
theorem isLinearlyCompact_of_isDomain_of_P_83 {A : Type u} [CommRing A] [IsDomain A]
    (h83 : P_83.left A) : IsLinearlyCompact A A := by
  have hF : IsField A := by
    refine ⟨exists_pair_ne A, mul_comm, fun {x} hx ↦ ?_⟩
    obtain ⟨⟨u, v, huv, -⟩, rfl⟩ := h83 x fun y hy ↦ (mul_eq_zero.mp hy).resolve_right hx
    exact ⟨v, huv⟩
  let := hF.toField
  exact isLinearlyCompact_of_isArtinianRing

/-- Co-Hopfian passes to the left factor of a product: if `x` is regular in `A`, then `(x, 1)` is
regular in `A × B`, hence a unit, so `x` is a unit. -/
theorem P_83_fst {A B : Type u} [CommRing A] [CommRing B] (h : P_83.left (A × B)) :
    P_83.left A := by
  intro x hx
  have hu := h (x, 1) fun y hy ↦ by
    have h1 := congrArg Prod.fst hy
    have h2 := congrArg Prod.snd hy
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, mul_one] at h1 h2
    exact Prod.ext (hx _ h1) h2
  simpa using hu.map (RingHom.fst A B)

/-- Co-Hopfian passes to the right factor of a product. -/
theorem P_83_snd {A B : Type u} [CommRing A] [CommRing B] (h : P_83.left (A × B)) :
    P_83.left B :=
  P_83_fst (P_83.well_defined (RingEquiv.prodComm (R := A) (S := B)) h)

private theorem not_qRing_of_coHopfian {R : Type u} [Ring R] (h : P_83.left R) :
    ¬ P_175 R := by
  rintro ⟨_, -, ⟨P, hP0, hP, hmin, hch, -, -⟩, hnl⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨N, hN, x, hxN, hreg⟩ := QRing.exists_regular_mem_maximal hP hmin hch hP0 hnl
  have hu : IsUnit x := h x fun y hy => hreg y (by rw [mul_comm]; exact hy)
  exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ hxN hu)


/-- **A co-Hopfian FGC ring is a maximal ring.**  By Brandal's Main Theorem 9.1
(`IsFGCRing.factor_induction`) `R` is a finite product of almost maximal valuation rings,
almost maximal Bézout domains and torch rings; co-Hopfian passes to the factors.  A co-Hopfian
domain is a field; a non-domain almost maximal valuation ring is maximal (`T_100118_gen`); a torch
ring is a ?-ring (`T_539`), and a ?-ring has a regular non-unit.  Finite products
of linearly compact rings are linearly compact. -/
theorem isLinearlyCompact_of_isFGCRing_of_P_83 {R : Type u} [CommRing R] (hR : IsFGCRing R)
    (h83 : P_83.left R) : IsLinearlyCompact R R := by
  refine IsFGCRing.factor_induction (motive := fun A _ ↦ P_83.left A → IsLinearlyCompact A A)
    (fun A _ hA h83 ↦ ?_) (fun A B _ _ hA hB h83 ↦ (hA (P_83_fst h83)).prodRing (hB (P_83_snd h83)))
    (fun A B _ _ e hA h83 ↦ (hA (P_83.well_defined e.symm h83)).of_ringEquiv e) hR h83
  by_cases hdom : IsDomain A
  · exact isLinearlyCompact_of_isDomain_of_P_83 h83
  rcases hA with hamv | ⟨hd, -⟩ | htorch
  · have h174 : P_174 A := ⟨⟨⟨mul_comm⟩⟩, fun I hI ↦
      ⟨⟨⟨mul_comm⟩⟩, linearlyCompact_of_congruenceSolvable (hamv.2 I hI)⟩⟩
    obtain ⟨_, hlc⟩ := T_100118 ⟨h174, hdom⟩
    exact (p170_left_iff_isLinearlyCompact A).mp hlc
  · exact absurd hd hdom
  · exact absurd (T_539 ⟨⟨⟨mul_comm⟩⟩, htorch⟩) (not_qRing_of_coHopfian h83)

/-! ### Commutative serial self-injective rings are maximal -/

/-- **A commutative serial self-injective ring is a maximal ring.**  Write `1 = ∑ aᵢ` along the
serial decomposition `R = ⊕ Iᵢ`; the `aᵢ` are orthogonal idempotents and `R ≅ ∏ R ⧸ (1 - aᵢ)`.
The ideals of `R ⧸ (1 - aᵢ)` correspond to the ideals of `R` inside `Iᵢ`, which form a chain, so
each factor is a valuation ring; it is self-injective
(`AdicCompletionQF.injective_quotient_span_idempotent`), hence maximal (Klatt–Levy, Thm 2.3;
`ValuationSelfInjective.congruenceSolvable_of_baer'`). -/
theorem isLinearlyCompact_of_P_77_of_injective {R : Type u} [CommRing R] (h77 : P_77.left R)
    (h80 : Module.Injective R R) : IsLinearlyCompact R R := by
  classical
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h77
  obtain ⟨a, haf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp f 1).mp (hsup ▸ Submodule.mem_top)
  have horth : ∀ i j, i ≠ j → a i * a j = 0 := fun i j hij ↦ by
    have hd := hindep.pairwiseDisjoint hij
    exact (Submodule.disjoint_def.mp hd) _ (Ideal.mul_mem_right _ _ (haf i))
      (Ideal.mul_mem_left _ _ (haf j))
  set s := a.support
  have hsum' : ∑ i : s, a i = 1 := by
    rw [Finset.sum_coe_sort s (fun i ↦ a i)]
    exact hsum
  have hidem : ∀ i, IsIdempotentElem (a i) := fun i ↦ by
    have h1 : a i * ∑ j ∈ s, a j = a i := by
      have : ∑ j ∈ s, a j = 1 := hsum
      rw [this, mul_one]
    rw [Finset.mul_sum] at h1
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ horth i j hji.symm] at h1
      exact h1
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact IsIdempotentElem.zero
  have hc : CompleteOrthogonalIdempotents (fun i : s ↦ a i) :=
    ⟨⟨fun i ↦ hidem i, fun i j hij ↦ horth i j fun h ↦ hij (Subtype.ext h)⟩, hsum'⟩
  refine motive_of_completeOrthogonalIdempotents (motive := fun A _ ↦ IsLinearlyCompact A A)
    (fun A _ _ ↦ IsLinearlyCompact.of_subsingleton)
    (fun _ _ _ _ hA hB ↦ hA.prodRing hB)
    (fun _ _ _ _ e hA ↦ hA.of_ringEquiv e)
    ((CompleteOrthogonalIdempotents.equiv
      ((Equiv.ulift : ULift.{u} (Fin (Fintype.card s)) ≃ _).trans (Fintype.equivFin s).symm)).mpr
      hc) fun j ↦ ?_
  set i : ι := ((Fintype.equivFin s).symm j.down : ι)
  change IsLinearlyCompact (R ⧸ Ideal.span {1 - a i}) (R ⧸ Ideal.span {1 - a i})
  set K := Ideal.span {1 - a i} with hK
  set π := Ideal.Quotient.mk K
  -- the ideals of `R ⧸ K` form a chain
  have htot : ∀ J L : Ideal (R ⧸ K), J ≤ L ∨ L ≤ J := by
    have key : ∀ J L : Ideal (R ⧸ K), J.comap π ⊓ f i ≤ L.comap π ⊓ f i → J ≤ L := by
      intro J L hJL z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hx : x = x * a i + x * (1 - a i) := by ring
      have h1 : x * a i ∈ L.comap π :=
        (hJL ⟨(J.comap π).mul_mem_right _ (show x ∈ J.comap π from hz),
          Ideal.mul_mem_left _ _ (haf i)⟩).1
      have h2 : x * (1 - a i) ∈ L.comap π := by
        change π (x * (1 - a i)) ∈ L
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _
          (Ideal.mem_span_singleton_self _))]
        exact L.zero_mem
      change π x ∈ L
      rw [hx]
      exact (L.comap π).add_mem h1 h2
    intro J L
    rcases hchain i _ _ inf_le_right inf_le_right with h | h
    · exact Or.inl (key J L h)
    · exact Or.inr (key L J h)
  have hinj : Module.Injective (R ⧸ K) (R ⧸ K) :=
    AdicCompletionQF.injective_quotient_span_idempotent h80 (hidem i).one_sub
  have : PreValuationRing (R ⧸ K) := preValuationRing_of_ideal_total htot
  exact (p170_left_iff_isLinearlyCompact _).mp (linearlyCompact_of_congruenceSolvable
    (ValuationSelfInjective.congruenceSolvable_of_baer' (Module.Baer.of_injective hinj)))

end FGCHelpers

end DartLean
