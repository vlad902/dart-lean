module

public import DartLean.Slop.Completion.AB5StarDomain
public import DartLean.Slop.Completion.AB5StarCompletion
public import DartLean.Slop.Completion.MaximalRingReduction

@[expose] public section

universe u

namespace DartLean

/-! # Finite-dimensional AB5\* rings are J-1

`AB5Ring.isOpen_regularLocus` (*Theorem M\**): a commutative ring of finite Krull dimension whose
ideal lattice is AB5\* (`IsAB5Star R R`) has open regular locus.  `isOpen_regularLocus_of_catenary`
is the catenary corollary used for `T_101961` (*a commutative catenary dual ring is J-1*): an AB5\*
ring has finitely many maximal ideals (`AB5Ring.finite_maximal`) and minimal primes
(`AB5Ring.finite_minimalPrimes`), so catenarity bounds its dimension.

**Local domains** (`isOpen_regularLocus_of_isDomain`, induction on the dimension).  An AB5\*
domain is local (`AB5Ring.isLocalRing_of_isDomain`).
* `R` Noetherian: J-1 by Lemma C (`AB5Ring.isOpen_regularLocus_of_isNoetherianRing`: every ideal
  of the completion is extended, so `Spec R̂ ≅ Spec R` with matching regular loci).
* Some nonzero nonunit `x` has `L = ⋂ₙ xⁿR ≠ 0`: `R[1/x]` is an AB5\* domain of smaller dimension
  (Lemma B, `AB5Ring.isAB5Star_away`) and Lemma Pb (`MaximalRing.isOpen_regularLocus_of_away`)
  transfers openness.
* Otherwise Theorem Z″\* (`AB5Ring.finite_primeSpectrum`) leaves a finite spectrum.

**Reduction to domains** (`isOpen_regularLocus`).  As in `MaximalRingReduction`, at a regular
prime `p` over the minimal prime `p₁`, the ideal `p₁` vanishes on a basic open `D(h) ∋ p` on which
the local rings of `R` are those of `R ⧸ p₁`.  This needs closed supports
(`exists_mem_supp_subset`): the minimal points `T` of the support of an ideal `I` are finitely
many, because elements `x'ₜ ∈ I` supported at `t` only (among `T`) would otherwise give an infinite
independent family in a quotient of `I` (`AB5Ring.not_iSupIndep`); then `w = Σₜ x'ₜ` works.

No published source is known; these arguments are this project's own.
-/

namespace AB5Ring

open IsLocalRing
open MaximalRing (ann mem_ann vanish mem_vanish mem_vanish_iff_not_le supp wellFoundedLT_of_dimLE
  DimLE isLocalization_quotient dimLE_quotient exists_series_head exists_series_last powInf
  isOpen_regularLocus_of_away dimLE_away isOpen_regularLocus_of_finite)

variable {R : Type u} [CommRing R]

/-! ### Local domains -/

/-- An AB5\* domain of dimension at most `n` is J-1. -/
theorem isOpen_regularLocus_of_isDomain (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsDomain R], IsAB5Star R R → DimLE R n →
      IsOpen (regularLocus R) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro R _ _ hab hdim
  have : IsLocalRing R := isLocalRing_of_isDomain hab
  by_cases hN : IsNoetherianRing R
  · exact isOpen_regularLocus_of_isNoetherianRing hab
  by_cases hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥
  · have := finite_primeSpectrum hab hL hN
    exact isOpen_regularLocus_of_finite
  push Not at hL
  obtain ⟨x, hx0, hxu, hLx⟩ := hL
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLx
  have hxm : x ∈ maximalIdeal R := hxu
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hn => ?_
    have hlt : (⊥ : PrimeSpectrum R) < IsLocalRing.closedPoint R := by
      refine lt_of_le_of_ne bot_le fun he => hx0 ?_
      have : x ∈ (IsLocalRing.closedPoint R).asIdeal := hxm
      rw [← he] at this
      simpa using this
    let t : LTSeries (PrimeSpectrum R) := (RelSeries.singleton _ ⊥).snoc _ hlt
    have := hdim t
    have hl : t.length = 1 := rfl
    omega
  let B := Localization.Away x
  have : IsDomain B := IsLocalization.isDomain_localization (M := Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hB := IH k (Nat.lt_succ_self k) B (isAB5Star_away hab hd0 hx0 hd)
    (dimLE_away hxm hdim)
  exact isOpen_regularLocus_of_away hx0 hLx hB

/-! ### Closed supports -/

/-- **Closed supports.** In a finite-dimensional AB5\* ring, the support
`{q | ∃ x ∈ I, ann x ⊆ q}` of an ideal `I` is the support `V(ann w)` of a single `w ∈ I`. -/
theorem exists_mem_supp_subset (hab : IsAB5Star R R) {n : ℕ} (hdim : DimLE R n)
    (I : Ideal R) : ∃ w ∈ I, ∀ q ∈ supp I, ann w ≤ q.asIdeal := by
  classical
  have := wellFoundedLT_of_dimLE hdim
  let T : Set (PrimeSpectrum R) := {t | t ∈ supp I ∧ ∀ q ∈ supp I, q ≤ t → q = t}
  have below : ∀ q ∈ supp I, ∃ t ∈ T, t ≤ q := by
    intro q hq
    obtain ⟨t, ⟨htS, htq⟩, hmin⟩ := (wellFounded_lt (α := PrimeSpectrum R)).has_min
      {q' | q' ∈ supp I ∧ q' ≤ q} ⟨q, hq, le_rfl⟩
    refine ⟨t, ⟨htS, fun q' hq' hle => ?_⟩, htq⟩
    by_contra hne
    exact hmin q' ⟨hq', hle.trans htq⟩ (lt_of_le_of_ne hle hne)
  have hTx : ∀ t : T, ∃ x ∈ I, ann x ≤ t.val.asIdeal := fun t => t.property.1
  choose x hxI hxt using hTx
  have hincomp : ∀ t t' : T, t' ≠ t → ¬ t'.val ≤ t.val := fun t t' hne hle =>
    hne (Subtype.ext (t.property.2 t' t'.property.1 hle))
  have kill : ∀ t t' : T, t' ≠ t → ann (x t) ≤ t'.val.asIdeal →
      ∃ s ∈ t'.val.asIdeal, s ∉ t.val.asIdeal ∧ ∃ k : ℕ, ∃ u ∉ t'.val.asIdeal,
        u * s ^ k * x t = 0 := by
    intro t t' hne hle
    obtain ⟨s, hs, hst⟩ := not_le_iff_exists_mem_notMem.mp
      (show ¬ t'.val.asIdeal ≤ t.val.asIdeal from hincomp t t' hne)
    refine ⟨s, hs, hst, ?_⟩
    by_contra! hcon
    let M : Submonoid R := t'.val.asIdeal.primeCompl ⊔ Submonoid.powers s
    have hdisj : Disjoint (ann (x t) : Set R) M := by
      rw [Set.disjoint_left]
      intro m hm hmM
      obtain ⟨u, hu, v, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hmM
      exact hcon k u hu hm
    obtain ⟨q, hq, hleq, hqdisj⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
    have hqS : (⟨q, hq⟩ : PrimeSpectrum R) ∈ supp I := ⟨x t, hxI t, hleq⟩
    have hqle : (⟨q, hq⟩ : PrimeSpectrum R) ≤ t'.val := by
      intro r hr
      by_contra hr'
      exact Set.disjoint_left.mp hqdisj hr
        (Submonoid.mem_sup_left (show r ∈ t'.val.asIdeal.primeCompl from hr'))
    have heq := t'.property.2 _ hqS hqle
    have hsq : s ∈ q := by
      have : s ∈ (⟨q, hq⟩ : PrimeSpectrum R).asIdeal := by rw [heq]; exact hs
      exact this
    exact Set.disjoint_left.mp hqdisj hsq (Submonoid.mem_sup_right (Submonoid.mem_powers s))
  have hF : ∀ t : T, {t' : T | ann (x t) ≤ t'.val.asIdeal}.Finite := by
    intro t
    refine ((finite_minimalPrimes hab (ann (x t))).preimage
      (f := fun t' : T => t'.val.asIdeal)
      (fun a _ b _ h => Subtype.ext (PrimeSpectrum.ext h))).subset ?_
    intro t' ht'
    refine ⟨⟨t'.val.isPrime, ht'⟩, fun q ⟨hq, hleq⟩ hqt => ?_⟩
    have := t'.property.2 ⟨q, hq⟩ ⟨x t, hxI t, hleq⟩ hqt
    change t'.val.asIdeal ≤ q
    rw [← this]
  choose! s hs hst k u hu hkill using kill
  let F : T → Finset T := fun t => ((hF t).toFinset).erase t
  let x' : T → R := fun t => (∏ t' ∈ F t, s t t' ^ k t t') * x t
  have hx'I : ∀ t, x' t ∈ I := fun t => Ideal.mul_mem_left _ _ (hxI t)
  have hx'ann : ∀ t : T, ann (x' t) ≤ t.val.asIdeal := by
    intro t a ha
    have h1 : a * (∏ t' ∈ F t, s t t' ^ k t t') ∈ t.val.asIdeal := by
      apply hxt t
      change a * _ * x t = 0
      rw [mul_assoc]; exact ha
    have hp := t.val.isPrime
    refine (hp.mem_or_mem h1).resolve_right fun hprod => ?_
    obtain ⟨t', ht', hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    have hne : t' ≠ t := Finset.ne_of_mem_erase ht'
    have hle : ann (x t) ≤ t'.val.asIdeal :=
      (hF t).mem_toFinset.mp (Finset.mem_of_mem_erase ht')
    exact hst t t' hne hle (hp.mem_of_pow_mem _ hmem)
  have hx'van : ∀ t t' : T, t' ≠ t → x' t ∈ vanish t'.val := by
    intro t t' hne
    by_cases hle : ann (x t) ≤ t'.val.asIdeal
    · have hmem : t' ∈ F t := Finset.mem_erase.mpr ⟨hne, (hF t).mem_toFinset.mpr hle⟩
      refine ⟨u t t', hu t t' hne hle, ?_⟩
      change u t t' * ((∏ t' ∈ F t, s t t' ^ k t t') * x t) = 0
      rw [← Finset.mul_prod_erase _ _ hmem]
      linear_combination (∏ t'' ∈ (F t).erase t', s t t'' ^ k t t'') * hkill t t' hne hle
    · obtain ⟨v, hv, hvt⟩ := not_le_iff_exists_mem_notMem.mp hle
      exact ⟨v, hvt, by
        change v * ((∏ t' ∈ F t, s t t' ^ k t t') * x t) = 0
        rw [mul_left_comm, (mem_ann.mp hv), mul_zero]⟩
  have hx'not : ∀ t : T, x' t ∉ vanish t.val := fun t h =>
    (mem_vanish_iff_not_le.mp h) (hx'ann t)
  clear_value x'
  -- finitely many minimal points
  have hTfin : Finite T := by
    by_contra hinf
    have : Infinite T := not_finite_iff_infinite.mp hinf
    let e : ℕ ↪ T := Infinite.natEmbedding T
    let y : ℕ → I := fun j => ⟨x' (e j), hx'I _⟩
    let K : Submodule R I := Submodule.comap I.subtype (⨅ j, vanish (e j).val)
    have hK : ∀ v : I, v ∈ K ↔ ∀ j, (v : R) ∈ vanish (e j).val := fun v => by
      rw [Submodule.mem_comap, Submodule.mem_iInf]; rfl
    let q := K.mkQ
    let z : ℕ → I ⧸ K := fun j => q (y j)
    refine not_iSupIndep ((hab.submodule I).quotient K) (finite_maximal hab)
      (fun j => R ∙ z j) (fun j h => ?_) fun j => ?_
    · rw [Submodule.span_singleton_eq_bot] at h
      have : y j ∈ K := by rw [← Submodule.Quotient.mk_eq_zero]; exact h
      exact hx'not (e j) ((hK _).mp this j)
    · rw [Submodule.disjoint_def]
      intro w hw hw'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      let S : Submodule R I := ⨆ i, ⨆ (_ : i ≠ j), R ∙ y i
      have hle : (⨆ i, ⨆ (_ : i ≠ j), R ∙ z i) ≤ S.map q :=
        iSup₂_le fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_map_of_mem (le_iSup₂ (f := fun i (_ : i ≠ j) => R ∙ y i) i hi
            (Submodule.mem_span_singleton_self _)))
      have hSvan : ∀ v ∈ S, (v : R) ∈ vanish (e j).val := by
        intro v hv
        have hSle : S ≤ Submodule.comap I.subtype (vanish (e j).val) :=
          iSup₂_le fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr
            (hx'van (e i) (e j) (fun h => hi (e.injective h).symm))
        exact hSle hv
      obtain ⟨v, hv, hvq⟩ := Submodule.mem_map.mp (hle hw')
      have hdiff : c • y j - v ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_smul]
        change c • z j - q v = 0
        rw [hvq, sub_self]
      have hcK : c • y j ∈ K := by
        refine (hK _).mpr fun i => ?_
        by_cases hij : i = j
        · subst hij
          have h1 := (hK _).mp hdiff i
          have h2 := hSvan v hv
          have : ((c • y i : I) : R) = ((c • y i - v : I) : R) + (v : R) := by
            simp
          rw [this]
          exact add_mem h1 h2
        · change c * x' (e j) ∈ vanish (e i).val
          exact Ideal.mul_mem_left _ _ (hx'van (e j) (e i) (fun h => hij (e.injective h)))
      change c • q (y j) = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hcK
  have := Fintype.ofFinite T
  obtain ⟨w, hwdef⟩ : ∃ w : R, w = ∑ t : T, x' t := ⟨_, rfl⟩
  refine ⟨w, hwdef ▸ Ideal.sum_mem _ fun t _ => hx'I t, fun q hq => ?_⟩
  obtain ⟨t, htT, htq⟩ := below q hq
  refine le_trans ?_ htq
  intro a ha
  by_contra hat
  have hwt : w - x' ⟨t, htT⟩ ∈ vanish t := by
    have hw' : w = x' ⟨t, htT⟩ + ∑ t' ∈ Finset.univ.erase ⟨t, htT⟩, x' t' :=
      hwdef.trans (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, htT⟩ : T))).symm
    rw [hw', add_sub_cancel_left]
    exact Ideal.sum_mem _ fun t' ht' => hx'van t' ⟨t, htT⟩ (Finset.ne_of_mem_erase ht').symm
  obtain ⟨v, hv, hvw⟩ := mem_vanish.mp hwt
  have : v * a ∈ ann (x' ⟨t, htT⟩) := by
    change v * a * x' ⟨t, htT⟩ = 0
    have ha' : a * w = 0 := ha
    linear_combination v * ha' - a * hvw
  have := hx'ann ⟨t, htT⟩ this
  exact (t.isPrime.mem_or_mem this).elim hv hat

/-! ### The general case -/

/-- A commutative AB5\* ring of finite Krull dimension is J-1. -/
theorem isOpen_regularLocus (hab : IsAB5Star R R) {n : ℕ} (hdim : DimLE R n) :
    IsOpen (regularLocus R) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hp
  let A := Localization.AtPrime p.asIdeal
  let f := algebraMap R A
  have hker : ∀ P ∈ minimalPrimes R, P ≤ p.asIdeal → P = (⊥ : Ideal A).comap f := by
    intro P hP hPp
    have hPprime : P.IsPrime := hP.1.1
    have hdisj : Disjoint (p.asIdeal.primeCompl : Set R) P := by
      rw [Set.disjoint_left]; intro r hr hr'; exact hr (hPp hr')
    have h1 : (⊥ : Ideal A).comap f ≤ P := by
      rw [← IsLocalization.under_map_of_isPrime_disjoint p.asIdeal.primeCompl A hPprime hdisj]
      exact Ideal.comap_mono bot_le
    exact le_antisymm (hP.2 ⟨Ideal.comap_isPrime f ⊥, bot_le⟩ h1) h1
  obtain ⟨p₁, hp₁, hp₁p⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal R) ≤ p.asIdeal from bot_le)
  have hp₁prime : p₁.IsPrime := hp₁.1.1
  have hvanp : ∀ y ∈ p₁, ∃ u ∉ p.asIdeal, u * y = 0 := by
    intro y hy
    have : f y = 0 := by
      have := (hker p₁ hp₁ hp₁p).le hy
      simpa using this
    obtain ⟨⟨u, hu⟩, huy⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A y).mp this
    exact ⟨u, hu, huy⟩
  obtain ⟨w, hwp₁, hw⟩ := exists_mem_supp_subset hab hdim p₁
  obtain ⟨u₀, hu₀p, hu₀w⟩ := hvanp w hwp₁
  have hmin : (minimalPrimes R).Finite := finite_minimalPrimes hab ⊥
  have hother : ∀ P ∈ minimalPrimes R, P ≠ p₁ → ∃ g ∈ P, g ∉ p.asIdeal := by
    intro P hP hne
    by_contra! h
    exact hne ((hker P hP h).trans (hker p₁ hp₁ hp₁p).symm)
  choose! g hgP hgp using hother
  let G : R := ∏ P ∈ hmin.toFinset.erase p₁, g P
  have hGp : G ∉ p.asIdeal := by
    intro hG
    obtain ⟨P, hP, hgP'⟩ := Ideal.IsPrime.prod_mem_iff.mp hG
    obtain ⟨hne, hP'⟩ := Finset.mem_erase.mp hP
    exact hgp P (hmin.mem_toFinset.mp hP') hne hgP'
  let h : R := u₀ * G
  have hhp : h ∉ p.asIdeal := fun hh => (p.isPrime.mem_or_mem hh).elim hu₀p hGp
  have hD1 : ∀ q : PrimeSpectrum R, h ∉ q.asIdeal → p₁ ≤ q.asIdeal := by
    intro q hq
    obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le
      (show (⊥ : Ideal R) ≤ q.asIdeal from bot_le)
    by_cases hPe : P = p₁
    · exact hPe ▸ hPq
    · exfalso
      refine hq (Ideal.mul_mem_left _ _ ?_)
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨P, Finset.mem_erase.mpr
        ⟨hPe, hmin.mem_toFinset.mpr hP⟩, hPq (hgP P hP hPe)⟩
  have hD2 : ∀ q : PrimeSpectrum R, h ∉ q.asIdeal → ∀ y ∈ p₁, ∃ u ∉ q.asIdeal, u * y = 0 := by
    intro q hq y hy
    have hu₀q : u₀ ∉ q.asIdeal := fun h' => hq (Ideal.mul_mem_right _ _ h')
    have hnot : q ∉ supp p₁ := fun hqs => hu₀q (hw q hqs hu₀w)
    have : ¬ ann y ≤ q.asIdeal := fun hle => hnot ⟨y, hy, hle⟩
    exact (mem_vanish_iff_not_le.mpr this)
  let Rb := R ⧸ p₁
  have hRbopen : IsOpen (regularLocus Rb) :=
    isOpen_regularLocus_of_isDomain n Rb (isAB5Star_quotient hab p₁) (dimLE_quotient hdim p₁)
  let ψ := PrimeSpectrum.comap (Ideal.Quotient.mk p₁)
  have hψ := PrimeSpectrum.isClosedEmbedding_comap_of_surjective Rb (Ideal.Quotient.mk p₁)
    Ideal.Quotient.mk_surjective
  obtain ⟨W, hWo, hW⟩ := hψ.isInducing.isOpen_iff.mp hRbopen
  have key : ∀ Q : PrimeSpectrum Rb, h ∉ (ψ Q).asIdeal →
      (ψ Q ∈ regularLocus R ↔ Q ∈ regularLocus Rb) := by
    intro Q hQ
    have : IsLocalization.AtPrime (Localization.AtPrime Q.asIdeal) (ψ Q).asIdeal :=
      isLocalization_quotient p₁ Q.asIdeal (hD2 (ψ Q) hQ)
    have e := TauCeti.Excellence.mem_regularLocus_iff_of_isLocalization (p := ψ Q)
      (Localization.AtPrime Q.asIdeal)
    rw [regularLocus_eq_tauCeti R]
    exact e
  have hrange : ∀ q : PrimeSpectrum R, p₁ ≤ q.asIdeal → ∃ Q, ψ Q = q := by
    intro q hq
    have : q ∈ Set.range ψ := by
      rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker]
      exact hq
    exact this
  refine ⟨(PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ∩ W, ?_,
    (PrimeSpectrum.basicOpen h).isOpen.inter hWo, ⟨hhp, ?_⟩⟩
  · rintro q ⟨hqh, hqW⟩
    obtain ⟨Q, rfl⟩ := hrange q (hD1 q hqh)
    exact (key Q hqh).mpr (by rw [← hW]; exact hqW)
  · obtain ⟨P, rfl⟩ := hrange p hp₁p
    have : P ∈ ψ ⁻¹' W := by rw [hW]; exact (key P hhp).mp hp
    exact this

/-! ### Catenary rings -/

/-- A catenary AB5\* ring has finite Krull dimension. -/
theorem exists_dimLE_of_catenary (hab : IsAB5Star R R)
    (hcat : IsCatenaryOrder (PrimeSpectrum R)) : ∃ n, DimLE R n := by
  classical
  have hcat' := isCatenaryOrder_iff_isCatenary.mp hcat
  choose N hN using hcat'.exists_length_le
  have hmin : {p : PrimeSpectrum R | p.asIdeal ∈ minimalPrimes R}.Finite :=
    (finite_minimalPrimes hab ⊥).preimage fun a _ b _ h => PrimeSpectrum.ext h
  have hmax : {p : PrimeSpectrum R | p.asIdeal.IsMaximal}.Finite :=
    (finite_maximal hab).preimage fun a _ b _ h => PrimeSpectrum.ext h
  refine ⟨(hmin.toFinset ×ˢ hmax.toFinset).sup fun ab => N ab.1 ab.2, fun s => ?_⟩
  obtain ⟨P, hP, hPs⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal R) ≤ s.head.asIdeal from bot_le)
  obtain ⟨M, hM, hsM⟩ := Ideal.exists_le_maximal s.last.asIdeal s.last.isPrime.ne_top
  let a : PrimeSpectrum R := ⟨P, hP.1.1⟩
  let b : PrimeSpectrum R := ⟨M, Ideal.IsMaximal.isPrime hM⟩
  obtain ⟨t, hta, htl, hlen⟩ := exists_series_head s (a := a) hPs
  obtain ⟨t', hta', htl', hlen'⟩ := exists_series_last t (b := b) (htl ▸ hsM)
  have := hN a b t' (hta'.trans hta) htl'
  refine hlen.trans (hlen'.trans (this.trans ?_))
  exact Finset.le_sup (f := fun ab : PrimeSpectrum R × PrimeSpectrum R => N ab.1 ab.2)
    (b := (a, b)) (Finset.mem_product.mpr ⟨hmin.mem_toFinset.mpr
      (show a ∈ {p : PrimeSpectrum R | p.asIdeal ∈ minimalPrimes R} from hP),
      hmax.mem_toFinset.mpr (show b ∈ {p : PrimeSpectrum R | p.asIdeal.IsMaximal} from hM)⟩)

/-- **Catenary AB5\* rings are J-1.** -/
theorem isOpen_regularLocus_of_catenary (hab : IsAB5Star R R)
    (hcat : IsCatenaryOrder (PrimeSpectrum R)) : IsOpen (regularLocus R) := by
  obtain ⟨n, hn⟩ := exists_dimLE_of_catenary hab hcat
  exact isOpen_regularLocus hab hn

end AB5Ring

end DartLean
