module

public import DartLean.Slop.Completion.AtomicCompactDomain
public import DartLean.Slop.Completion.CompactCatenary
public import TauCeti.RingTheory.Finiteness.Nakayama.Basic

@[expose] public section

/-! # The adic kernel of an atomic compact domain

The adic kernel has no atoms by simultaneous scalar division. A directed family
of ideals whose intersection is zero must reach this kernel whenever the
corresponding quotient is Artinian. These are the finite-length reductions of
the nonattained separation argument. -/

namespace DartLean.AtomicCompactDomain

open IsLocalRing

section Kernel

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The adic kernel is unchanged by multiplication with the maximal ideal. -/
theorem omegaIdeal_le_maximal_mul (hab : IsAB5Star R R) :
    J2LC.omegaIdeal R ≤ maximalIdeal R * J2LC.omegaIdeal R := by
  let I := J2LC.omegaIdeal R
  let m := maximalIdeal R
  have hN := CompactCatenary.isNoetherianRing_quotient_omegaIdeal hab
  obtain ⟨F, hF, hFI, hIF⟩ := AB5Ring.exists_fg_le_sup hab I
  let : IsNoetherianRing (R ⧸ m * I) :=
    J2LC.isNoetherianRing_quotient_mul hN J2LC.omegaIdeal_le_maximalIdeal hF hFI hIF
  obtain ⟨hloc, hmax⟩ := J2LC.isLocalRing_quotient (show m * I ≤ m from Ideal.mul_le_left)
  let q := Ideal.Quotient.mk (m * I)
  have hkrull := Ideal.iInf_pow_eq_bot_of_isLocalRing (R := R ⧸ m * I) (m.map q)
    (by rw [← hmax hloc]; exact (maximalIdeal.isMaximal _).ne_top)
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q x = 0
  rw [← Ideal.mem_bot, ← hkrull, Submodule.mem_iInf]
  intro n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem q (J2LC.omegaIdeal_le_pow n hx)

theorem omegaIdeal_le_maximal_pow_mul (hab : IsAB5Star R R) (n : ℕ) :
    J2LC.omegaIdeal R ≤ maximalIdeal R ^ n * J2LC.omegaIdeal R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (omegaIdeal_le_maximal_mul hab).trans (Ideal.mul_mono_right ih)

/-- No irreducible element belongs to the adic kernel. -/
theorem not_irreducible_of_mem_omegaIdeal (hab : IsAB5Star R R)
    {x : R} (hx : x ∈ J2LC.omegaIdeal R) : ¬ Irreducible x := by
  intro hi
  classical
  let I := J2LC.omegaIdeal R
  let m := maximalIdeal R
  have hdiv : m • (⊤ : Submodule R I) = ⊤ := by
    apply (Submodule.map_injective_of_injective (Submodule.subtype_injective I))
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
    exact le_antisymm Ideal.mul_le_right (omegaIdeal_le_maximal_mul hab)
  let z : I := ⟨x, hx⟩
  obtain ⟨t, htm, ht⟩ := (hab.submodule I).exists_common_scalar (AB5Ring.finite_maximal hab)
    m (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) hdiv ({z} : Finset I)
  obtain ⟨y, hy⟩ := ht z (Finset.mem_singleton_self _)
  have he : x = t * (y : R) := (congrArg Subtype.val hy).symm
  exact (hi.isUnit_or_isUnit he).elim ((mem_maximalIdeal t).mp htm)
    ((mem_maximalIdeal _).mp (J2LC.omegaIdeal_le_maximalIdeal y.property))

/-- The adic kernel contains no nonzero prime of an atomic domain. -/
theorem prime_eq_bot_of_le_omegaIdeal
    (hab : IsAB5Star R R)
    (hatomic : ∀ r : R, r ≠ 0 → ¬ IsUnit r →
      ∃ l : List R, (∀ a ∈ l, Irreducible a) ∧ l.prod = r)
    (P : Ideal R) [P.IsPrime] (hP : P ≤ J2LC.omegaIdeal R) : P = ⊥ := by
  by_contra hp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hxu : ¬ IsUnit x := fun h => ‹P.IsPrime›.ne_top (P.eq_top_of_isUnit_mem hx h)
  obtain ⟨l, hl, rfl⟩ := hatomic x hx0 hxu
  have hmem {L : List R} (hp : L.prod ∈ P) : ∃ a ∈ L, a ∈ P := by
    induction L with
    | nil => exact False.elim (‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr hp))
    | cons a t ih =>
      rw [List.prod_cons] at hp
      rcases ‹P.IsPrime›.mem_or_mem hp with ha | ht
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨z, hz, hzP⟩ := ih ht
        exact ⟨z, List.mem_cons_of_mem _ hz, hzP⟩
  obtain ⟨a, ha, haP⟩ := hmem hx
  exact not_irreducible_of_mem_omegaIdeal hab (hP haP) (hl a ha)

end Kernel

section Directed

variable {R : Type*} [CommRing R]

/-- An Artinian quotient detects the intersection of a downward directed family. -/
theorem exists_le_of_directed_of_artinian (hab : IsAB5Star R R)
    {ι : Type*} [Nonempty ι] (X : ι → Ideal R) (hX : Directed (· ≥ ·) X)
    (J : Ideal R) (hsep : ⨅ n, X n ≤ J) (hArt : IsArtinianRing (R ⧸ J)) :
    ∃ n, X n ≤ J := by
  let q := Ideal.Quotient.mk J
  let Y n := (X n).map q
  have hY (n : ι) : (Y n).comap q = J ⊔ X n := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_comm]
  have hi : (⨅ n, Y n) = ⊥ := by
    apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    rw [Ideal.comap_iInf]
    simp only [hY]
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    have h := hab J (Set.range X) (directedOn_range.mpr hX)
    rw [iInf_range, sInf_range, sup_eq_left.mpr hsep] at h
    exact le_antisymm h (le_iInf fun _ => le_sup_left)
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hArt.set_has_minimal (Set.range Y)
    ⟨Y (Classical.choice ‹Nonempty ι›), ⟨_, rfl⟩⟩
  have hYn : Y n ≤ ⨅ k, Y k := by
    refine le_iInf fun j => ?_
    obtain ⟨k, hk, hk'⟩ := hX n j
    have hle : Y k ≤ Y n := Ideal.map_mono hk
    exact ((lt_or_eq_of_le hle).resolve_left (hmin _ ⟨k, rfl⟩)).symm.le.trans (Ideal.map_mono hk')
  refine ⟨n, ?_⟩
  have h := (Ideal.map_eq_bot_iff_le_ker _).mp (le_bot_iff.mp (hi ▸ hYn))
  rwa [Ideal.mk_ker] at h

/-- If the adic quotient is Artinian, the separation prime is nonzero whenever
it is nonattained. -/
theorem separationPrime_ne_bot_of_artinian_quotient [IsDomain R] [IsLocalRing R]
    (hab : IsAB5Star R R)
    (hatt : ¬∃ s : deepDenominators R, chartPrime hab s = separationPrime hab)
    (hatomic : ∀ r : R, r ≠ 0 → ¬ IsUnit r →
      ∃ l : List R, (∀ a ∈ l, Irreducible a) ∧ l.prod = r)
    (hArt : IsArtinianRing (R ⧸ J2LC.omegaIdeal R)) : separationPrime hab ≠ ⊥ := by
  intro hP
  obtain ⟨s, hs⟩ := exists_le_of_directed_of_artinian hab (chartPrime hab)
    (chartPrime_directed hab) (J2LC.omegaIdeal R) (show separationPrime hab ≤ J2LC.omegaIdeal R from hP.symm ▸ bot_le) hArt
  let : (chartPrime hab s).IsPrime := chartPrime_isPrime hab s
  exact hatt ⟨s, (prime_eq_bot_of_le_omegaIdeal hab hatomic (chartPrime hab s) hs).trans hP.symm⟩

end Directed

section Chart

open MaximalRing (powInf mem_powInf span_pow_antitone)

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- At a deep denominator with nonnilpotent adic image, the principal
conductor is the whole adic kernel. -/
theorem omegaIdeal_eq_powInf_of_not_mem_radical (hab : IsAB5Star R R)
    (s : deepDenominators R) (hs : (s : R) ∈ maximalIdeal R)
    (hsep : (s : R) ∉ (J2LC.omegaIdeal R).radical) :
    J2LC.omegaIdeal R = powInf (s : R) := by
  classical
  let x : R := s
  let I := J2LC.omegaIdeal R
  let L := powInf x
  let m := maximalIdeal R
  let P := chartPrime hab s
  have hx0 : x ≠ 0 := deep_nonzero s
  have hxP : x ∉ P := (not_mem_chartPrime_iff hab s x).mpr ⟨1, by simp [x]⟩
  have hIP : I ≤ P := by
    intro y hy
    by_contra hyP
    obtain ⟨n, hn⟩ := (not_mem_chartPrime_iff hab s y).mp hyP
    obtain ⟨a, ha⟩ := hn
    exact hsep (Ideal.mem_radical_iff.mpr ⟨n, ha ▸ I.mul_mem_right a hy⟩)
  have hLI : L ≤ I := by
    intro a ha
    apply (Submodule.mem_iInf _).mpr
    intro n
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hs n) (mem_powInf.mp ha n)
  apply le_antisymm ?_ hLI
  obtain ⟨n, G, hG, hGI, hcut⟩ :=
    exists_fg_inf_le_sup hab (fun n => Ideal.span {x ^ n}) (span_pow_antitone x).directed_ge I
  let c := x ^ n
  have hcI : Ideal.span {c} * I ≤ G ⊔ L :=
    (le_inf Ideal.mul_le_right Ideal.mul_le_left).trans hcut
  let q := L.mkQ
  have hqL : Submodule.map q L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero L).mpr hy
  let N : Submodule R (R ⧸ L) := Submodule.map q G
  have hN : N.FG := Submodule.FG.map q hG
  have hcG (k : ℕ) : Ideal.span {c} * G ≤ m ^ k * G ⊔ L := by
    calc
      Ideal.span {c} * G ≤ Ideal.span {c} * (m ^ k * I) :=
        Ideal.mul_mono_right (hGI.trans (omegaIdeal_le_maximal_pow_mul hab k))
      _ = m ^ k * (Ideal.span {c} * I) := mul_left_comm _ _ _
      _ ≤ m ^ k * (G ⊔ L) := Ideal.mul_mono_right hcI
      _ ≤ m ^ k * G ⊔ L := by rw [Ideal.mul_sup]; exact sup_le_sup_left Ideal.mul_le_right _
  have hNdiv (k : ℕ) : (Ideal.span {c}) • N ≤ m ^ k • N := by
    simp only [N, ← Submodule.map_smul'', Ideal.smul_eq_mul]
    refine (Submodule.map_mono (hcG k)).trans ?_
    rw [Submodule.map_sup, hqL, sup_bot_eq]
  have hNdiv' (k : ℕ) (z : N) : c • z ∈ m ^ k • (⊤ : Submodule R N) := by
    have hh := hNdiv k (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self c) z.property)
    exact (Submodule.mem_smul_top_iff (m ^ k) N (c • z)).mpr hh
  obtain ⟨d, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.iff_fg.mpr hN).fg_top
  let A := Module.annihilator R N
  have han (k : ℕ) : ∃ a : R, a ∈ A ∧ a - c ^ d ∈ m ^ k := by
    obtain ⟨a, ha, hu⟩ := Submodule.exists_sub_prod_mem_and_smul_eq_zero (m ^ k) hb
      (fun _ => c) (fun i => hNdiv' k (b i))
    refine ⟨a, Module.mem_annihilator.mpr hu, ?_⟩
    simpa using ha
  have hmem : c ^ d ∈ A ⊔ I := by
    apply AB5Ring.iInf_sup_le hab A _ (fun _ _ h => Ideal.pow_le_pow_right h)
    apply (Submodule.mem_iInf _).mpr
    intro k
    obtain ⟨a, ha, hk⟩ := han k
    have hh := (A ⊔ m ^ k).sub_mem (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hk)
    simpa using hh
  obtain ⟨a, ha, z, hz, he⟩ := Submodule.mem_sup.mp hmem
  have haP : a ∉ P := by
    intro h
    exact hxP ((chartPrime_isPrime hab s).mem_of_pow_mem (n * d) (by
      change x ^ (n * d) ∈ P
      rw [pow_mul, ← show c = x ^ n from rfl, ← he]
      exact add_mem h (hIP hz)))
  let : P.IsPrime := chartPrime_isPrime hab s
  have hacP : a * c ∉ P := by
    intro h
    exact (‹P.IsPrime›.mem_or_mem h).elim haP fun h => hxP (‹P.IsPrime›.mem_of_pow_mem n h)
  obtain ⟨k, y, hy⟩ := (not_mem_chartPrime_iff hab s (a * c)).mp hacP
  intro t ht
  have hct : c * t ∈ G ⊔ L :=
    hcI (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) ht)
  have hq : q (c * t) ∈ N := by
    have hh := Submodule.mem_map_of_mem (f := q) hct
    rwa [Submodule.map_sup, hqL, sup_bot_eq] at hh
  have hkill : a * (c * t) ∈ L := by
    have hh := congrArg Subtype.val (Module.mem_annihilator.mp ha ⟨q (c * t), hq⟩)
    exact (Submodule.Quotient.mk_eq_zero L).mp ((map_smul q a (c * t)).trans hh)
  have hxt : x ^ k * t ∈ L := by
    have hh := L.mul_mem_left y hkill
    have hh' : x ^ k * t = y * (a * (c * t)) := by
      rw [show x ^ k = a * c * y from hy]; ring
    exact hh'.symm ▸ hh
  apply mem_powInf.mpr
  intro l
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (mem_powInf.mp hxt (k + l))
  exact Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ (pow_ne_zero k hx0) (by
    rw [hq, pow_add, mul_assoc])⟩

end Chart

section NoetherianCharts

variable {A B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CommRing B] [IsLocalRing B] [Algebra A B]

/-- A principal chart of a Noetherian local domain that remains local after
inverting a nonunit must be a field. -/
theorem isField_of_isLocalRing_away [IsDomain A] {x : A}
    (hx : x ∈ maximalIdeal A) [IsLocalization.Away x B] : IsField B := by
  classical
  let m := maximalIdeal A
  let f := algebraMap A B
  let Q : Ideal A := (maximalIdeal B).comap f
  let : Q.IsPrime := Ideal.comap_isPrime (maximalIdeal B) f
  have hxQ : x ∉ Q := fun h =>
    (maximalIdeal.isMaximal B).ne_top ((maximalIdeal B).eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit (S := B) x))
  have hQm : Q < m := lt_of_le_of_ne (le_maximalIdeal ‹Q.IsPrime›.ne_top')
    (fun h => hxQ (h.symm ▸ hx))
  have hxn : x ≠ 0 := fun h => hxQ (h ▸ Q.zero_mem)
  by_contra hb
  have hQne : Q ≠ ⊥ := by
    intro he
    apply hb
    apply isField_iff_maximalIdeal_eq.mpr
    rw [← IsLocalization.map_under (Submonoid.powers x) B (maximalIdeal B)]
    change Q.map f = ⊥
    simp [Q, f, he]
  have hQh : 1 ≤ Q.height :=
    Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hQne)
  have hmheight : 1 < m.height := lt_of_lt_of_le (by decide : (1 : ℕ∞) < 1 + 1)
    ((add_le_add_left hQh 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hQm))
  let S := insert Q (Ideal.span {x}).minimalPrimes
  have hS : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing A _).insert _
  have hSprime : ∀ p ∈ S, p.IsPrime := by
    intro p hp
    rcases hp with hp | hp
    · subst p; infer_instance
    · exact hp.isPrime
  have hmS : m ∉ S := by
    rintro (he | hmin)
    · exact hQm.ne he.symm
    · exact hmheight.not_ge (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin)
  have he : ¬ (m : Set A) ⊆ ⋃ p ∈ S, (p : Set A) := by
    rw [Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite hS Q Q
      (fun p hp _ _ => hSprime p hp) ‹Q.IsPrime›.ne_top ‹Q.IsPrime›.ne_top]
    exact hmS
  obtain ⟨y, hym, havoid⟩ := Set.not_subset.mp he
  have hy (p : Ideal A) (hp : p ∈ S) : y ∉ p :=
    fun h => havoid (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, h⟩⟩)
  have hyQ : y ∉ Q := hy Q (Set.mem_insert _ _)
  have hy0 : y ≠ 0 := fun h => hyQ (h ▸ Q.zero_mem)
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem m).mpr hym)
  let : P.IsPrime := hP.isPrime
  have hyn : y ∈ P := hP.le (Ideal.mem_span_singleton_self _)
  have hPheight := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  have hxP : x ∉ P := by
    intro hxP
    obtain ⟨P', hP', hP'P⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem P).mpr hxP)
    have hne : P' ≠ ⊥ := fun h => hxn (Ideal.mem_bot.mp
      (h ▸ hP'.le (Ideal.mem_span_singleton_self x)))
    let : P'.IsPrime := hP'.isPrime
    have hh : 1 ≤ P'.height :=
      Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne)
    rcases lt_or_eq_of_le hP'P with h | rfl
    · have hp := Ideal.height_add_one_le_of_lt_of_isPrime h
      exact (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 1 + 1) ((add_le_add_left hh 1).trans hp)).not_ge hPheight
    · exact hy P' (Set.mem_insert_of_mem _ hP') hyn
  have hdis : Disjoint (Submonoid.powers x : Set A) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hxP (‹P.IsPrime›.mem_of_pow_mem n h)
  have hPB := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) B P ‹P.IsPrime› hdis
  exact hyQ (le_maximalIdeal hPB.ne_top' (Ideal.mem_map_of_mem f hyn))

/-- If a principal localization of a Noetherian local ring at a nonunit is
local, it has dimension zero. -/
theorem isArtinianRing_of_isLocalRing_away {x : A}
    (hx : x ∈ maximalIdeal A) [IsLocalization.Away x B] : IsArtinianRing B := by
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers x) B inferInstance
  refine @IsNoetherianRing.isArtinianRing_of_krullDimLE_zero B _ _ ?_
  apply Ring.krullDimLE_zero_iff.mpr
  intro Q hQ
  let : Q.IsPrime := hQ
  let p := Q.comap (algebraMap A B)
  let C := A ⧸ p
  let E := B ⧸ Q
  let : p.IsPrime := Ideal.comap_isPrime _ _
  have hpm : p ≤ maximalIdeal A := le_maximalIdeal ‹p.IsPrime›.ne_top'
  obtain ⟨hlC, hmC⟩ := J2LC.isLocalRing_quotient hpm
  obtain ⟨hlE, hmE⟩ := J2LC.isLocalRing_quotient (le_maximalIdeal hQ.ne_top')
  let : IsLocalRing C := hlC
  let : IsLocalRing E := hlE
  let : IsLocalization.Away (Ideal.Quotient.mk p x) E := by
    have hh := isLocalization_quotient_of_isLocalization (Submonoid.powers x) (Rₛ := B) Q
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hh
  have he : IsField E := isField_of_isLocalRing_away (A := C) (x := Ideal.Quotient.mk p x) (by
    rw [hmC hlC]; exact Ideal.mem_map_of_mem _ hx)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr he

end NoetherianCharts

section Nonzero

open MaximalRing (powInf mem_powInf)

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- Nonattainment in an atomic compact domain forces a nonzero separation prime. -/
theorem separationPrime_ne_bot (hlc : IsLinearlyCompact R R)
    (hatt : ¬∃ s : deepDenominators R, chartPrime hlc.isAB5Star s = separationPrime hlc.isAB5Star)
    (hatomic : ∀ r : R, r ≠ 0 → ¬ IsUnit r →
      ∃ l : List R, (∀ a ∈ l, Irreducible a) ∧ l.prod = r) :
    separationPrime hlc.isAB5Star ≠ ⊥ := by
  let hab := hlc.isAB5Star
  let I := J2LC.omegaIdeal R
  let m := maximalIdeal R
  have hN := CompactCatenary.isNoetherianRing_quotient_omegaIdeal hab
  by_cases hArt : IsArtinianRing (R ⧸ I)
  · exact separationPrime_ne_bot_of_artinian_quotient hab hatt hatomic hArt
  intro hP
  obtain ⟨x, hxm, hxI⟩ : ∃ x ∈ m, x ∉ I.radical := by
    by_contra! h
    apply hArt
    refine @IsNoetherianRing.isArtinianRing_of_krullDimLE_zero (R ⧸ I) _ hN ?_
    apply Ring.krullDimLE_zero_iff.mpr
    intro Q hQ
    let q := Ideal.Quotient.mk I
    let p := Q.comap q
    let : p.IsPrime := Ideal.comap_isPrime Q q
    have hip : I ≤ p := fun y hy => by
      change Ideal.Quotient.mk I y ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy]
      exact zero_mem _
    have hmp : m ≤ p := fun y hy => (Ideal.radical_mono hip) (h y hy) |> fun h' =>
      ‹p.IsPrime›.radical ▸ h'
    have hpm : p = m := (le_maximalIdeal ‹p.IsPrime›.ne_top').antisymm hmp
    have hmQ := Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective
      (show p.IsMaximal from hpm.symm ▸ (maximalIdeal.isMaximal R))
    rw [show p.map q = Q from Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _] at hmQ
    exact hmQ.resolve_left hQ.ne_top
  have hx0 : x ≠ 0 := fun h => hxI (h ▸ zero_mem _)
  let s : deepDenominators R := ⟨x, (mem_separationPrime_iff hab x).not.mp
    (by rw [hP, Ideal.mem_bot]; exact hx0)⟩
  have he : I = powInf x := omegaIdeal_eq_powInf_of_not_mem_radical hab s hxm hxI
  let B := Localization.Away x
  let f := algebraMap R B
  let : IsLocalRing B := chart_isLocalRing hab s
  have hnz : Submonoid.powers x ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hx0)
  have hinj := IsLocalization.injective B hnz
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
  have hB := isLinearlyCompact_localization hlc (Submonoid.powers x) hnz hc0 (fun t => by
    obtain ⟨n, hn⟩ := t.property
    rw [← hn]
    exact Ideal.mem_span_singleton.mp (mem_powInf.mp hc n)) B
  let J := I.map f
  have hJp : J.comap f = I := by
    refine le_antisymm ?_ Ideal.le_comap_map
    intro y hy
    obtain ⟨t, ⟨n, hn⟩, ht⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers x) B I y).mp hy
    rw [← hn, he] at ht
    rw [he]
    apply mem_powInf.mpr
    intro k
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (mem_powInf.mp ht (n + k))
    exact Ideal.mem_span_singleton.mpr ⟨z, mul_left_cancel₀ (pow_ne_zero n hx0) (by
      rw [hz, pow_add, mul_assoc])⟩
  have hJtop : J ≠ ⊤ := fun e => by
    have h := hJp
    rw [e, Ideal.comap_top] at h
    exact (maximalIdeal.isMaximal R).ne_top (top_unique ((le_of_eq h).trans J2LC.omegaIdeal_le_maximalIdeal))
  let C := R ⧸ J.comap f
  let E := B ⧸ J
  let : IsNoetherianRing C :=
    (congrArg (fun J : Ideal R => IsNoetherianRing (R ⧸ J)) hJp.symm).mp hN
  obtain ⟨hlC, hmC⟩ := J2LC.isLocalRing_quotient
    (show J.comap f ≤ m from hJp.symm ▸ J2LC.omegaIdeal_le_maximalIdeal)
  obtain ⟨hlE, hmE⟩ := J2LC.isLocalRing_quotient (le_maximalIdeal hJtop)
  let : IsLocalRing C := hlC
  let : IsLocalRing E := hlE
  let : IsLocalization.Away (Ideal.Quotient.mk (J.comap f) x) E := by
    have hh := isLocalization_quotient_of_isLocalization (Submonoid.powers x) (Rₛ := B) J
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hh
  have hArtE : IsArtinianRing E := isArtinianRing_of_isLocalRing_away (A := C) (x := Ideal.Quotient.mk (J.comap f) x) (by
    rw [hmC hlC]; exact Ideal.mem_map_of_mem _ hxm)
  let X (t : deepDenominators R) := (chartPrime hab (s * t)).map f
  have hX (t : deepDenominators R) : (X t).comap f = chartPrime hab (s * t) := by
    have hdis : Disjoint (Submonoid.powers x : Set R) (chartPrime hab (s * t)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ h
      have hh := (chartPrime_isPrime hab (s * t)).mem_of_pow_mem n h
      exact ((not_mem_chartPrime_iff hab (s * t) x).mpr
        ⟨1, by simp [s]⟩) hh
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) B
      (chartPrime_isPrime hab (s * t)) hdis
  have hdir : Directed (· ≥ ·) X := by
    intro t u
    refine ⟨t * u, Ideal.map_mono (chartPrime_le_of_dvd hab ?_),
      Ideal.map_mono (chartPrime_le_of_dvd hab ?_)⟩
    · exact ⟨u, by rw [← mul_assoc]; rfl⟩
    · exact ⟨t, by change (s : R) * ((t : R) * (u : R)) = (s : R) * (u : R) * (t : R); ring⟩
  have hzero : (⨅ t, X t) = ⊥ := by
    apply (IsLocalization.orderEmbedding (Submonoid.powers x) B).injective
    change (⨅ t, X t).comap f = (⊥ : Ideal B).comap f
    rw [Ideal.comap_iInf, Ideal.comap_bot_of_injective f hinj]
    simp only [hX]
    exact le_antisymm (hP ▸ le_iInf fun t =>
      (iInf_le _ t).trans (chartPrime_le_of_dvd hab (dvd_mul_left _ _))) bot_le
  obtain ⟨t, ht⟩ := exists_le_of_directed_of_artinian hB.isAB5Star X hdir J
    (hzero.symm ▸ bot_le) hArtE
  have hle : chartPrime hab (s * t) ≤ I := by
    have hh := Ideal.comap_mono (f := f) ht
    rwa [hX, hJp] at hh
  let : (chartPrime hab (s * t)).IsPrime := chartPrime_isPrime hab _
  exact hatt ⟨s * t, (prime_eq_bot_of_le_omegaIdeal hab hatomic _ hle).trans hP.symm⟩

end Nonzero

end DartLean.AtomicCompactDomain
