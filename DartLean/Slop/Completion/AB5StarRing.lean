module

public import DartLean.Slop.Injectivity.AB5Star
public import DartLean.Slop.Completion.MaximalRingPunctured
public import Mathlib.Combinatorics.Matroid.Basic

@[expose] public section

universe u v

namespace DartLean

/-! # Commutative rings with an AB5\* ideal lattice

A commutative ring `R` is **AB5\*** (its ideal lattice is *lower continuous*) when
`K + ⋂ᵢ Tᵢ = ⋂ᵢ (K + Tᵢ)` for every ideal `K` and every downward directed family `(Tᵢ)` of ideals
(`IsAB5Star R R`, `DartLean/Slop/Injectivity/AB5Star.lean`).  Linearly compact rings and
commutative dual rings are AB5\*.  This file collects the structure theory used for
`T_101961` (*commutative catenary dual rings are J-1*):

* `IsAB5Star.of_embedding`: AB5\* transfers along a map of submodule lattices that reflects the
  order and preserves binary joins and nonempty meets.  Instances: submodules
  (`IsAB5Star.submodule`), quotient rings (`AB5Ring.isAB5Star_quotient`) and the localization
  `R[1/x]` of a domain with `⋂ₙ xⁿR ≠ 0` (`AB5Ring.isAB5Star_away`, *Lemma B*: multiplication by
  `0 ≠ d ∈ ⋂ₙ xⁿR` embeds the ideals of `R[1/x]` into those of `R`).
* `AB5Ring.isAB5Star_of_P91`: a commutative dual ring is AB5\* (the annihilator is an
  inclusion-reversing involution of the ideal lattice, and ideal lattices are upper continuous).
* `AB5Ring.finite_maximal`: an AB5\* ring has finitely many maximal ideals.  If `M₀, M₁, …` are
  distinct maximal ideals, AB5\* applied to `Mⱼ` and the finite intersections of the others gives
  `xⱼ ∈ ⋂_{i ≠ j} Mᵢ ∖ Mⱼ`; then `K = Σ xⱼR` is comaximal with every `⋂_{i<n} Mᵢ`, and AB5\*
  writes `1 = k + d` with `k ∈ Σ_{j<N} xⱼR ⊆ M_N` and `d ∈ ⋂ Mᵢ`.
* `AB5Ring.not_iSupIndep`: an AB5\* module over a ring with finitely many maximal ideals has no
  infinite independent family of nonzero submodules (pass to cyclic submodules whose
  annihilators lie in one maximal ideal `𝔪`, divide out `Σ 𝔪xₖ`, and apply Nicholson–Yousif's
  Proposition 6.25 (2), `not_isAB5Star_of_iSupIndep`).  Hence every AB5\* ring has finite uniform
  dimension (`P_85_left`) and every ideal has finitely many minimal primes
  (`finite_minimalPrimes`).
* `AB5Ring.not_antichain` (*Lemma A0*): a local AB5\* ring has no sequence `aₙ` with
  `aₙ ∉ Σ_{i ≠ n} aᵢR`; and `AB5Ring.exists_fg_le_sup` (*Lemma U(b)*): every ideal `I` of a local
  AB5\* ring has a finitely generated `J ≤ I` with `I = J + 𝔪I`.
* `AB5Ring.isLocalRing_of_isDomain` (*Lemma L*, domain case): an AB5\* domain is local.  For
  nonunits `x + y = 1`, a Zorn-minimal ideal `I ⊆ xR` comaximal with `yR` (minimal by AB5\*)
  contains `i = 1 - yr` with `iR = i²R`, so `i` is zero or a unit.

The arguments are this project's.  AB5\* background: W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius
Rings*, Cambridge Tracts in Math. 158 (2003), §6.5.
-/

/-- Discrete linear compactness implies lower continuity of the submodule lattice. -/
theorem IsLinearlyCompact.isAB5Star {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (h : IsLinearlyCompact R M) : IsAB5Star R M := by
  classical
  intro K T hT x hx
  by_cases hne : T.Nonempty
  · have decomp (X : T) : x ∈ K ⊔ (X : Submodule R M) := (Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp hx (X : Submodule R M)) X.property
    choose a ha b hb heq using fun X => Submodule.mem_sup.mp (decomp X)
    obtain ⟨z, hz⟩ := h.of_directed (fun X : T => K ⊓ (X : Submodule R M)) (fun X => a X)
      (by
        intro X Y
        obtain ⟨Z, hZ, hZX, hZY⟩ := hT _ X.property _ Y.property
        refine ⟨⟨Z, hZ⟩, ⟨⟨sub_mem (ha _) (ha _), ?_⟩, inf_le_inf_left _ hZX⟩,
          ⟨⟨sub_mem (ha _) (ha _), ?_⟩, inf_le_inf_left _ hZY⟩⟩
        · rw [show a ⟨Z, hZ⟩ - a X = b X - b ⟨Z, hZ⟩ by
                rw [sub_eq_sub_iff_add_eq_add, heq, add_comm, heq]]
          exact sub_mem (hb X) (hZX (hb ⟨Z, hZ⟩))
        · rw [show a ⟨Z, hZ⟩ - a Y = b Y - b ⟨Z, hZ⟩ by
                rw [sub_eq_sub_iff_add_eq_add, heq, add_comm, heq]]
          exact sub_mem (hb Y) (hZY (hb ⟨Z, hZ⟩)))
    obtain ⟨X₀, hX₀⟩ := hne
    refine Submodule.mem_sup.mpr ⟨z, ?_, x - z, Submodule.mem_sInf.mpr fun X hX => ?_, by abel⟩
    · rw [← sub_add_cancel z (a ⟨X₀, hX₀⟩)]
      exact add_mem (hz ⟨X₀, hX₀⟩).1 (ha _)
    · let i : T := ⟨X, hX⟩
      rw [← heq i, show a i + b i - z = b i - (z - a i) by abel]
      exact sub_mem (hb i) (hz i).2
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-! ### Transfer -/

section Transfer

variable {A B : Type*} [Ring A] [Ring B] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N]

/-- AB5\* transfers along a map of submodule lattices that is monotone, reflects the order,
preserves binary joins and nonempty meets. -/
theorem IsAB5Star.of_embedding (hab : IsAB5Star A M) (φ : Submodule B N → Submodule A M)
    (hmono : Monotone φ) (hrefl : ∀ X Y, φ X ≤ φ Y → X ≤ Y)
    (hsup : ∀ X Y, φ (X ⊔ Y) ≤ φ X ⊔ φ Y)
    (hinf : ∀ T : Set (Submodule B N), T.Nonempty → sInf (φ '' T) ≤ φ (sInf T)) :
    IsAB5Star B N := by
  intro K T hT
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  apply hrefl
  have hdir : DirectedOn (· ≥ ·) (φ '' T) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    obtain ⟨Z, hZ, hZX, hZY⟩ := hT X hX Y hY
    exact ⟨φ Z, ⟨Z, hZ, rfl⟩, hmono hZX, hmono hZY⟩
  calc φ (⨅ X ∈ T, (K ⊔ X)) ≤ ⨅ X ∈ T, (φ K ⊔ φ X) :=
        le_iInf₂ fun X hX => (hmono (iInf₂_le X hX)).trans (hsup K X)
    _ = ⨅ X' ∈ φ '' T, (φ K ⊔ X') := by rw [iInf_image]
    _ ≤ φ K ⊔ sInf (φ '' T) := hab (φ K) (φ '' T) hdir
    _ ≤ φ K ⊔ φ (sInf T) := sup_le_sup_left (hinf T hTne) _
    _ ≤ φ (K ⊔ sInf T) := sup_le (hmono le_sup_left) (hmono le_sup_right)

/-- A submodule of an AB5\* module is AB5\*. -/
theorem IsAB5Star.submodule (hab : IsAB5Star A M) (P : Submodule A M) : IsAB5Star A P := by
  refine hab.of_embedding (fun X => X.map P.subtype) (fun _ _ h => Submodule.map_mono h)
    (fun X Y h => (Submodule.map_le_map_iff_of_injective P.injective_subtype X Y).mp h)
    (fun X Y => (Submodule.map_sup X Y _).le) fun T hT => ?_
  intro x hx
  obtain ⟨X₀, hX₀⟩ := hT
  have hall : ∀ X ∈ T, x ∈ X.map P.subtype := fun X hX =>
    (Submodule.mem_sInf.mp hx) _ ⟨X, hX, rfl⟩
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.mp (hall X₀ hX₀)
  refine Submodule.mem_map_of_mem (Submodule.mem_sInf.mpr fun X hX => ?_)
  obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp (hall X hX)
  rwa [P.injective_subtype hzy] at hz

end Transfer

namespace AB5Ring

open IsLocalRing MaximalRing

variable {R : Type u} [CommRing R]

/-- A quotient ring of an AB5\* ring is AB5\*. -/
theorem isAB5Star_quotient (hab : IsAB5Star R R) (J : Ideal R) :
    IsAB5Star (R ⧸ J) (R ⧸ J) := by
  have hs := Ideal.Quotient.mk_surjective (I := J)
  refine hab.of_embedding (fun X => Ideal.comap (Ideal.Quotient.mk J) X)
    (fun _ _ h => Ideal.comap_mono h)
    (fun X Y h => ?_) (fun X Y => ?_) fun T _ => ?_
  · intro x hx
    obtain ⟨x', rfl⟩ := hs x
    exact h hx
  · intro z hz
    obtain ⟨a, ha, b, hb, hab'⟩ := Submodule.mem_sup.mp (show Ideal.Quotient.mk J z ∈ X ⊔ Y from hz)
    obtain ⟨a', rfl⟩ := hs a
    refine Submodule.mem_sup.mpr ⟨a', ha, z - a', ?_, by abel⟩
    change Ideal.Quotient.mk J (z - a') ∈ Y
    rw [map_sub, ← hab', add_sub_cancel_left]
    exact hb
  · intro z hz
    refine Ideal.mem_comap.mpr (Submodule.mem_sInf.mpr fun X hX => ?_)
    exact (Submodule.mem_sInf.mp hz) _ ⟨X, hX, rfl⟩

/-! ### Chains -/

/-- **Chain property**: `⋂ₙ (K + Aₙ) ⊆ K + ⋂ₙ Aₙ` for a descending chain. -/
theorem iInf_sup_le (hab : IsAB5Star R R) (K : Ideal R) (A : ℕ → Ideal R) (hA : Antitone A) :
    ⨅ n, (K ⊔ A n) ≤ K ⊔ ⨅ n, A n := by
  have hdir : DirectedOn (· ≥ ·) (Set.range A) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨A (max m n), ⟨_, rfl⟩, hA (le_max_left _ _), hA (le_max_right _ _)⟩
  have := hab K (Set.range A) hdir
  rwa [iInf_range, sInf_range] at this

/-- Every ideal is closed in the `a`-adic topology when `⋂ₙ aⁿR = 0`. -/
theorem mem_of_forall_mem_sup (hab : IsAB5Star R R) {a : R} (ha : powInf a = ⊥)
    (Z : Ideal R) {x : R} (hx : ∀ m : ℕ, x ∈ Z ⊔ Ideal.span {a ^ m}) : x ∈ Z := by
  have := iInf_sup_le hab Z _ (span_pow_antitone a) ((Submodule.mem_iInf _).mpr hx)
  change x ∈ Z ⊔ powInf a at this
  simpa [ha] using this

/-! ### Finitely many maximal ideals -/

/-- **An AB5\* ring has finitely many maximal ideals.** -/
theorem finite_maximal (hab : IsAB5Star R R) : {P : Ideal R | P.IsMaximal}.Finite := by
  classical
  by_contra hinf
  let e : ℕ ↪ {P : Ideal R | P.IsMaximal} := Set.Infinite.natEmbedding _ hinf
  let M : ℕ → Ideal R := fun n => (e n).val
  have hM : ∀ n, (M n).IsMaximal := fun n => (e n).property
  have hinj : Function.Injective M := fun a b h => e.injective (Subtype.ext h)
  have hcop : ∀ i j, i ≠ j → M j ⊔ M i = ⊤ := fun i j hij =>
    (hM j).coprime_of_ne (hM i) fun h => hij (hinj h.symm)
  -- step 1: separating elements
  have hx : ∀ j, ∃ x, (∀ i, i ≠ j → x ∈ M i) ∧ x ∉ M j := by
    intro j
    let D : ℕ → Ideal R := fun n => ⨅ i ∈ (Finset.range n).erase j, M i
    have hD : Antitone D := fun m n hmn =>
      le_iInf₂ fun i hi => iInf₂_le i
        (Finset.erase_subset_erase j (Finset.range_subset_range.mpr hmn) hi)
    have htop : ∀ n, M j ⊔ D n = ⊤ := fun n =>
      Ideal.sup_iInf_eq_top fun i hi => hcop i j (Finset.ne_of_mem_erase hi)
    have h1 : (1 : R) ∈ M j ⊔ ⨅ n, D n :=
      iInf_sup_le hab (M j) D hD ((Submodule.mem_iInf _).mpr fun n => by rw [htop n]; trivial)
    have hnot : ¬ (⨅ n, D n) ≤ M j := fun hle => (hM j).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa [sup_eq_left.mpr hle] using h1))
    obtain ⟨x, hxD, hxM⟩ := Set.not_subset.mp hnot
    refine ⟨x, fun i hij => ?_, hxM⟩
    have := (Submodule.mem_iInf _).mp hxD (i + 1)
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp this i)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr (Nat.lt_succ_self i)⟩)
  choose x hxM hxnM using hx
  -- step 2
  let K : Ideal R := Ideal.span (Set.range x)
  let D : ℕ → Ideal R := fun n => (Finset.range n).inf M
  have hD : Antitone D := fun m n hmn => Finset.inf_mono (Finset.range_subset_range.mpr hmn)
  have htop : ∀ n, K ⊔ D n = ⊤ := by
    intro n
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨i, hi, hiP⟩ := (hP.isPrime.inf_le' (s := Finset.range n) (f := M)).mp
      (le_sup_right.trans hle)
    have heq : M i = P := (hM i).eq_of_le hP.ne_top hiP
    exact hxnM i (heq ▸ le_sup_left.trans hle (Ideal.subset_span ⟨i, rfl⟩))
  have h1 : (1 : R) ∈ K ⊔ ⨅ n, D n :=
    iInf_sup_le hab K D hD ((Submodule.mem_iInf _).mpr fun n => by rw [htop n]; trivial)
  obtain ⟨k, hk, d, hd, hkd⟩ := Submodule.mem_sup.mp h1
  obtain ⟨N, hN⟩ := exists_mem_piece hk
  have hkN : k ∈ M N := by
    refine (Ideal.span_le.mpr ?_) hN
    rintro _ ⟨i, hi, rfl⟩
    exact hxM i N (by rintro rfl; exact lt_irrefl _ (Set.mem_Iio.mp hi))
  have hdN : d ∈ M N := (show D (N + 1) ≤ M N from
    Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self N))) ((Submodule.mem_iInf _).mp hd (N + 1))
  exact (hM N).ne_top ((Ideal.eq_top_iff_one _).mpr (hkd ▸ add_mem hkN hdN))

/-! ### Finite uniform dimension -/

/-- **An AB5\* module over a ring with finitely many maximal ideals has no infinite independent
family of nonzero submodules.** -/
theorem not_iSupIndep {M : Type v} [AddCommGroup M] [Module R M] (hab : IsAB5Star R M)
    (hfin : {P : Ideal R | P.IsMaximal}.Finite) (N : ℕ → Submodule R M) (hN : ∀ n, N n ≠ ⊥)
    (hind : iSupIndep N) : False := by
  classical
  have hx : ∀ n, ∃ x ∈ N n, x ≠ 0 := fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hN n)
  choose x hxN hx0 using hx
  let ann : ℕ → Ideal R := fun n => LinearMap.ker (LinearMap.toSpanSingleton R M (x n))
  have hmemann : ∀ n a, a ∈ ann n ↔ a • x n = 0 := fun n a => by
    simp [ann, LinearMap.toSpanSingleton_apply]
  have hmax : ∀ n, ∃ P : Ideal R, P.IsMaximal ∧ ann n ≤ P := fun n =>
    let ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (ann n) fun h => hx0 n (by
      have : (1 : R) ∈ ann n := h ▸ Submodule.mem_top
      simpa using (hmemann n 1).mp this)
    ⟨P, hP, hle⟩
  choose P hP hannP using hmax
  have : Finite {P : Ideal R | P.IsMaximal} := hfin.to_subtype
  obtain ⟨⟨𝔪, h𝔪⟩, hinf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ => (⟨P n, hP n⟩ : {P : Ideal R | P.IsMaximal}))
  have hinfS : (Set.preimage (fun n : ℕ => (⟨P n, hP n⟩ : {P : Ideal R | P.IsMaximal}))
      {⟨𝔪, h𝔪⟩}).Infinite := Set.infinite_coe_iff.mp hinf
  let σ : ℕ ↪ ℕ := (Set.Infinite.natEmbedding _ hinfS).trans (Function.Embedding.subtype _)
  have hσ : ∀ k, P (σ k) = 𝔪 := fun k => by
    have := (Set.Infinite.natEmbedding _ hinfS k).property
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at this
    exact this
  let y : ℕ → M := fun k => x (σ k)
  have hyann : ∀ k (a : R), a • y k = 0 → a ∈ 𝔪 := fun k a ha =>
    hσ k ▸ hannP (σ k) ((hmemann _ a).mpr ha)
  let Ny : ℕ → Submodule R M := fun k => R ∙ y k
  have hindy : iSupIndep Ny := (hind.comp σ.injective).mono fun k =>
    (Submodule.span_singleton_le_iff_mem _ _).mpr (hxN (σ k))
  let Pk : ℕ → Submodule R M := fun k => 𝔪 • Ny k
  let Ptot : Submodule R M := ⨆ k, Pk k
  have hPk : ∀ k, Pk k ≤ Ny k := fun k => Submodule.smul_le_right
  -- the decomposition of `Ptot` at `k`
  have hsplit : ∀ k, Ptot ≤ Pk k ⊔ ⨆ j, ⨆ (_ : j ≠ k), Ny j := fun k => iSup_le fun j => by
    by_cases hj : j = k
    · subst hj; exact le_sup_left
    · exact le_sup_of_le_right ((hPk j).trans (le_iSup₂ (f := fun j (_ : j ≠ k) => Ny j) j hj))
  have hdisj : ∀ k, ∀ w ∈ Ny k, w ∈ ⨆ j, ⨆ (_ : j ≠ k), Ny j → w = 0 := fun k =>
    Submodule.disjoint_def.mp (hindy k)
  -- an element of `Ny k` lying in `Ptot + Σ_{j ≠ k} Ny j` lies in `Pk k`
  have key : ∀ k w, w ∈ Ny k → w ∈ Ptot ⊔ ⨆ j, ⨆ (_ : j ≠ k), Ny j → w ∈ Pk k := by
    intro k w hw hwP
    have hwP' : w ∈ Pk k ⊔ ⨆ j, ⨆ (_ : j ≠ k), Ny j :=
      (sup_le (hsplit k) le_sup_right) hwP
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hwP'
    have h0 := hdisj k (w - u) (sub_mem hw (hPk k hu)) (by rw [← huv, add_sub_cancel_left]; exact hv)
    rwa [sub_eq_zero.mp h0]
  have hPk_mem : ∀ k w, w ∈ Pk k → ∃ m ∈ 𝔪, m • y k = w := fun k w hw =>
    Submodule.mem_smul_span_singleton.mp hw
  -- the quotient
  let q := Ptot.mkQ
  let z : ℕ → M ⧸ Ptot := fun k => q (y k)
  have hzmem : ∀ k (a : R), a • z k = 0 → a ∈ 𝔪 := by
    intro k a ha
    have h1 : a • y k ∈ Ptot := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]; exact ha
    obtain ⟨m, hm, hmy⟩ := hPk_mem k _ (key k _ (Submodule.smul_mem _ a
      (Submodule.mem_span_singleton_self _)) (le_sup_left (a := Ptot) h1))
    have : (a - m) • y k = 0 := by rw [sub_smul, hmy, sub_self]
    have := hyann k _ this
    simpa using 𝔪.add_mem this hm
  have hPy : ∀ k (a : R), a ∈ 𝔪 → a • z k = 0 := by
    intro k a ha
    change q (a • y k) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact le_iSup Pk k (Submodule.smul_mem_smul ha (Submodule.mem_span_singleton_self _))
  have hz0 : z 0 ≠ 0 := fun h => h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr
    (hzmem 0 1 (by rw [one_smul]; exact h)))
  have hindz : iSupIndep fun k => R ∙ z k := by
    intro k
    rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hle : (⨆ j, ⨆ (_ : j ≠ k), R ∙ z j) ≤ (⨆ j, ⨆ (_ : j ≠ k), Ny j).map q :=
      iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_map_of_mem (le_iSup₂ (f := fun j (_ : j ≠ k) => Ny j) j hj
          (Submodule.mem_span_singleton_self _)))
    obtain ⟨v, hv, hvq⟩ := Submodule.mem_map.mp (hle hw')
    have hdiff : c • y k - v ∈ Ptot := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      change c • z k - q v = 0
      rw [hvq, sub_self]
    have hmem : c • y k ∈ Ptot ⊔ ⨆ j, ⨆ (_ : j ≠ k), Ny j := by
      have : c • y k = (c • y k - v) + v := by abel
      rw [this]; exact Submodule.add_mem_sup hdiff hv
    obtain ⟨m, hm, hmy⟩ := hPk_mem k _ (key k _ (Submodule.smul_mem _ c
      (Submodule.mem_span_singleton_self _)) hmem)
    have hcm : c • z k = m • z k := by
      change q (c • y k) = q (m • y k); rw [hmy]
    rw [hcm]
    exact hPy k m hm
  exact not_isAB5Star_of_iSupIndep (hab.quotient Ptot) (x := z) (N := fun k => R ∙ z k)
    (fun _ => rfl) hindz hz0 fun k a ha => hPy 0 a (hzmem k a ha)

/-- **An AB5\* ring has finite uniform dimension.** -/
theorem P_85_left (hab : IsAB5Star R R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  exact not_iSupIndep hab (finite_maximal hab) f hne hind

/-- In a commutative AB5\* ring every ideal has finitely many minimal primes. -/
theorem finite_minimalPrimes (hab : IsAB5Star R R) (I : Ideal R) : I.minimalPrimes.Finite := by
  let J : Ideal R := I.radical
  let : IsReduced (R ⧸ J) :=
    (Ideal.isRadical_iff_quotient_reduced J).mp (Ideal.radical_isRadical _)
  have hfin := finite_minimalPrimes_of_isReduced (P_85_left (isAB5Star_quotient hab J))
  simpa only [J, Ideal.radical_minimalPrimes] using
    (show J.minimalPrimes.Finite from J.minimalPrimes_eq_comap ▸ hfin.image _)

/-! ### Antichains in local AB5\* rings -/

/-- In a local ring, if `u aⱼ ∈ Σ_{i ≠ j} aᵢR + 𝔪 · Σ aᵢR` with `u ∉ 𝔪`, then
`aⱼ ∈ Σ_{i ≠ j} aᵢR`. -/
theorem mem_span_of_unit_coeff [IsLocalRing R] (a : ℕ → R) (j : ℕ) {u : R}
    (hu : u ∉ maximalIdeal R)
    (h : u * a j ∈ Ideal.span (a '' {i | i ≠ j}) ⊔ maximalIdeal R * Ideal.span (Set.range a)) :
    a j ∈ Ideal.span (a '' {i | i ≠ j}) := by
  set S := Ideal.span (a '' {i | i ≠ j})
  have hI : Ideal.span (Set.range a) ≤ S ⊔ Ideal.span {a j} := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    by_cases hij : i = j
    · subst hij; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, hij, rfl⟩))
  have hle : maximalIdeal R * Ideal.span (Set.range a) ≤ S ⊔ maximalIdeal R * Ideal.span {a j} :=
    (Ideal.mul_mono_right hI).trans (by
      rw [Ideal.mul_sup]; exact sup_le_sup_right Ideal.mul_le_right _)
  have h' : u * a j ∈ S ⊔ maximalIdeal R * Ideal.span {a j} :=
    (sup_le le_sup_left hle) h
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp h'
  obtain ⟨m, hm, rfl⟩ := Ideal.mem_mul_span_singleton.mp ht
  have hunit : IsUnit (u - m) := by
    by_contra hnu
    have h1 : u - m ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hnu
    exact hu (by simpa using add_mem h1 hm)
  have : (u - m) * a j = s := by rw [sub_mul, ← hst]; ring
  have hmem : (u - m) * a j ∈ S := this ▸ hs
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  have : a j = v * ((u - m) * a j) := by rw [← mul_assoc, hv, one_mul]
  rw [this]; exact Ideal.mul_mem_left _ _ hmem

/-- A local AB5\* ring has no infinite ideal antichain. -/
theorem not_antichain [IsLocalRing R] (hab : IsAB5Star R R) (a : ℕ → R)
    (ha : ∀ n, a n ∉ Ideal.span (a '' {i | i ≠ n})) : False := by
  classical
  let I : Ideal R := Ideal.span (Set.range a)
  let P : Submodule R R := maximalIdeal R * I
  let q := P.mkQ
  let z : ℕ → R ⧸ P := fun n => q (a n)
  have hunit : ∀ n (c : R) (v : R), v ∈ Ideal.span (a '' {i | i ≠ n}) →
      c * a n - v ∈ P → c ∈ maximalIdeal R := by
    intro n c v hv hcv
    by_contra hc
    refine ha n (mem_span_of_unit_coeff a n hc ?_)
    have : c * a n = v + (c * a n - v) := by ring
    rw [this]; exact Submodule.add_mem_sup hv hcv
  have hPm : ∀ n (c : R), c ∈ maximalIdeal R → c • z n = 0 := by
    intro n c hc
    change q (c • a n) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_mul hc (Ideal.subset_span ⟨n, rfl⟩)
  refine not_iSupIndep (hab.quotient P) (finite_maximal hab) (fun n => R ∙ z n) (fun n h => ?_)
    fun k => ?_
  · have hz : z n = 0 := by
      rw [Submodule.span_singleton_eq_bot] at h; exact h
    have : a n ∈ P := by
      rw [← Submodule.Quotient.mk_eq_zero]; exact hz
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hunit n 1 0 (zero_mem _) (by simpa using this)))
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hle : (⨆ j, ⨆ (_ : j ≠ k), R ∙ z j) ≤ Submodule.map q (Ideal.span (a '' {i | i ≠ k})) :=
      iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_map_of_mem (Ideal.subset_span ⟨j, hj, rfl⟩))
    obtain ⟨v, hv, hvq⟩ := Submodule.mem_map.mp (hle hw')
    refine hPm k c (hunit k c v hv ?_)
    rw [← Submodule.Quotient.mk_eq_zero, ← smul_eq_mul, Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_smul]
    change c • z k - q v = 0
    rw [hvq, sub_self]

/-- Every ideal `I` of a local AB5\* ring has a finitely generated `J ≤ I` with
`I ≤ J + 𝔪 I`. -/
theorem exists_fg_le_sup [IsLocalRing R] (hab : IsAB5Star R R) (I : Ideal R) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ I ≤ J ⊔ maximalIdeal R * I := by
  classical
  by_contra! h
  have pick : ∀ s : Finset R, (s : Set R) ⊆ I →
      ∃ y ∈ I, y ∉ Ideal.span (s : Set R) ⊔ maximalIdeal R * I := by
    intro s hs
    exact Set.not_subset.mp (h (Ideal.span s) ⟨s, rfl⟩ (Ideal.span_le.mpr hs))
  choose g hgI hgn using pick
  let seq : ℕ → {s : Finset R // (s : Set R) ⊆ I} := fun k => Nat.rec ⟨∅, by simp⟩
    (fun _ s => ⟨insert (g s.val s.property) s.val, by
      rw [Finset.coe_insert]
      exact Set.insert_subset (hgI s.val s.property) s.property⟩) k
  let a : ℕ → R := fun n => g (seq n).val (seq n).property
  have haI : ∀ n, a n ∈ I := fun n => hgI _ _
  have hseq : ∀ n, ((seq n).val : Set R) = a '' Set.Iio n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((insert (a n) (seq n).val : Finset R) : Set R) = _
      rw [Finset.coe_insert, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact Or.inr ⟨i, h, rfl⟩
        · exact Or.inl rfl
  have hchoice : ∀ n, a n ∉ Ideal.span (a '' Set.Iio n) ⊔ maximalIdeal R * I := fun n => by
    have := hgn (seq n).val (seq n).property
    rwa [hseq] at this
  refine not_antichain hab a fun n hn => ?_
  -- `aₙ` avoids every finite stage
  let T : ℕ → Ideal R := fun m => Ideal.span (a '' {i | i < m ∧ i ≠ n}) ⊔ maximalIdeal R * I
  have hTle : ∀ m, m ≤ n + 1 → T m ≤ Ideal.span (a '' Set.Iio n) ⊔ maximalIdeal R * I := by
    intro m hm
    refine sup_le_sup_right (Ideal.span_mono ?_) _
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨i, ?_, rfl⟩
    have h1 : i < m := hi.1
    have h2 : i ≠ n := hi.2
    change i < n
    omega
  have hTlt : ∀ m, T m ≤ Ideal.span (a '' Set.Iio m) ⊔ maximalIdeal R * I := by
    intro m
    refine sup_le_sup_right (Ideal.span_mono ?_) _
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi.1, rfl⟩
  have hTsucc : ∀ m, T (m + 1) ≤ T m ⊔ Ideal.span {a m} := by
    intro m
    refine sup_le (Ideal.span_le.mpr ?_) (le_sup_right.trans le_sup_left)
    rintro _ ⟨i, hi, rfl⟩
    have h1 : i < m + 1 := hi.1
    have h2 : i ≠ n := hi.2
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨i, ⟨h, h2⟩, rfl⟩))
    · subst h; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hT : ∀ m, a n ∉ T m := by
    intro m
    induction m with
    | zero => exact fun hm => hchoice n (hTle 0 (Nat.zero_le _) hm)
    | succ m ih =>
      intro hm
      by_cases hmn : m ≤ n
      · exact hchoice n (hTle (m + 1) (by omega) hm)
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hTsucc m hm)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ht
      by_cases hr : r ∈ maximalIdeal R
      · refine ih ?_
        rw [← hst]
        exact add_mem hs (Ideal.mem_sup_right (Ideal.mul_mem_mul hr (haI m)))
      · obtain ⟨v, hv⟩ := (IsLocalRing.notMem_maximalIdeal.mp hr).exists_left_inv
        have hn : a n ∈ Ideal.span (a '' Set.Iio m) ⊔ maximalIdeal R * I :=
          Ideal.mem_sup_left (Ideal.subset_span ⟨n, show n < m by omega, rfl⟩)
        refine hchoice m ?_
        have : a m = v * (a n - s) := by
          rw [← hst, add_sub_cancel_left, ← mul_assoc, hv, one_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ (sub_mem hn (hTlt m hs))
  -- the span of the others lies in some finite stage
  let b : ℕ → R := fun i => if i = n then 0 else a i
  have hsub : Ideal.span (a '' {i | i ≠ n}) ≤ Ideal.span (Set.range b) := Ideal.span_le.mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact Ideal.subset_span ⟨i, by simp [b, show i ≠ n from hi]⟩)
  obtain ⟨N, hN⟩ := exists_mem_piece (hsub hn)
  refine hT N (Ideal.mem_sup_left ((Ideal.span_le.mpr ?_) hN))
  rintro _ ⟨i, hi, rfl⟩
  by_cases hin : i = n
  · simp [b, hin]
  · simp only [b, hin, ite_false]
    exact Ideal.subset_span ⟨i, ⟨hi, hin⟩, rfl⟩

/-! ### AB5\* domains are local -/

/-- An AB5\* domain is local. -/
theorem isLocalRing_of_isDomain [IsDomain R] (hab : IsAB5Star R R) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_contra! hxy
  obtain ⟨hx, hy⟩ := hxy
  set y := 1 - x
  let F : Set (Ideal R) := {I | I ≤ Ideal.span {x} ∧ I ⊔ Ideal.span {y} = ⊤}
  have hxF : Ideal.span {x} ∈ F := ⟨le_rfl, by
    rw [Ideal.eq_top_iff_one]
    exact Submodule.mem_sup.mpr ⟨x, Ideal.mem_span_singleton_self _, y,
      Ideal.mem_span_singleton_self _, by simp [y]⟩⟩
  obtain ⟨I, -, hIF, hImin⟩ := zorn_ge_nonempty₀ F (fun c hcF hc z hz => by
    refine ⟨sInf c, ⟨(sInf_le hz).trans (hcF hz).1, ?_⟩, fun w hw => sInf_le hw⟩
    have h := hab (Ideal.span {y}) c hc.directedOn
    have htop : (⨅ X ∈ c, (Ideal.span {y} ⊔ X)) = ⊤ :=
      eq_top_iff.mpr (le_iInf₂ fun X hX => by rw [sup_comm, (hcF hX).2])
    rw [htop, top_le_iff] at h
    rwa [sup_comm]) (Ideal.span {x}) hxF
  obtain ⟨i, hi, w, hw, hiw⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hIF.2)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  have hi2F : Ideal.span {i ^ 2} ∈ F := by
    refine ⟨(Ideal.span_le.mpr (by simpa [pow_two] using I.mul_mem_left i hi)).trans hIF.1, ?_⟩
    rw [Ideal.eq_top_iff_one]
    refine Submodule.mem_sup.mpr ⟨i ^ 2, Ideal.mem_span_singleton_self _, (2 * r - r ^ 2 * y) * y,
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩
    have : i = 1 - r * y := by rw [← hiw]; ring
    rw [this]; ring
  have hle : I ≤ Ideal.span {i ^ 2} :=
    hImin hi2F ((Ideal.span_le.mpr (by simpa [pow_two] using I.mul_mem_left i hi)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hle hi)
  have h0 : i * (1 - c * i) = 0 := by linear_combination -hc
  rcases mul_eq_zero.mp h0 with h | h
  · exact hy (IsUnit.of_mul_eq_one r (by rw [mul_comm, ← hiw, h, zero_add]))
  · obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (hIF.1 hi)
    have hiu : IsUnit i := IsUnit.of_mul_eq_one c (by linear_combination -h)
    exact hx (isUnit_of_mul_isUnit_right (he ▸ hiu))

/-! ### Localization at an element with `⋂ₙ xⁿR ≠ 0` -/

/-- If `0 ≠ d ∈ ⋂ₙ xⁿR` in an AB5\* domain, then `R[1/x]` is AB5\*: the map
`𝔟 ↦ {r | r ∈ d𝔟}` embeds the ideal lattice of `R[1/x]` into that of `R`, preserving joins
and nonempty meets. -/
theorem isAB5Star_away [IsDomain R] (hab : IsAB5Star R R) {d x : R} (hd : d ≠ 0) (hx : x ≠ 0)
    (h : d ∈ powInf x) : IsAB5Star (Localization.Away x) (Localization.Away x) := by
  let S := Localization.Away x
  let f := algebraMap R S
  have hf : Function.Injective f := IsLocalization.injective S (M := Submonoid.powers x) (by
    rintro y ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx))
  let : IsDomain S := IsLocalization.isDomain_localization (M := Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hfd : f d ≠ 0 := fun he => hd (hf (he.trans (map_zero f).symm))
  have hrange (s : S) : ∃ r : R, f r = f d * s := by
    obtain ⟨⟨r, c⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) s
    obtain ⟨n, hn⟩ := c.property
    change x ^ n = (c : R) at hn
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (mem_powInf.mp h n)
    refine ⟨q * r, ?_⟩
    change algebraMap R S (q * r) = algebraMap R S d * IsLocalization.mk' S r c
    rw [← hq]
    simp only [map_mul]
    rw [hn, mul_assoc, IsLocalization.mk'_spec']
  have hmemφ : ∀ (X : Ideal S) (r : R), r ∈ Ideal.comap f (Ideal.span {f d} * X) ↔
      ∃ b ∈ X, f d * b = f r := fun X r => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton_mul]
  refine hab.of_embedding (fun X => Ideal.comap f (Ideal.span {f d} * X))
    (fun _ _ h => Ideal.comap_mono (Ideal.mul_mono_right h)) (fun X Y hXY b hb => ?_)
    (fun X Y z hz => ?_) fun T hT z hz => ?_
  · obtain ⟨r, hr⟩ := hrange b
    obtain ⟨c, hc, hce⟩ := (hmemφ Y r).mp (hXY ((hmemφ X r).mpr ⟨b, hb, hr.symm⟩))
    rwa [mul_left_cancel₀ hfd (hce.trans hr)] at hc
  · obtain ⟨w, hw, hwe⟩ := (hmemφ _ z).mp hz
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r₁, hr₁⟩ := hrange b
    obtain ⟨r₂, hr₂⟩ := hrange c
    have hz' : z = r₁ + r₂ := hf (by rw [map_add, hr₁, hr₂, ← mul_add, hwe])
    rw [hz']
    exact Submodule.add_mem_sup ((hmemφ X r₁).mpr ⟨b, hb, hr₁.symm⟩)
      ((hmemφ Y r₂).mpr ⟨c, hc, hr₂.symm⟩)
  · obtain ⟨X₀, hX₀⟩ := hT
    have hall : ∀ X ∈ T, ∃ b ∈ X, f d * b = f z := fun X hX =>
      (hmemφ X z).mp ((Submodule.mem_sInf.mp hz) _ ⟨X, hX, rfl⟩)
    obtain ⟨b₀, -, hb₀⟩ := hall X₀ hX₀
    refine (hmemφ _ z).mpr ⟨b₀, Submodule.mem_sInf.mpr fun X hX => ?_, hb₀⟩
    obtain ⟨b, hb, hbe⟩ := hall X hX
    rwa [mul_left_cancel₀ hfd (hbe.trans hb₀.symm)] at hb

/-! ### Commutative dual rings are AB5\* -/

/-- **A commutative dual ring is AB5\*.**  The annihilator is an inclusion-reversing involution
of the ideal lattice, so it exchanges joins and meets, and the ideal lattice is upper
continuous. -/
theorem isAB5Star_of_P91 (h : P_91.left R) : IsAB5Star R R := by
  let ann : Ideal R → Ideal R := fun B => Submodule.annihilator B
  have hmem : ∀ (B : Ideal R) (r : R), r ∈ ann B ↔ ∀ b ∈ B, r * b = 0 := fun B r => by
    simp [ann, Submodule.mem_annihilator]
  have hinv : ∀ B, ann (ann B) = B := by
    intro B
    ext z
    rw [hmem, ← SetLike.mem_coe, ← h B]
    simp only [Set.mem_ofPred_eq, hmem]
    constructor
    · intro H y hy
      exact H y fun b hb => by rw [mul_comm]; exact hy b hb
    · intro H y hy
      exact H y fun b hb => by rw [mul_comm]; exact hy b hb
  have hsup : ∀ A B, ann (A ⊔ B) = ann A ⊓ ann B := by
    intro A B
    ext r
    simp only [Submodule.mem_inf, hmem]
    constructor
    · intro H
      exact ⟨fun a ha => H a (Ideal.mem_sup_left ha), fun b hb => H b (Ideal.mem_sup_right hb)⟩
    · rintro ⟨HA, HB⟩ w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
      rw [mul_add, HA a ha, HB b hb, add_zero]
  have hinf : ∀ A B, ann (A ⊓ B) = ann A ⊔ ann B := by
    intro A B
    calc ann (A ⊓ B) = ann (ann (ann A) ⊓ ann (ann B)) := by rw [hinv, hinv]
      _ = ann (ann (ann A ⊔ ann B)) := by rw [hsup]
      _ = ann A ⊔ ann B := hinv _
  intro K T hT
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  have : Nonempty T := hTne.to_subtype
  let Sg : Ideal R := ⨆ X : T, ann X
  have h1 : sInf T = ann Sg := by
    change sInf T = Submodule.annihilator (⨆ X : T, ann X)
    rw [Submodule.annihilator_iSup, sInf_eq_iInf']
    exact iInf_congr fun X => (hinv _).symm
  have h2 : K ⊔ sInf T = ann (ann K ⊓ Sg) := by
    rw [hinf, hinv, h1]
  have hdir : Directed (· ≤ ·) fun X : T => ann X := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩
    obtain ⟨Z, hZ, hZX, hZY⟩ := hT X hX Y hY
    refine ⟨⟨Z, hZ⟩, fun r hr => (hmem _ r).mpr fun b hb => (hmem _ r).mp hr b (hZX hb),
      fun r hr => (hmem _ r).mpr fun b hb => (hmem _ r).mp hr b (hZY hb)⟩
  intro z hz
  rw [h2, hmem]
  intro w hw
  obtain ⟨hwK, hwS⟩ := Submodule.mem_inf.mp hw
  obtain ⟨⟨X, hX⟩, hwX⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hwS
  have hzX : z ∈ K ⊔ X := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz X) hX
  have : K ⊔ X = ann (ann K ⊓ ann X) := by rw [hinf, hinv, hinv]
  rw [this, hmem] at hzX
  exact hzX w (Submodule.mem_inf.mpr ⟨hwK, hwX⟩)

end AB5Ring

end DartLean
