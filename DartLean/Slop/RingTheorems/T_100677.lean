module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.Excellence.RegularLocusCriterion
public import DartLean.Slop.Radicals.SemilocalRefutations

@[expose] public section

universe u

namespace DartLean

/-! # `T_100677` — commutative ∧ arithmetical ∧ semilocal ∧ catenary ⟹ J-1

**Proof.**  No literature source known for the rule; the one non-elementary input is
Stacks 0AFS (the regular locus is stable under generalization,
`stableUnderGeneralization_regularLocus`).
1. *Primes inside a maximal ideal `𝔪` form a chain* (arithmetical: `s + t = 1` with `s b ∈ (a)`,
   `t a ∈ (b)`; one of `s, t` avoids `𝔪`).
2. *Only finitely many primes lie in `𝔪`.*  Take a minimal prime `p ⊆ 𝔪`; catenarity (only its
   existence half) gives a finite saturated chain `p = s₀ ⋖ ⋯ ⋖ sₙ = 𝔪`.  Every prime `Q ⊆ 𝔪`
   satisfies `p ⊆ Q` and, the primes in `𝔪` being a chain, `Q` is some `sᵢ` (otherwise it would lie
   strictly between two consecutive terms).
3. Semilocal: finitely many maximal ideals, so `Spec R` is finite.
4. In a finite spectrum, a set stable under generalization is open: its complement is the finite
   union of the closures of its points.

So in fact every commutative ring with finitely many primes is J-1; the length-equality half of
catenarity is not used.
-/

namespace ArithSemilocalCatenary

variable {A : Type u} [CommRing A]

/-- In an arithmetical ring, two primes inside a common proper ideal are comparable. -/
theorem le_total_of_le (h159 : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    {P Q M : Ideal A} (hP' : P.IsPrime) (hQ' : Q.IsPrime) (hP : P ≤ M) (hQ : Q ≤ M)
    (hM : M ≠ ⊤) : P ≤ Q ∨ Q ≤ P := by
  by_contra hcon
  simp only [not_or, IsConcreteLE.not_le_iff_exists] at hcon
  obtain ⟨⟨a, haP, haQ⟩, ⟨b, hbQ, hbP⟩⟩ := hcon
  obtain ⟨s, t, u, v, hst, hs, ht⟩ := arithCriterion_of_distrib h159 a b
  by_cases hsM : s ∈ M
  · have htM : t ∉ M := fun htM => hM ((Ideal.eq_top_iff_one _).mpr (hst ▸ M.add_mem hsM htM))
    have htQ : t ∉ Q := fun h => htM (hQ h)
    have : t * a ∈ Q := ht ▸ Q.mul_mem_left v hbQ
    exact (hQ'.mem_or_mem this).elim htQ haQ
  · have hsP : s ∉ P := fun h => hsM (hP h)
    have : s * b ∈ P := hs ▸ P.mul_mem_left u haP
    exact (hP'.mem_or_mem this).elim hsP hbP

/-- In an arithmetical ring with a saturated-chain-existence (catenary) spectrum, only finitely many
primes lie in a given maximal ideal. -/
theorem finite_le_maximal (h159 : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (hcat : IsCatenaryOrder (PrimeSpectrum A)) (M : Ideal A) (hM : M.IsMaximal) :
    {Q : PrimeSpectrum A | Q.asIdeal ≤ M}.Finite := by
  classical
  set m : PrimeSpectrum A := ⟨M, hM.isPrime⟩ with hm
  obtain ⟨p, hpmin, hpM⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := M)
    bot_le
  have hpprime : p.IsPrime := hpmin.1.1
  set pp : PrimeSpectrum A := ⟨p, hpprime⟩ with hpp
  obtain ⟨s, hs0, hslast, hcov⟩ := hcat.1 pp m hpM
  refine (Set.finite_range s).subset ?_
  intro Q hQ
  change Q.asIdeal ≤ M at hQ
  -- comparability of points below `M`
  have htot : ∀ X Y : PrimeSpectrum A, X.asIdeal ≤ M → Y.asIdeal ≤ M → X ≤ Y ∨ Y ≤ X :=
    fun X Y hX hY => le_total_of_le h159 X.isPrime Y.isPrime hX hY hM.ne_top
  have hsM : ∀ i, (s i).asIdeal ≤ M := by
    intro i
    have : s i ≤ s.last := s.monotone (Fin.le_last i)
    rw [hslast] at this
    exact this
  have hpQ : pp ≤ Q := by
    rcases htot pp Q hpM hQ with h | h
    · exact h
    · exact hpmin.2 ⟨Q.isPrime, bot_le⟩ h
  set F := Finset.univ.filter (fun i : Fin (s.length + 1) => s i ≤ Q) with hF
  have h0F : (0 : Fin (s.length + 1)) ∈ F := by
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : s 0 = s.head := rfl
    rw [this, hs0]
    exact hpQ
  set i₀ := F.max' ⟨0, h0F⟩ with hi₀
  have hi₀Q : s i₀ ≤ Q := (Finset.mem_filter.mp (F.max'_mem _)).2
  by_cases hlast : i₀ = Fin.last s.length
  · refine ⟨i₀, le_antisymm hi₀Q ?_⟩
    have : s i₀ = m := by rw [hlast]; exact hslast
    rw [this]
    exact hQ
  · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hlast
    have hnot : ¬ s j.succ ≤ Q := by
      intro h
      have hmem : j.succ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have := F.le_max' _ hmem
      rw [← hi₀, ← hj] at this
      exact absurd this (not_le.mpr Fin.castSucc_lt_succ)
    have hQlt : Q < s j.succ := by
      rcases htot Q (s j.succ) hQ (hsM _) with h | h
      · exact lt_of_le_of_ne h (fun he => hnot (he ▸ le_rfl))
      · exact absurd h hnot
    by_contra hnr
    have hlt : s j.castSucc < Q := by
      rw [hj]
      exact lt_of_le_of_ne hi₀Q (fun he => hnr ⟨i₀, he⟩)
    exact (hcov j).2 hlt hQlt

/-- **T_100677, core.** A commutative arithmetical semilocal catenary ring has finitely many primes,
hence is J-1. -/
theorem isOpen_regularLocus (h159 : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (h24 : P_24 A) (hcat : IsCatenaryOrder (PrimeSpectrum A)) : IsOpen (regularLocus A) := by
  classical
  have hmax : {I : Ideal A | I.IsMaximal}.Finite := by
    by_contra hinf
    exact SemilocalRefute.not_P_24_of_infinite_maximal hinf h24
  have hfin : (Set.univ : Set (PrimeSpectrum A)).Finite := by
    refine (hmax.biUnion fun M hM => finite_le_maximal h159 hcat M hM).subset ?_
    intro Q _
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q.asIdeal Q.isPrime.ne_top
    exact Set.mem_biUnion hM hQM
  have hstab := stableUnderGeneralization_regularLocus (R := A)
  have hcompl : (regularLocus A)ᶜ = ⋃ z ∈ (regularLocus A)ᶜ, closure {z} := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · exact Set.mem_biUnion hz (subset_closure (Set.mem_singleton z))
    · refine Set.iUnion₂_subset fun z hz y hy hyreg => hz ?_
      exact hstab (specializes_iff_mem_closure.mpr hy) hyreg
  rw [← isClosed_compl_iff, hcompl]
  exact (hfin.subset (Set.subset_univ _)).isClosed_biUnion fun _ _ => isClosed_closure

end ArithSemilocalCatenary

variable {R : Type u} [Ring R]

/-- **T_100677** (matching `T_100677/LOG.yaml`, side codes `0:1 ∧ 0:159 ∧ 0:24 ∧ 0:131 ⟹ 0:141`):
*a commutative arithmetical semilocal catenary ring is J-1.* -/
@[dart_ring_theorem]
theorem T_100677 : P_1 R ∧ P_159 R ∧ P_24 R ∧ P_131 R → P_141 R := by
  rintro ⟨-, ⟨hc, h159⟩, h24, ⟨hc', hcat⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, ArithSemilocalCatenary.isOpen_regularLocus h159 h24 hcat⟩

end DartLean
