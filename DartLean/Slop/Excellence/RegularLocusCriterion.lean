module

public import DartLean.Slop.RingProperties.P_141.Def
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization

@[expose] public section

universe u

namespace DartLean

open TopologicalSpace

/-! # Stacks [07P8]: the J-1 criterion, and its topological input [0541]

`isOpen_of_forall_isIrreducible` is Stacks Topology Lemma 5.16.5
([0541](https://stacks.math.columbia.edu/tag/0541)): *on a Noetherian topological space, a subset
`E` is open as soon as, for every irreducible closed `Y` meeting `E`, the trace `E ∩ Y` contains a
nonempty open of `Y`.*

`isOpen_regularLocus_iff` is Stacks [07P8](https://stacks.math.columbia.edu/tag/07P8)
(Lemma 15.48.2), the criterion for a Noetherian ring to be J-1, which is the topological engine of
Stacks [07P9](https://stacks.math.columbia.edu/tag/07P9).
-/

section Topology

variable {X : Type u} [TopologicalSpace X]

/-- **Stacks [0541]** (Topology Lemma 5.16.5): on a Noetherian topological space a subset `E` is
open as soon as for every irreducible closed `Y` meeting `E`, `E ∩ Y` contains a nonempty open
subset of `Y`.

The proof is well-founded induction on closed subsets `Z`, showing `E ∩ Z` is open in `Z`.  If `Z`
is irreducible the hypothesis provides `V` with `∅ ≠ V ∩ Z ⊆ E`, and the induction hypothesis
applied to the smaller closed set `Z \ V` finishes.  If `Z` is *not* irreducible it splits as a
union of two proper closed subsets, and the two induction hypotheses glue. -/
@[stacks 0541]
theorem isOpen_of_forall_isIrreducible [NoetherianSpace X] {E : Set X}
    (h : ∀ Y : Set X, IsClosed Y → IsIrreducible Y → (E ∩ Y).Nonempty →
      ∃ V : Set X, IsOpen V ∧ (V ∩ Y).Nonempty ∧ V ∩ Y ⊆ E) :
    IsOpen E := by
  suffices H : ∀ Z : Closeds X, ∃ O : Set X, IsOpen O ∧ O ∩ (Z : Set X) = E ∩ (Z : Set X) by
    obtain ⟨O, hO, hEq⟩ := H ⊤
    have : O = E := by simpa using hEq
    exact this ▸ hO
  intro Z
  induction Z using WellFoundedLT.induction with
  | _ Z IH =>
    rcases Set.eq_empty_or_nonempty (E ∩ (Z : Set X)) with hE | hEne
    · exact ⟨∅, isOpen_empty, by simp [hE]⟩
    by_cases hirr : IsIrreducible (Z : Set X)
    · -- irreducible case
      obtain ⟨V, hV, hVne, hVsub⟩ := h (Z : Set X) Z.isClosed hirr hEne
      set W : Closeds X := ⟨(Z : Set X) \ V, Z.isClosed.sdiff hV⟩ with hW
      have hWle : W ≤ Z := Set.sdiff_subset
      have hWlt : W < Z := by
        refine lt_of_le_of_ne hWle ?_
        intro hcon
        obtain ⟨x, hxV, hxZ⟩ := hVne
        have : x ∈ (W : Set X) := by rw [hcon]; exact hxZ
        exact this.2 hxV
      obtain ⟨O', hO', hO'eq⟩ := IH W hWlt
      refine ⟨V ∪ O', hV.union hO', ?_⟩
      apply Set.Subset.antisymm
      · rintro x ⟨hxO, hxZ⟩
        rcases hxO with hxV | hxO'
        · exact ⟨hVsub ⟨hxV, hxZ⟩, hxZ⟩
        · by_cases hxV : x ∈ V
          · exact ⟨hVsub ⟨hxV, hxZ⟩, hxZ⟩
          · have hxW : x ∈ (W : Set X) := ⟨hxZ, hxV⟩
            have : x ∈ E ∩ (W : Set X) := hO'eq ▸ ⟨hxO', hxW⟩
            exact ⟨this.1, hxZ⟩
      · rintro x ⟨hxE, hxZ⟩
        by_cases hxV : x ∈ V
        · exact ⟨Or.inl hxV, hxZ⟩
        · have hxW : x ∈ (W : Set X) := ⟨hxZ, hxV⟩
          have : x ∈ O' ∩ (W : Set X) := hO'eq ▸ ⟨hxE, hxW⟩
          exact ⟨Or.inr this.1, hxZ⟩
    · -- reducible case: split `Z` into two proper closed pieces
      have hZne : (Z : Set X).Nonempty := ⟨hEne.choose, hEne.choose_spec.2⟩
      have hpre : ¬ IsPreirreducible (Z : Set X) := fun hp ↦ hirr ⟨hZne, hp⟩
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hpre
      push Not at hpre
      obtain ⟨z₁, z₂, hz₁, hz₂, hcover, hn₁, hn₂⟩ := hpre
      set Z₁ : Closeds X := ⟨(Z : Set X) ∩ z₁, Z.isClosed.inter hz₁⟩ with hZ₁
      set Z₂ : Closeds X := ⟨(Z : Set X) ∩ z₂, Z.isClosed.inter hz₂⟩ with hZ₂
      have hZ₁lt : Z₁ < Z := by
        refine lt_of_le_of_ne Set.inter_subset_left ?_
        intro hcon
        exact hn₁ fun x hx ↦ (show x ∈ (Z₁ : Set X) by rw [hcon]; exact hx).2
      have hZ₂lt : Z₂ < Z := by
        refine lt_of_le_of_ne Set.inter_subset_left ?_
        intro hcon
        exact hn₂ fun x hx ↦ (show x ∈ (Z₂ : Set X) by rw [hcon]; exact hx).2
      obtain ⟨O₁, hO₁, hO₁eq⟩ := IH Z₁ hZ₁lt
      obtain ⟨O₂, hO₂, hO₂eq⟩ := IH Z₂ hZ₂lt
      refine ⟨(O₁ \ (Z₂ : Set X)) ∪ (O₂ \ (Z₁ : Set X)) ∪ (O₁ ∩ O₂),
        ((hO₁.sdiff Z₂.isClosed).union (hO₂.sdiff Z₁.isClosed)).union (hO₁.inter hO₂), ?_⟩
      have hmem₁ : ∀ x, x ∈ E ∩ (Z₁ : Set X) ↔ x ∈ O₁ ∩ (Z₁ : Set X) := fun x ↦ by
        rw [hO₁eq]
      have hmem₂ : ∀ x, x ∈ E ∩ (Z₂ : Set X) ↔ x ∈ O₂ ∩ (Z₂ : Set X) := fun x ↦ by
        rw [hO₂eq]
      apply Set.Subset.antisymm
      · rintro x ⟨hxO, hxZ⟩
        refine ⟨?_, hxZ⟩
        rcases hxO with (⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩) | ⟨hx₁, hx₂⟩
        · have hxz₁ : x ∈ z₁ := by rcases hcover hxZ with h | h; exacts [h, absurd ⟨hxZ, h⟩ hx₂]
          exact ((hmem₁ x).mpr ⟨hx₁, hxZ, hxz₁⟩).1
        · have hxz₂ : x ∈ z₂ := by rcases hcover hxZ with h | h; exacts [absurd ⟨hxZ, h⟩ hx₁, h]
          exact ((hmem₂ x).mpr ⟨hx₂, hxZ, hxz₂⟩).1
        · rcases hcover hxZ with h | h
          · exact ((hmem₁ x).mpr ⟨hx₁, hxZ, h⟩).1
          · exact ((hmem₂ x).mpr ⟨hx₂, hxZ, h⟩).1
      · rintro x ⟨hxE, hxZ⟩
        refine ⟨?_, hxZ⟩
        by_cases hx₁ : x ∈ (Z₁ : Set X) <;> by_cases hx₂ : x ∈ (Z₂ : Set X)
        · exact Or.inr ⟨((hmem₁ x).mp ⟨hxE, hx₁⟩).1, ((hmem₂ x).mp ⟨hxE, hx₂⟩).1⟩
        · exact Or.inl (Or.inl ⟨((hmem₁ x).mp ⟨hxE, hx₁⟩).1, hx₂⟩)
        · exact Or.inl (Or.inr ⟨((hmem₂ x).mp ⟨hxE, hx₂⟩).1, hx₁⟩)
        · rcases hcover hxZ with h | h
          exacts [absurd ⟨hxZ, h⟩ hx₁, absurd ⟨hxZ, h⟩ hx₂]

end Topology

section RegularLocus

variable {R : Type u} [CommRing R]

/-- **Stacks [0AFS]**: the regular locus is stable under generalization.  If `p ≤ q` are primes
and `R_q` is a regular local ring, then so is `R_p`.

(This is the localization statement `isRegularLocalRing_localization` of `MathlibPRs/PR29802`,
transported along `R_p ≃ (R_q)_{p R_q}`; the proof is the one of
`isRegularRing_of_localization_maximal_isRegularLocalRing` in that file with the maximal ideal
replaced by an arbitrary prime `q ⊇ p`.) -/
@[stacks 0AFS]
theorem isRegularLocalRing_atPrime_of_le {p q : Ideal R} [hp : p.IsPrime] [q.IsPrime]
    (le : p ≤ q) (h : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let Rq := Localization.AtPrime q
  let Rp := Localization.AtPrime p
  have : IsRegularLocalRing Rq := h
  have disj := Set.disjoint_compl_left_iff_subset.mpr le
  have : (p.map (algebraMap R Rq)).IsPrime := by
    simpa [IsLocalization.isPrime_iff_isPrime_disjoint q.primeCompl Rq, hp,
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl Rq hp disj] using! disj
  have le' : q.primeCompl ≤ p.primeCompl := by simpa [Ideal.primeCompl] using le
  let _ : Algebra Rq Rp := IsLocalization.localizationAlgebraOfSubmonoidLe Rq Rp _ _ le'
  have := IsLocalization.localization_isScalarTower_of_submonoid_le Rq Rp _ _ le'
  have : IsLocalization.AtPrime (Localization.AtPrime (Ideal.map (algebraMap R Rq) p)) p := by
    convert IsLocalization.isLocalization_atPrime_localization_atPrime q.primeCompl
      (p.map (algebraMap R Rq))
    rw [← Ideal.under_def, IsLocalization.under_map_of_isPrime_disjoint q.primeCompl Rq hp disj]
  let e' := IsLocalization.algEquiv p.primeCompl Rp
    (Localization.AtPrime (Ideal.map (algebraMap R Rq) p))
  let e : Rp ≃ₐ[Rq] Localization.AtPrime (Ideal.map (algebraMap R Rq) p) :=
    AlgEquiv.ofLinearEquiv (LinearEquiv.extendScalarsOfIsLocalization q.primeCompl Rq e')
      (map_one e') (map_mul e')
  have : IsLocalization.AtPrime Rp (Ideal.map (algebraMap R Rq) p) :=
    IsLocalization.isLocalization_of_algEquiv (Ideal.map (algebraMap R Rq) p).primeCompl e.symm
  exact IsRegularLocalRing.of_isLocalization Rq (Ideal.map (algebraMap R Rq) p) Rp

/-- The regular locus of `Spec R` is stable under generalization. -/
theorem stableUnderGeneralization_regularLocus :
    StableUnderGeneralization (regularLocus R) := by
  rintro p q hpq hq
  have hle : q.asIdeal ≤ p.asIdeal := by
    rwa [← PrimeSpectrum.le_iff_specializes] at hpq
  exact isRegularLocalRing_atPrime_of_le hle hq

/-- **Stacks [07P8]** (Lemma 15.48.2): a Noetherian ring `R` is J-1 (its regular locus is open) if
and only if, for every regular point `p`, the intersection `V(p) ∩ Reg(Spec R)` contains a nonempty
open subset of `V(p)`. -/
@[stacks 07P8]
theorem isOpen_regularLocus_iff [IsNoetherianRing R] :
    IsOpen (regularLocus R) ↔
      ∀ p : PrimeSpectrum R, p ∈ regularLocus R →
        ∃ V : Set (PrimeSpectrum R), IsOpen V ∧
          (V ∩ PrimeSpectrum.zeroLocus (p.asIdeal : Set R)).Nonempty ∧
          V ∩ PrimeSpectrum.zeroLocus (p.asIdeal : Set R) ⊆ regularLocus R := by
  constructor
  · intro hopen p hp
    refine ⟨regularLocus R, hopen, ⟨p, hp, ?_⟩, Set.inter_subset_left⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl
  · intro hcrit
    refine isOpen_of_forall_isIrreducible ?_
    intro Y hYclosed hYirr hYne
    obtain ⟨p, hp⟩ := QuasiSober.sober hYirr hYclosed
    have hYeq : Y = PrimeSpectrum.zeroLocus (p.asIdeal : Set R) := by
      rw [← hp, PrimeSpectrum.closure_singleton]
    obtain ⟨q, hqE, hqY⟩ := hYne
    have hpq : p.asIdeal ≤ q.asIdeal := by
      rw [hYeq] at hqY
      exact (PrimeSpectrum.mem_zeroLocus _ _).mp hqY
    have hpE : p ∈ regularLocus R := isRegularLocalRing_atPrime_of_le hpq hqE
    obtain ⟨V, hV, hVne, hVsub⟩ := hcrit p hpE
    exact ⟨V, hV, by rwa [hYeq], by rwa [hYeq]⟩

end RegularLocus

end DartLean
