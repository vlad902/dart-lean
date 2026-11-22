module

public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Radicals.Periodic
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.RingTheory.FiniteLength


@[expose] public section

universe u

namespace DartLean

/-! # `T_100857` — periodic ∧ orthogonally finite ⟹ countable

**Citation.**  None for the combined statement; the proof is this project's own.  The only deep input is Jacobson's commutativity
theorem (N. Jacobson, *Structure theory of algebraic algebras of bounded degree*, Ann. of Math.
46 (1945) 695–707, Thm 11; DaRT's `LOG_000401`), formalized as `mul_comm_of_isPeriodicRing`.

**Proof.**  Let `R` be periodic (`x ^ n(x) = x`, `n(x) > 1`) and orthogonally finite.
1. `R` is commutative (Jacobson) and von Neumann regular (`x = x · x ^ (n - 2) · x`), hence
   reduced.
2. `R` is Noetherian.  Every finitely generated ideal of a commutative regular ring is `(e)` for
   an idempotent `e`.  A strictly ascending chain `(e₀) ⊊ (e₁) ⊊ ⋯` of such ideals gives a
   strictly decreasing chain of idempotents `1 - eₙ`, whose successive differences
   `eₙ₊₁ (1 - eₙ)` are infinitely many nonzero orthogonal idempotents — impossible.
3. Hence `R` is semisimple, so Artinian, and being reduced `R ≅ ∏_{𝔪} R / 𝔪`, a finite product
   (`IsArtinianRing.equivPi`).
4. Each `R / 𝔪` is a periodic field, so each element is a root of some `Xⁿ - X` (`n ≥ 2`): a
   countable union of finite root sets.  A finite product of countable sets is countable.

Not an iff: the subring
`𝔽₂^{(ℕ)} + 𝔽₂ · 1` of `𝔽₂^ℕ` is countable and periodic but not orthogonally finite. -/

namespace PeriodicOrthFinite

/-- A periodic integral domain is countable: every element is a root of some `Xⁿ - X`. -/
theorem countable_of_periodic_domain {D : Type*} [CommRing D] [IsDomain D]
    (h : ∀ x : D, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : Countable D := by
  classical
  have hsub : (Set.univ : Set D) ⊆
      ⋃ n : ℕ, ((Polynomial.X ^ (n + 2) - Polynomial.X : Polynomial D).roots.toFinset : Set D) := by
    intro x _
    obtain ⟨n, hn, hx⟩ := h x
    refine Set.mem_iUnion.2 ⟨n - 2, ?_⟩
    have hn2 : n - 2 + 2 = n := by omega
    rw [hn2, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hn)]
    simp [hx]
  exact Set.countable_univ_iff.1
    ((Set.countable_iUnion fun _ => Finset.countable_toSet _).mono hsub)

variable {R : Type u} [CommRing R]

/-- A commutative von Neumann regular orthogonally finite ring is Noetherian. -/
theorem isNoetherianRing (hreg : IsVonNeumannRegular R) (horth : P_39 R) :
    IsNoetherianRing R := by
  rw [IsNoetherianRing, isNoetherian_iff_fg_wellFounded, WellFoundedGT,
    RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  -- `f` is a strictly increasing sequence of f.g. ideals
  have hsm : StrictMono fun n => (f n).val := fun a b h => f.map_rel_iff.2 h
  choose e he hspan using fun n => exists_isIdempotentElem_span_eq_of_fg hreg (f n).val (f n).property
  -- `e i ∈ (e j)` for `i ≤ j`, i.e. `e i * e j = e i`
  have hle : ∀ i j, i ≤ j → e i * e j = e i := by
    intro i j hij
    have : e i ∈ Ideal.span {e j} := by
      rw [← hspan j]; exact hsm.monotone hij (hspan i ▸ Ideal.subset_span rfl)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 this
    rw [← hr, mul_assoc, (he j).eq]
  have hne : ∀ n, e (n + 1) * e n ≠ e (n + 1) := by
    intro n h
    apply (hsm (Nat.lt_succ_self n)).ne'
    apply le_antisymm _ (hsm.monotone (Nat.le_succ n))
    rw [hspan (n + 1), hspan n, Ideal.span_le, Set.singleton_subset_iff, ← h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  -- the successive differences `d n = e (n+1) (1 - e n)` are nonzero orthogonal idempotents
  let d : ℕ → R := fun n => e (n + 1) * (1 - e n)
  have hd : ∀ i j, i < j → d i * d j = 0 := by
    intro i j hij
    have h1 := hle (i + 1) j hij
    simp only [d]
    linear_combination (-(1 - e i) * e (j + 1)) * h1
  refine horth ⟨d, ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => hne n ?_⟩
  · change e (n + 1) * (1 - e n) * (e (n + 1) * (1 - e n)) = e (n + 1) * (1 - e n)
    linear_combination (1 - e n) ^ 2 * (he (n + 1)).eq + e (n + 1) * (he n).eq
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · rw [mul_comm]; exact hd j i h
  · simp only [d] at hn
    linear_combination -hn

/-- **Main lemma.**  A commutative periodic orthogonally finite ring is countable. -/
theorem countable (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) (horth : P_39 R) : Countable R := by
  have hreg : IsVonNeumannRegular R := fun x => by
    obtain ⟨n, hn, hx⟩ := h x
    refine ⟨x ^ (n - 2), ?_⟩
    calc x = x ^ n := hx.symm
      _ = x * x ^ (n - 2) * x := by rw [← pow_succ', ← pow_succ]; congr 1; omega
  have : IsNoetherianRing R := isNoetherianRing hreg horth
  have : IsSemisimpleRing R := isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular hreg
  have : IsReduced R := isReduced_of_mul_comm_of_vonNeumannRegular mul_comm hreg
  have hc : ∀ I : MaximalSpectrum R, Countable (R ⧸ I.asIdeal) := fun I => by
    have := I.isMaximal
    refine countable_of_periodic_domain fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n, hn, hx⟩ := h x
    exact ⟨n, hn, by rw [← map_pow, hx]⟩
  exact Countable.of_equiv _ (IsArtinianRing.equivPi R).toEquiv.symm

end PeriodicOrthFinite

/-- **T_100857** (matching `T_100857/LOG.yaml`, side codes `0:151 ∧ 0:39 ⟹ 0:149`):
*periodic ∧ orthogonally finite ⟹ countable.* -/
@[dart_ring_theorem]
theorem T_100857 {R : Type u} [Ring R] : P_151 R ∧ P_39 R → P_149 R := by
  rintro ⟨h151, h39⟩
  let _ : CommRing R := { ‹Ring R› with mul_comm := mul_comm_of_isPeriodicRing (R := R) h151 }
  exact PeriodicOrthFinite.countable h151 h39

end DartLean
