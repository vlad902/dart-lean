module

public import DartLean.Slop.CommutativeAlgebra.GoldmanDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

universe u

namespace DartLean

/-! # A Noetherian domain of Krull dimension `≥ 2` is **not** a Goldman domain

Kaplansky (*Commutative Rings*, rev. ed., Chapter 1 §3, Theorems 19–22) characterises Goldman
domains ("G-domains") by: `R` is a G-domain iff the intersection of its nonzero primes is
nonzero, equivalently iff `R[u⁻¹]` is a field for some `u ≠ 0`.  Consequently a *Noetherian*
G-domain has Krull dimension `≤ 1`.

The proof formalized here is the standard one and needs only Krull's principal ideal theorem,
finiteness of minimal primes over an ideal, and prime avoidance:

Let `u ≠ 0` be a Goldman witness, so every nonzero `b` divides a power of `u`; equivalently
`u` lies in every nonzero prime.  Suppose `⊥ < 𝔭 < 𝔮` is a chain of primes.  The minimal primes
`S` over `(u)` form a finite set, each of height `≤ 1` (Krull), so `𝔮 ⊄ P` for every `P ∈ S`
(otherwise `𝔭 < P` would force `height P ≥ 2`).  Prime avoidance gives `t ∈ 𝔮` outside every
`P ∈ S`, and `t ≠ 0` because `S ≠ ∅`.  Now `t ∣ uⁿ`, so a minimal prime `P'` over `(t)` contains
`u`, hence contains some `P ∈ S`; `height P' ≤ 1` and `P ≠ ⊥` force `P = P'`, so `t ∈ P` —
contradicting the choice of `t`.

`not_P_145_of_lt_of_lt` is the version taking the chain explicitly; it is what refutes
`RING_000061 × PROP_000145` (`ℚ[X, Y]_{(X,Y)}` has Krull dimension `2`, so DART's recorded
"has" is wrong).
-/

variable {R : Type u} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- In a Goldman domain every nonzero prime contains the witness `u`: a nonzero `b ∈ J` divides
`uⁿ`, so `uⁿ ∈ J` and `J` is prime. -/
theorem mem_of_isPrime_of_ne_bot_of_forall_dvd_pow {u : R}
    (hdvd : ∀ b : R, b ≠ 0 → ∃ n : ℕ, b ∣ u ^ n) {J : Ideal R} (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) :
    u ∈ J := by
  obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨n, c, hc⟩ := hdvd b hb0
  refine hJ.mem_of_pow_mem n ?_
  rw [hc]
  exact J.mul_mem_right c hbJ

private theorem one_le_height_of_ne_bot {P : Ideal R} [P.IsPrime] (hP : P ≠ ⊥) :
    (1 : ℕ∞) ≤ P.height := by
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  exact hP

/-- If `P < P'` are primes of a domain with `P ≠ ⊥` then `height P' ≥ 2`, so `height P' ≤ 1`
forces `P = P'`. -/
private theorem eq_of_le_of_height_le_one {P P' : Ideal R} [P.IsPrime] [P'.IsPrime]
    (hP0 : P ≠ ⊥) (hle : P ≤ P') (hh : P'.height ≤ 1) : P = P' := by
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exfalso
    have h1 : (1 : ℕ∞) ≤ P.height := one_le_height_of_ne_bot hP0
    have h2 : P.height + 1 ≤ P'.height := Ideal.height_add_one_le_of_lt_of_isPrime h
    have : (2 : ℕ∞) ≤ 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ P.height + 1 := by gcongr
        _ ≤ P'.height := h2
        _ ≤ 1 := hh
    exact absurd this (by decide)

/-- **A Noetherian domain carrying a chain of primes `⊥ < 𝔭 < 𝔮` is not a Goldman domain.** -/
theorem not_P_145_of_lt_of_lt [IsNoetherianRing R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (hp0 : p ≠ ⊥) (hpq : p < q) : ¬ P_145 R := by
  classical
  intro hP
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 hP
  -- `u` lies in `p`, so `(u)` is a proper ideal.
  have hup : u ∈ p := mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd ‹p.IsPrime› hp0
  have hspan_le : Ideal.span ({u} : Set R) ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hup
  -- the (finitely many) minimal primes over `(u)`
  have hfin : (Ideal.span ({u} : Set R)).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R _
  set s : Finset (Ideal R) := hfin.toFinset with hs
  have hmem_s : ∀ P : Ideal R, P ∈ s ↔ P ∈ (Ideal.span ({u} : Set R)).minimalPrimes := by
    intro P; simp [hs]
  -- every minimal prime over `(u)` has height ≤ 1 and is nonzero
  have hheight : ∀ P ∈ s, P.height ≤ 1 := fun P hP =>
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P ((hmem_s P).mp hP)
  have hprime : ∀ P ∈ s, P.IsPrime := fun P hP => ((hmem_s P).mp hP).isPrime
  have hne_bot : ∀ P ∈ s, P ≠ ⊥ := by
    intro P hP h0
    have : u ∈ P := ((hmem_s P).mp hP).1.2 (Ideal.mem_span_singleton_self u)
    rw [h0] at this
    exact hu (by simpa using this)
  -- `s` is nonempty
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le (J := p) hspan_le
  have hsne : P₀ ∈ s := (hmem_s P₀).mpr hP₀
  -- `q` is contained in no `P ∈ s`
  have hqP : ∀ P ∈ s, ¬ q ≤ P := by
    intro P hP hle
    have := hprime P hP
    have hlt : p < P := lt_of_lt_of_le hpq hle
    exact hp0 (by
      have := eq_of_le_of_height_le_one (P := p) (P' := P) hp0 hlt.le (hheight P hP)
      exact absurd this hlt.ne)
  -- prime avoidance
  have hnotsub : ¬ ((q : Set R) ⊆ ⋃ i ∈ (↑s : Set (Ideal R)), (i : Set R)) := by
    rw [Ideal.subset_union_prime (f := fun i : Ideal R => i) (⊥ : Ideal R) ⊥
      (fun i hi _ _ => hprime i hi)]
    rintro ⟨P, hPs, hqP'⟩
    exact hqP P hPs hqP'
  obtain ⟨t, htq, htn⟩ := Set.not_subset.mp hnotsub
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact htn (Set.mem_biUnion (by simpa using hsne) (Submodule.zero_mem P₀))
  -- a minimal prime over `(t)`
  have hspant : Ideal.span ({t} : Set R) ≤ q := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact htq
  obtain ⟨P', hP', -⟩ := Ideal.exists_minimalPrimes_le (J := q) hspant
  have : P'.IsPrime := hP'.isPrime
  have hP'h : P'.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P' hP'
  have htP' : t ∈ P' := hP'.1.2 (Ideal.mem_span_singleton_self t)
  -- `u ∈ P'`, so `P'` contains a minimal prime of `(u)`
  obtain ⟨n, c, hc⟩ := hdvd t ht0
  have huP' : u ∈ P' := by
    refine ‹P'.IsPrime›.mem_of_pow_mem n ?_
    rw [hc]
    exact P'.mul_mem_right c htP'
  have hspan_le' : Ideal.span ({u} : Set R) ≤ P' := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact huP'
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (J := P') hspan_le'
  have hPs : P ∈ s := (hmem_s P).mpr hPmin
  have := hprime P hPs
  have : P = P' := eq_of_le_of_height_le_one (hne_bot P hPs) hPle hP'h
  exact htn (Set.mem_biUnion (by simpa using hPs) (this ▸ htP'))

end DartLean
