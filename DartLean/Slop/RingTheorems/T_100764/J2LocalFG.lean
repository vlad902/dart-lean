module

public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

/-! # A countably generated maximal ideal of a local J-2 ring is finitely generated

`NotJ2.fg_maximalIdeal_of_isJ2_of_countable` proves this for *zero-dimensional* local rings, where
nilpotence supplies the elements `x ∉ J n`, `x² ∈ J n` required by the NN obstruction
`NotJ2.not_isJ2_of_chain`.  Here the dimension hypothesis is removed.

Let `(R, 𝔪)` be local and J-2 with `𝔪 = (t₀, t₁, …)`.  By `NotJ2.finite_cotangentSpace_of_isJ2`
there is a finitely generated `I ⊆ 𝔪` with `𝔪 = I + 𝔪²`.  If `𝔪` is not finitely generated pick
`s ∈ 𝔪 ∖ I` and put `G n = (s, t₀, …, t_{n-1})` and `J n = I + 𝔪 · G n`.  The chain `J n` is
increasing, lies in `𝔪` and exhausts `𝔪` (since `𝔪 = I + 𝔪 · 𝔪` and `𝔪 = ⋃ G n`).  By Nakayama
`G n ⊄ J n` (else `G n ⊆ I`, so `s ∈ I`); any `x ∈ G n ∖ J n` has `x² ∈ 𝔪 · G n ⊆ J n`.  So
`not_isJ2_of_chain` applies. -/

universe u

namespace DartLean

namespace NotJ2

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **NN for local rings.**  A local J-2 ring whose maximal ideal is countably generated has
finitely generated maximal ideal (no dimension hypothesis). -/
theorem fg_maximalIdeal_of_isJ2_of_span_range (h : IsJ2 R) (t : ℕ → R)
    (ht : Ideal.span (Set.range t) = maximalIdeal R) : (maximalIdeal R).FG := by
  set 𝔪 := maximalIdeal R with h𝔪
  have := finite_cotangentSpace_of_isJ2 h
  obtain ⟨I, hIfg, hI𝔪, h𝔪I⟩ := exists_fg_sup_sq_of_finite_cotangentSpace (R := R)
  by_contra hnfg
  have hnle : ¬ 𝔪 ≤ I := fun hle => hnfg (le_antisymm hle hI𝔪 ▸ hIfg)
  obtain ⟨s, hs𝔪, hsI⟩ := Set.not_subset.mp hnle
  have ht𝔪 : ∀ i, t i ∈ 𝔪 := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  let G : ℕ → Ideal R := fun n => Ideal.span (insert s ((fun i : Fin n => t i) '' Set.univ))
  let J : ℕ → Ideal R := fun n => I ⊔ 𝔪 * G n
  have hGmono : Monotone G := fun n m hnm => by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    rintro _ ⟨i, -, rfl⟩
    exact ⟨⟨i, lt_of_lt_of_le i.isLt hnm⟩, Set.mem_univ _, rfl⟩
  have hG𝔪 : ∀ n, G n ≤ 𝔪 := fun n => by
    rw [Ideal.span_le, Set.insert_subset_iff]
    refine ⟨hs𝔪, ?_⟩
    rintro _ ⟨i, -, rfl⟩
    exact ht𝔪 i
  have hJmono : Monotone J := fun n m hnm => sup_le_sup_left (Ideal.mul_mono_right (hGmono hnm)) _
  have hJ𝔪 : ∀ n, J n ≤ 𝔪 := fun n => sup_le hI𝔪 Ideal.mul_le_left
  have h𝔪G : 𝔪 ≤ ⨆ n, G n := by
    rw [← ht, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_iSup_of_mem (i + 1) (Ideal.subset_span (Set.mem_insert_of_mem _ ?_))
    exact ⟨⟨i, Nat.lt_succ_self i⟩, Set.mem_univ _, rfl⟩
  have hdir : Directed (· ≤ ·) J := hJmono.directed_le
  have hcov : ∀ c ∈ 𝔪, ∃ n, c ∈ J n := by
    intro c hc
    have hc' : c ∈ ⨆ n, J n := by
      have h1 : 𝔪 ≤ I ⊔ 𝔪 * ⨆ n, G n := by
        refine h𝔪I.trans (sup_le_sup_left ?_ _)
        rw [pow_two]
        exact Ideal.mul_mono_right h𝔪G
      have h2 : I ⊔ 𝔪 * ⨆ n, G n ≤ ⨆ n, J n := by
        rw [Ideal.mul_iSup]
        refine sup_le (le_trans le_sup_left (le_iSup J 0)) (iSup_le fun n => ?_)
        exact le_trans le_sup_right (le_iSup J n)
      exact h2 (h1 hc)
    exact (Submodule.mem_iSup_of_directed J hdir).mp hc'
  have hwit : ∀ n, ∃ x, x ∉ J n ∧ x ^ 2 ∈ J n := by
    intro n
    have hGfg : (G n).FG := Submodule.fg_span ((Set.finite_univ.image _).insert s)
    have hnot : ¬ G n ≤ J n := by
      intro hle
      have hle' : G n ≤ I ⊔ 𝔪 • G n := hle
      have := Submodule.le_of_le_smul_of_le_jacobson hGfg
        (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hle'
      exact hsI (this (Ideal.subset_span (Set.mem_insert s _)))
    obtain ⟨x, hxG, hxJ⟩ := Set.not_subset.mp hnot
    refine ⟨x, hxJ, ?_⟩
    rw [pow_two]
    exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hG𝔪 n hxG) hxG)
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  exact not_isJ2_of_chain 𝔪 J hJmono hJ𝔪 hcov hwit h

/-- **NN for countable local rings.**  A countable local J-2 ring has finitely generated maximal
ideal. -/
theorem fg_maximalIdeal_of_isJ2_of_countable' [Countable R] (h : IsJ2 R) :
    (maximalIdeal R).FG := by
  obtain ⟨t, ht⟩ := exists_surjective_nat (maximalIdeal R)
  refine fg_maximalIdeal_of_isJ2_of_span_range h (fun n => (t n : R)) ?_
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    exact (t n).property
  · intro x hx
    obtain ⟨n, hn⟩ := ht ⟨x, hx⟩
    exact Ideal.subset_span ⟨n, by simp [hn]⟩

end NotJ2

end DartLean
