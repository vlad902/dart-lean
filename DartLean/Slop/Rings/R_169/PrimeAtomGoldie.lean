module

public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.RingProperties.P_86.Def

@[expose] public section

namespace DartLean

/-! # A commutative ring with a *prime atom* is Goldie

Kerr's ring `R_169` (J. W. Kerr, *An example of a Goldie ring whose matrix ring is not Goldie*,
J. Algebra **61** (1979) 590–592) is Goldie for a completely soft reason, isolated here:

> Let `R` be a commutative ring carrying an ideal `N` which is simultaneously
> * **prime** (`R ⧸ N` is a domain), and
> * an **atom** of the ideal lattice (a minimal nonzero ideal).
>
> Then `R` has uniform dimension at most `2` and has only four annihilator ideals,
> `⊥`, `N`, `l(N)` and `⊤`; in particular `R` is a Goldie ring (`PROP_000086`).

Both halves are Kerr's own arguments (p. 591), stated for a general ring rather than for his
`R = T/I`:

* *rank*: if `J₁, J₂` are nonzero ideals with `J₁ ⊓ J₂ = ⊥` then `J₁J₂ = 0`, so primeness of `N`
  puts one of them inside `N`; and two independent nonzero ideals cannot both sit inside the
  atom `N`.  Hence no three-element independent family, a fortiori no infinite one.
* *annihilators*: for `S ⊆ R` with `S ⊄ N` primeness gives `l(S) ≤ N`, so `l(S) ∈ {⊥, N}`; and
  for `0 ≠ S ⊆ N` minimality of `N` gives `l(S) = l(N)`.

Note that this is genuinely special: the conclusion uses *only* that `N` is a minimal prime which
happens to be an atom, and such an `N` is automatically the whole nilradical when `N² = 0`. -/

namespace R_169

variable {R : Type*} [CommRing R] {N : Ideal R}

section

variable (hprime : ∀ a b : R, a * b ∈ N → a ∈ N ∨ b ∈ N) (hatom : IsAtom N)

include hprime in
/-- Two ideals with zero intersection cannot both escape the prime `N`. -/
theorem le_or_le_of_inf_eq_bot {A B : Ideal R} (h : A ⊓ B = ⊥) : A ≤ N ∨ B ≤ N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨a, haA, haN⟩ := IsConcreteLE.not_le_iff_exists.mp hA
  obtain ⟨b, hbB, hbN⟩ := IsConcreteLE.not_le_iff_exists.mp hB
  have hab : a * b ∈ A ⊓ B :=
    ⟨Ideal.mul_mem_right _ _ haA, Ideal.mul_mem_left _ _ hbB⟩
  rw [h] at hab
  have : a * b = 0 := hab
  rcases hprime a b (this ▸ N.zero_mem) with h' | h'
  · exact haN h'
  · exact hbN h'

include hatom in
/-- Two independent nonzero ideals cannot both sit inside the atom `N`. -/
theorem not_both_le {A B : Ideal R} (hA : A ≠ ⊥) (hB : B ≠ ⊥) (h : A ⊓ B = ⊥)
    (hAN : A ≤ N) (hBN : B ≤ N) : False := by
  have hA' : A = N := ((hatom.le_iff).mp hAN).resolve_left hA
  have hB' : B = N := ((hatom.le_iff).mp hBN).resolve_left hB
  rw [hA', hB', inf_idem] at h
  exact hatom.1 h

include hprime hatom in
/-- **Kerr's rank computation**: a commutative ring with a prime atom has finite uniform
dimension (in fact at most `2`). -/
theorem hasFiniteUniformDimension : HasFiniteUniformDimension R R := by
  rintro ⟨f, hne, hind⟩
  have hdisj : ∀ i j : ℕ, i ≠ j → f i ⊓ f j = ⊥ := by
    intro i j hij
    have h1 : Disjoint (f i) (⨆ k, ⨆ _ : k ≠ i, f k) := hind i
    have h2 : f j ≤ ⨆ k, ⨆ _ : k ≠ i, f k := le_iSup_of_le j (le_iSup_of_le (Ne.symm hij) le_rfl)
    exact (h1.mono_right h2).eq_bot
  have key : ∀ i j : ℕ, i ≠ j → f i ≤ N ∨ f j ≤ N :=
    fun i j hij => le_or_le_of_inf_eq_bot hprime (hdisj i j hij)
  have fin : ∀ i j : ℕ, i ≠ j → f i ≤ N → f j ≤ N → False :=
    fun i j hij hi hj => not_both_le hatom (hne i) (hne j) (hdisj i j hij) hi hj
  rcases key 0 1 (by omega) with h01 | h01 <;> rcases key 0 2 (by omega) with h02 | h02 <;>
    rcases key 1 2 (by omega) with h12 | h12
  · exact fin 0 1 (by omega) h01 h12
  · exact fin 0 2 (by omega) h01 h12
  · exact fin 0 1 (by omega) h01 h12
  · exact fin 0 2 (by omega) h01 h02
  · exact fin 0 1 (by omega) h02 h01
  · exact fin 1 2 (by omega) h01 h12
  · exact fin 1 2 (by omega) h12 h02
  · exact fin 1 2 (by omega) h01 h02

include hprime in
/-- If `S` escapes `N`, its annihilator is trapped inside `N`. -/
theorem leftAnnihilator_le_of_notMem {X : Set R} {x : R} (hx : x ∈ X) (hxN : x ∉ N) :
    leftAnnihilator X ≤ N := by
  intro r hr
  have : r * x = 0 := hr x hx
  exact (hprime r x (this ▸ N.zero_mem)).resolve_right hxN

include hatom in
/-- If `S` is a nonzero subset of the atom `N`, its annihilator is `l(N)`. -/
theorem leftAnnihilator_eq_of_subset {X : Set R} (hXN : X ⊆ (N : Set R)) {x : R} (hx : x ∈ X)
    (hx0 : x ≠ 0) : leftAnnihilator X = leftAnnihilator (N : Set R) := by
  refine le_antisymm ?_ (leftAnnihilator_antitone hXN)
  intro r hr
  have hspan : Ideal.span ({x} : Set R) = N := by
    refine ((hatom.le_iff).mp ?_).resolve_left ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hXN hx
    · simpa using hx0
  intro y hy
  rw [← hspan] at hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [show r * (c * x) = c * (r * x) by ring, hr x hx, mul_zero]

include hprime hatom in
/-- **Kerr's annihilator computation**: there are only four annihilator ideals. -/
theorem leftAnnihilator_cases (X : Set R) :
    leftAnnihilator X = ⊤ ∨ leftAnnihilator X = ⊥ ∨ leftAnnihilator X = N ∨
      leftAnnihilator X = leftAnnihilator (N : Set R) := by
  classical
  by_cases hX : ∀ x ∈ X, x = 0
  · refine Or.inl (eq_top_iff.mpr fun r _ => ?_)
    intro x hx
    rw [hX x hx, mul_zero]
  push Not at hX
  obtain ⟨x, hx, hx0⟩ := hX
  by_cases hXN : X ⊆ (N : Set R)
  · exact Or.inr (Or.inr (Or.inr (leftAnnihilator_eq_of_subset hatom hXN hx hx0)))
  · obtain ⟨y, hy, hyN⟩ := Set.not_subset.mp hXN
    have := leftAnnihilator_le_of_notMem hprime hy hyN
    rcases (hatom.le_iff).mp this with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

include hprime hatom in
/-- The annihilator ideals of `R` form a finite (four-element) set, so `R` has ACC on
annihilators. -/
theorem wellFoundedGT_annihilator :
    WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} := by
  classical
  have hsub : {I : Ideal R | ∃ X : Set R, I = leftAnnihilator X} ⊆
      {⊤, ⊥, N, leftAnnihilator (N : Set R)} := by
    rintro I ⟨X, rfl⟩
    rcases leftAnnihilator_cases hprime hatom X with h | h | h | h <;> simp [h]
  have : Finite {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} :=
    Set.Finite.to_subtype ((Set.toFinite _).subset hsub)
  exact Finite.to_wellFoundedGT

include hprime hatom in
/-- **`PROP_000086` (Goldie) for a commutative ring with a prime atom.** -/
theorem P_86_left : P_86.left R :=
  ⟨hasFiniteUniformDimension hprime hatom, wellFoundedGT_annihilator hprime hatom⟩

end

end R_169

end DartLean
