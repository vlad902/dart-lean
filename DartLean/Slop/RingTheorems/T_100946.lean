module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Distributive.UniserialNoetherian
public import DartLean.Slop.Products.PiCentralIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_100946` — semiprime ∧ right uniserial ∧ ¬domain ⟹ subdirectly irreducible

**Proof.**  Elementary.  No source states this result.  The informal argument this rule came with goes through
Bessenrodt–Brungs–Törner, *Right Chain Rings, Part 1*, Schriftenreihe des Fachbereichs
Mathematik, Universität Duisburg, SM-DU-181 (1990), Lemma 1.8(iii) and Theorem 1.15(ii), which
show that `⋂ₙ Iⁿ` is completely prime.  The proof below is shorter and does not use them.

Let `R` be semiprime, with its right ideals linearly ordered (`RC`: for all `x, y`, `x ∈ yR` or
`y ∈ xR`).  Since `R` is not a domain, there are `a, b ≠ 0` with `ab = 0`.

1. *Every nonzero two-sided ideal `I` contains `a` or `b`* (`mem_or_mem`).  Suppose not, and let
   `x ∈ I` and `r ∈ R`.  The chain condition and `a ∉ I` give `x = au`.  Since `urx ∈ I` and
   `b ∉ I`, it also gives `urx = bt`.  So `xrx = a(urx) = abt = 0`.  Semiprimeness gives
   `x = 0`, so `I = 0`.
2. *Two nonzero two-sided ideals meet nontrivially.*  For nonzero `x ∈ J₀` and `y ∈ J`, either
   `x = ys ∈ J` or `y = xs ∈ J₀`.
3. If `a` lies in every nonzero ideal, then `(a)` is the monolith.  Otherwise `a ∉ J₀ ≠ 0`.  Then
   `b` lies in every nonzero `J`: otherwise `J₀ ∩ J ≠ 0` (step 2) contains neither `a` nor `b`,
   which contradicts step 1.  So `(b)` is the monolith.

**`Nontrivial`** is needed: the zero ring is semiprime, uniserial and not a domain, but it is not
subdirectly irreducible. -/

namespace SemiprimeChainSI

open UniserialNoeth

variable {R : Type u} [Ring R]

/-- Step 1: in a semiprime right chain ring, a nonzero two-sided ideal contains one of two
factors of `0`. -/
theorem mem_or_mem (hs : P_11 R) (hc : RC R) {a b : R} (hab : a * b = 0)
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : a ∈ I ∨ b ∈ I := by
  by_contra h
  push Not at h
  obtain ⟨ha, hb⟩ := h
  obtain ⟨x, hx, hx0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hI
  refine hx0 (hs x fun r => ?_)
  obtain ⟨u, hu⟩ : ∃ u, x = a * u := by
    rcases hc x a with h | ⟨s, hs'⟩
    · exact h
    · exact absurd (hs' ▸ I.mul_mem_right x s hx) ha
  have hurx : u * r * x ∈ I := I.mul_mem_left _ _ hx
  obtain ⟨t, ht⟩ : ∃ t, u * r * x = b * t := by
    rcases hc (u * r * x) b with h | ⟨s, hs'⟩
    · exact h
    · exact absurd (hs' ▸ I.mul_mem_right _ s hurx) hb
  calc x * r * x = a * (u * r * x) := by
        rw [show x * r * x = a * u * r * x by rw [← hu]]
        simp only [mul_assoc]
    _ = 0 := by rw [ht, ← mul_assoc, hab, zero_mul]

/-- Step 2: in a right chain ring two nonzero two-sided ideals meet nontrivially. -/
theorem inf_ne_bot (hc : RC R) {I J : TwoSidedIdeal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ⊓ J ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hI
  obtain ⟨y, hy, hy0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hJ
  intro h
  rcases hc x y with ⟨s, hs⟩ | ⟨s, hs⟩
  · have : x ∈ I ⊓ J := ⟨hx, hs ▸ J.mul_mem_right y s hy⟩
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact hx0 this
  · have : y ∈ I ⊓ J := ⟨hs ▸ I.mul_mem_right x s hx, hy⟩
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact hy0 this

/-- An element `c ≠ 0` lying in every nonzero two-sided ideal generates a monolith. -/
theorem P_178_of_mem_all {c : R} (hc0 : c ≠ 0) (hc : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → c ∈ J) :
    P_178 R := by
  refine ⟨TwoSidedIdeal.span {c}, fun h => hc0 ?_, fun J hJ => ?_⟩
  · have : c ∈ TwoSidedIdeal.span {c} := TwoSidedIdeal.subset_span rfl
    rwa [h, TwoSidedIdeal.mem_bot] at this
  · exact TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (hc J hJ))

/-- A nontrivial ring that is not a domain has two nonzero elements with product `0`. -/
theorem exists_zero_divisors [Nontrivial R] (hnd : ¬ IsDomain R) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  by_contra h
  push Not at h
  refine hnd (@NoZeroDivisors.to_isDomain R _ _ ⟨fun {a b} hab => ?_⟩)
  by_contra hne
  push Not at hne
  exact h a b hne.1 hne.2 hab

/-- The core of T_100946, stated with the elementwise right chain condition `RC`. -/
theorem P_178_of_rc [Nontrivial R] (hs : P_11 R) (hc : RC R) (hnd : ¬ IsDomain R) : P_178 R := by
  obtain ⟨a, b, ha0, hb0, hab⟩ := exists_zero_divisors hnd
  by_cases hall : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → a ∈ J
  · exact P_178_of_mem_all ha0 hall
  push Not at hall
  obtain ⟨J₀, hJ₀, haJ₀⟩ := hall
  refine P_178_of_mem_all hb0 fun J hJ => ?_
  by_contra hbJ
  rcases mem_or_mem hs hc hab (inf_ne_bot hc hJ₀ hJ) with h | h
  · exact haJ₀ h.1
  · exact hbJ h.2

theorem rc_of_P_76_right (h : P_76.right R) : RC R := rc_of_lc_op (lc_of_P76 h)

end SemiprimeChainSI

open SemiprimeChainSI

variable {R : Type u} [Ring R]

/-- **T_100946** (matching `T_100946/LOG.yaml`, side codes `0 ∧ 3 ∧ ¬0 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_100946 [Nontrivial R] : P_11 R ∧ P_76.right R ∧ ¬ P_8 R → P_178 R :=
  fun ⟨hs, h76, h8⟩ => P_178_of_rc hs (rc_of_P_76_right h76) h8

/-- **T_100946, mirror** (side codes `0 ∧ 2 ∧ ¬0 ⟹ 0`): *semiprime ∧ left uniserial ∧ not a domain ⟹
subdirectly irreducible*. -/
theorem T_100946_left [Nontrivial R] : P_11 R ∧ P_76.left R ∧ ¬ P_8 R → P_178 R :=
  fun ⟨hs, h76, h8⟩ => (SymmetricRingProperty.symmetric_iff' R P_178).mpr
    (T_100946 (R := Rᵐᵒᵖ) ⟨P_11.symmetric hs, (RingProperty.left_iff_right_op R).mp h76,
      fun h => h8 ((SymmetricRingProperty.symmetric_iff' R P_8).mpr h)⟩)

end DartLean
