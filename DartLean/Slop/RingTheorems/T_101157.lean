module

public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.RingProperties.P_10.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101157` — J-2 ∧ reduced ⟹ Goldie (and DCC on annihilators)

**Proof.**  In a commutative reduced J-2 ring there is no
sequence of nonzero pairwise orthogonal elements `aₙ` (`aₘaₙ = 0` for `m ≠ n`): choose a prime
`Pₙ ∌ aₙ` (`aₙ` is not nilpotent); then `aₘ ∈ Pₙ` for `m ≠ n`, and the t-trick
`J2Noetherian.not_isJ2_of_orthogonal` (`B = R[t] ⧸ (aₙ(aₙt − 1))` has infinitely many nonzero
orthogonal idempotents) refutes J-2.  Then:
* *finite uniform dimension*: nonzero elements of an independent family of ideals are orthogonal;
* *ACC on annihilators*: a strictly ascending chain of annihilators `Aₙ` with `Bₙ = ann Aₙ` has
  `Aₙ₊₁ ∩ Bₙ ≠ 0` (otherwise `Bₙ ⊆ Bₙ₊₁`, so `Aₙ₊₁ = ann Bₙ₊₁ ⊆ ann Bₙ = Aₙ`), and nonzero
  `cₙ ∈ Aₙ₊₁ ∩ Bₙ` are orthogonal;
* *DCC on annihilators*: `ann` reverses a strictly descending chain of annihilators into a strictly
  ascending one.

**Strengthenings over the proposed row** `1:0 ∧ 134:0 ∧ 10:0 ⟹ 86:2`:
* the hypothesis *commutative* (`P_1`) is dropped: `P_134` is a commutative-ring property
  (`SymmetricRingProperty.ofCommRingProperty`), so it already carries commutativity;
* the conclusion adds DCC on annihilators (`P_90`).

Citation: none.  The J-2 ingredient (orthogonal elements refute J-2) is this repo's own
`J2Noetherian.not_isJ2_of_orthogonal`.
-/

namespace J2Goldie

variable {R : Type u} [CommRing R]

/-- **No infinite orthogonal family in a reduced J-2 ring.** -/
theorem no_orthogonal [IsReduced R] (hJ : IsJ2 R) (a : ℕ → R) (hne : ∀ n, a n ≠ 0)
    (hortho : ∀ m n, m ≠ n → a m * a n = 0) : False := by
  have hP : ∀ n, ∃ P : Ideal R, P.IsPrime ∧ a n ∉ P := by
    intro n
    by_contra! h
    have : a n ∈ nilradical R := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun {P} hP => h P hP
    exact hne n (IsReduced.eq_zero _ (mem_nilradical.mp this))
  choose P hPp haP using hP
  have : ∀ n, (P n).IsPrime := hPp
  refine J2Noetherian.not_isJ2_of_orthogonal a hortho P haP (fun m n hmn => ?_) hJ
  have h0 : a m * a n ∈ P n := by rw [hortho m n hmn]; exact (P n).zero_mem
  exact ((this n).mem_or_mem h0).resolve_right (haP n)

/-- The (left = right) annihilator of a set. -/
def annS (X : Set R) : Set R := {a | ∀ x ∈ X, a * x = 0}

theorem annS_antitone {X Y : Set R} (h : X ⊆ Y) : annS Y ⊆ annS X :=
  fun _ ha x hx => ha x (h hx)

theorem subset_annS_annS (X : Set R) : X ⊆ annS (annS X) :=
  fun x hx a ha => by rw [mul_comm]; exact ha x hx

theorem annS_annS_annS (X : Set R) : annS (annS (annS X)) = annS X :=
  le_antisymm (annS_antitone (subset_annS_annS X)) (subset_annS_annS _)

/-- **No strictly ascending chain of annihilators** in a reduced J-2 ring. -/
theorem no_strict_chain [IsReduced R] (hJ : IsJ2 R) (A : ℕ → Set R)
    (hA : ∀ n, ∃ X : Set R, A n = annS X) (hmono : ∀ n, A n ⊆ A (n + 1))
    (hstrict : ∀ n, ¬ A (n + 1) ⊆ A n) : False := by
  have hAA : ∀ n, A n = annS (annS (A n)) := fun n => by
    obtain ⟨X, hX⟩ := hA n; rw [hX, annS_annS_annS]
  have hmono' : Monotone A := monotone_nat_of_le_succ hmono
  have hc : ∀ n, ∃ c, c ∈ A (n + 1) ∧ c ∈ annS (A n) ∧ c ≠ 0 := by
    intro n
    by_contra! h
    apply hstrict n
    have hB : annS (A n) ⊆ annS (A (n + 1)) := by
      intro b hb x hx
      obtain ⟨X, hX⟩ := hA (n + 1)
      have hz1 : x * b ∈ A (n + 1) := by
        rw [hX] at hx ⊢
        intro y hy
        rw [mul_right_comm, hx y hy, zero_mul]
      have hz2 : x * b ∈ annS (A n) := by
        intro w hw
        rw [mul_assoc, hb w hw, mul_zero]
      rw [mul_comm]; exact h _ hz1 hz2
    rw [hAA (n + 1), hAA n]
    exact annS_antitone hB
  choose c hcA hcB hc0 using hc
  refine no_orthogonal hJ c hc0 fun m n hmn => ?_
  rcases lt_or_gt_of_ne hmn with h | h
  · rw [mul_comm]; exact hcB n (c m) (hmono' (Nat.succ_le_of_lt h) (hcA m))
  · exact hcB m (c n) (hmono' (Nat.succ_le_of_lt h) (hcA n))

/-- Finite uniform dimension. -/
theorem p85 [IsReduced R] (hJ : IsJ2 R) : P_85.left R := by
  rintro ⟨f, hf, hind⟩
  choose a ha ha0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hf n)
  refine no_orthogonal hJ a ha0 fun m n hmn => ?_
  have hd := hind.pairwiseDisjoint hmn
  refine (Submodule.disjoint_def.mp hd) _ ?_ ?_
  · rw [mul_comm]; exact (f m).smul_mem (a n) (ha m)
  · exact (f n).smul_mem (a m) (ha n)

/-- ACC on annihilators. -/
theorem wellFoundedGT [IsReduced R] (hJ : IsJ2 R) :
    WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} := by
  rw [WellFoundedGT, wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun f => ?_⟩
  obtain ⟨f, hf⟩ := f
  refine no_strict_chain hJ (fun n => ((f n).val : Set R)) (fun n => ?_) (fun n => (hf n).le)
    (fun n h => (hf n).not_ge h)
  obtain ⟨X, hX⟩ := (f n).property
  exact ⟨X, by rw [hX]; rfl⟩

/-- DCC on annihilators. -/
theorem p90 [IsReduced R] (hJ : IsJ2 R) : P_90.left R := by
  intro f hf hanti
  by_contra! h
  refine no_strict_chain hJ (fun n => annS (f n)) (fun n => ⟨f n, rfl⟩)
    (fun n => annS_antitone (hanti n)) (fun n hn => h n ?_)
  have hff : ∀ n, f n = annS (annS (f n)) := fun n => by
    obtain ⟨X, hX⟩ := hf n
    rw [hX]
    exact (annS_annS_annS X).symm
  rw [hff n, hff (n + 1)]
  exact annS_antitone hn

end J2Goldie

variable {R : Type u} [Ring R]

/-- **T_101157**: *a reduced J-2 ring is Goldie and has DCC on annihilators.*  (J-2 is a property of
commutative rings, so commutativity is implicit.) -/
@[dart_ring_theorem]
theorem T_101157 : P_134 R ∧ P_10 R → P_86.left R ∧ P_90.left R := by
  rintro ⟨⟨hc, hJ⟩, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsReduced R := hred
  exact ⟨⟨J2Goldie.p85 hJ, J2Goldie.wellFoundedGT hJ⟩, J2Goldie.p90 hJ⟩

end DartLean
