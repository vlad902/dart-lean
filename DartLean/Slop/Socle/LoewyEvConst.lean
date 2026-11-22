module

public import DartLean.Slop.Socle.LoewyLength
public import DartLean.Slop.Socle.SubringPiFieldSocle

@[expose] public section

universe u

namespace DartLean

/-! # Loewy length `2` for rings whose socle is a maximal ideal

If the socle of `R` is a coatom of the ideal lattice, then `R ⧸ soc R` is simple (so semisimple),
hence `loewyLengthLeft R ≤ 2`, while `soc R ≠ R` means `R` is not semisimple, so
`loewyLengthLeft R ≠ 1`.  The eventually-constant sequence rings `A ≤ ∏_ℕ K` containing `⊕_ℕ K`
are the examples: `soc A = ⊕_ℕ K` and `A / ⊕_ℕ K ≅ K`. -/

theorem loewyLengthLeft_eq_two_of_socle_isCoatom {R : Type u} [Ring R]
    (hc : IsCoatom (Ring.socle R)) : loewyLengthLeft R = 2 := by
  have h2 : loewyLengthLeft R ≤ 2 := by
    refine loewyLength_le_two_iff.mpr ?_
    have : IsSimpleModule R (R ⧸ Ring.socle R) := isSimpleModule_iff_isCoatom.mpr hc
    infer_instance
  have h1 : ¬ loewyLengthLeft R ≤ 1 := by
    intro h
    have hss : IsSemisimpleRing R := loewyLengthLeft_le_one_iff.mp h
    exact hc.1 ((socle_eq_top_iff_isSemisimpleRing R).mpr hss)
  induction hx : loewyLengthLeft R using WithTop.recTopCoe with
  | top => rw [hx] at h2; exact absurd h2 (by simp)
  | coe α =>
    rw [hx] at h1 h2
    have h1' : ¬ α ≤ (1 : Ordinal.{u}) := by exact_mod_cast h1
    have h2' : α ≤ (2 : Ordinal.{u}) := by
      rwa [← WithTop.coe_ofNat, WithTop.coe_le_coe] at h2
    have : α = (2 : Ordinal.{u}) := by
      refine le_antisymm h2' ?_
      have : (2 : Ordinal.{u}) = Order.succ 1 := by
        rw [Order.succ_eq_add_one]; norm_num
      rw [this]
      exact Order.succ_le_of_lt (not_le.1 h1')
    rw [this]; rfl

/-- **Eventually constant sequence rings.**  Let `A ≤ ∏_ℕ K` contain every `Pi.single i c`, consist
of eventually constant sequences, and contain a pointwise inverse of each of its elements.  Then
`A` has left Loewy length `2`: `soc A = ⊕_ℕ K` (`SubringPiSocle.socle_eq`) is a maximal ideal. -/
theorem loewyLengthLeft_eq_two_of_evConst {K : Type*} [Field K] (A : Subring (ℕ → K))
    (hA : ∀ i (c : K), Pi.single i c ∈ A)
    (hconst : ∀ x ∈ A, ∃ (c : K) (N : ℕ), ∀ n, N ≤ n → x n = c)
    (hinv : ∀ x ∈ A, ∃ y ∈ A, ∀ n, x n ≠ 0 → y n = (x n)⁻¹) :
    loewyLengthLeft A = 2 := by
  apply loewyLengthLeft_eq_two_of_socle_isCoatom
  rw [SubringPiSocle.socle_eq hA]
  refine ⟨?_, fun I hI => ?_⟩
  · intro h
    have h1 : (1 : A) ∈ SubringPiSocle.finsupp A := by rw [h]; exact Submodule.mem_top
    rw [SubringPiSocle.mem_finsupp] at h1
    exact Set.infinite_univ (α := ℕ) (h1.subset fun j _ => by simp)
  · obtain ⟨x, hxI, hxS⟩ := Set.exists_of_ssubset hI
    obtain ⟨c, N, hc⟩ := hconst x.val x.property
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hxS
      rw [SetLike.mem_coe, SubringPiSocle.mem_finsupp]
      exact (Set.finite_lt_nat N).subset fun j hj => by
        by_contra hjN
        exact hj (hc j (not_lt.mp hjN))
    obtain ⟨y, hyA, hy⟩ := hinv x.val x.property
    have hmem : (1 : A) - ⟨y, hyA⟩ * x ∈ SubringPiSocle.finsupp A := by
      rw [SubringPiSocle.mem_finsupp]
      refine (Set.finite_lt_nat N).subset fun j hj => ?_
      by_contra hjN
      have hxj : x.val j = c := hc j (not_lt.mp hjN)
      apply hj
      change (1 : ℕ → K) j - y j * x.val j = 0
      rw [hy j (by rw [hxj]; exact hc0), hxj]
      simp [hc0]
    have h1 : (1 : A) ∈ I := by
      have : (1 : A) = ((1 : A) - ⟨y, hyA⟩ * x) + ⟨y, hyA⟩ * x := by ring
      rw [this]
      exact I.add_mem (hI.le hmem) (I.mul_mem_left _ hxI)
    exact (Ideal.eq_top_iff_one I).mpr h1

end DartLean
