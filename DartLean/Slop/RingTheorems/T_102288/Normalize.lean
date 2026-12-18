module

public import DartLean.Slop.RingTheorems.T_102288.Basic
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.Radicals.TNilpotent
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-! # Normalizing nonzero reverse radical products

A quotient maximal subject to preserving the nonzero prefixes makes every nonzero
two-sided ideal inside the radical contain a prefix. A finite cover argument then
gives one maximal left ideal whose zero saturation misses all the prefixes.
-/

namespace DartLean.DistributiveTNilpotent

variable {R : Type*} [Ring R]

/-- A two-sided ideal maximal among the ideals in the radical disjoint from the prefixes. -/
theorem exists_normalizingIdeal (a : ℕ → R) (hbad : ∀ n, reversePrefix a n ≠ 0) :
    ∃ L : TwoSidedIdeal R, L.asIdeal ≤ Ring.jacobson R ∧
      (∀ n, reversePrefix a n ∉ L) ∧
      ∀ I : TwoSidedIdeal R, L ≤ I → I.asIdeal ≤ Ring.jacobson R →
        (∀ n, reversePrefix a n ∉ I) → I = L := by
  let F : Set (TwoSidedIdeal R) := {I | I.asIdeal ≤ Ring.jacobson R ∧
    ∀ n, reversePrefix a n ∉ I}
  have hbot : (⊥ : TwoSidedIdeal R) ∈ F := ⟨by
    intro x hx
    have : x = 0 := by simpa using (TwoSidedIdeal.mem_asIdeal.mp hx)
    simp [this], fun n hn => hbad n (by simpa using hn)⟩
  have hbound : ∀ C ⊆ F, IsChain (· ≤ ·) C → ∃ U ∈ F, ∀ I ∈ C, I ≤ U := by
    intro C hCF hchain
    rcases C.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
    · exact ⟨⊥, hbot, by simp⟩
    · let U : TwoSidedIdeal R :=
        TwoSidedIdeal.mk' {x : R | ∃ I ∈ C, x ∈ I} ⟨I₀, hI₀, zero_mem _⟩
          (by
            rintro x y ⟨I, hI, hx⟩ ⟨K, hK, hy⟩
            rcases hchain.total hI hK with h | h
            · exact ⟨K, hK, add_mem (h hx) hy⟩
            · exact ⟨I, hI, add_mem hx (h hy)⟩)
          (by rintro x ⟨I, hI, hx⟩; exact ⟨I, hI, neg_mem hx⟩)
          (by rintro r x ⟨I, hI, hx⟩; exact ⟨I, hI, I.mul_mem_left _ _ hx⟩)
          (by rintro x r ⟨I, hI, hx⟩; exact ⟨I, hI, I.mul_mem_right _ _ hx⟩)
      have hU (x : R) : x ∈ U ↔ ∃ I ∈ C, x ∈ I := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
      refine ⟨U, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨I, hI, hxI⟩ := (hU x).mp (TwoSidedIdeal.mem_asIdeal.mp hx)
        exact (hCF hI).1 (TwoSidedIdeal.mem_asIdeal.mpr hxI)
      · intro n hn
        obtain ⟨I, hI, hnI⟩ := (hU _).mp hn
        exact (hCF hI).2 n hnI
      · intro I hI x hx
        exact (hU x).mpr ⟨I, hI, hx⟩
  obtain ⟨L, hL, hmax⟩ := zorn_le₀ F hbound
  exact ⟨L, hL.1, hL.2, fun I hLI hJ hmiss => le_antisymm (hmax ⟨hJ, hmiss⟩ hLI) hLI⟩

private theorem map_reversePrefix {S : Type*} [Ring S] (f : R →+* S) (a : ℕ → R) (n : ℕ) :
    f (reversePrefix a n) = reversePrefix (fun k => f (a k)) n := by
  simp only [reversePrefix, map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def]

private theorem exists_detectingMax (hd : P_104.left R) (a : ℕ → R)
    (hbad : ∀ n, reversePrefix a n ≠ 0) :
    ∃ M : MaxLeft R, ∀ n, reversePrefix a n ∉ zeroSat hd M := by
  classical
  by_contra! h
  let ι := {p : ℕ × R // p.2 * reversePrefix a p.1 = 0}
  let u : ι → R := fun p => p.val.2
  have hcover (M : MaxLeft R) (_ : (⊥ : Ideal R) ≤ M.val) : ∃ i, u i ∉ M.val := by
    obtain ⟨n, hn⟩ := h M
    obtain ⟨s, hs, hsa⟩ := mem_zeroSat.mp hn
    exact ⟨⟨(n, s), hsa⟩, hs⟩
  obtain ⟨F, hF⟩ := exists_finset_cover_maximal ⊥ u hcover
  let n := F.sup fun p => p.val.1
  let A : Ideal R := (LinearMap.mulRight R (reversePrefix a n)).ker
  have hA : A ≠ ⊤ := by
    intro he
    have hm : (1 : R) ∈ A := he ▸ Submodule.mem_top
    have : 1 * reversePrefix a n = 0 := hm
    exact hbad n (by simpa using this)
  obtain ⟨M, hM, hAM⟩ := Ideal.exists_le_maximal A hA
  let N : MaxLeft R := ⟨M, hM⟩
  obtain ⟨i, hi, hiN⟩ := hF N bot_le
  have hmem : reversePrefix a i.val.1 ∈ zeroSat hd N :=
    mem_zeroSat.mpr ⟨u i, hiN, i.property⟩
  have hn : reversePrefix a n ∈ zeroSat hd N := by
    have step {k : ℕ} (hk : reversePrefix a k ∈ zeroSat hd N) :
        reversePrefix a (k + 1) ∈ zeroSat hd N := by
      rw [reversePrefix_succ]
      exact Ideal.mul_mem_left _ _ hk
    have hin : i.val.1 ≤ n := Finset.le_sup (f := fun p : ι => p.val.1) hi
    exact Nat.le_induction (motive := fun k _ => reversePrefix a k ∈ zeroSat hd N)
      hmem (fun _ _ => step) n hin
  obtain ⟨s, hs, hsa⟩ := mem_zeroSat.mp hn
  exact hs (hAM hsa)

private theorem normalize_of_prefix_property (hd : P_104.left R) (a : ℕ → R)
    (ha : ∀ n, a n ∈ Ring.jacobson R) (hbad : ∀ n, reversePrefix a n ≠ 0)
    (hprefix : ∀ I : TwoSidedIdeal R, I.asIdeal ≤ Ring.jacobson R → I ≠ ⊥ →
      ∃ n, reversePrefix a n ∈ I) :
    Nonempty (NormalizedBadSequence R hd) := by
  obtain ⟨M, hM⟩ := exists_detectingMax hd a hbad
  let K : Ideal R := Ring.jacobson R ⊓ zeroSat hd M
  let : K.IsTwoSided := ⟨fun r hx => ⟨Ideal.mul_mem_right r _ hx.1, Ideal.mul_mem_right r _ hx.2⟩⟩
  let K' := K.toTwoSided
  have hKmem {x : R} : x ∈ K' ↔ x ∈ K := Ideal.mem_toTwoSided
  have hK : K' = ⊥ := by
    by_contra hn
    obtain ⟨n, hn⟩ := hprefix K' (fun x hx => (hKmem.mp (TwoSidedIdeal.mem_asIdeal.mp hx)).1) hn
    exact hM n (hKmem.mp hn).2
  refine ⟨⟨a, ha, hbad, M, hM, ?_, ?_⟩⟩
  · intro x hx hx'
    have hm : x ∈ K' := hKmem.mpr (Submodule.mem_inf.mpr ⟨hx, hx'⟩)
    simpa [hK] using hm
  · intro x hx hx0
    by_contra! hann
    let B : TwoSidedIdeal R := TwoSidedIdeal.mk'
      {y : R | y ∈ Ring.jacobson R ∧ ∀ j ∈ Ring.jacobson R, j * y = 0}
      ⟨zero_mem _, by simp⟩
      (by
        rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
        exact ⟨add_mem hy hz, fun j hj => by rw [mul_add, hy' j hj, hz' j hj, add_zero]⟩)
      (by
        rintro y ⟨hy, hy'⟩
        exact ⟨neg_mem hy, fun j hj => by rw [mul_neg, hy' j hj, neg_zero]⟩)
      (by
        rintro r y ⟨hy, hy'⟩
        exact ⟨Ideal.mul_mem_left _ r hy, fun j hj => by
          rw [← mul_assoc, hy' _ (Ideal.mul_mem_right r _ hj)]⟩)
      (by
        rintro y r ⟨hy, hy'⟩
        exact ⟨Ideal.mul_mem_right r _ hy, fun j hj => by
          rw [← mul_assoc, hy' _ hj, zero_mul]⟩)
    have hBmem (y : R) :
        y ∈ B ↔ y ∈ Ring.jacobson R ∧ ∀ j ∈ Ring.jacobson R, j * y = 0 :=
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    have hxB : x ∈ B := (hBmem x).mpr ⟨hx, hann⟩
    have hB : B ≠ ⊥ := fun he => hx0 (by simpa [he] using hxB)
    obtain ⟨n, hn⟩ := hprefix B (fun y hy => ((hBmem y).mp (TwoSidedIdeal.mem_asIdeal.mp hy)).1) hB
    have hn' : ∀ j ∈ Ring.jacobson R, j * reversePrefix a n = 0 :=
      ((hBmem _).mp hn).2
    exact hbad (n + 1) (by rw [reversePrefix_succ]; exact hn' _ (ha _))

/-- Quotient normalization preserves distributivity and forward T-nilpotence. -/
theorem normalize_badSequence (hd : P_104.left R) (hT : P_97.left R)
    (a : ℕ → R) (ha : ∀ n, a n ∈ Ring.jacobson R)
    (hbad : ∀ n, reversePrefix a n ≠ 0) :
    ∃ (L : TwoSidedIdeal R) (hd' : P_104.left (R ⧸ L.asIdeal)),
      P_97.left (R ⧸ L.asIdeal) ∧ Nonempty (NormalizedBadSequence (R ⧸ L.asIdeal) hd') := by
  obtain ⟨L, hL, hmiss, hmax⟩ := exists_normalizingIdeal a hbad
  let π := Ideal.Quotient.mk L.asIdeal
  let b := fun i => π (a i)
  have hd' := PIRDistributive.P_104_left_of_surjective π Ideal.Quotient.mk_surjective hd
  refine ⟨L, hd', P_97_left_quotient_of_le_jacobson L.asIdeal hL hT,
    normalize_of_prefix_property hd' b ?_ ?_ ?_⟩
  · intro n
    rw [Ring.jacobson_quotient_of_le hL]
    exact ⟨a n, ha n, rfl⟩
  · intro n hn
    change reversePrefix (fun i => π (a i)) n = 0 at hn
    rw [← map_reversePrefix π a n] at hn
    exact hmiss n (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hn))
  · intro I hI hI0
    by_contra! hnone
    have hLI : L ≤ I.comap π := fun x hx => by
      change π x ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hx)]
      exact zero_mem _
    have hle : (I.comap π).asIdeal ≤ Ring.jacobson R := by
      intro x hx
      have hy := hI (TwoSidedIdeal.mem_asIdeal.mpr
        (show π x ∈ I from (TwoSidedIdeal.mem_asIdeal).mp hx))
      rw [Ring.jacobson_quotient_of_le hL] at hy
      obtain ⟨y, hy, he⟩ := hy
      have hdiff : y - x ∈ L.asIdeal := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub]
        exact sub_eq_zero.mpr he
      simpa using sub_mem hy (hL hdiff)
    have he := hmax (I.comap π) hLI hle (fun n hn => by
      apply hnone n
      change reversePrefix (fun i => π (a i)) n ∈ I
      rw [← map_reversePrefix π a n]
      exact hn)
    apply hI0
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hm : y ∈ I.comap π := hx
    rw [he] at hm
    have hy : π y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr hm)
    change π y ∈ (⊥ : TwoSidedIdeal (R ⧸ L.asIdeal))
    rw [hy]
    exact zero_mem _

end DartLean.DistributiveTNilpotent
