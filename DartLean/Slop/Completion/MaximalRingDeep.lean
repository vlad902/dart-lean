module

public import DartLean.Slop.Completion.MaximalRingAntichain
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

universe u

namespace DartLean

/-! # Deep parts of ideals in a linearly compact ring are finitely generated

Let `R` be a commutative linearly compact ring and `a ∈ R` with `L a = ⋂ₙ aⁿR = 0`.

* `MaximalRing.false_of_null_seq` (*Theorem F*, specialized to the `a`-adic filtration): there is
  no sequence `yᵢ ∈ aⁱR` with `yᵢ ∉ Σ_{j<i} yⱼR` for every `i`.  The series `Σ rᵢyᵢ` converge
  (linear compactness), every ideal is closed (chain property), and a Baire-type diagonal
  construction produces coefficients `r` whose sum avoids each `Σ_{j<N} yⱼR`, although it lies in
  `Σ yⱼR`.  The Baire step is done by hand with nested agreement conditions.
* `MaximalRing.exists_fg_inf_le` (*Corollary F″*): every ideal `J` has an `n` and a finitely
  generated `J₀ ≤ J` with `J ∩ aⁿR ≤ J₀`.
* `MaximalRing.isNoetherianRing_localization` (*Lemma P*): `R_P` is Noetherian for every prime
  `P ∌ a`.

The linear-compactness background is D. Zelinsky, *Linearly compact modules and rings*, Amer. J.
Math. 75 (1953) 79–90.
-/

namespace MaximalRing

variable {R : Type u} [CommRing R]

/-- Every ideal is closed in the `a`-adic topology when `L a = 0`. -/
theorem mem_of_forall_mem_sup (hlc : IsLinearlyCompact R R) {a : R} (ha : powInf a = ⊥)
    (Z : Ideal R) {x : R} (hx : ∀ m : ℕ, x ∈ Z ⊔ Ideal.span {a ^ m}) : x ∈ Z := by
  have := LCACCP.iInf_sup_le hlc Z _ (span_pow_antitone a) ((Submodule.mem_iInf _).mpr hx)
  change x ∈ Z ⊔ powInf a at this
  simpa [ha] using this

section NullSeq

variable (y : ℕ → R)

/-- Partial sums `Σ_{i<k} rᵢ yᵢ`. -/
def psum (r : ℕ → R) (k : ℕ) : R := ∑ i ∈ Finset.range k, r i * y i

/-- The finitely generated pieces `Σ_{j<N} yⱼR`. -/
def piece (N : ℕ) : Ideal R := Ideal.span (y '' Set.Iio N)

theorem piece_mono {N N' : ℕ} (h : N ≤ N') : piece y N ≤ piece y N' :=
  Ideal.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

variable {y}

theorem exists_mem_piece {x : R} (hx : x ∈ Ideal.span (Set.range y)) : ∃ N, x ∈ piece y N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i + 1, Ideal.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hz
    exact ⟨max N M, add_mem (piece_mono y (le_max_left _ _) hN)
      (piece_mono y (le_max_right _ _) hM)⟩
  | smul r x _ hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, Ideal.mul_mem_left _ r hN⟩

variable {a : R} (hy : ∀ i, y i ∈ Ideal.span {a ^ i})
include hy

theorem psum_sub_mem (r : ℕ → R) {k K : ℕ} (h : k ≤ K) :
    psum y r K - psum y r k ∈ Ideal.span {a ^ k} := by
  unfold psum
  rw [← Finset.sum_Ico_eq_sub _ h]
  refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ ?_
  exact span_pow_antitone a (Finset.mem_Ico.mp hi).1 (hy i)

theorem exists_sum (hlc : IsLinearlyCompact R R) (r : ℕ → R) :
    ∃ x, ∀ k, x - psum y r k ∈ Ideal.span {a ^ k} := by
  obtain ⟨x, hx⟩ := hlc.system (ι := ℕ) (fun k => Ideal.span {a ^ k}) (psum y r) fun s => by
    refine ⟨psum y r (s.sup id), fun k hk => psum_sub_mem hy r ?_⟩
    exact Finset.le_sup (f := id) hk
  exact ⟨x, hx⟩

/-- Specialized to the `a`-adic filtration: no sequence `yᵢ ∈ aⁱR` has
`yᵢ ∉ Σ_{j<i} yⱼR` for all `i`. -/
theorem false_of_null_seq (hlc : IsLinearlyCompact R R) (ha : powInf a = ⊥)
    (hind : ∀ i, y i ∉ piece y i) : False := by
  classical
  choose σ hσ using exists_sum hy hlc
  -- agreement below `k` gives congruence modulo `aᵏ`
  have agree : ∀ (r r' : ℕ → R) (k : ℕ), (∀ i < k, r i = r' i) →
      σ r - σ r' ∈ Ideal.span {a ^ k} := by
    intro r r' k h
    have hps : psum y r k = psum y r' k :=
      Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
    have := sub_mem (hσ r k) (hσ r' k)
    rw [hps] at this
    simpa using this
  -- the sums lie in `Σ yᵢR`
  have hmem : ∀ r, ∃ N, σ r ∈ piece y N := by
    intro r
    refine exists_mem_piece (mem_of_forall_mem_sup hlc ha _ fun m => ?_)
    have hps : psum y r m ∈ Ideal.span (Set.range y) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have : σ r = psum y r m + (σ r - psum y r m) := by ring
    rw [this]
    exact Submodule.add_mem_sup hps (hσ r m)
  -- bumping one coefficient adds `yᵢ`
  have bump : ∀ (r : ℕ → R) (i : ℕ),
      σ (fun j => r j + if j = i then 1 else 0) = σ r + y i := by
    intro r i
    set r' : ℕ → R := fun j => r j + if j = i then 1 else 0
    have hps : ∀ k, psum y r' k = psum y r k + if i < k then y i else 0 := by
      intro k
      simp only [psum, r', add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_range]
    rw [← sub_eq_zero, ← Submodule.mem_bot R, ← ha, mem_powInf]
    intro k
    have e : σ r' - (σ r + y i) =
        (σ r' - psum y r' k) - (σ r - psum y r k) + ((if i < k then y i else 0) - y i) := by
      rw [hps]; ring
    rw [e]
    refine add_mem (sub_mem (hσ _ k) (hσ _ k)) ?_
    split_ifs with hik
    · simp
    · simpa using span_pow_antitone a (not_lt.mp hik) (hy i)
  -- one diagonal step
  have step : ∀ (f : ℕ → R) (k N : ℕ), ∃ (f' : ℕ → R) (k' : ℕ), k ≤ k' ∧ N + 1 ≤ k' ∧
      (∀ i < k, f' i = f i) ∧ ∀ r : ℕ → R, (∀ i < k', r i = f' i) → σ r ∉ piece y N := by
    intro f k N
    obtain ⟨g, hgf, hg⟩ : ∃ g : ℕ → R, (∀ i < k, g i = f i) ∧ σ g ∉ piece y N := by
      by_cases hf : σ f ∈ piece y N
      · refine ⟨fun j => f j + if j = max k N then 1 else 0, fun i hi => ?_, ?_⟩
        · have : i ≠ max k N := by omega
          simp [this]
        · rw [bump]
          intro h
          refine hind (max k N) (piece_mono y (le_max_right k N) ?_)
          simpa using sub_mem h hf
      · exact ⟨f, fun _ _ => rfl, hf⟩
    have hm : ∃ m, σ g ∉ piece y N ⊔ Ideal.span {a ^ m} := by
      by_contra! h
      exact hg (mem_of_forall_mem_sup hlc ha _ h)
    obtain ⟨m, hm⟩ := hm
    refine ⟨g, max (max k (N + 1)) m, by omega, by omega, hgf, fun r hr hrN => hm ?_⟩
    have hd := span_pow_antitone a (le_max_right (max k (N + 1)) m) (agree r g _ hr)
    have : σ g = σ r - (σ r - σ g) := by ring
    rw [this]
    exact Submodule.sub_mem_sup hrN hd
  choose F K hK hKN hagree hgood using step
  -- the recursion
  let st : ℕ → (ℕ → R) × ℕ := fun n => Nat.rec ((0 : ℕ → R), 0)
    (fun N p => (F p.1 p.2 N, K p.1 p.2 N)) n
  have st_succ : ∀ N, st (N + 1) = (F (st N).1 (st N).2 N, K (st N).1 (st N).2 N) :=
    fun _ => rfl
  have Kmono : ∀ N, (st N).2 ≤ (st (N + 1)).2 := fun N => by rw [st_succ]; exact hK _ _ _
  have KN : ∀ N, N ≤ (st N).2 := by
    intro N
    cases N with
    | zero => exact Nat.zero_le _
    | succ N => rw [st_succ]; exact hKN _ _ _
  have Kle : ∀ N M, N ≤ M → (st N).2 ≤ (st M).2 := by
    intro N M h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (Kmono _)
  have mono_agree : ∀ N N', N ≤ N' → ∀ i < (st N).2, (st N').1 i = (st N).1 i := by
    intro N N' h
    induction h with
    | refl => exact fun _ _ => rfl
    | step h ih =>
      intro i hi
      rename_i M
      have hiM : i < (st M).2 := lt_of_lt_of_le hi (Kle N M h)
      rw [← ih i hi, st_succ]
      exact hagree _ _ _ i hiM
  let r : ℕ → R := fun i => (st (i + 1)).1 i
  have hr : ∀ N, ∀ i < (st N).2, r i = (st N).1 i := by
    intro N i hi
    rcases le_or_gt (i + 1) N with h | h
    · exact (mono_agree (i + 1) N h i (lt_of_lt_of_le (Nat.lt_succ_self i) (KN _))).symm
    · exact mono_agree N (i + 1) (by omega) i hi
  obtain ⟨N, hN⟩ := hmem r
  have := hgood (st N).1 (st N).2 N r (by
    intro i hi
    have h1 := hr (N + 1) i (by rw [st_succ]; exact hi)
    rwa [st_succ] at h1)
  exact this hN

end NullSeq

/-- If `L a = 0`, every ideal `J` has an `n` and a finitely generated `J₀ ≤ J`
with `J ∩ aⁿR ≤ J₀`. -/
theorem exists_fg_inf_le (hlc : IsLinearlyCompact R R) {a : R} (ha : powInf a = ⊥)
    (J : Ideal R) : ∃ n : ℕ, ∃ J₀ : Ideal R, J₀.FG ∧ J₀ ≤ J ∧ J ⊓ Ideal.span {a ^ n} ≤ J₀ := by
  classical
  by_contra! h
  have pick : ∀ (n : ℕ) (s : Finset R), (s : Set R) ⊆ J →
      ∃ y ∈ J ⊓ Ideal.span {a ^ n}, y ∉ Ideal.span (s : Set R) := by
    intro n s hs
    have := h n (Ideal.span s) ⟨s, rfl⟩ (Ideal.span_le.mpr hs)
    exact Set.not_subset.mp this
  choose g hgJ hgn using pick
  let seq : ℕ → {s : Finset R // (s : Set R) ⊆ J} := fun k => Nat.rec ⟨∅, by simp⟩
    (fun n s => ⟨insert (g n s.val s.property) s.val, by
      rw [Finset.coe_insert]
      exact Set.insert_subset ((hgJ n s.val s.property).1) s.property⟩) k
  let y : ℕ → R := fun n => g n (seq n).val (seq n).property
  have hseq : ∀ n, ((seq n).val : Set R) = y '' Set.Iio n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((insert (y n) (seq n).val : Finset R) : Set R) = _
      rw [Finset.coe_insert, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact Or.inr ⟨i, h, rfl⟩
        · exact Or.inl rfl
  refine false_of_null_seq (y := y) (a := a) (fun i => (hgJ i _ _).2) hlc ha fun i hi => ?_
  refine hgn i (seq i).val (seq i).property ?_
  change y i ∈ Ideal.span ((seq i).val : Set R)
  rw [hseq]
  exact hi

/-- If `L a = 0` and `a ∉ P`, then `R_P` is Noetherian. -/
theorem isNoetherianRing_localization (hlc : IsLinearlyCompact R R) {a : R} (ha : powInf a = ⊥)
    (P : Ideal R) [P.IsPrime] (haP : a ∉ P) : IsNoetherianRing (Localization.AtPrime P) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro b
  let f := algebraMap R (Localization.AtPrime P)
  obtain ⟨n, J₀, hfg, hle, hJ⟩ := exists_fg_inf_le hlc ha (b.comap f)
  have hb : b = J₀.map f := by
    refine le_antisymm ?_ ?_
    · have hmc : (b.comap f).map f = b := IsLocalization.map_under P.primeCompl (Localization.AtPrime P) b
      rw [← hmc, Ideal.map_le_iff_le_comap]
      intro j hj
      have hmem : a ^ n * j ∈ J₀ :=
        hJ ⟨Ideal.mul_mem_left _ _ hj, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
      have hu : IsUnit (f (a ^ n)) := IsLocalization.map_units (Localization.AtPrime P)
        (⟨a ^ n, fun h => haP (‹P.IsPrime›.mem_of_pow_mem n h)⟩ : P.primeCompl)
      have := Ideal.mem_map_of_mem f hmem
      rw [map_mul] at this
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp this
    · rw [Ideal.map_le_iff_le_comap]; exact hle
  rw [hb]
  exact hfg.map f

end MaximalRing

end DartLean
