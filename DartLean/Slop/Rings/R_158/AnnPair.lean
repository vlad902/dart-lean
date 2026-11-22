module

public import DartLean.Slop.Rings.R_158.KillMaps
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

namespace DartLean

open MvPolynomial BadRelation

/-! # An Osofsky annihilator pair in a localization of `R_158`

We build a progression-free set `J ⊆ ℤ` with `2 ∈ J`, `0, 1 ∉ J`, such that `J ∪ {0}` and
`J ∪ {1}` are still progression-free, while every other index `i ∉ J ∪ {0, 1}` is the first term of
a progression `i, N, 2N - i` with `N, 2N - i ∈ J` (`R_158.AP.J`).  The set is built greedily:
enumerate `ℤ`, and when the current index `i` is not yet in the finite set built so far, add the
pair `4B, 8B - i` with `B` larger than everything seen; at that scale no new progression can
appear except `i, 4B, 8B - i` itself (`progressionFree_union_pair`).

Inverting the variables `xⱼ`, `j ∈ J`, kills every `xᵢ` with `i ∉ J ∪ {0, 1}` (and `x₀x₁`, since
`x₀x₁x₂ = 0`), and in the localization `L` we get `ann x₀ = (x₁)`, `ann x₁ = (x₀)`,
`(x₀, x₁) ≠ L` (`R_158.AP.ann_x`, `R_158.AP.span_ne_top`).  Hence `weakGlobalDim L = ⊤` and so
`weakGlobalDim R_158 = ⊤`. -/

namespace R_158.AP

/-- Adjoining a far-away pair `4B, 8B - i` to a progression-free set bounded by `B` and avoiding `i`
creates no progression (the only candidate, `i, 4B, 8B - i`, needs `i`). -/
theorem progressionFree_union_pair {S : Set ℤ} (hS : ProgressionFree S) {B i : ℤ}
    (hb : ∀ u ∈ S, |u| < B ∧ u ≠ i) (hi : |i| < B) :
    ProgressionFree (S ∪ {4 * B, 8 * B - i}) := by
  rintro z a ha ⟨h1, h2, h3⟩
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
  rw [abs_lt] at hi
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals first
    | exact hS z a ha ⟨h1, h2, h3⟩
    | (try obtain ⟨hb1, hn1⟩ := hb _ h1); (try obtain ⟨hb2, hn2⟩ := hb _ h2);
      (try obtain ⟨hb3, hn3⟩ := hb _ h3); (try rw [abs_lt] at hb1); (try rw [abs_lt] at hb2);
      (try rw [abs_lt] at hb3); omega

/-- The bound used at each step. -/
def bound (A : Finset ℤ) (i : ℤ) : ℤ := ∑ a ∈ A, |a| + |i| + 2

/-- The enumeration of `ℤ`. -/
def enum (n : ℕ) : ℤ := Equiv.intEquivNat.symm n

/-- The greedy sequence of finite sets. -/
def seqJ : ℕ → Finset ℤ
  | 0 => {2}
  | n + 1 =>
    if enum n ∈ seqJ n ∨ enum n = 0 ∨ enum n = 1 then seqJ n
    else insert (4 * bound (seqJ n) (enum n))
      (insert (8 * bound (seqJ n) (enum n) - enum n) (seqJ n))

theorem seqJ_succ_subset (n : ℕ) : seqJ n ⊆ seqJ (n + 1) := by
  intro u hu
  simp only [seqJ]
  split_ifs
  · exact hu
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)

theorem seqJ_mono : Monotone seqJ := monotone_nat_of_le_succ seqJ_succ_subset

theorem abs_lt_bound {A : Finset ℤ} {u : ℤ} (hu : u ∈ A) (i : ℤ) : |u| < bound A i := by
  have := Finset.single_le_sum (f := fun a => |a|) (fun a _ => abs_nonneg a) hu
  have := abs_nonneg i
  simp only [bound]
  omega

theorem abs_lt_bound' (A : Finset ℤ) (i : ℤ) : |i| < bound A i := by
  have := Finset.sum_nonneg (s := A) (f := fun a => |a|) (fun a _ => abs_nonneg a)
  simp only [bound]
  omega

theorem two_le_bound (A : Finset ℤ) (i : ℤ) : 2 ≤ bound A i := by
  have := Finset.sum_nonneg (s := A) (f := fun a => |a|) (fun a _ => abs_nonneg a)
  have := abs_nonneg i
  simp only [bound]
  omega

/-- The invariant of the construction. -/
theorem seqJ_spec (n : ℕ) : 0 ∉ seqJ n ∧ 1 ∉ seqJ n ∧
    ∀ c : ℤ, (c = 0 ∨ c = 1) → ProgressionFree (insert c (seqJ n : Set ℤ)) := by
  induction n with
  | zero =>
    refine ⟨by simp [seqJ], by simp [seqJ], fun c hc => ?_⟩
    rintro z a ha ⟨h1, h2, h3⟩
    simp only [seqJ, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    omega
  | succ n ih =>
    obtain ⟨h0, h1, hpf⟩ := ih
    simp only [seqJ]
    split_ifs with hif
    · exact ⟨h0, h1, hpf⟩
    · push Not at hif
      obtain ⟨hin, hi0, hi1⟩ := hif
      have hB := two_le_bound (seqJ n) (enum n)
      have hiB := abs_lt_bound' (seqJ n) (enum n)
      rw [abs_lt] at hiB
      refine ⟨?_, ?_, fun c hc => ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨by omega, by omega, h0⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨by omega, by omega, h1⟩
      · have := progressionFree_union_pair (hpf c hc)
          (B := bound (seqJ n) (enum n)) (i := enum n) ?_ (abs_lt_bound' _ _)
        · refine ProgressionFree.mono ?_ this
          intro u hu
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu
          simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff]
          tauto
        · intro u hu
          simp only [Set.mem_insert_iff, Finset.mem_coe] at hu
          rcases hu with rfl | hu
          · refine ⟨?_, ?_⟩
            · rw [abs_lt]; omega
            · omega
          · exact ⟨abs_lt_bound hu _, fun h => hin (h ▸ hu)⟩

/-- The progression-free set `J`. -/
def J : Set ℤ := ⋃ n, (seqJ n : Set ℤ)

theorem two_mem_J : (2 : ℤ) ∈ J := Set.mem_iUnion.mpr ⟨0, by simp [seqJ]⟩

theorem zero_notMem_J : (0 : ℤ) ∉ J := by
  simp only [J, Set.mem_iUnion, Finset.mem_coe, not_exists]
  exact fun n => (seqJ_spec n).1

theorem one_notMem_J : (1 : ℤ) ∉ J := by
  simp only [J, Set.mem_iUnion, Finset.mem_coe, not_exists]
  exact fun n => (seqJ_spec n).2.1

theorem progressionFree_insert_J {c : ℤ} (hc : c = 0 ∨ c = 1) :
    ProgressionFree (insert c J) := by
  have key : ∀ u ∈ insert c J, ∃ n, ∀ m, n ≤ m → u ∈ insert c (seqJ m : Set ℤ) := by
    intro u hu
    rcases hu with rfl | hu
    · exact ⟨0, fun m _ => Set.mem_insert _ _⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
      exact ⟨n, fun m hm => Set.mem_insert_of_mem _ (seqJ_mono hm hn)⟩
  rintro z a ha ⟨h1, h2, h3⟩
  obtain ⟨n1, k1⟩ := key _ h1
  obtain ⟨n2, k2⟩ := key _ h2
  obtain ⟨n3, k3⟩ := key _ h3
  exact (seqJ_spec (n1 + n2 + n3)).2.2 c hc z a ha
    ⟨k1 _ (by omega), k2 _ (by omega), k3 _ (by omega)⟩

theorem progressionFree_J : ProgressionFree J :=
  ProgressionFree.mono (Set.subset_insert 0 J) (progressionFree_insert_J (Or.inl rfl))

/-- Every index outside `J ∪ {0, 1}` starts a progression whose other two terms lie in `J`. -/
theorem exists_kill {i : ℤ} (hi : i ∉ J) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    ∃ N, N ∈ J ∧ 2 * N - i ∈ J ∧ i < N := by
  set n := Equiv.intEquivNat i
  have he : enum n = i := by simp [enum, n]
  have hin : i ∉ seqJ n := fun h => hi (Set.mem_iUnion.mpr ⟨n, h⟩)
  have hstep : seqJ (n + 1) = insert (4 * bound (seqJ n) i)
      (insert (8 * bound (seqJ n) i - i) (seqJ n)) := by
    simp only [seqJ, he]
    rw [ite_eq_right_iff.mpr (by tauto)]
  have hiB := abs_lt_bound' (seqJ n) i
  rw [abs_lt] at hiB
  refine ⟨4 * bound (seqJ n) i, Set.mem_iUnion.mpr ⟨n + 1, ?_⟩,
    Set.mem_iUnion.mpr ⟨n + 1, ?_⟩, by omega⟩
  · rw [hstep]; simp
  · rw [hstep]
    have : 2 * (4 * bound (seqJ n) i) - i = 8 * bound (seqJ n) i - i := by ring
    rw [this]; simp

/-! ### The localization -/

/-- The multiplicative set generated by the variables `xⱼ`, `j ∈ J`. -/
noncomputable def M : Submonoid R_158 := Submonoid.closure (x '' J)

/-- The localization `R_158[xⱼ⁻¹ : j ∈ J]`. -/
abbrev L := Localization M

theorem x_mem_M {j : ℤ} (hj : j ∈ J) : x j ∈ M :=
  Submonoid.subset_closure ⟨j, hj, rfl⟩

theorem x_mul_x_mul_x (z N : ℤ) (h : z < N) : x z * x N * x (2 * N - z) = 0 := by
  have := R_158Ideal_gen z (N - z) (by omega)
  rw [show z + (N - z) = N by ring, show z + 2 * (N - z) = 2 * N - z by ring] at this
  rw [x, x, x, ← map_mul, ← map_mul, mk, Ideal.Quotient.eq_zero_iff_mem]
  exact this

theorem algebraMap_x_eq_zero {i : ℤ} (hi : i ∉ J) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    algebraMap R_158 L (x i) = 0 := by
  obtain ⟨N, hN, hN', hlt⟩ := exists_kill hi hi0 hi1
  have hu := IsLocalization.map_units L
    (⟨x N * x (2 * N - i), M.mul_mem (x_mem_M hN) (x_mem_M hN')⟩ : M)
  have h := congrArg (algebraMap R_158 L) (x_mul_x_mul_x i N hlt)
  rw [mul_assoc, map_mul, map_zero] at h
  exact (hu.mul_left_eq_zero).mp h

theorem algebraMap_x_one_mul_x_zero : algebraMap R_158 L (x 1 * x 0) = 0 := by
  have hu := IsLocalization.map_units L (⟨x 2, x_mem_M two_mem_J⟩ : M)
  have h := congrArg (algebraMap R_158 L) x_zero_mul_x_one_mul_x_two
  rw [← mul_assoc, map_mul, map_zero] at h
  rw [mul_comm]
  exact (hu.mul_left_eq_zero).mp h

/-- Every element of `M` survives `piS T` for `T ⊇ J`. -/
theorem piS_ne_zero_of_mem_M {T : Set ℤ} (hT : ProgressionFree T) (hJT : J ⊆ T) {m : R_158}
    (hm : m ∈ M) : piS T hT m ≠ 0 := by
  have : M ≤ (nonZeroDivisors (MvPolynomial ℤ ℚ)).comap (piS T hT) := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, Submonoid.mem_comap, piS_x_of_mem hT (hJT hj)]
    exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero j)
  exact nonZeroDivisors.ne_zero (this hm)

/-- `r - mk (piS T r)` lies in the ideal generated by the variables outside `T`. -/
theorem sub_mk_piS_mem {T : Set ℤ} (hT : ProgressionFree T) (r : R_158) :
    r - mk (piS T hT r) ∈ Ideal.span (x '' Tᶜ) := by
  classical
  obtain ⟨F, rfl⟩ := mk_surjective r
  rw [piS_mk]
  set K : Ideal (MvPolynomial ℤ ℚ) := Ideal.span (X '' Tᶜ)
  have hcomp : (Ideal.Quotient.mkₐ ℚ K).comp (killOutside T) = Ideal.Quotient.mkₐ ℚ K := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, killOutside, aeval_X]
    split_ifs with hi
    · rfl
    · rw [map_zero, eq_comm, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
  have hK : F - killOutside T F ∈ K := by
    rw [← Ideal.Quotient.eq]
    have := congrArg (fun φ : MvPolynomial ℤ ℚ →ₐ[ℚ] _ => φ F) hcomp
    simpa [Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have := Ideal.mem_map_of_mem mk hK
  rw [Ideal.map_span, ← Set.image_comp] at this
  rw [← map_sub]
  exact this

/-- **The annihilator computation**, uniformly for `(c, d) = (0, 1)` and `(1, 0)`. -/
theorem ann_x {c d : ℤ} (hc : c = 0 ∨ c = 1) (hd : d = 1 - c) :
    ann (algebraMap R_158 L (x c)) = Ideal.span {algebraMap R_158 L (x d)} := by
  have hT := progressionFree_insert_J hc
  ext y
  rw [mem_ann]
  constructor
  · intro hy
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only at hy ⊢
    have hspec := IsLocalization.mk'_spec L f s
    have hfx : algebraMap R_158 L (f * x c) = 0 := by
      rw [map_mul, ← hspec, mul_right_comm, hy, zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M L _).mp hfx
    have hpf : piS (insert c J) hT f = 0 := by
      have h1 := congrArg (piS (insert c J) hT) hm
      rw [map_mul, map_mul, map_zero, piS_x_of_mem hT (Set.mem_insert _ _)] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (piS_ne_zero_of_mem_M hT (Set.subset_insert _ _) m.property)
      · exact (mul_eq_zero.mp h).resolve_right (X_ne_zero c)
    have hmem := sub_mk_piS_mem hT f
    rw [hpf, map_zero, sub_zero] at hmem
    have hmap : algebraMap R_158 L f ∈ Ideal.span {algebraMap R_158 L (x d)} := by
      have := Ideal.mem_map_of_mem (algebraMap R_158 L) hmem
      rw [Ideal.map_span] at this
      refine (Ideal.span_le.mpr ?_) this
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hi
      by_cases hid : i = d
      · subst hid; exact Ideal.subset_span rfl
      · rw [SetLike.mem_coe, algebraMap_x_eq_zero hi.2] <;> first | exact Ideal.zero_mem _ | omega
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ hmap
  · intro hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [mul_assoc, ← map_mul]
    rcases hc with rfl | rfl <;> subst hd
    · rw [show (1 : ℤ) - 0 = 1 by norm_num, algebraMap_x_one_mul_x_zero, mul_zero]
    · rw [show (1 : ℤ) - 1 = 0 by norm_num, mul_comm (x 0), algebraMap_x_one_mul_x_zero, mul_zero]

/-- `(x₀, x₁)` is a proper ideal of `L`: map to the fraction field of `ℚ[xᵢ]` via `piS J`. -/
theorem span_ne_top : Ideal.span {algebraMap R_158 L (x 0)} ⊔
    Ideal.span {algebraMap R_158 L (x 1)} ≠ ⊤ := by
  let ψ : R_158 →+* FractionRing (MvPolynomial ℤ ℚ) :=
    (algebraMap (MvPolynomial ℤ ℚ) _).comp (piS J progressionFree_J)
  have hψ : ∀ m : M, IsUnit (ψ m) := fun m => by
    refine IsUnit.mk0 _ ?_
    simp only [ψ, RingHom.comp_apply, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact piS_ne_zero_of_mem_M progressionFree_J subset_rfl m.property
  let φ : L →+* FractionRing (MvPolynomial ℤ ℚ) := IsLocalization.lift hψ
  intro htop
  have hle : Ideal.span {algebraMap R_158 L (x 0)} ⊔ Ideal.span {algebraMap R_158 L (x 1)} ≤
      RingHom.ker φ := by
    refine sup_le ?_ ?_ <;> rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, IsLocalization.lift_eq]
    · simp [ψ, piS_x_of_notMem progressionFree_J zero_notMem_J]
    · simp [ψ, piS_x_of_notMem progressionFree_J one_notMem_J]
  rw [htop, top_le_iff] at hle
  exact one_ne_zero (map_one φ ▸ (RingHom.mem_ker.mp (hle ▸ Submodule.mem_top : (1 : L) ∈ RingHom.ker φ)))

theorem weakGlobalDim_L : weakGlobalDim L = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair (ann_x (Or.inl rfl) rfl)
    (ann_x (Or.inr rfl) rfl) span_ne_top

end R_158.AP

end DartLean
