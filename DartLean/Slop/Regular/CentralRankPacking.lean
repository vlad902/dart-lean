module

public import DartLean.Slop.Regular.AmbientCornerRank
public import Mathlib.Algebra.Algebra.Basic
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Regular.SeparatedRankCuts
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # Rank packing in corners

Scalar-pencil estimates bound rank losses in a finite matrix-unit decomposition.
A finite family of rank tests then transfers separated sets to a corner.
-/

/-! ## Rank bounds for distinct eigenspaces

Interpolation polynomials replace idempotents with disjoint eigenspace images by orthogonal
idempotents of the same ranks. -/

@[expose] public section

namespace DartLean.PseudoRankFunction

variable {R : Type*} [Ring R] (N : PseudoRankFunction R)

theorem rank_sum_orthogonal {ι : Type*} (s : Finset ι) (e : ι → R)
    (he : ∀ i ∈ s, IsIdempotentElem (e i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) :
    IsIdempotentElem (∑ i ∈ s, e i) ∧ N (∑ i ∈ s, e i) = ∑ i ∈ s, N (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsIdempotentElem.zero]
  | insert i s hi ih =>
    have hmem {j : ι} : j ∈ s → j ∈ insert i s := fun hj => Finset.mem_insert_of_mem hj
    have himem : i ∈ insert i s := Finset.mem_insert_self i s
    obtain ⟨hs, hsum⟩ := ih (fun j hj => he j (hmem hj))
      (fun j hj k hk hjk => ho j (hmem hj) k (hmem hk) hjk)
    have h₁ : e i * (∑ j ∈ s, e j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (fun j hj => ho i himem j (hmem hj) (fun h => hi (h ▸ hj)))
    have h₂ : (∑ j ∈ s, e j) * e i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero (fun j hj => ho j (hmem hj) i himem (fun h => hi (h ▸ hj)))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨?_, by rw [N.add_of_orthogonal (he i himem) hs h₁ h₂, hsum]⟩
    change (e i + ∑ j ∈ s, e j) * (e i + ∑ j ∈ s, e j) = e i + ∑ j ∈ s, e j
    rw [mul_add, add_mul, add_mul, (he i himem).eq, hs.eq, h₁, h₂, zero_add, add_zero]

variable {K : Type*} [Field K] [Algebra K R]

/-- Images in distinct eigenspaces have total rank at most one. -/
theorem sum_rank_of_eigenIdempotents_le_one {ι : Type*} [Fintype ι] (μ : ι → K)
    (hμ : Function.Injective μ) (T : R) (e : ι → R)
    (he : ∀ i, IsIdempotentElem (e i)) (hT : ∀ i, T * e i = μ i • e i) :
    ∑ i, N (e i) ≤ 1 := by
  classical
  let factor (i j : ι) : R := (μ i - μ j)⁻¹ • (T - algebraMap K R (μ j))
  have hfactor (i j k : ι) :
      factor i j * e k = ((μ i - μ j)⁻¹ * (μ k - μ j)) • e k := by
    change ((μ i - μ j)⁻¹ • (T - algebraMap K R (μ j))) * e k = _
    rw [smul_mul_assoc, sub_mul, hT, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ← sub_smul, smul_smul]
  let L (i : ι) : List ι := (Finset.univ.erase i).toList
  let P (i : ι) : R := ((L i).map (factor i)).prod
  have hp₁ (i : ι) : P i * e i = e i := by
    have hmain (l : List ι) (hl : i ∉ l) : (l.map (factor i)).prod * e i = e i := by
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc, ih (fun h => hl (List.mem_cons_of_mem _ h)),
          hfactor, inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => hl (by simp [hμ h]))), one_smul]
    exact hmain (L i) (by simp [L])
  have hp₀ (i j : ι) (hij : i ≠ j) : P i * e j = 0 := by
    have hmain (l : List ι) (hl : j ∈ l) : (l.map (factor i)).prod * e j = 0 := by
      induction l with
      | nil => simp at hl
      | cons k l ih =>
        rw [List.map_cons, List.prod_cons]
        by_cases hj : j ∈ l
        · rw [mul_assoc, ih hj, mul_zero]
        · obtain rfl : j = k := (List.mem_cons.mp hl).resolve_right hj
          have htail (u : List ι) : ∃ t : K, (u.map (factor i)).prod * e j = t • e j := by
            induction u with
            | nil => exact ⟨1, by simp⟩
            | cons q u ihu =>
              obtain ⟨t, ht⟩ := ihu
              refine ⟨t * ((μ i - μ q)⁻¹ * (μ j - μ q)), ?_⟩
              rw [List.map_cons, List.prod_cons, mul_assoc, ht, mul_smul_comm, hfactor, smul_smul]
          obtain ⟨t, ht⟩ := htail l
          rw [mul_assoc, ht, mul_smul_comm, hfactor, sub_self, mul_zero, zero_smul, smul_zero]
    exact hmain (L i) (by simp [L, hij.symm])
  let d (i : ι) : R := e i * P i
  have hde (i : ι) : d i * e i = e i := by dsimp [d]; rw [mul_assoc, hp₁, (he i).eq]
  have hed (i : ι) : e i * d i = d i := by dsimp [d]; rw [← mul_assoc, (he i).eq]
  have hd (i : ι) : IsIdempotentElem (d i) := by
    change d i * (e i * P i) = e i * P i
    rw [← mul_assoc, hde]
  have ho (i j : ι) (hij : i ≠ j) : d i * d j = 0 := by
    dsimp [d]
    rw [show e i * P i * (e j * P j) = e i * (P i * e j) * P j by noncomm_ring,
      hp₀ i j hij, mul_zero, zero_mul]
  have hr (i : ι) : N (e i) = N (d i) := le_antisymm
    (hde i ▸ N.mul_le_left (d i) (e i)) (hed i ▸ N.mul_le_left (e i) (d i))
  simp_rw [hr]
  rw [← (N.rank_sum_orthogonal Finset.univ d (fun i _ => hd i) (fun i _ j _ => ho i j)).2]
  simpa only [one_mul, N.map_one] using N.mul_le_left 1 (∑ i, d i)

/-- Among distinct nonzero central scalar tests, one pencil loses at most the reciprocal of
the number of tests in rank. -/
theorem exists_pencil_rank_ge (hreg : IsVonNeumannRegular R) {ι : Type*}
    [Fintype ι] [Nonempty ι] (t : ι → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0)
    (x y : R) :
    ∃ i, N x - 1 / (Fintype.card ι : ℝ) ≤ N (x + t i • y) := by
  classical
  obtain ⟨z, hz⟩ := hreg x
  let p := z * x
  have hp : IsIdempotentElem p := by
    change z * x * (z * x) = z * x
    rw [show z * x * (z * x) = z * (x * z * x) by noncomm_ring, hz.symm]
  have hpx : x * p = x := by dsimp [p]; rwa [← mul_assoc, eq_comm]
  have hpr : N p = N x := N.rank_eq_of_left_factors hpx rfl
  let q (i : ι) := (x + t i • y) * p
  have hqp (i : ι) : q i * p = q i := by dsimp [q]; rw [mul_assoc, hp.eq]
  have hex (i : ι) := exists_innerInverse_supported hreg hp IsIdempotentElem.one (one_mul (q i)) (hqp i)
  choose u hpu _ hu using hex
  let e (i : ι) := p - u i * q i
  have he (i : ι) := N.rank_kernel_idempotent hp (hqp i) (hpu i) (hu i)
  have heq (i : ι) : (x + t i • y) * e i = 0 := by
    have hpe : p * e i = e i := (he i).2.1
    rw [← hpe, ← mul_assoc]
    exact (he i).2.2.2.1
  let μ (i : ι) := -(t i)⁻¹
  have hμ : Function.Injective μ := fun _ _ h => ht (inv_injective (neg_injective h))
  have hTe (i : ι) : (z * y) * e i = μ i • e i := by
    have hh := congrArg (z * ·) (heq i)
    simp only [mul_add, mul_zero, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc] at hh
    change p * e i + t i • ((z * y) * e i) = 0 at hh
    have hpe : p * e i = e i := (he i).2.1
    rw [hpe, add_comm, add_eq_zero_iff_eq_neg] at hh
    calc
      (z * y) * e i = (t i)⁻¹ • (t i • ((z * y) * e i)) := by
        rw [smul_smul, inv_mul_cancel₀ (ht₀ i), one_smul]
      _ = μ i • e i := by rw [hh, smul_neg, neg_smul]
  have hsum := N.sum_rank_of_eigenIdempotents_le_one μ hμ (z * y) e
    (fun i => (he i).1) hTe
  let n : ℝ := Fintype.card ι
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast Fintype.card_ne_zero
  have hsmall : ∃ i, N (e i) ≤ 1/n := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, show (↑(Fintype.card ι) : ℝ) = n from rfl,
      mul_div_cancel₀ _ hn] at hlt
    exact hsum.not_gt hlt
  obtain ⟨i, hi⟩ := hsmall
  have hri : N (e i) = N p - N (q i) := (he i).2.2.2.2
  rw [hpr] at hri
  exact ⟨i, (show N x - 1/n ≤ N (q i) by linarith).trans (N.mul_le_left _ _)⟩

/-- The central scalar tests control the rank of the part of an entry that maps from
the kernel of the current approximation outside its image. -/
theorem rank_residual_le_of_pencil_tests (hreg : IsVonNeumannRegular R) {ι : Type*}
    [Fintype ι] [Nonempty ι] (t : ι → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0)
    {a b z : R} (ha : a * z * a = a) {δ : ℝ} (hb : ∀ i, N (a + t i • b) ≤ N a + δ) :
    N ((1 - a * z) * b * (1 - z * a)) ≤ δ + 1 / (Fintype.card ι : ℝ) := by
  let p := a * z
  let k := 1 - z * a
  let w := b * k
  obtain ⟨u, hu⟩ := hreg w
  let q := w * u
  have hp : IsIdempotentElem p := by
    change a * z * (a * z) = a * z
    rw [← mul_assoc, ha]
  have hq : IsIdempotentElem q := by
    change w * u * (w * u) = w * u
    rw [← mul_assoc, ← hu]
  have hw : q * w = w := hu.symm
  have hqu : N q = N w :=
    le_antisymm (N.mul_le_left w u) (hw ▸ N.mul_le_left q w)
  have hpa : p * a = a := ha
  have hpr : N p = N a :=
    le_antisymm (N.mul_le_left a z) (hpa ▸ N.mul_le_left p a)
  have hwq : N ((1 - p) * q) = N ((1 - p) * w) := by
    have hh : (1 - p) * q * w = (1 - p) * w := by rw [mul_assoc, hw]
    have hh' : (1 - p) * w * u = (1 - p) * q := mul_assoc _ _ _
    exact le_antisymm (hh' ▸ N.mul_le_left _ _) (hh ▸ N.mul_le_left _ _)
  have haq : N ((1 - q) * p) = N ((1 - q) * a) := by
    have hh : (1 - q) * p * a = (1 - q) * a := by rw [mul_assoc, hpa]
    have hh' : (1 - q) * a * z = (1 - q) * p := mul_assoc _ _ _
    exact le_antisymm (hh' ▸ N.mul_le_left _ _) (hh ▸ N.mul_le_left _ _)
  have hswap := N.rank_mask_swap hreg hp hq
  rw [hpr, hqu, hwq, haq] at hswap
  obtain ⟨i, hi⟩ := N.exists_pencil_rank_ge hreg t ht ht₀ ((1 - q) * a) ((1 - q) * b)
  rw [← mul_smul_comm, ← mul_add] at hi
  let x := a + t i • b
  have hak : a * k = 0 := by dsimp [k]; rw [mul_sub, mul_one, ← mul_assoc, ha, sub_self]
  have hxk : x * k = t i • w := by dsimp [x, w]; rw [add_mul, hak, smul_mul_assoc, zero_add]
  have hqxk : ((1 - q) * x) * k = 0 := by
    rw [mul_assoc, hxk, mul_smul_comm, sub_mul, one_mul, hw, sub_self, smul_zero]
  let m := (1 - q) * x
  obtain ⟨v, hv⟩ := hreg m
  have hker : (1 - v * m) * k = k := by
    rw [sub_mul, one_mul, mul_assoc]
    change k - v * (((1 - q) * x) * k) = k
    rw [hqxk, mul_zero, sub_zero]
  have hsplit := N.rank_postcomp_add_kernel hreg IsIdempotentElem.one (mul_one x) (one_mul v) hv.symm
  have hkeep : N (x * k) ≤ N (x * (1 - v * m)) := by
    have hh : x * (1 - v * m) * k = x * k := by rw [mul_assoc, hker]
    exact hh ▸ N.mul_le_left (x * (1 - v * m)) k
  have hxr : N (x * k) = N w := by
    rw [hxk]
    have hh : (t i)⁻¹ • (t i • w) = w := by rw [smul_smul, inv_mul_cancel₀ (ht₀ i), one_smul]
    exact le_antisymm (by rw [Algebra.smul_def]; exact N.mul_le_right _ _)
      (by nth_rw 1 [← hh]; rw [Algebra.smul_def]; exact N.mul_le_right _ _)
  rw [hxr] at hkeep
  have hub := hb i
  change N x ≤ N a + δ at hub
  change N x = N m + N (x * (1 - v * m)) at hsplit
  change N ((1 - q) * a) - 1 / (Fintype.card ι : ℝ) ≤ N m at hi
  rw [mul_assoc]
  change N ((1 - p) * w) ≤ _
  linarith

end DartLean.PseudoRankFunction

end

/-! ## Rank estimates through a finite matrix-unit decomposition -/

@[expose] public section

namespace DartLean.PseudoRankFunction

universe u

variable {R : Type u} [Ring R] (N : PseudoRankFunction R)

noncomputable def corner {h : R} (hh : IsIdempotentElem h) (hN : 0 < N h) :
    PseudoRankFunction hh.Corner where
  toFun x := N x.val / N h
  nonneg' x := div_nonneg (N.nonneg _) hN.le
  map_one' := div_self hN.ne'
  mul_le_left' x y := div_le_div_of_nonneg_right (N.mul_le_left x.val y.val) hN.le
  mul_le_right' x y := div_le_div_of_nonneg_right (N.mul_le_right x.val y.val) hN.le
  add_of_orthogonal' hx hy hxy hyx := by
    change N (_ + _) / N h = _ / N h + _ / N h
    rw [N.add_of_orthogonal (congrArg Subtype.val hx.eq) (congrArg Subtype.val hy.eq)
      (congrArg Subtype.val hxy) (congrArg Subtype.val hyx), add_div]
  add_le' x y := by
    change N (x.val + y.val) / N h ≤ N x.val / N h + N y.val / N h
    rw [← add_div]
    exact div_le_div_of_nonneg_right (N.add_le _ _) hN.le

@[simp] theorem corner_apply {h : R} (hh : IsIdempotentElem h) (hN : 0 < N h) (x : hh.Corner) :
    N.corner hh hN x = N x.val / N h := rfl

theorem rank_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.add_le _ _).trans (add_le_add_right ih _)

/-- Estimate the rank of a matrix from the ranks of the parts discarded by two diagonal
cuts and from the ranks of the remaining entries. -/
theorem rank_le_matrix_cuts {ι : Type*} [Fintype ι] {h p k : R} (a b : ι → R)
    (hah : ∀ i, a i * h = a i) (hunit : ∑ i, a i * b i = 1) (X : R) :
    N X ≤ (Fintype.card ι : ℝ) * N (h - k) + (Fintype.card ι : ℝ) * N p +
      ∑ i, ∑ j, N ((h - p) * b i * X * a j * k) := by
  classical
  let diag (y : R) := ∑ i, a i * y * b i
  have hadd (x y : R) : diag (x + y) = diag x + diag y := by
    simp only [diag, mul_add, add_mul, Finset.sum_add_distrib]
  have hdiag : diag h = 1 := by simpa only [diag, hah] using hunit
  have hdecomp (x : R) : diag (h - x) + diag x = 1 := by rw [← hadd, sub_add_cancel, hdiag]
  have hNdiag (x : R) : N (diag x) ≤ (Fintype.card ι : ℝ) * N x := by
    refine (N.rank_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => (N.mul_le_left _ _).trans (N.mul_le_right _ _))
  have hres : N (diag (h - p) * X * diag k) ≤ ∑ i, ∑ j, N ((h - p) * b i * X * a j * k) := by
    have hh : diag (h - p) * X * diag k =
        ∑ i, ∑ j, a i * ((h - p) * b i * X * a j * k) * b j := by
      unfold diag
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by noncomm_ring
    rw [hh]
    refine (N.rank_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    exact (N.rank_sum_le _ _).trans (Finset.sum_le_sum (fun j _ =>
      (N.mul_le_left _ _).trans (N.mul_le_right _ _)))
  calc
    N X = N (X * diag (h - k) + (diag p * X * diag k + diag (h - p) * X * diag k)) := by
      rw [← add_mul, ← add_mul, add_comm (diag p), hdecomp, one_mul, ← mul_add, hdecomp, mul_one]
    _ ≤ N (X * diag (h - k)) + (N (diag p * X * diag k) + N (diag (h - p) * X * diag k)) :=
      (N.add_le _ _).trans (add_le_add_right (N.add_le _ _) _)
    _ ≤ _ := by
      have h₁ := (N.mul_le_right X (diag (h - k))).trans (hNdiag (h - k))
      have h₂ := ((N.mul_le_left (diag p * X) (diag k)).trans (N.mul_le_left (diag p) X)).trans
        (hNdiag p)
      linarith

/-- A separated subset can be extended to a separated cover at the same scale. -/
theorem exists_separated_cover (X P : Set R) {r : ℝ} (hr : 0 < r)
    (hPX : P ⊆ X) (hP : P.Pairwise (fun x y => r ≤ N (x - y))) :
    ∃ Q : Set R, P ⊆ Q ∧ Q ⊆ X ∧ Q.Pairwise (fun x y => r ≤ N (x - y)) ∧
      ∀ x ∈ X, ∃ y ∈ Q, N (x - y) < r := by
  classical
  let S := {Q : Set R | Q ⊆ X ∧ Q.Pairwise (fun x y => r ≤ N (x - y))}
  have hchain (c : Set (Set R)) (hc : c ⊆ S) (hch : IsChain (· ⊆ ·) c) (_ : c.Nonempty) :
      ∃ U ∈ S, ∀ T ∈ c, T ⊆ U := by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro x ⟨s, hs, hxs⟩
      exact (hc hs).1 hxs
    · rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
      rcases hch.total hs ht with hst | hts
      · exact (hc ht).2 (hst hxs) hyt hxy
      · exact (hc hs).2 hxs (hts hyt) hxy
  obtain ⟨Q, hPQ, hmax⟩ := zorn_subset_nonempty S hchain P ⟨hPX, hP⟩
  have hQ : Q ⊆ X ∧ Q.Pairwise (fun x y => r ≤ N (x - y)) := hmax.prop
  refine ⟨Q, hPQ, hQ.1, hQ.2, fun x hx => ?_⟩
  by_contra! h
  have hxQ : x ∉ Q := fun hmem => hr.not_ge (by simpa using h x hmem)
  have hI : insert x Q ∈ S := by
    refine ⟨Set.insert_subset hx hQ.1, ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with hae | haQ
    · rcases Set.mem_insert_iff.mp hb with hbe | hbQ
      · exact (hab (hae.trans hbe.symm)).elim
      · simpa only [hae] using h b hbQ
    · rcases Set.mem_insert_iff.mp hb with hbe | hbQ
      · rw [hbe, N.sub_comm]
        exact h a haQ
      · exact hQ.2 haQ hbQ hab
  exact hxQ (hmax.2 hI (Set.subset_insert x Q) (Set.mem_insert x Q))

open Cardinal in
/-- Finitely many additive tests detecting distances transfer an infinite packing to their
target, also at a singular packing cardinal. -/
theorem exists_packing_of_finite_tests {S : Type u} [Ring S] (M : PseudoRankFunction S)
    {ι : Type u} [Finite ι] (f : ι → R →+ S) (E : Set R) {r s : ℝ} (hs : 0 < s)
    (hE : E.Pairwise (fun x y => r ≤ N (x - y))) (hcard : ℵ₀ ≤ #E)
    (hdetect : ∀ x, r ≤ N x → ∃ i, 2 * s ≤ M (f i x)) :
    ∃ Q : Set S, Q.Pairwise (fun x y => s ≤ M (x - y)) ∧ #Q = #E := by
  classical
  let := Fintype.ofFinite ι
  have hc (i : ι) := M.exists_separated_cover (f i '' E) ∅ hs (Set.empty_subset _) (by simp)
  choose Q _ hQsub hQsep hQcover using hc
  suffices hh : ∃ i, #E ≤ #(Q i) by
    obtain ⟨i, hi⟩ := hh
    refine ⟨Q i, hQsep i, le_antisymm ?_ hi⟩
    exact (Cardinal.mk_le_mk_of_subset (hQsub i)).trans Cardinal.mk_image_le
  by_contra! hsizes
  have hx (x : E) (i : ι) : ∃ y : Q i, M (f i x - y) < s := by
    obtain ⟨y, hy, hxy⟩ := hQcover i (f i x) ⟨x, x.property, rfl⟩
    exact ⟨⟨y, hy⟩, hxy⟩
  choose g hg using hx
  have hginj : Function.Injective g := by
    intro x y heq
    by_contra hne
    obtain ⟨i, hi⟩ := hdetect ((x : R) - y) (hE x.property y.property
      (fun h => hne (Subtype.ext h)))
    rw [map_sub] at hi
    have hxy := M.sub_le_sub (f i x) (g x i) (f i y)
    rw [M.sub_comm (g x i), congrFun heq i] at hxy
    have hxi := hg x i
    rw [congrFun heq i] at hxi
    linarith [hg y i]
  let κ := Finset.univ.sup (fun i => #(Q i))
  have hκ : κ < #E := (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr
    (aleph0_pos.trans_le hcard).ne')).mpr (fun i _ => hsizes i)
  have hemb (i : ι) : Nonempty (Q i ↪ κ.out) := (Cardinal.le_def _ _).mp
    (by rw [Cardinal.mk_out]; exact Finset.le_sup (f := fun i => #(Q i)) (Finset.mem_univ i))
  let G (x : E) (i : ι) := (hemb i).some (g x i)
  have hG : Function.Injective G := fun _ _ h => hginj (funext fun i =>
    (hemb i).some.injective (congrFun h i))
  have hle := Cardinal.mk_le_of_injective hG
  rw [Cardinal.mk_arrow, Cardinal.mk_out, Cardinal.mk_fintype (α := ι), Cardinal.lift_natCast,
    Cardinal.lift_id] at hle
  apply hκ.not_ge
  rcases le_or_gt ℵ₀ κ with h | h
  · exact hle.trans (Cardinal.power_nat_le h)
  · exact False.elim ((Cardinal.power_lt_aleph0 h Cardinal.natCast_lt_aleph0).not_ge (hcard.trans hle))

open Cardinal in
/-- Central scalar tests transfer a packing to the base corner of a finite matrix-unit
decomposition, losing at most a factor of eight in the normalized separation. -/
theorem exists_packing_in_matrix_base {h : R} (hh : IsIdempotentElem h) (hN : 0 < N h)
    (hreg : IsVonNeumannRegular R) {K : Type*} [Field K] [CharZero K] [Algebra K hh.Corner]
    {m : ℕ} (a b : Fin m → R) (hah : ∀ i, a i * h = a i) (hhb : ∀ i, h * b i = b i)
    (hunit : ∑ i, a i * b i = 1) (hm : (m : ℝ) * N h = 1)
    (E : Set R) {r : ℝ} (hr : 0 < r)
    (hE : E.Pairwise (fun x y => r ≤ N (x - y))) (hcard : ℵ₀ ≤ #E) :
    ∃ Q : Set hh.Corner, Q.Pairwise (fun x y => r / 8 ≤ N.corner hh hN (x - y)) ∧ #Q = #E := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * m / r : ℝ)
  have hL' := (div_lt_iff₀ hr).mp hL
  have hL₀ : 0 < L := by
    by_contra! h
    have hz : L = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.cast_zero, zero_mul] at hL'
    exact (by positivity : 0 ≤ (4 : ℝ) * m).not_gt hL'
  have : Nonempty (Fin L) := ⟨⟨0, hL₀⟩⟩
  let t (i : Fin L) : K := (i.val + 1 : ℕ)
  have ht : Function.Injective t := fun i j h => Fin.ext (by
    have h' : (i.val + 1 : ℕ) = j.val + 1 := Nat.cast_injective h
    omega)
  have ht₀ (i : Fin L) : t i ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let entry (i j : Fin m) : R →+ hh.Corner :=
    { toFun := fun X => ⟨b i * X * a j, (Subsemigroup.mem_corner_iff hh).mpr
          ⟨by rw [← mul_assoc, ← mul_assoc, hhb], by rw [mul_assoc, hah]⟩⟩
      map_zero' := Subtype.ext (by change b i * 0 * a j = 0; simp)
      map_add' := fun X Y => Subtype.ext (by
        change b i * (X + Y) * a j = b i * X * a j + b i * Y * a j
        rw [mul_add, add_mul]) }
  let T := Fin m × Fin m × Fin L
  let test (i : T) : R →+ hh.Corner :=
    ((LinearMap.lsmul K hh.Corner (t i.2.2)).toAddMonoidHom).comp (entry i.1 i.2.1)
  let I := {l : List T // l.length ≤ L}
  have : Finite I := Finite.of_injective (fun l : I => fun k : Fin L => l.val[k.val]?) (by
    intro l l' h
    apply Subtype.ext
    apply List.ext_getElem?
    intro k
    by_cases hk : k < L
    · exact congrFun h (⟨k, hk⟩ : Fin L)
    · rw [List.getElem?_eq_none (l.property.trans (Nat.le_of_not_gt hk)),
        List.getElem?_eq_none (l'.property.trans (Nat.le_of_not_gt hk))])
  let J := ULift.{u} I
  let M := N.corner hh hN
  let f (i : J) : R →+ hh.Corner :=
    { toFun := fun X => (i.down.val.map (fun j => test j X)).sum
      map_zero' := by simp
      map_add' := fun X Y => by simp only [map_add, List.sum_map_add] }
  refine N.exists_packing_of_finite_tests M f E (by positivity : 0 < r / 8) hE hcard ?_
  intro X hX
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL₀
  obtain ⟨l, hl, hgood⟩ := M.exists_greedy_rank_word (fun i => test i X)
    (by positivity : 0 ≤ 1 / (L : ℝ)) (L := L) (by rw [mul_one_div_cancel (ne_of_gt hLreal)])
  let j : J := ⟨⟨l, hl⟩⟩
  let c := f j X
  have htest (i k : Fin m) (l : Fin L) :
      M (c + t l • entry i k X) ≤ M c + 1 / (L : ℝ) := hgood (i, k, l)
  obtain ⟨z, hz⟩ := Corner.isVonNeumannRegular hh hreg c
  have hres (i k : Fin m) :
      N ((h - c.val * z.val) * b i * X * a k * (h - z.val * c.val)) ≤
        (1 / (L : ℝ) + 1 / L) * N h := by
    have hh' := M.rank_residual_le_of_pencil_tests (Corner.isVonNeumannRegular hh hreg)
      t ht ht₀ hz.symm (htest i k)
    rw [Fintype.card_fin] at hh'
    change N ((h - c.val * z.val) * (b i * X * a k) * (h - z.val * c.val)) / N h ≤ _ at hh'
    simpa only [mul_assoc] using (div_le_iff₀ hN).mp hh'
  have hz' : c.val * z.val * c.val = c.val := congrArg Subtype.val hz.symm
  have hlr : N (z.val * c.val) = N c.val :=
    N.rank_eq_of_left_factors (by rwa [← mul_assoc]) rfl
  have hrr : N (c.val * z.val) = N c.val :=
    le_antisymm (N.mul_le_left _ _) (by calc N c.val = N (c.val * z.val * c.val) := congrArg N hz'.symm
         _ ≤ N (c.val * z.val) := N.mul_le_left _ _)
  have hdecomp := N.rank_le_matrix_cuts a b hah hunit (p := c.val * z.val)
    (k := h - z.val * c.val) X
  rw [sub_sub_cancel, hlr, hrr] at hdecomp
  have hsum : (∑ i : Fin m, ∑ k : Fin m,
      N ((h - c.val * z.val) * b i * X * a k * (h - z.val * c.val))) ≤
        (m : ℝ) * ((m : ℝ) * ((1 / (L : ℝ) + 1 / L) * N h)) := by
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hres i k))).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hscale : (m : ℝ) * N c.val = M c := by
    change (m : ℝ) * N c.val = N c.val / N h
    apply (eq_div_iff hN.ne').mpr
    rw [mul_right_comm, hm, one_mul]
  have hrest : (m : ℝ) * ((m : ℝ) * ((1 / (L : ℝ) + 1 / L) * N h)) ≤ r / 2 := by
    calc
      _ = 2 * m / (L : ℝ) := by
        calc
          _ = ((m : ℝ) * N h) * (2 * m / (L : ℝ)) := by ring
          _ = _ := by rw [hm, one_mul]
      _ ≤ _ := (div_le_iff₀ hLreal).mpr (by linarith)
  refine ⟨j, ?_⟩
  change 2 * (r / 8) ≤ M c
  rw [Fintype.card_fin, hscale] at hdecomp
  linarith [hsum.trans hrest]

open Cardinal in
/-- Nested packings for a decreasing sequence of scales, with labels eventually distinguishing
every pair of elements. If all the packings are countable, the ring has size at most continuum. -/
theorem exists_nested_rank_packings (hfaith : N.IsRankFunction) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hmono : Antitone r)
    (hlim : Filter.Tendsto r Filter.atTop (nhds 0)) :
    ∃ E : ℕ → Set R, Monotone E ∧
      (∀ n, (E n).Pairwise (fun x y => r n ≤ N (x - y))) ∧
      ∃ lab : (n : ℕ) → R → E n,
        (∀ n x, N (x - (lab n x : R)) < r n) ∧
        (∀ x y : R, x ≠ y → ∀ᶠ n in Filter.atTop, lab n x ≠ lab n y) ∧
        ((∀ n, #(E n) ≤ ℵ₀) → #R ≤ 𝔠) := by
  classical
  let C (n : ℕ) := {Q : Set R // Q.Pairwise (fun x y => r n ≤ N (x - y)) ∧
    ∀ x : R, ∃ y ∈ Q, N (x - y) < r n}
  have make (n : ℕ) (Q : Set R) (hQ : Q.Pairwise (fun x y => r n ≤ N (x - y))) :
      ∃ P : C n, Q ⊆ P.val := by
    obtain ⟨P, hQP, _, hP, hcov⟩ := N.exists_separated_cover Set.univ Q (hr n)
      (Set.subset_univ _) hQ
    exact ⟨⟨P, hP, fun x => hcov x (Set.mem_univ _)⟩, hQP⟩
  let next (n : ℕ) (Q : C n) := make (n + 1) Q.val (fun a ha b hb hab =>
    (hmono (Nat.le_succ n)).trans (Q.property.1 ha hb hab))
  let F : ∀ n, C n := Nat.rec (make 0 ∅ (by simp)).choose (fun n Q => (next n Q).choose)
  let E (n : ℕ) := (F n).val
  have hE : Monotone E := monotone_nat_of_le_succ (fun n => (next n (F n)).choose_spec)
  have ex (n : ℕ) (x : R) : ∃ y : E n, N (x - (y : R)) < r n := by
    obtain ⟨y, hy, hr⟩ := (F n).property.2 x
    exact ⟨⟨y, hy⟩, hr⟩
  choose lab hlab using ex
  have hdistinct (x y : R) (hne : x ≠ y) : ∀ᶠ n in Filter.atTop, lab n x ≠ lab n y := by
    have hpos : 0 < N (x - y) :=
      lt_of_le_of_ne (N.nonneg _) (fun h => hne (sub_eq_zero.mp (hfaith _ h.symm)))
    have hh := hlim.eventually_lt_const (show 0 < N (x - y) / 2 by positivity)
    filter_upwards [hh] with n hn heq
    have hxy := N.sub_le_sub x (lab n x) y
    rw [N.sub_comm (lab n x), heq] at hxy
    have hx := hlab n x
    rw [heq] at hx
    linarith [hlab n y]
  refine ⟨E, hE, fun n => (F n).property.1, lab, hlab, hdistinct, fun hsmall => ?_⟩
  have hex (n : ℕ) : ∃ f : E n → ℕ, Function.Injective f := by
    let : Countable (E n) := Cardinal.mk_le_aleph0_iff.mp (hsmall n)
    exact exists_injective_nat (E n)
  choose f hf using hex
  let G (x : R) (n : ℕ) := f n (lab n x)
  have hG : Function.Injective G := by
    intro x y heq
    by_contra hne
    obtain ⟨n, hn⟩ := (hdistinct x y hne).exists
    exact hn (hf n (congrFun heq n))
  simpa [Cardinal.aleph0_power_aleph0] using Cardinal.lift_mk_le_lift_mk_of_injective hG

end DartLean.PseudoRankFunction

end
