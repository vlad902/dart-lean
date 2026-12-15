module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DartLean.Slop.Regular.AmbientCornerRank
public import DartLean.Slop.Regular.SeparatedRankCuts

/-! # Rank-separated column bundles

Finite bundles give rectangular coefficient matrices whose kernel ranks satisfy
a recurrence. The bound yields simultaneous extraction with rapidly decreasing
errors for every fixed finite tuple of columns.
-/

/-! ## Finite-tuple rank defect estimates

A recurrence compares the rank defect for the first j+1 columns with the
defect for the first j columns as successive row bundles are added. A
geometric estimate on successive intervals gives the bound for a finite
tuple. The polynomial width schedule makes this bound rapidly decreasing.
-/

@[expose] public section

namespace DartLean

/-- A rank-deficiency row drops geometrically while the preceding row stays below
its value at the start of the interval. Use one interval per column. -/
theorem rankDefect_recurrence_bound (D : ℕ → ℕ → ℝ) {γ ε : ℝ} (hγ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε) (hnonneg : ∀ j i, 0 ≤ D j i) (hzero : ∀ i, D 0 i = 0)
    (hbound : ∀ j i, D j i ≤ j) (hmono : ∀ j, Antitone (D j))
    (hstep : ∀ j i, D (j + 1) (i + 1) ≤ (1 - γ) * D (j + 1) i + γ * D j i + γ * ε)
    (r L : ℕ) :
    D r (r * L) ≤ (r : ℝ) * ε + (r : ℝ) ^ 2 * Real.exp (-(γ * L)) := by
  have hc : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  have hinter (j m n : ℕ) :
      D (j + 1) (m + n) ≤ D j m + ε + (j + 1 : ℝ) * (1 - γ) ^ n := by
    induction n with
    | zero =>
      simp only [Nat.add_zero, pow_zero, mul_one]
      have hb := hbound (j + 1) m
      rw [Nat.cast_add, Nat.cast_one] at hb
      linarith [hnonneg j m]
    | succ n ih =>
      rw [Nat.add_succ]
      calc
        D (j + 1) (m + n + 1) ≤ (1 - γ) * D (j + 1) (m + n) + γ * D j (m + n) + γ * ε := hstep _ _
        _ ≤ (1 - γ) * (D j m + ε + (j + 1 : ℝ) * (1 - γ) ^ n) + γ * D j m + γ * ε := by
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left ih hc)
              (mul_le_mul_of_nonneg_left (hmono j (Nat.le_add_right m n)) hγ)) le_rfl
        _ = D j m + ε + (j + 1 : ℝ) * (1 - γ) ^ (n + 1) := by rw [pow_succ]; ring
  have hexp : (1 - γ) ^ L ≤ Real.exp (-(γ * L)) := by
    calc
      (1 - γ) ^ L ≤ (Real.exp (-γ)) ^ L := by
        exact pow_le_pow_left₀ hc (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-γ)) _
      _ = Real.exp (-(γ * L)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  induction r with
  | zero => simp [hzero]
  | succ r ih =>
    rw [Nat.succ_mul]
    rw [Nat.cast_add, Nat.cast_one]
    calc
      D (r + 1) (r * L + L) ≤ D r (r * L) + ε + (r + 1 : ℝ) * (1 - γ) ^ L := hinter _ _ _
      _ ≤ ((r : ℝ) * ε + (r : ℝ) ^ 2 * Real.exp (-(γ * L))) + ε +
          (r + 1 : ℝ) * Real.exp (-(γ * L)) := by
        exact add_le_add (add_le_add ih le_rfl) (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ ≤ ((r : ℝ) + 1) * ε + ((r : ℝ) + 1) ^ 2 * Real.exp (-(γ * L)) := by
        have h : 0 ≤ (r : ℝ) * Real.exp (-(γ * L)) := by positivity
        nlinarith only [h]

open Filter Topology

/-- At height n the width n⁴ leaves n⁴/(64 n)/r whole bundles per phase.
The phase length times the contraction parameter grows at least linearly
in n for each fixed positive tuple size r. -/
theorem rankDefect_phase_exponent (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * 64 ^ 3 * r) ≤
      ((1 : ℝ) / (64 * n) / (64 * n)) * ((n ^ 4 / (64 * n) / r : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (128 * r), eventually_ge_atTop (1 : ℕ)] with n hn hn₀
  let L := n ^ 4 / (64 * n) / r
  let m := 64 * n * r
  have hm : 0 < m := by dsimp [m]; positivity
  have hL : n ^ 4 / m = L := (Nat.div_div_eq_div_mul _ _ _).symm
  have hd : n ^ 4 < m * (L + 1) := by
    calc
      n ^ 4 = m * (n ^ 4 / m) + n ^ 4 % m := (Nat.div_add_mod _ _).symm
      _ < m * (n ^ 4 / m) + m := Nat.add_lt_add_left (Nat.mod_lt _ hm) _
      _ = m * (L + 1) := by rw [hL, mul_add, mul_one]
  change n ^ 4 < 64 * n * r * (L + 1) at hd
  have hdR : (n : ℝ) ^ 4 ≤ 64 * n * r * (L + 1) := by exact_mod_cast hd.le
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hnr : (128 : ℝ) * r ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnR) (by positivity : 0 ≤ (n : ℝ) ^ 2),
      mul_nonneg (sub_nonneg.mpr hnR) (by positivity : 0 ≤ (n : ℝ))]
  have hfact : (n : ℝ) ^ 3 ≤ 64 * r * (L + 1) := by
    apply (mul_le_mul_iff_right₀ hnpos).mp
    convert hdR using 1 <;> ring
  have hb : (n : ℝ) ^ 3 ≤ 2 * 64 * r * L := by nlinarith only [hfact, hn3, hnr]
  change (n : ℝ) / (2 * 64 ^ 3 * r) ≤ (1 / (64 * n) / (64 * n)) * (L : ℝ)
  rw [div_div, div_mul_eq_mul_div, one_mul]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hb]

/-- Under the polynomial width schedule, the finite-tuple defect bound
decays faster than any reciprocal power. -/
theorem tendsto_pow_mul_rankDefect_bound (p r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p *
      ((r : ℝ) * (64 * n * Real.exp (-(n : ℝ))) + (r : ℝ) ^ 2 *
        Real.exp (-(((1 : ℝ) / (64 * n) / (64 * n)) * ((n ^ 4 / (64 * n) / r : ℕ) : ℝ))))) atTop (𝓝 0) := by
  let a : ℝ := 1 / (2 * 64 ^ 3 * r)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : Tendsto (fun n : ℕ => (n : ℝ) ^ (p + 1) * Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).comp tendsto_natCast_atTop_atTop
  have hf' : Tendsto (fun n : ℕ => (n : ℝ) ^ p * ((r : ℝ) * (64 * n * Real.exp (-(n : ℝ))))) atTop (𝓝 0) := by
    have hh := hf.const_mul ((r : ℝ) * 64)
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    rw [pow_succ]
    ring
  have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-(a * n))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) a ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun n => ?_
    change (n : ℝ) ^ (p : ℝ) * Real.exp (-a * n) = _
    rw [Real.rpow_natCast, neg_mul]
  have hg' : Tendsto (fun n : ℕ => (n : ℝ) ^ p *
      Real.exp (-(((1 : ℝ) / (64 * n) / (64 * n)) * ((n ^ 4 / (64 * n) / r : ℕ) : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hg
    filter_upwards [rankDefect_phase_exponent r hr] with n hn
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have h : a * (n : ℝ) = (n : ℝ) / (2 * 64 ^ 3 * r) := by
      dsimp [a]
      ring
    exact neg_le_neg (h ▸ hn)
  have hh := hg'.const_mul ((r : ℝ) ^ 2)
  rw [mul_zero] at hh
  have h := hf'.add hh
  rw [zero_add] at h
  refine h.congr fun n => ?_
  ring

end DartLean

end

/-! ## Finite matrices assembled from rank-separated column bundles -/

@[expose] public section

namespace DartLean

variable {B : Type*} [Ring B] {s : ℕ}

/-- A finite column formed by placing successive bundles in consecutive rows. -/
def bundleColumn (hs : 0 < s) (t : ℕ) (U : ℕ → Fin s → B) (k : ℕ) : B :=
  if k / s < t then U (k / s) ⟨k % s, Nat.mod_lt _ hs⟩ else 0

private theorem bundleColumn_apply (hs : 0 < s) (t i : ℕ) (hi : i < t)
    (U : ℕ → Fin s → B) (j : Fin s) : bundleColumn hs t U (i * s + j.val) = U i j := by
  have hd : (i * s + j.val) / s = i := by
    rw [mul_comm, add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.isLt, zero_add]
  have hm : (i * s + j.val) % s = j.val := by
    rw [mul_comm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [bundleColumn, hd, ite_eq_left hi]
  congr 1
  exact Fin.ext hm

variable {R : Type*} [Ring R] {h : R} {hh : IsIdempotentElem h} {m r t : ℕ}
    (N : PseudoRankFunction R)

open MatrixBlockLegs in
/-- Each ordered finite tuple of columns has a simultaneous approximate left inverse. -/
theorem exists_column_leftInverse {ι : Type*} [LinearOrder ι] (L : MatrixBlockLegs hh (Fin m))
    (hreg : IsVonNeumannRegular R) (hN : 0 < N h)
    (hs : 0 < s) (hr : 0 < r) (hrm : r ≤ m) (htm : t * s ≤ m)
    (U : ι → ℕ → Fin s → hh.Corner) (a : Fin r → ι) (ha : StrictMono a)
    (γ ε : ℝ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    (hU : ∀ a i, ∃ A : Subring hh.Corner,
      (∀ b n j, b < a ∨ (b = a ∧ n < i) → U b n j ∈ A) ∧
      (∀ X : Matrix (Fin m) (Fin m) hh.Corner, (∀ i j, X i j ∈ A) →
        ∃ V : Matrix (Fin m) (Fin m) hh.Corner, (∀ i j, V i j ∈ A) ∧ X * V * X = X) ∧
      ∀ f ∈ A, ∀ b : Fin s → hh.Corner, (∀ i, b i ∈ A) →
        ∃ j, γ * (N f.val - ε * N h) ≤ N (((U a i j - b j) * f).val)) :
    ∃ Z : Fin r → Fin m → hh.Corner, ∀ j k : Fin r,
      N ((∑ v, Z j v * bundleColumn hs t (U (a k)) v.val) -
          (if j = k then 1 else 0) : hh.Corner).val / N h ≤
        (r : ℝ) * ε + (r : ℝ) ^ 2 * Real.exp (-(γ * ((t / r : ℕ) : ℝ))) := by
  classical
  let M : Matrix (Fin m) (Fin m) hh.Corner := fun i j =>
    if hj : j.val < r then bundleColumn hs t (U (a ⟨j.val, hj⟩)) i.val else 0
  let rows (n : ℕ) : Finset (Fin m) := Finset.univ.filter fun k => k.val / s < n
  let fresh (n : ℕ) : Finset (Fin m) := Finset.univ.filter fun k => k.val / s = n
  let cols (j : ℕ) : Finset (Fin m) := Finset.univ.filter fun k => k.val < j
  have hrows (n : ℕ) (i : Fin m) : i ∈ rows n ↔ i.val / s < n := by simp [rows]
  have hfresh (n : ℕ) (i : Fin m) : i ∈ fresh n ↔ i.val / s = n := by simp [fresh]
  have hcols (j : ℕ) (i : Fin m) : i ∈ cols j ↔ i.val < j := by simp [cols]
  have hcard (j : ℕ) (hj : j ≤ r) : (cols j).card = j :=
    Fin.card_filter_val_lt.trans (min_eq_right (hj.trans hrm))
  let D (j i : ℕ) : ℝ :=
    if j ≤ r ∧ i ≤ t then (j : ℝ) - N (L.embed (masked (rows i) (cols j) M)) / N h else 0
  have hnonneg (j i : ℕ) : 0 ≤ D j i := by
    by_cases hj : j ≤ r ∧ i ≤ t
    · simp only [D, ite_eq_left hj]
      apply sub_nonneg.mpr (div_le_iff₀ hN |>.mpr _)
      simpa only [hcard _ hj.1] using L.rank_masked_le N (rows i) (cols j) M
    · simp [D, hj]
  have hzero (i : ℕ) : D 0 i = 0 := by
    have hz : masked (rows i) (cols 0) M = 0 := by
      ext k l
      simp [masked, hcols]
    simp [D, hz]
  have hbound (j i : ℕ) : D j i ≤ j := by
    by_cases hj : j ≤ r ∧ i ≤ t
    · simp only [D, ite_eq_left hj]
      exact sub_le_self _ (div_nonneg (N.nonneg _) hN.le)
    · simp [D, hj]
  have hmono (j : ℕ) : Antitone (D j) := by
    intro i i' hii'
    by_cases hi' : j ≤ r ∧ i' ≤ t
    · have hi : j ≤ r ∧ i ≤ t := ⟨hi'.1, hii'.trans hi'.2⟩
      simp only [D, ite_eq_left hi', ite_eq_left hi]
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ hN.le
      exact L.rank_masked_mono_rows N (fun k hk =>
        (hrows i' k).mpr ((hrows i k).mp hk |>.trans_le hii')) _ _
    · simp only [D, ite_eq_right hi']
      exact hnonneg j i
  have hstep (j i : ℕ) : D (j + 1) (i + 1) ≤
      (1 - γ) * D (j + 1) i + γ * D j i + γ * ε := by
    by_cases hij : j + 1 ≤ r ∧ i + 1 ≤ t
    · have hJ : j < r := hij.1
      have hI : i < t := hij.2
      let k : Fin m := ⟨j, hJ.trans_le hrm⟩
      let kr : Fin r := ⟨j, hJ⟩
      obtain ⟨A, hA, hAinv, hAsep⟩ := hU (a kr) i
      have hinsert : insert k (cols j) = cols (j + 1) := by
        ext l
        simp only [Finset.mem_insert, hcols]
        rw [Fin.ext_iff]
        change (l.val = j ∨ l.val < j) ↔ l.val < j + 1
        omega
      have hunion : rows i ∪ fresh i = rows (i + 1) := by
        ext l
        simp only [Finset.mem_union, hrows, hfresh]
        omega
      have hk : k ∉ cols j := by simp [hcols, k]
      have hdis : Disjoint (rows i) (fresh i) := by
        simp only [Finset.disjoint_left, hrows, hfresh]
        omega
      have hX (u : Fin m) (hu : u ∈ rows i) (v : Fin m) (hv : v ∈ insert k (cols j)) :
          M u v ∈ A := by
        rw [hinsert, hcols] at hv
        have hvr : v.val < r := hv.trans_le hij.1
        have hur : u.val / s < t := ((hrows _ _).mp hu).trans hI
        simp only [M, dite_eq_left hvr, bundleColumn, ite_eq_left hur]
        apply hA
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | he
        · exact Or.inl (ha hlt)
        · exact Or.inr ⟨congrArg a (Fin.ext he), (hrows _ _).mp hu⟩
      have hY (u : Fin m) (hu : u ∈ fresh i) (v : Fin m) (hv : v ∈ cols j) :
          M u v ∈ A := by
        have hvr := (hcols _ _).mp hv
        have huv := (hfresh _ _).mp hu
        have hvt := hvr.trans hJ
        have hut := huv.symm ▸ hI
        simp only [M, dite_eq_left hvt, bundleColumn, ite_eq_left hut]
        exact hA _ _ _ (Or.inl (ha hvr))
      let row (v : Fin s) : Fin m :=
        ⟨i * s + v.val, ((Nat.add_lt_add_left v.isLt _).trans_eq (Nat.succ_mul i s).symm).trans_le
          (htm.trans' (Nat.mul_le_mul_right s hij.2))⟩
      have hrow (v : Fin s) : row v ∈ fresh i := by
        rw [hfresh]
        change (i * s + v.val) / s = i
        rw [mul_comm, add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt v.isLt, zero_add]
      have hMr (v : Fin s) : M (row v) k = U (a kr) i v := by
        simp only [M, k, dite_eq_left hJ]
        exact bundleColumn_apply hs t i hI _ v
      have hs' (f : hh.Corner) (hf : f ∈ A) (b : Fin s → hh.Corner) (hb : ∀ i, b i ∈ A) :
          ∃ v, γ * (N f.val - ε * N h) ≤ N (((M (row v) k - b v) * f).val) := by
        simpa only [hMr] using hAsep f hf b hb
      have h := rank_masked_append L N hreg A hAinv M (rows i) (fresh i) (cols j) k hk hdis
        hX hY row hrow γ ε hs'
      rw [hinsert, hunion] at h
      have hd : j ≤ r ∧ i ≤ t := ⟨hJ.le, hI.le⟩
      have hd' : j + 1 ≤ r ∧ i ≤ t := ⟨hij.1, hI.le⟩
      simp only [D, ite_eq_left hij, ite_eq_left hd, ite_eq_left hd', Nat.cast_add, Nat.cast_one]
      apply (mul_le_mul_iff_right₀ hN).mp
      field_simp
      nlinarith only [h]
    · simp only [D, ite_eq_right hij]
      exact add_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁) (hnonneg _ _)) (mul_nonneg hγ (hnonneg _ _)))
        (mul_nonneg hγ hε)
  have hD := rankDefect_recurrence_bound D hγ hγ₁ hε hnonneg hzero hbound hmono hstep r (t / r)
  have htD := (hmono r (Nat.mul_div_le t r)).trans hD
  have hM : masked (rows t) (cols r) M = M := by
    ext i j
    by_cases hj : j.val < r <;> by_cases hi : i.val / s < t <;>
      simp [masked, hrows, hcols, M, bundleColumn, hi, hj]
  simp only [D, ite_eq_left (show r ≤ r ∧ t ≤ t from ⟨le_rfl, le_rfl⟩), hM] at htD
  let d : Matrix (Fin m) (Fin m) hh.Corner := mask (cols r)
  have hid : IsIdempotentElem d := by
    change d * d = d
    simp only [d, mask, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    split_ifs <;> simp
  have hMd : M * d = M := by
    ext i j
    change (M * Matrix.diagonal (fun k : Fin m => if k ∈ cols r then (1 : hh.Corner) else 0)) i j = M i j
    rw [Matrix.mul_diagonal]
    simp only [M, hcols]
    by_cases hj : j.val < r <;> simp [hj]
  let : Nonempty (Fin m) := ⟨⟨0, hr.trans_le hrm⟩⟩
  obtain ⟨W, hW⟩ := isVonNeumannRegular_matrix (Corner.isVonNeumannRegular hh hreg) M
  let V := d * W
  have hdV : d * V = V := by change d * (d * W) = d * W; rw [← mul_assoc, hid.eq]
  have hMV : M * V * M = M := by change M * (d * W) * M = M; rw [← mul_assoc, hMd, ← hW]
  obtain ⟨_, _, _, _, hdef⟩ := N.rank_kernel_idempotent (hid.map L.embed)
    (by rw [← map_mul, hMd]) (by rw [← map_mul, hdV]) (by rw [← map_mul, ← map_mul, hMV])
  have hdRank : N (L.embed d) = (r : ℝ) * N h := by
    dsimp only [d]
    rw [L.rank_mask, hcard _ le_rfl]
  rw [← map_mul, ← map_sub, hdRank] at hdef
  let js (j : Fin r) : Fin m := ⟨j.val, j.isLt.trans_le hrm⟩
  refine ⟨fun j v => V (js j) v, fun j k => ?_⟩
  have hentry := L.rank_entry_le N (d - V * M) (js j) (js k)
  have hEntry : (d - V * M) (js j) (js k) =
      (if j = k then 1 else 0) - ∑ v, V (js j) v * bundleColumn hs t (U (a k)) v.val := by
    have hjk : js j = js k ↔ j = k := ⟨fun h => Fin.ext (congrArg (fun x : Fin m => x.val) h), congrArg js⟩
    have hMk (v : Fin m) : M v (js k) = bundleColumn hs t (U (a k)) v.val := by
      change (if hk : k.val < r then bundleColumn hs t (U (a ⟨k.val, hk⟩)) v.val else 0) = _
      rw [dite_eq_left k.isLt]
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [hMk]
    simp only [d, mask, Matrix.diagonal_apply, hcols, js, j.isLt, ite_true]
    by_cases he : j = k
    · subst k
      simp
    · have hh' : (⟨j.val, j.isLt.trans_le hrm⟩ : Fin m) ≠ ⟨k.val, k.isLt.trans_le hrm⟩ :=
        hjk.not.mpr he
      simp [hh', he]
  rw [hEntry, hdef] at hentry
  have heq : (((if j = k then 1 else 0) : hh.Corner) -
      ∑ v, V (js j) v * bundleColumn hs t (U (a k)) v.val).val =
        ((if j = k then 1 else 0) : hh.Corner).val -
          (∑ v, V (js j) v * bundleColumn hs t (U (a k)) v.val).val := rfl
  change N ((∑ v, V (js j) v * bundleColumn hs t (U (a k)) v.val).val -
    ((if j = k then 1 else 0) : hh.Corner).val) / N h ≤ _
  rw [N.sub_comm]
  exact ((div_le_div_of_nonneg_right (heq ▸ hentry) hN.le).trans_eq
    (by rw [sub_div, mul_div_cancel_right₀ _ hN.ne'])).trans htD

namespace MatrixBlockLegs

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (L : MatrixBlockLegs hh ι)

/-- A column over the coefficient corner, realized as an ambient element. -/
noncomputable def column (X : ι → hh.Corner) : R :=
  ∑ i, L.left i * (X i).val

/-- A row over the coefficient corner, realized as an ambient element. -/
noncomputable def row (Z : ι → hh.Corner) : R :=
  ∑ i, (Z i).val * L.right i

theorem column_support (X : ι → hh.Corner) (e : R) (he : ∀ i, e * L.left i = L.left i) :
    e * L.column X = L.column X ∧ L.column X * h = L.column X := by
  constructor
  · simp only [column, Finset.mul_sum, ← mul_assoc, he]
  · simp only [column, Finset.sum_mul, mul_assoc, Corner.val_mul]

theorem row_support (Z : ι → hh.Corner) (e : R) (he : ∀ i, L.right i * e = L.right i) :
    h * L.row Z = L.row Z ∧ L.row Z * e = L.row Z := by
  constructor
  · simp only [row, Finset.mul_sum, ← mul_assoc, Corner.mul_val]
  · simp only [row, Finset.sum_mul, mul_assoc, he]

theorem row_mul_column (Z X : ι → hh.Corner) :
    L.row Z * L.column X = (∑ i, Z i * X i).val := by
  let val : hh.Corner →+ R := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
  change L.row Z * L.column X = val (∑ i, Z i * X i)
  rw [map_sum]
  simp only [row, column, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [show (Z i).val * L.right i * (L.left i * (X i).val) =
      (Z i).val * (L.right i * L.left i) * (X i).val by noncomm_ring,
      L.right_mul_left, ite_eq_left rfl, Corner.val_mul]
    rfl
  · intro j _ hj
    rw [show (Z j).val * L.right j * (L.left i * (X i).val) =
      (Z j).val * (L.right j * L.left i) * (X i).val by noncomm_ring,
      L.right_mul_left, ite_eq_right hj, mul_zero, zero_mul]
  · simp

end MatrixBlockLegs

end DartLean

end
