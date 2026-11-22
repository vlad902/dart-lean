module


public import DartLean.Slop.FreeAlgebra.FreeAlgebraOrder
public import DartLean.Slop.Rings.R_100234.NilPolyRMaps

@[expose] public section

/-!
# Powers of a matrix over `K⟨x, y, z⟩` lie in a small right ideal

Smoktunowicz's Lemma 1 and Theorem 2 (A. Smoktunowicz, *Polynomial rings over nil rings need not
be nil*, J. Algebra **233** (2000) 427–436, §1), in the matrix form of Puczyłowski–Smoktunowicz
Lemmas 3.1–3.2 and Theorem 3.3 (Israel J. Math. **124** (2001) 317–325, §3).

Let `f ∈ M_j(A)` have entries with zero constant term and all words of length `≤ t`.

* `pow_identity`: `f^m = lo_n(f^m) + ∑_{k<m} hi_n(lo_n(f^k) f) f^{m-k-1}` (entrywise degree
  projections `lo_n` / `hi_n` onto degrees `< n` / `≥ n`), valid for any `f`.
* `lemma1` (Lemma 1): for `t < n ≤ m`, every entry of `f^m` lies in the span of
  `g · h · e · a` with `g ∈ Gset f t n ⊆ H_n` (a finite set of size `≤ n j² #words(≤ t)`),
  `h` a word of length `< t`, `e` an entry of `f^{m-n}`, `a ∈ A`.
* `thm2` (Theorem 2): for `2t < r < w`, with `S = Sset f t r ⊆ H_r`, every `u · e · a`
  (`u` a word, `e` an entry of `f^{10w}`) lies in `B_w(S) = span {u' s v : w ∣ |u'|, s ∈ S}`.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA

variable {K : Type*} [Field K]

/-! ### Degree projections -/

/-- Projection onto degrees `< n`. -/
noncomputable def lo (n : ℕ) : FA K (Fin 3) →ₗ[K] FA K (Fin 3) := ∑ d ∈ Finset.range n, hpart d

/-- Projection onto degrees `≥ n`. -/
noncomputable def hi (n : ℕ) : FA K (Fin 3) →ₗ[K] FA K (Fin 3) := LinearMap.id - lo n

theorem coeff_lo (n : ℕ) (x : FA K (Fin 3)) (w : Wd) :
    (lo n x).coeff w = if w.toList.length < n then x.coeff w else 0 := by
  simp only [lo, LinearMap.sum_apply, coeff_finsetSum, coeff_hpart]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem lo_add_hi (n : ℕ) (x : FA K (Fin 3)) : lo n x + hi n x = x := by
  simp [hi]

theorem coeff_hi (n : ℕ) (x : FA K (Fin 3)) (w : Wd) :
    (hi n x).coeff w = if n ≤ w.toList.length then x.coeff w else 0 := by
  simp only [hi, LinearMap.sub_apply, LinearMap.id_apply, coeff_sub, Finsupp.coe_sub,
    Pi.sub_apply, coeff_lo]
  split_ifs <;> first | omega | simp

theorem lowDeg_hi (n : ℕ) (x : FA K (Fin 3)) : LowDeg (hi n x) n := by
  intro w hw
  by_contra h
  push Not at h
  apply Finsupp.mem_support_iff.mp hw
  simp [hi, coeff_lo, h]

theorem lo_eq_zero_of_lowDeg {n : ℕ} {z : FA K (Fin 3)} (hz : LowDeg z n) : lo n z = 0 := by
  simp only [lo, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun d hd => hpart_eq_zero_of_lowDeg hz (Finset.mem_range.mp hd)

theorem hi_eq_self_of_lowDeg {n : ℕ} {z : FA K (Fin 3)} (hz : LowDeg z n) : hi n z = z := by
  simp [hi, lo_eq_zero_of_lowDeg hz]

theorem lo_one {n : ℕ} (hn : 0 < n) : lo n (1 : FA K (Fin 3)) = 1 := by
  ext w
  rw [coeff_lo]
  split_ifs with h
  · rfl
  · have : w ≠ 1 := fun h' => h (by rw [h']; simpa using hn)
    rw [← ofW_one]; simp [ofW, coeff_single, Ne.symm this]

theorem hi_of_isHomog {n D : ℕ} {z : FA K (Fin 3)} (hz : IsHomog z D) :
    hi n z = if n ≤ D then z else 0 := by
  split_ifs with h
  · exact hi_eq_self_of_lowDeg fun w hw => by rw [hz w hw]; exact h
  · ext w
    rw [coeff_hi]
    by_cases hw : w ∈ z.coeff.support
    · have := hz w hw
      simp only [show ¬ n ≤ w.toList.length by omega, ↓reduceIte, coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply]
    · simp [Finsupp.notMem_support_iff.mp hw]

/-! ### The power identity -/

variable {j : ℕ}

/-- Entrywise `lo`. -/
noncomputable def loM (n : ℕ) (M : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    Matrix (Fin j) (Fin j) (FA K (Fin 3)) := M.map (lo n)

/-- Entrywise `hi`. -/
noncomputable def hiM (n : ℕ) (M : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    Matrix (Fin j) (Fin j) (FA K (Fin 3)) := M.map (hi n)

theorem loM_add_hiM (n : ℕ) (M : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    loM n M + hiM n M = M := by
  refine Matrix.ext fun a b => ?_; simp [loM, hiM, lo_add_hi]

theorem loM_add (n : ℕ) (M N : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    loM n (M + N) = loM n M + loM n N := by
  refine Matrix.ext fun a b => ?_; simp [loM]

theorem hiM_add (n : ℕ) (M N : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    hiM n (M + N) = hiM n M + hiM n N := by
  refine Matrix.ext fun a b => ?_; simp [hiM]

/-- Entries of a product of matrices whose left factor has `LowDeg n` entries. -/
theorem lowDeg_mul_entries {n : ℕ} {M N : Matrix (Fin j) (Fin j) (FA K (Fin 3))}
    (hM : ∀ a b, LowDeg (M a b) n) (a b : Fin j) : LowDeg ((M * N) a b) n := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun z => LowDeg z n) (fun _ _ => lowDeg_add) (lowDeg_of_zero n) ?_
  intro c _
  have := lowDeg_mul (hM a c) (lowDeg_zero (N c b))
  simpa using this

theorem loM_hiM_mul (n : ℕ) (M N : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    loM n (hiM n M * N) = 0 := by
  refine Matrix.ext fun a b => ?_
  simp only [loM, Matrix.map_apply, Matrix.zero_apply]
  exact lo_eq_zero_of_lowDeg (lowDeg_mul_entries (M := hiM n M) (fun a b => lowDeg_hi n (M a b)) a b)

theorem hiM_hiM_mul (n : ℕ) (M N : Matrix (Fin j) (Fin j) (FA K (Fin 3))) :
    hiM n (hiM n M * N) = hiM n M * N := by
  refine Matrix.ext fun a b => ?_
  simp only [hiM, Matrix.map_apply]
  exact hi_eq_self_of_lowDeg (lowDeg_mul_entries (M := hiM n M) (fun a b => lowDeg_hi n (M a b)) a b)

theorem loM_one {n : ℕ} (hn : 0 < n) : loM n (1 : Matrix (Fin j) (Fin j) (FA K (Fin 3))) = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [loM, Matrix.map_apply, Matrix.one_apply]
  split_ifs
  · exact lo_one hn
  · exact map_zero (lo n)

/-- **The power identity.** -/
theorem pow_identity {n : ℕ} (hn : 0 < n) (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (m : ℕ) :
    f ^ m = loM n (f ^ m) +
      ∑ k ∈ Finset.range m, hiM n (loM n (f ^ k) * f) * f ^ (m - k - 1) := by
  induction m with
  | zero => simp [loM_one hn]
  | succ m ih =>
    have hsplit : f ^ (m + 1) = loM n (f ^ m) * f + hiM n (f ^ m) * f := by
      rw [pow_succ, ← add_mul, loM_add_hiM]
    have hlo : loM n (f ^ (m + 1)) = loM n (loM n (f ^ m) * f) := by
      rw [hsplit, loM_add, loM_hiM_mul, add_zero]
    rw [Finset.sum_range_succ, hlo, show m + 1 - m - 1 = 0 by omega, pow_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range m, hiM n (loM n (f ^ k) * f) * f ^ (m + 1 - k - 1) =
        (∑ k ∈ Finset.range m, hiM n (loM n (f ^ k) * f) * f ^ (m - k - 1)) * f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← pow_succ]
      congr 2
      have := Finset.mem_range.mp hk
      omega
    rw [hsum]
    have hmain : f ^ (m + 1) = f ^ m * f := pow_succ f m
    conv_lhs => rw [hmain, ih]
    have hloS : loM n (f ^ m) * f = loM n (loM n (f ^ m) * f) + hiM n (loM n (f ^ m) * f) :=
      (loM_add_hiM n _).symm
    conv_lhs => rw [add_mul, hloS]
    abel

/-! ### Lemma 1 -/

/-- All words of length `≤ t`. -/
noncomputable def wordsLe (t : ℕ) : Finset Wd := (Finset.range (t + 1)).biUnion wordsLen

theorem mem_wordsLe {t : ℕ} {w : Wd} : w ∈ wordsLe t ↔ w.toList.length ≤ t := by
  simp [wordsLe, mem_wordsLen]

/-- All words of length `< t`. -/
noncomputable def wordsLt (t : ℕ) : Finset Wd := (Finset.range t).biUnion wordsLen

theorem mem_wordsLt {t : ℕ} {w : Wd} : w ∈ wordsLt t ↔ w.toList.length < t := by
  simp [wordsLt, mem_wordsLen]

/-- Every word of `x` has length `≤ t`. -/
def DegLe (x : FA K (Fin 3)) (t : ℕ) : Prop := ∀ w ∈ x.coeff.support, w.toList.length ≤ t

open Classical in
/-- Smoktunowicz's set `G(f, n) ⊆ H_n`. -/
noncomputable def Gset (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (t n : ℕ) :
    Finset (FA K (Fin 3)) :=
  ((Finset.range n) ×ˢ ((Finset.univ : Finset (Fin j)) ×ˢ ((Finset.univ : Finset (Fin j)) ×ˢ
    wordsLe t))).image fun x => hpart (n - x.2.2.2.toList.length) ((f ^ x.1) x.2.1 x.2.2.1) * ofW x.2.2.2

theorem card_Gset_le (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (t n : ℕ) :
    (Gset f t n).card ≤ n * (j * (j * (wordsLe t).card)) := by
  classical
  unfold Gset
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_product]

theorem mem_Gset {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t n k : ℕ} (hk : k < n)
    (a b : Fin j) {ω : Wd} (hω : ω.toList.length ≤ t) :
    hpart (n - ω.toList.length) ((f ^ k) a b) * ofW ω ∈ Gset f t n := by
  classical
  unfold Gset
  exact Finset.mem_image.mpr ⟨(k, a, b, ω), by simp [hk, mem_wordsLe, hω], rfl⟩

theorem isHomog_of_mem_Gset {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t n : ℕ} (htn : t < n)
    {g : FA K (Fin 3)} (hg : g ∈ Gset f t n) : IsHomog g n := by
  classical
  unfold Gset at hg
  obtain ⟨⟨k, a, b, ω⟩, hx, rfl⟩ := Finset.mem_image.mp hg
  simp only [Finset.mem_product, mem_wordsLe] at hx
  have := isHomog_mul (isHomog_hpart (n - ω.toList.length) ((f ^ k) a b)) (isHomog_ofW (K := K) ω)
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem lowDeg_pow_entries {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))}
    (hf1 : ∀ a b, LowDeg (f a b) 1) : ∀ k a b, LowDeg ((f ^ k) a b) k := by
  intro k
  induction k with
  | zero => intro a b; exact lowDeg_zero _
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_induction _ (fun z => LowDeg z (k + 1)) (fun _ _ => lowDeg_add)
      (lowDeg_of_zero _) fun c _ => lowDeg_mul (ih a c) (hf1 c b)

/-- The generators `g · h` (`g ∈ G(f,n)`, `|h| < t`). -/
def Zset (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (t n : ℕ) : Set (FA K (Fin 3)) :=
  {y | ∃ g ∈ Gset f t n, ∃ h : Wd, h.toList.length < t ∧ y = g * ofW h}

theorem hi_lo_mul_mem {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t n k : ℕ} (hk : k < n)
    (a b : Fin j) {g : FA K (Fin 3)} (hg : DegLe g t) :
    hi n (lo n ((f ^ k) a b) * g) ∈ Submodule.span K (Zset f t n) := by
  set e := (f ^ k) a b
  have hexp : lo n e * g = ∑ d ∈ Finset.range n, ∑ w ∈ g.coeff.support,
      g.coeff w • (hpart d e * ofW w) := by
    conv_lhs => rw [eq_sum_ofW g]
    simp only [lo, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [Finset.smul_sum]
  rw [hexp, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [hi_of_isHomog (isHomog_mul (isHomog_hpart d e) (isHomog_ofW (K := K) w))]
  split_ifs with hnd
  · have hd' := Finset.mem_range.mp hd
    have hwt := hg w hw
    have hω : (tk (n - d) w).toList.length = n - d := length_tk (by omega)
    have hrest : (dr (n - d) w).toList.length < t := by rw [length_dr]; omega
    refine Submodule.subset_span ⟨hpart d e * ofW (tk (n - d) w), ?_, dr (n - d) w, hrest, ?_⟩
    · have := mem_Gset (f := f) (t := t) hk a b (ω := tk (n - d) w) (by omega)
      rwa [hω, show n - (n - d) = d by omega] at this
    · rw [mul_assoc, ofW_mul, tk_mul_dr]
  · exact Submodule.zero_mem _

/-- The target set of Lemma 1. -/
def Tset (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (t n m : ℕ) : Set (FA K (Fin 3)) :=
  {y | ∃ g ∈ Gset f t n, ∃ h : Wd, h.toList.length < t ∧ ∃ c d : Fin j, ∃ z : FA K (Fin 3),
    y = g * ofW h * (f ^ (m - n)) c d * z}

theorem mul_mem_Tset {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t n m : ℕ} {x : FA K (Fin 3)}
    (hx : x ∈ Submodule.span K (Zset f t n)) (c d : Fin j) (z : FA K (Fin 3)) :
    x * (f ^ (m - n)) c d * z ∈ Submodule.span K (Tset f t n m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, h, hh, rfl⟩ := hy
    exact Submodule.subset_span ⟨g, hg, h, hh, c, d, z, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, add_mul]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- **Smoktunowicz, Lemma 1** (matrix form, Puczyłowski–Smoktunowicz Lemma 3.2). -/
theorem lemma1 {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t : ℕ}
    (hf1 : ∀ a b, LowDeg (f a b) 1) (hft : ∀ a b, DegLe (f a b) t) {n m : ℕ} (hn : 0 < n)
    (hnm : n ≤ m) (a b : Fin j) : (f ^ m) a b ∈ Submodule.span K (Tset f t n m) := by
  rw [pow_identity hn f m]
  have hlo : loM n (f ^ m) = 0 := by
    refine Matrix.ext fun a b => ?_
    simp only [loM, Matrix.map_apply, Matrix.zero_apply]
    exact lo_eq_zero_of_lowDeg (lowDeg_mono hnm (lowDeg_pow_entries hf1 m a b))
  rw [hlo, zero_add, Matrix.sum_apply]
  refine Submodule.sum_mem _ fun k hk => ?_
  by_cases hkn : n ≤ k
  · have : loM n (f ^ k) = 0 := by
      refine Matrix.ext fun a b => ?_
      simp only [loM, Matrix.map_apply, Matrix.zero_apply]
      exact lo_eq_zero_of_lowDeg (lowDeg_mono hkn (lowDeg_pow_entries hf1 k a b))
    rw [this, zero_mul]
    have : hiM n (0 : Matrix (Fin j) (Fin j) (FA K (Fin 3))) = 0 := by
      refine Matrix.ext fun a b => ?_; simp [hiM]
    rw [this, zero_mul, Matrix.zero_apply]
    exact Submodule.zero_mem _
  · push Not at hkn
    have hk' := Finset.mem_range.mp hk
    rw [show m - k - 1 = (m - n) + (n - k - 1) by omega, pow_add, ← mul_assoc,
      Matrix.mul_apply]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Submodule.sum_mem _ fun c _ => ?_
    refine mul_mem_Tset ?_ c d _
    simp only [hiM, loM, Matrix.map_apply, Matrix.mul_apply, map_sum]
    exact Submodule.sum_mem _ fun b' _ => hi_lo_mul_mem hkn a b' (hft b' c)

/-! ### Theorem 2 -/

open Classical in
/-- Smoktunowicz's set `S = ⋃_{|h| < t} h · G(f, r - |h|) ⊆ H_r`. -/
noncomputable def Sset2 (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (t r : ℕ) :
    Finset (FA K (Fin 3)) :=
  (wordsLt t).biUnion fun h => (Gset f t (r - h.toList.length)).image (ofW h * ·)

theorem mem_Sset2 {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t r : ℕ} {h : Wd}
    (hh : h.toList.length < t) {g : FA K (Fin 3)} (hg : g ∈ Gset f t (r - h.toList.length)) :
    ofW h * g ∈ Sset2 f t r := by
  classical
  unfold Sset2
  exact Finset.mem_biUnion.mpr ⟨h, mem_wordsLt.mpr hh, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩

theorem isHomog_of_mem_Sset2 {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t r : ℕ}
    (hrt : 2 * t < r) {s : FA K (Fin 3)} (hs : s ∈ Sset2 f t r) : IsHomog s r := by
  classical
  unfold Sset2 at hs
  obtain ⟨h, hh, hs⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  have hh' := mem_wordsLt.mp hh
  have := isHomog_mul (isHomog_ofW (K := K) h) (isHomog_of_mem_Gset (by omega) hg)
  rwa [Nat.add_sub_cancel' (by omega)] at this

theorem card_Sset2_le (f : Matrix (Fin j) (Fin j) (FA K (Fin 3))) (t r : ℕ) :
    (Sset2 f t r).card ≤ (wordsLt t).card * (r * (j * (j * (wordsLe t).card))) := by
  classical
  unfold Sset2
  refine Finset.card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun h _ => Finset.card_image_le.trans ((card_Gset_le f t _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- `B_w(S) = span {u s v : w ∣ |u|, s ∈ S}`. -/
noncomputable def Bsp (w : ℕ) (S : Finset (FA K (Fin 3))) : Submodule K (FA K (Fin 3)) :=
  Submodule.span K {x | ∃ (u v : Wd), ∃ s ∈ S, w ∣ u.toList.length ∧ x = ofW u * s * ofW v}

theorem Bsp_mul_right {w : ℕ} {S : Finset (FA K (Fin 3))} {x : FA K (Fin 3)} (hx : x ∈ Bsp w S)
    (y : FA K (Fin 3)) : x * y ∈ Bsp w S := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨u, v, s, hs, hdvd, rfl⟩ := hg
    rw [eq_sum_ofW y, Finset.mul_sum]
    refine Submodule.sum_mem _ fun w' _ => ?_
    rw [mul_smul_comm, mul_assoc, ofW_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, v * w', s, hs, hdvd, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem Bsp_mul_left {w : ℕ} {S : Finset (FA K (Fin 3))} {x : FA K (Fin 3)} (hx : x ∈ Bsp w S)
    {u' : Wd} (hu' : w ∣ u'.toList.length) : ofW u' * x ∈ Bsp w S := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨u, v, s, hs, hdvd, rfl⟩ := hg
    refine Submodule.subset_span ⟨u' * u, v, s, hs, ?_, ?_⟩
    · rw [length_mul]; exact dvd_add hu' hdvd
    · rw [← ofW_mul]; simp only [mul_assoc]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem mem_of_span_le {X : Set (FA K (Fin 3))} {B : Submodule K (FA K (Fin 3))}
    (L : FA K (Fin 3) →ₗ[K] FA K (Fin 3)) (hX : ∀ x ∈ X, L x ∈ B) {e : FA K (Fin 3)}
    (he : e ∈ Submodule.span K X) : L e ∈ B := by
  have : Submodule.span K X ≤ B.comap L := Submodule.span_le.mpr hX
  exact this he

/-- **Smoktunowicz, Theorem 2** (matrix form, Puczyłowski–Smoktunowicz Theorem 3.3). -/
theorem thm2 {f : Matrix (Fin j) (Fin j) (FA K (Fin 3))} {t : ℕ}
    (hf1 : ∀ a b, LowDeg (f a b) 1) (hft : ∀ a b, DegLe (f a b) t) {r w : ℕ} (hrt : 2 * t < r)
    (hrw : r < w) (u : Wd) (a b : Fin j) (y : FA K (Fin 3)) :
    ofW u * (f ^ (10 * w)) a b * y ∈ Bsp w (Sset2 f t r) := by
  refine Bsp_mul_right ?_ y
  set d := u.toList.length % w
  have hd : d < w := Nat.mod_lt _ (by omega)
  have hu' : (tk (w * (u.toList.length / w)) u).toList.length = w * (u.toList.length / w) :=
    length_tk (Nat.mul_div_le _ _)
  have hu'' : (dr (w * (u.toList.length / w)) u).toList.length = d := by
    rw [length_dr]; have := Nat.div_add_mod u.toList.length w; omega
  rw [← tk_mul_dr (w * (u.toList.length / w)) u, ← ofW_mul, mul_assoc]
  refine Bsp_mul_left ?_ (by rw [hu']; exact dvd_mul_right _ _)
  set u'' := dr (w * (u.toList.length / w)) u
  -- the inner statement for homogeneous `x` of degree `2w`
  have inner : ∀ (h : Wd), h.toList.length < t → ∀ c c' : Fin j, ∀ x : FA K (Fin 3), IsHomog x (2 * w) →
      x * ofW h * (f ^ (10 * w - (2 * w - d))) c c' ∈ Bsp w (Sset2 f t r) := by
    intro h hh c c' x hx
    refine IsHomog.induction hx (P := fun z => z * ofW h * (f ^ (10 * w - (2 * w - d))) c c' ∈
      Bsp w (Sset2 f t r)) (by simp) (fun p q hp hq => by
        rw [add_mul, add_mul]; exact Submodule.add_mem _ hp hq) ?_
    intro v e hv
    rw [smul_mul_assoc, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    have hl := lemma1 hf1 hft (n := r - h.toList.length) (m := 10 * w - (2 * w - d)) (by omega)
      (by omega) c c'
    rw [mul_assoc]
    refine mem_of_span_le ((LinearMap.mulLeft K (ofW v)) ∘ₗ (LinearMap.mulLeft K (ofW h)))
      ?_ hl
    rintro _ ⟨g, hg, h', hh', c₁, c₂, z, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have hs := mem_Sset2 (r := r) hh hg
    have : ofW v * (ofW h * (g * ofW h' * (f ^ (10 * w - (2 * w - d) - (r - h.toList.length))) c₁ c₂ *
        z)) = ofW v * (ofW h * g) * ofW 1 * (ofW h' * (f ^ (10 * w - (2 * w - d) -
          (r - h.toList.length))) c₁ c₂ * z) := by
      rw [ofW_one]; simp only [mul_assoc, one_mul]
    rw [this]
    exact Bsp_mul_right (Submodule.subset_span ⟨v, 1, _, hs, by rw [hv]; exact dvd_mul_left _ _,
      rfl⟩) _
  have hl := lemma1 hf1 hft (n := 2 * w - d) (m := 10 * w) (by omega) (by omega) a b
  refine mem_of_span_le (LinearMap.mulLeft K (ofW u'')) ?_ hl
  rintro _ ⟨g, hg, h, hh, c, c', z, rfl⟩
  simp only [LinearMap.mulLeft_apply]
  have hx : IsHomog (ofW u'' * g) (2 * w) := by
    have := isHomog_mul (isHomog_ofW (K := K) u'') (isHomog_of_mem_Gset (by omega) hg)
    rwa [hu'', show d + (2 * w - d) = 2 * w by omega] at this
  have := Bsp_mul_right (inner h hh c c' _ hx) z
  simpa only [mul_assoc] using this

end R_100234

end DartLean
