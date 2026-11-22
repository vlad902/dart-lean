module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraHomog
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Words, letter contents and the position-symmetric forms `W(n)` in `K⟨x, y, z⟩`

Word-combinatorics layer for Smoktunowicz's nil algebra whose polynomial ring is not nil
(A. Smoktunowicz, *Polynomial rings over nil rings need not be nil*, J. Algebra **233** (2000)
427–436, §3), in the matrix form of E. R. Puczyłowski and A. Smoktunowicz, *A polynomial ring that
is Jacobson radical and not nil*, Israel J. Math. **124** (2001) 317–325.

`A = FA K (Fin 3)` is the free algebra on three letters (`x, y, z = 0, 1, 2`).  For a triple
`n : Fin 3 → ℤ`, `W n` is the sum of all words whose letter content is `n` (zero if some entry is
negative).  The two facts used downstream are Smoktunowicz's Lemma 7:

* `W_split` (Lemma 7(b)): `W n = ∑_{a ∈ T p} W a * W (n - a)` when `n` has total `p + q`;
* `eq_zero_of_sum_W_mul` (Lemma 7(a)): the `W a`, `a ∈ T p`, are left-independent over `A`.

Also: the linear extension `lin` of a function on words, and an induction principle for
homogeneous elements.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA

/-- Words in three letters. -/
abbrev Wd := FreeMonoid (Fin 3)

instance : DecidableEq Wd := fun a b => decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm

variable {K : Type*} [Field K]

/-- The word `w` as an element of the free algebra. -/
noncomputable abbrev ofW (w : Wd) : FA K (Fin 3) := single w 1

theorem ofW_mul (u v : Wd) : (ofW u * ofW v : FA K (Fin 3)) = ofW (u * v) := by
  simp [ofW, single_mul_single]

theorem isHomog_ofW (w : Wd) : IsHomog (ofW w : FA K (Fin 3)) w.toList.length := by
  intro v hv
  have : v = w := by
    by_contra h
    simp [ofW, coeff_single, h] at hv
  rw [this]

theorem isHomog_smul {x : FA K (Fin 3)} {m : ℕ} (c : K) (hx : IsHomog x m) :
    IsHomog (c • x) m := by
  intro w hw
  refine hx w ?_
  rw [Finsupp.mem_support_iff] at hw ⊢
  intro h
  apply hw
  simp [h]

theorem isHomog_add {x y : FA K (Fin 3)} {m : ℕ} (hx : IsHomog x m) (hy : IsHomog y m) :
    IsHomog (x + y) m := by
  intro w hw
  rw [Finsupp.mem_support_iff] at hw
  by_cases h : x.coeff w = 0
  · exact hy w (Finsupp.mem_support_iff.mpr (by simpa [h] using hw))
  · exact hx w (Finsupp.mem_support_iff.mpr h)

theorem isHomog_sum {ι : Type*} (s : Finset ι) (f : ι → FA K (Fin 3)) {m : ℕ}
    (h : ∀ i ∈ s, IsHomog (f i) m) : IsHomog (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero (K := K) (σ := Fin 3) m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomog_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem isHomog_neg {x : FA K (Fin 3)} {m : ℕ} (hx : IsHomog x m) : IsHomog (-x) m := by
  simpa using isHomog_smul (-1 : K) hx

theorem isHomog_sub {x y : FA K (Fin 3)} {m : ℕ} (hx : IsHomog x m) (hy : IsHomog y m) :
    IsHomog (x - y) m := by
  rw [sub_eq_add_neg]; exact isHomog_add hx (isHomog_neg hy)

/-- The homogeneous elements of degree `m`, as a subspace. -/
def Hs (K : Type*) [Field K] (m : ℕ) : Submodule K (FA K (Fin 3)) where
  carrier := {x | IsHomog x m}
  add_mem' := isHomog_add
  zero_mem' := isHomog_zero m
  smul_mem' c _ hx := isHomog_smul c hx

theorem mem_Hs {m : ℕ} {x : FA K (Fin 3)} : x ∈ Hs K m ↔ IsHomog x m := Iff.rfl

theorem coeff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → FA K (Fin 3)) (w : Wd) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  simp [coeff_sum, Finsupp.finsetSum_apply]

theorem eq_sum_ofW (x : FA K (Fin 3)) :
    x = ∑ w ∈ x.coeff.support, x.coeff w • ofW w := by
  ext w
  simp only [ofW, coeff_sum, coeff_smul, coeff_single, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with h <;> simp_all

/-- **Induction on a homogeneous element** through its words. -/
theorem IsHomog.induction {P : FA K (Fin 3) → Prop} {m : ℕ} {x : FA K (Fin 3)}
    (hx : IsHomog x m) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hw : ∀ (w : Wd) (c : K), w.toList.length = m → P (c • ofW w)) : P x := by
  rw [eq_sum_ofW x]
  exact Finset.sum_induction _ P hadd h0 fun w hws => hw w _ (hx w hws)

/-! ### Linear extension from words -/

/-- The linear map `A → M` taking the value `φ w` on the word `w`. -/
noncomputable def lin {M : Type*} [AddCommGroup M] [Module K M] (φ : Wd → M) :
    FA K (Fin 3) →ₗ[K] M :=
  (MonoidAlgebra.basis Wd K).constr K φ

@[simp] theorem lin_ofW {M : Type*} [AddCommGroup M] [Module K M] (φ : Wd → M) (w : Wd) :
    lin (K := K) φ (ofW w) = φ w := by
  have := (MonoidAlgebra.basis Wd K).constr_basis K φ w
  simpa [lin] using this

theorem lin_smul_ofW {M : Type*} [AddCommGroup M] [Module K M] (φ : Wd → M) (w : Wd) (c : K) :
    lin (K := K) φ (c • ofW w) = c • φ w := by
  rw [map_smul, lin_ofW]

/-! ### Words of a given length -/

/-- All words of length `k`. -/
noncomputable def wordsLen (k : ℕ) : Finset Wd :=
  (Finset.univ : Finset (Fin k → Fin 3)).image fun f => FreeMonoid.ofList (List.ofFn f)

theorem mem_wordsLen {k : ℕ} {w : Wd} : w ∈ wordsLen k ↔ w.toList.length = k := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp (show w ∈ Finset.image _ _ from h)
    simp
  · intro h
    refine Finset.mem_image.mpr ⟨fun i : Fin k => w.toList.get ⟨i, by
      have : w.toList.length = k := h
      omega⟩, Finset.mem_univ _, ?_⟩
    apply FreeMonoid.ext
    have hk : w.toList.length = k := h
    subst hk
    exact List.ofFn_get _

/-! ### Letter content -/

/-- The letter content of a word, as an integer triple. -/
def cnt (w : Wd) : Fin 3 → ℤ := fun a => (w.toList.count a : ℤ)

/-- Total of a triple. -/
def tot (n : Fin 3 → ℤ) : ℤ := n 0 + n 1 + n 2

theorem tot_add (a b : Fin 3 → ℤ) : tot (a + b) = tot a + tot b := by
  simp only [tot, Pi.add_apply]; ring

theorem tot_sub (a b : Fin 3 → ℤ) : tot (a - b) = tot a - tot b := by
  simp only [tot, Pi.sub_apply]; ring

theorem cnt_mul (u v : Wd) : cnt (u * v) = cnt u + cnt v := by
  funext a
  simp [cnt, FreeMonoid.toList_mul, List.count_append]

theorem cnt_nonneg (w : Wd) (i : Fin 3) : 0 ≤ cnt w i := by
  simp [cnt]

theorem tot_cnt (w : Wd) : tot (cnt w) = w.toList.length := by
  change tot (cnt (FreeMonoid.ofList w.toList)) = (w.toList.length : ℤ)
  generalize w.toList = l
  induction l with
  | nil => simp [tot, cnt]
  | cons b l ih =>
    have h : cnt (FreeMonoid.ofList (b :: l)) =
        cnt (FreeMonoid.of b) + cnt (FreeMonoid.ofList l) := by
      rw [← cnt_mul]; rfl
    rw [h, tot_add, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have : tot (cnt (FreeMonoid.of b)) = 1 := by
      fin_cases b <;> simp [tot, cnt, FreeMonoid.toList_of]
    omega

/-! ### The position-symmetric forms -/

/-- Words with content `n`. -/
noncomputable def wordsOf (n : Fin 3 → ℤ) : Finset Wd :=
  (wordsLen (tot n).toNat).filter fun w => cnt w = n

theorem mem_wordsOf {n : Fin 3 → ℤ} {w : Wd} : w ∈ wordsOf n ↔ cnt w = n := by
  simp only [wordsOf, Finset.mem_filter, mem_wordsLen, and_iff_right_iff_imp]
  rintro rfl
  rw [tot_cnt]; simp

theorem length_of_mem_wordsOf {n : Fin 3 → ℤ} {w : Wd} (h : w ∈ wordsOf n) :
    (w.toList.length : ℤ) = tot n := by
  rw [← tot_cnt, mem_wordsOf.mp h]

/-- `W n`: the sum of all words of letter content `n`. -/
noncomputable def W (K : Type*) [Field K] (n : Fin 3 → ℤ) : FA K (Fin 3) :=
  ∑ w ∈ wordsOf n, ofW w

theorem coeff_W (n : Fin 3 → ℤ) (w : Wd) :
    (W K n).coeff w = if cnt w = n then 1 else 0 := by
  simp only [W, ofW, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', mem_wordsOf]

theorem isHomog_W {n : Fin 3 → ℤ} {m : ℕ} (hn : tot n = m) : IsHomog (W K n) m := by
  refine isHomog_sum _ _ fun w hw => ?_
  have := length_of_mem_wordsOf hw
  have h2 := isHomog_ofW (K := K) w
  rwa [show w.toList.length = m by omega] at h2

theorem W_eq_zero_of_neg {n : Fin 3 → ℤ} {i : Fin 3} (hi : n i < 0) : W K n = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  have := cnt_nonneg w i
  rw [mem_wordsOf.mp hw] at this
  omega

/-- Nonnegative triples of total `p`. -/
noncomputable def T (p : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) p).filter fun n => tot n = p

theorem mem_T {p : ℕ} {n : Fin 3 → ℤ} : n ∈ T p ↔ (∀ i, 0 ≤ n i) ∧ tot n = p := by
  simp only [T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h, ht⟩; exact ⟨fun i => (h i).1, ht⟩
  · rintro ⟨h, ht⟩
    refine ⟨fun i => ⟨h i, ?_⟩, ht⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [tot] at ht
    fin_cases i <;> simp <;> omega

theorem cnt_mem_T (w : Wd) : cnt w ∈ T w.toList.length :=
  mem_T.mpr ⟨cnt_nonneg w, tot_cnt w⟩

/-! ### Prefixes and suffixes -/

/-- The first `p` letters. -/
def tk (p : ℕ) (w : Wd) : Wd := FreeMonoid.ofList (w.toList.take p)

/-- All but the first `p` letters. -/
def dr (p : ℕ) (w : Wd) : Wd := FreeMonoid.ofList (w.toList.drop p)

@[simp] theorem tk_mul_dr (p : ℕ) (w : Wd) : tk p w * dr p w = w := by
  apply FreeMonoid.ext
  simp [tk, dr, FreeMonoid.toList_mul]

theorem length_tk {p : ℕ} {w : Wd} (h : p ≤ w.toList.length) : (tk p w).toList.length = p := by
  simp only [tk, FreeMonoid.toList_ofList, List.length_take]
  exact min_eq_left h

theorem length_dr (p : ℕ) (w : Wd) : (dr p w).toList.length = w.toList.length - p := by
  simp [dr]

theorem tk_mul {p : ℕ} {u v : Wd} (h : u.toList.length = p) : tk p (u * v) = u := by
  apply FreeMonoid.ext
  simp only [tk, FreeMonoid.toList_ofList, FreeMonoid.toList_mul]
  subst h
  exact List.take_left

theorem dr_mul {p : ℕ} {u v : Wd} (h : u.toList.length = p) : dr p (u * v) = v := by
  apply FreeMonoid.ext
  simp only [dr, FreeMonoid.toList_ofList, FreeMonoid.toList_mul]
  subst h
  exact List.drop_left

theorem length_mul (u v : Wd) : (u * v).toList.length = u.toList.length + v.toList.length :=
  by simp [FreeMonoid.toList_mul]

/-! ### Lemma 7(b): splitting `W n` -/

/-- **Smoktunowicz, Lemma 7(b).** -/
theorem W_split (p q : ℕ) (n : Fin 3 → ℤ) (hn : tot n = p + q) :
    W K n = ∑ a ∈ T p, W K a * W K (n - a) := by
  classical
  simp only [W, Finset.sum_mul_sum, ofW_mul]
  simp_rw [← Finset.sum_product' (f := fun u v => (ofW (K := K) (u * v)))]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => x.2.1 * x.2.2)
    (fun w _ => ⟨cnt (tk p w), (tk p w, dr p w)⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, u, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, mem_wordsOf] at hx ⊢
    rw [cnt_mul, hx.2.1, hx.2.2]; abel
  · intro w hw
    have hlen := length_of_mem_wordsOf hw
    have hp : p ≤ w.toList.length := by omega
    simp only [Finset.mem_sigma, Finset.mem_product, mem_wordsOf]
    refine ⟨?_, ?_⟩
    · have := cnt_mem_T (tk p w)
      rwa [length_tk hp] at this
    · have h2 := cnt_mul (tk p w) (dr p w)
      rw [tk_mul_dr, mem_wordsOf.mp hw] at h2
      simp [h2]
  · rintro ⟨a, u, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, mem_wordsOf] at hx
    have hu : u.toList.length = p := by
      have h1 := tot_cnt u
      rw [hx.2.1, (mem_T.mp hx.1).2] at h1
      omega
    simp only [tk_mul hu, dr_mul hu, hx.2.1]
  · intro w _
    simp

/-! ### Lemma 7(a): left independence of the `W a` -/

/-- A word of content `a`, for a nonnegative triple `a`. -/
def wordOf (a : Fin 3 → ℤ) : Wd :=
  FreeMonoid.ofList (List.replicate (a 0).toNat 0 ++ List.replicate (a 1).toNat 1 ++
    List.replicate (a 2).toNat 2)

theorem cnt_wordOf {a : Fin 3 → ℤ} (ha : ∀ i, 0 ≤ a i) : cnt (wordOf a) = a := by
  funext i
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  fin_cases i <;> simp [cnt, wordOf, List.count_replicate] <;> omega

theorem coeff_ofW_mul_self (u v : Wd) (y : FA K (Fin 3)) :
    (ofW u * y).coeff (u * v) = y.coeff v := by
  rw [ofW, coeff_single_mul_eq_mul_coeff v, one_mul]
  intro m' _
  exact ⟨fun h => mul_left_cancel h, fun h => h ▸ rfl⟩

theorem coeff_ofW_mul_of_ne {u u' v : Wd} (y : FA K (Fin 3))
    (hlen : u'.toList.length = u.toList.length) (h : u' ≠ u) : (ofW u' * y).coeff (u * v) = 0 := by
  rw [ofW, coeff_single_mul_of_forall_mul_ne]
  intro d hd
  apply h
  have := congrArg (tk u.toList.length) hd
  rwa [tk_mul hlen, tk_mul rfl] at this

/-- **Smoktunowicz, Lemma 7(a).** -/
theorem eq_zero_of_sum_W_mul {p : ℕ} (y : (Fin 3 → ℤ) → FA K (Fin 3))
    (h : ∑ a ∈ T p, W K a * y a = 0) : ∀ a ∈ T p, y a = 0 := by
  intro a ha
  obtain ⟨ha0, hat⟩ := mem_T.mp ha
  set u := wordOf a
  have hcu : cnt u = a := cnt_wordOf ha0
  have hul : u.toList.length = p := by
    have := tot_cnt u; rw [hcu, hat] at this; omega
  ext v
  have hv := congrArg (fun z : FA K (Fin 3) => z.coeff (u * v)) h
  simp only [coeff_finsetSum, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hv
  rw [Finset.sum_eq_single a] at hv
  · simp only [W, Finset.sum_mul, coeff_finsetSum] at hv
    rw [Finset.sum_eq_single u] at hv
    · rw [coeff_ofW_mul_self] at hv
      simpa using hv
    · intro u' hu' hne
      have := length_of_mem_wordsOf hu'
      exact coeff_ofW_mul_of_ne _ (by omega) hne
    · intro hu; exact absurd (mem_wordsOf.mpr hcu) hu
  · intro b hb hba
    simp only [W, Finset.sum_mul, coeff_finsetSum]
    refine Finset.sum_eq_zero fun u' hu' => ?_
    have hl := length_of_mem_wordsOf hu'
    rw [(mem_T.mp hb).2] at hl
    refine coeff_ofW_mul_of_ne _ (by omega) ?_
    rintro rfl
    exact hba ((mem_wordsOf.mp hu').symm.trans hcu)
  · intro h'; exact absurd ha h'

end R_100234

end DartLean
