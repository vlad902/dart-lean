module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import DartLean.Slop.Divisibility.PrincipalIdealOfLeftDiv
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Algebra.Field.IsField

@[expose] public section

open SkewMonoidAlgebra Multiplicative

namespace DartLean

/-- The **twisted (skew) Laurent polynomial ring** `k[t, t⁻¹; σ]` over a field `k`, where `σ` is
the automorphism given by the action of `ofAdd 1 : Multiplicative ℤ`.  Multiplication is
determined by `t * a = σ(a) * t`. -/
abbrev SkewLaurent (k : Type*) [Field k] [MulSemiringAction (Multiplicative ℤ) k] : Type _ :=
  SkewMonoidAlgebra k (Multiplicative ℤ)

namespace SkewLaurent

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-- `σ^n a`, the `n`-th iterate of the twisting automorphism applied to `a`. -/
abbrev sg (n : ℤ) (a : k) : k := (Multiplicative.ofAdd n) • a

/-- The monomial `t^n`. -/
noncomputable def T (n : ℤ) : SkewLaurent k := single (ofAdd n) 1

/-- The constant Laurent polynomial `a`. -/
noncomputable def Cc (a : k) : SkewLaurent k := single 1 a

lemma T_def (n : ℤ) : (T n : SkewLaurent k) = single (ofAdd n) 1 := rfl

lemma Cc_def (a : k) : (Cc a : SkewLaurent k) = single (ofAdd (0 : ℤ)) a := rfl

/-- The coefficient of `t^n`. -/
def cf (f : SkewLaurent k) (n : ℤ) : k := f.coeff (ofAdd n)

@[simp] lemma sg_zero (a : k) : sg 0 a = a := by simp [sg]

lemma sg_add (m n : ℤ) (a : k) : sg (m + n) a = sg m (sg n a) := by
  rw [sg, sg, sg, ofAdd_add, mul_smul]

@[simp] lemma sg_one_eq (n : ℤ) : sg n (1 : k) = 1 := smul_one _

@[simp] lemma sg_mul (n : ℤ) (a b : k) : sg n (a * b) = sg n a * sg n b := smul_mul' _ _ _

@[simp] lemma sg_zero_eq (n : ℤ) : sg n (0 : k) = 0 := smul_zero _

lemma sg_injective (n : ℤ) : Function.Injective (sg (k := k) n) :=
  fun _ _ h => (MulAction.injective (ofAdd n)) h

@[simp] lemma sg_eq_zero_iff {n : ℤ} {a : k} : sg n a = 0 ↔ a = 0 :=
  ⟨fun h => sg_injective n (by simpa using h), fun h => by simp [h]⟩

lemma sg_surjective (n : ℤ) : Function.Surjective (sg (k := k) n) := by
  intro a
  exact ⟨sg (-n) a, by rw [← sg_add]; simp⟩

@[simp] lemma cf_zero (n : ℤ) : cf (0 : SkewLaurent k) n = 0 := rfl

@[simp] lemma cf_add (f g : SkewLaurent k) (n : ℤ) : cf (f + g) n = cf f n + cf g n := by
  simp [cf, coeff_add]

@[simp] lemma cf_neg (f : SkewLaurent k) (n : ℤ) : cf (-f) n = - cf f n := by
  have : cf (f + -f) n = 0 := by simp [cf]
  rw [cf_add] at this; exact eq_neg_of_add_eq_zero_right this

@[simp] lemma cf_sub (f g : SkewLaurent k) (n : ℤ) : cf (f - g) n = cf f n - cf g n := by
  rw [sub_eq_add_neg, cf_add, cf_neg, sub_eq_add_neg]

lemma cf_single (m : ℤ) (a : k) (n : ℤ) :
    cf (single (ofAdd m) a) n = if n = m then a else 0 := by
  classical
  simp only [cf, coeff_single, Finsupp.single_apply]
  by_cases h : n = m
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (by simpa [Multiplicative.ofAdd.injective.eq_iff] using fun hh => h hh.symm)]

lemma ext_cf {f g : SkewLaurent k} (h : ∀ n : ℤ, cf f n = cf g n) : f = g := by
  refine SkewMonoidAlgebra.ext fun a => ?_
  simpa [cf] using h (toAdd a)

@[simp] lemma cf_T (m n : ℤ) : cf (T m : SkewLaurent k) n = if n = m then 1 else 0 :=
  cf_single m 1 n

@[simp] lemma cf_Cc (a : k) (n : ℤ) : cf (Cc a) n = if n = 0 then a else 0 := by
  rw [Cc_def, cf_single]

lemma single_eq_Cc_mul_T (m : ℤ) (a : k) : single (ofAdd m) a = Cc a * T m := by
  rw [Cc_def, T_def, single_mul_single]
  simp

@[simp] lemma T_zero : (T 0 : SkewLaurent k) = 1 := rfl

@[simp] lemma T_mul_T (m n : ℤ) : (T m : SkewLaurent k) * T n = T (m + n) := by
  rw [T_def, T_def, T_def, single_mul_single]
  simp [← ofAdd_add]

@[simp] lemma Cc_mul_Cc (a b : k) : (Cc a : SkewLaurent k) * Cc b = Cc (a * b) := by
  rw [Cc_def, Cc_def, Cc_def, single_mul_single]
  simp

@[simp] lemma Cc_one : (Cc 1 : SkewLaurent k) = 1 := rfl

@[simp] lemma Cc_zero : (Cc 0 : SkewLaurent k) = 0 := by
  rw [Cc_def]; exact single_zero _

lemma T_mul_Cc (n : ℤ) (a : k) : (T n : SkewLaurent k) * Cc a = Cc (sg n a) * T n := by
  rw [T_def, Cc_def, Cc_def, single_mul_single, single_mul_single]
  simp [sg]

/-! ### Support, degree and order -/

/-- The support of `f` as a `Finset ℤ`. -/
noncomputable def zsupp (f : SkewLaurent k) : Finset ℤ := f.support.image toAdd

lemma mem_zsupp {f : SkewLaurent k} {n : ℤ} : n ∈ zsupp f ↔ cf f n ≠ 0 := by
  simp only [zsupp, Finset.mem_image, mem_support_iff, cf]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨ofAdd n, h, rfl⟩

lemma zsupp_eq_empty_iff {f : SkewLaurent k} : zsupp f = ∅ ↔ f = 0 := by
  constructor
  · intro h
    refine ext_cf fun n => ?_
    by_contra hn
    exact absurd (mem_zsupp.2 (by simpa using hn)) (by simp [h])
  · rintro rfl; simp [zsupp]

lemma zsupp_nonempty {f : SkewLaurent k} (hf : f ≠ 0) : (zsupp f).Nonempty :=
  Finset.nonempty_of_ne_empty fun h => hf (zsupp_eq_empty_iff.1 h)

/-- The degree (top exponent) of a nonzero Laurent polynomial; junk value `0` at `0`. -/
noncomputable def deg (f : SkewLaurent k) : ℤ :=
  if h : (zsupp f).Nonempty then (zsupp f).max' h else 0

/-- The order (bottom exponent) of a nonzero Laurent polynomial; junk value `0` at `0`. -/
noncomputable def ord (f : SkewLaurent k) : ℤ :=
  if h : (zsupp f).Nonempty then (zsupp f).min' h else 0

/-- The width `deg f - ord f`, the Euclidean size function on the skew Laurent ring. -/
noncomputable def width (f : SkewLaurent k) : ℕ := (deg f - ord f).toNat

lemma cf_deg_ne_zero {f : SkewLaurent k} (hf : f ≠ 0) : cf f (deg f) ≠ 0 := by
  rw [deg, dite_eq_left (zsupp_nonempty hf)]
  exact mem_zsupp.1 ((zsupp f).max'_mem _)

lemma cf_ord_ne_zero {f : SkewLaurent k} (hf : f ≠ 0) : cf f (ord f) ≠ 0 := by
  rw [ord, dite_eq_left (zsupp_nonempty hf)]
  exact mem_zsupp.1 ((zsupp f).min'_mem _)

lemma le_deg {f : SkewLaurent k} {n : ℤ} (h : cf f n ≠ 0) : n ≤ deg f := by
  have hf : f ≠ 0 := by rintro rfl; simp at h
  rw [deg, dite_eq_left (zsupp_nonempty hf)]
  exact (zsupp f).le_max' n (mem_zsupp.2 h)

lemma ord_le {f : SkewLaurent k} {n : ℤ} (h : cf f n ≠ 0) : ord f ≤ n := by
  have hf : f ≠ 0 := by rintro rfl; simp at h
  rw [ord, dite_eq_left (zsupp_nonempty hf)]
  exact (zsupp f).min'_le n (mem_zsupp.2 h)

lemma ord_le_deg {f : SkewLaurent k} (hf : f ≠ 0) : ord f ≤ deg f :=
  le_deg (cf_ord_ne_zero hf)

/-- `f` is supported in the interval `[a, b]`. -/
def SuppIn (f : SkewLaurent k) (a b : ℤ) : Prop := ∀ n : ℤ, cf f n ≠ 0 → a ≤ n ∧ n ≤ b

lemma suppIn_self {f : SkewLaurent k} (_hf : f ≠ 0) : SuppIn f (ord f) (deg f) :=
  fun _ h => ⟨ord_le h, le_deg h⟩

lemma SuppIn.mono {f : SkewLaurent k} {a b a' b' : ℤ} (h : SuppIn f a b)
    (ha : a' ≤ a) (hb : b ≤ b') : SuppIn f a' b' :=
  fun n hn => ⟨ha.trans (h n hn).1, ((h n hn).2).trans hb⟩

lemma SuppIn.deg_le {f : SkewLaurent k} {a b : ℤ} (h : SuppIn f a b) (hf : f ≠ 0) : deg f ≤ b :=
  (h _ (cf_deg_ne_zero hf)).2

lemma SuppIn.le_ord {f : SkewLaurent k} {a b : ℤ} (h : SuppIn f a b) (hf : f ≠ 0) : a ≤ ord f :=
  (h _ (cf_ord_ne_zero hf)).1

lemma SuppIn.width_le {f : SkewLaurent k} {a b : ℤ} (h : SuppIn f a b) :
    (width f : ℤ) ≤ max 0 (b - a) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [width, deg, ord, zsupp]
  · have h1 := h.deg_le hf
    have h2 := h.le_ord hf
    have h3 := ord_le_deg hf
    simp only [width]
    omega

lemma suppIn_zero (a b : ℤ) : SuppIn (0 : SkewLaurent k) a b := by intro n hn; simp at hn

lemma SuppIn.sub {f g : SkewLaurent k} {a b : ℤ} (hf : SuppIn f a b) (hg : SuppIn g a b) :
    SuppIn (f - g) a b := by
  intro n hn
  rw [cf_sub] at hn
  by_cases h : cf f n = 0
  · exact hg n (by intro h'; rw [h, h'] at hn; simp at hn)
  · exact hf n h

lemma suppIn_single {a : k} {m : ℤ} : SuppIn (single (ofAdd m) a) m m := by
  intro n hn
  rw [cf_single] at hn
  by_cases h : n = m
  · omega
  · rw [ite_eq_right h] at hn; exact absurd rfl hn

lemma suppIn_T (m : ℤ) : SuppIn (T m : SkewLaurent k) m m := suppIn_single
lemma suppIn_Cc (a : k) : SuppIn (Cc a : SkewLaurent k) 0 0 := suppIn_single

/-! ### The multiplication formula -/

lemma cf_mul (f g : SkewLaurent k) (m : ℤ) :
    cf (f * g) m = ∑ i ∈ zsupp f, cf f i * sg i (cf g (m - i)) := by
  rw [cf, coeff_mul_left, Finsupp.sum, zsupp,
    Finset.sum_image (fun x _ y _ h => toAdd.injective h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ofAdd (toAdd a) = a := rfl
  have h2 : a⁻¹ * ofAdd m = ofAdd (m - toAdd a) := by
    apply Multiplicative.toAdd.injective
    change toAdd (a⁻¹ * ofAdd m) = m - toAdd a
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    omega
  rw [h2]
  simp only [cf, sg, h1]

lemma SuppIn.mul {f g : SkewLaurent k} {a b c d : ℤ} (hf : SuppIn f a b) (hg : SuppIn g c d) :
    SuppIn (f * g) (a + c) (b + d) := by
  intro m hm
  by_contra hcon
  refine hm ?_
  rw [cf_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := hf i (mem_zsupp.1 hi)
  have : cf g (m - i) = 0 := by
    by_contra h
    have := hg _ h
    omega
  rw [this]
  simp

lemma cf_mul_top {f g : SkewLaurent k} {a b c d : ℤ} (hf : SuppIn f a b) (hg : SuppIn g c d) :
    cf (f * g) (b + d) = cf f b * sg b (cf g d) := by
  rw [cf_mul]
  by_cases hb : cf f b = 0
  · rw [hb, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := hf i (mem_zsupp.1 hi)
    have hne : i ≠ b := by rintro rfl; exact (mem_zsupp.1 hi) hb
    have : cf g (b + d - i) = 0 := by
      by_contra h
      have := hg _ h
      omega
    rw [this]; simp
  · rw [Finset.sum_eq_single b]
    · simp
    · intro i hi hne
      have hi' := hf i (mem_zsupp.1 hi)
      have : cf g (b + d - i) = 0 := by
        by_contra h
        have := hg _ h
        omega
      rw [this]; simp
    · intro h; exact absurd (mem_zsupp.2 hb) h

lemma cf_mul_bot {f g : SkewLaurent k} {a b c d : ℤ} (hf : SuppIn f a b) (hg : SuppIn g c d) :
    cf (f * g) (a + c) = cf f a * sg a (cf g c) := by
  rw [cf_mul]
  by_cases ha : cf f a = 0
  · rw [ha, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := hf i (mem_zsupp.1 hi)
    have hne : i ≠ a := by rintro rfl; exact (mem_zsupp.1 hi) ha
    have : cf g (a + c - i) = 0 := by
      by_contra h
      have := hg _ h
      omega
    rw [this]; simp
  · rw [Finset.sum_eq_single a]
    · simp
    · intro i hi hne
      have hi' := hf i (mem_zsupp.1 hi)
      have : cf g (a + c - i) = 0 := by
        by_contra h
        have := hg _ h
        omega
      rw [this]; simp
    · intro h; exact absurd (mem_zsupp.2 ha) h

/-! ### `SkewLaurent k` is a domain -/

instance : NoZeroDivisors (SkewLaurent k) := by
  constructor
  intro f g h
  by_contra hcon
  push Not at hcon
  obtain ⟨hf, hg⟩ := hcon
  have := cf_mul_top (suppIn_self hf) (suppIn_self hg)
  rw [h] at this
  simp only [cf_zero] at this
  exact (mul_ne_zero (cf_deg_ne_zero hf) (by simpa using cf_deg_ne_zero hg)) this.symm

instance : IsDomain (SkewLaurent k) := IsDomain.mk

lemma deg_mul {f g : SkewLaurent k} (hf : f ≠ 0) (hg : g ≠ 0) :
    deg (f * g) = deg f + deg g := by
  have hne : f * g ≠ 0 := mul_ne_zero hf hg
  have h1 : cf (f * g) (deg f + deg g) ≠ 0 := by
    rw [cf_mul_top (suppIn_self hf) (suppIn_self hg)]
    exact mul_ne_zero (cf_deg_ne_zero hf) (by simpa using cf_deg_ne_zero hg)
  have h2 := ((suppIn_self hf).mul (suppIn_self hg)).deg_le hne
  exact le_antisymm h2 (le_deg h1)

lemma ord_mul {f g : SkewLaurent k} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord (f * g) = ord f + ord g := by
  have hne : f * g ≠ 0 := mul_ne_zero hf hg
  have h1 : cf (f * g) (ord f + ord g) ≠ 0 := by
    rw [cf_mul_bot (suppIn_self hf) (suppIn_self hg)]
    exact mul_ne_zero (cf_ord_ne_zero hf) (by simpa using cf_ord_ne_zero hg)
  have h2 := ((suppIn_self hf).mul (suppIn_self hg)).le_ord hne
  exact le_antisymm (ord_le h1) h2

lemma width_mul {f g : SkewLaurent k} (hf : f ≠ 0) (hg : g ≠ 0) :
    width (f * g) = width f + width g := by
  have h1 := ord_le_deg hf
  have h2 := ord_le_deg hg
  simp only [width, deg_mul hf hg, ord_mul hf hg]
  omega

/-! ### Units and monomials -/

lemma deg_single {a : k} (ha : a ≠ 0) (m : ℤ) : deg (single (ofAdd m) a : SkewLaurent k) = m := by
  have h : cf (single (ofAdd m) a : SkewLaurent k) m ≠ 0 := by rw [cf_single]; simpa using ha
  exact le_antisymm ((suppIn_single).deg_le (by rintro h0; rw [h0] at h; simp at h)) (le_deg h)

lemma ord_single {a : k} (ha : a ≠ 0) (m : ℤ) : ord (single (ofAdd m) a : SkewLaurent k) = m := by
  have h : cf (single (ofAdd m) a : SkewLaurent k) m ≠ 0 := by rw [cf_single]; simpa using ha
  exact le_antisymm (ord_le h) ((suppIn_single).le_ord (by rintro h0; rw [h0] at h; simp at h))

lemma width_single {a : k} (ha : a ≠ 0) (m : ℤ) :
    width (single (ofAdd m) a : SkewLaurent k) = 0 := by
  simp [width, deg_single ha, ord_single ha]

lemma isUnit_single {a : k} (ha : a ≠ 0) (m : ℤ) :
    IsUnit (single (ofAdd m) a : SkewLaurent k) := by
  have h1 : ofAdd m * ofAdd (-m) = (1 : Multiplicative ℤ) := by rw [← ofAdd_add]; simp
  have h1' : ofAdd (-m) * ofAdd m = (1 : Multiplicative ℤ) := by rw [← ofAdd_add]; simp
  refine isUnit_iff_exists.2 ⟨single (ofAdd (-m)) (sg (-m) a⁻¹), ?_, ?_⟩
  · rw [single_mul_single, h1]
    have h2 : a * (ofAdd m) • (sg (-m) a⁻¹) = 1 := by
      change a * sg m (sg (-m) a⁻¹) = 1
      rw [← sg_add]; simp [mul_inv_cancel₀ ha]
    rw [h2]; rfl
  · rw [single_mul_single, h1']
    have h2 : sg (-m) a⁻¹ * (ofAdd (-m)) • a = 1 := by
      change sg (-m) a⁻¹ * sg (-m) a = 1
      rw [← sg_mul]; simp [inv_mul_cancel₀ ha]
    rw [h2]; rfl

lemma isUnit_T (m : ℤ) : IsUnit (T m : SkewLaurent k) := isUnit_single one_ne_zero m

@[simp] lemma deg_T (m : ℤ) : deg (T m : SkewLaurent k) = m := deg_single one_ne_zero m
@[simp] lemma ord_T (m : ℤ) : ord (T m : SkewLaurent k) = m := ord_single one_ne_zero m

lemma T_ne_zero (m : ℤ) : (T m : SkewLaurent k) ≠ 0 := by
  intro hc
  have h := cf_T m m (k := k)
  rw [hc] at h; simp at h

@[simp] lemma T_mul_T_neg (m : ℤ) : (T m : SkewLaurent k) * T (-m) = 1 := by simp

@[simp] lemma T_neg_mul_T (m : ℤ) : (T (-m) : SkewLaurent k) * T m = 1 := by simp

@[simp] lemma width_one : width (1 : SkewLaurent k) = 0 := width_single one_ne_zero 0

lemma width_eq_zero_of_isUnit {f : SkewLaurent k} (hf : IsUnit f) : width f = 0 := by
  obtain ⟨u, rfl⟩ := hf
  have h1 : (u : SkewLaurent k) ≠ 0 := u.ne_zero
  have h2 : (↑u⁻¹ : SkewLaurent k) ≠ 0 := u⁻¹.ne_zero
  have := width_mul h1 h2
  rw [show (u : SkewLaurent k) * ↑u⁻¹ = 1 from u.mul_inv, width_one] at this
  omega

lemma eq_single_of_width_eq_zero {f : SkewLaurent k} (hf : f ≠ 0) (h : width f = 0) :
    f = single (ofAdd (deg f)) (cf f (deg f)) := by
  have hdo : deg f = ord f := by
    have := ord_le_deg hf
    simp only [width] at h
    omega
  refine ext_cf fun n => ?_
  rw [cf_single]
  by_cases hn : n = deg f
  · rw [ite_eq_left hn, hn]
  · rw [ite_eq_right hn]
    by_contra hc
    have h1 := le_deg hc
    have h2 := ord_le hc
    omega

lemma isUnit_of_width_eq_zero {f : SkewLaurent k} (hf : f ≠ 0) (h : width f = 0) : IsUnit f := by
  rw [eq_single_of_width_eq_zero hf h]
  exact isUnit_single (cf_deg_ne_zero hf) _

/-! ### The division algorithm -/

/-- One step of top reduction: kill the coefficient in degree `N`. -/
lemma reduce_top_step {f h : SkewLaurent k} {n N : ℤ} (hfs : SuppIn f 0 n) (hfn : cf f n ≠ 0)
    (hhs : SuppIn h 0 N) (hnN : n ≤ N) : ∃ q, SuppIn (h - q * f) 0 (N - 1) := by
  refine ⟨single (ofAdd (N - n)) (cf h N * (sg (N - n) (cf f n))⁻¹), ?_⟩
  set q : SkewLaurent k := single (ofAdd (N - n)) (cf h N * (sg (N - n) (cf f n))⁻¹) with hq
  have hqs : SuppIn q (N - n) (N - n) := suppIn_single
  have hqf : SuppIn (q * f) 0 N := by
    have := hqs.mul hfs
    exact this.mono (by omega) (by omega)
  have hcq : cf q (N - n) = cf h N * (sg (N - n) (cf f n))⁻¹ := by
    rw [hq, cf_single]; simp
  have hcqf : cf (q * f) N = cf h N := by
    have := cf_mul_top hqs hfs
    rw [show N - n + n = N by omega] at this
    rw [this, hcq]
    exact inv_mul_cancel_right₀ (by simpa using hfn) _
  intro m hm
  rw [cf_sub] at hm
  have h1 : 0 ≤ m ∧ m ≤ N := by
    by_cases hc : cf h m = 0
    · have : cf (q * f) m ≠ 0 := by intro hz; rw [hc, hz] at hm; simp at hm
      exact hqf m this
    · exact hhs m hc
  refine ⟨h1.1, ?_⟩
  rcases lt_or_eq_of_le h1.2 with hlt | heq
  · omega
  · exfalso; rw [heq, hcqf] at hm; simp at hm

lemma reduce_top {f : SkewLaurent k} {n : ℤ} (hfs : SuppIn f 0 n) (hfn : cf f n ≠ 0) (_hn : 0 ≤ n) :
    ∀ (N : ℤ) (h : SkewLaurent k), SuppIn h 0 N → ∃ q, SuppIn (h - q * f) 0 (n - 1) := by
  intro N
  rcases le_or_gt N (n - 1) with hle | hgt
  · exact fun h hh => ⟨0, by simpa using hh.mono le_rfl hle⟩
  · -- strong induction on `(N - n).toNat`
    obtain ⟨j, hj⟩ : ∃ j : ℕ, N = n + j := ⟨(N - n).toNat, by omega⟩
    subst hj
    clear hgt
    induction j with
    | zero =>
      intro h hh
      obtain ⟨q, hq⟩ := reduce_top_step hfs hfn (by simpa using hh) le_rfl
      exact ⟨q, by simpa using hq⟩
    | succ j ih =>
      intro h hh
      obtain ⟨q₁, hq₁⟩ := reduce_top_step hfs hfn
        (show SuppIn h 0 (n + (j + 1 : ℕ)) by exact_mod_cast hh) (by push_cast; omega)
      obtain ⟨q₂, hq₂⟩ := ih (h - q₁ * f) (by
        refine hq₁.mono le_rfl ?_
        push_cast; omega)
      refine ⟨q₁ + q₂, ?_⟩
      have : h - (q₁ + q₂) * f = h - q₁ * f - q₂ * f := by rw [add_mul]; abel
      rw [this]; exact hq₂

/-- One step of bottom reduction: kill the coefficient in degree `m < 0`. -/
lemma reduce_bot_step {f h : SkewLaurent k} {n m N : ℤ} (hfs : SuppIn f 0 n) (hf0 : cf f 0 ≠ 0)
    (hhs : SuppIn h m N) : ∃ q, SuppIn (h - q * f) (m + 1) (max N (m + n)) := by
  refine ⟨single (ofAdd m) (cf h m * (sg m (cf f 0))⁻¹), ?_⟩
  set q : SkewLaurent k := single (ofAdd m) (cf h m * (sg m (cf f 0))⁻¹) with hq
  have hqs : SuppIn q m m := suppIn_single
  have hqf : SuppIn (q * f) m (m + n) := by
    have := hqs.mul hfs
    exact this.mono (by omega) (by omega)
  have hcq : cf q m = cf h m * (sg m (cf f 0))⁻¹ := by rw [hq, cf_single]; simp
  have hcqf : cf (q * f) m = cf h m := by
    have := cf_mul_bot hqs hfs
    rw [show m + 0 = m by omega] at this
    rw [this, hcq]
    exact inv_mul_cancel_right₀ (by simpa using hf0) _
  intro j hj
  rw [cf_sub] at hj
  have h1 : m ≤ j ∧ j ≤ max N (m + n) := by
    by_cases hc : cf h j = 0
    · have : cf (q * f) j ≠ 0 := by intro hz; rw [hc, hz] at hj; simp at hj
      have := hqf j this
      exact ⟨this.1, le_trans this.2 (le_max_right _ _)⟩
    · have := hhs j hc
      exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩
  refine ⟨?_, h1.2⟩
  rcases lt_or_eq_of_le h1.1 with hlt | heq
  · omega
  · exfalso; rw [← heq, hcqf] at hj; simp at hj

lemma reduce_bot {f : SkewLaurent k} {n : ℤ} (hfs : SuppIn f 0 n) (hf0 : cf f 0 ≠ 0) (_hn : 0 ≤ n) :
    ∀ (j : ℕ) (m N : ℤ) (h : SkewLaurent k), m = -(j : ℤ) → SuppIn h m N →
      ∃ q, SuppIn (h - q * f) 0 (max N n) := by
  intro j
  induction j with
  | zero =>
    intro m N h hm hh
    exact ⟨0, by simpa using hh.mono (by omega) (le_max_left _ _)⟩
  | succ j ih =>
    intro m N h hm hh
    obtain ⟨q₁, hq₁⟩ := reduce_bot_step hfs hf0 hh
    obtain ⟨q₂, hq₂⟩ := ih (m + 1) (max N (m + n)) (h - q₁ * f) (by push_cast at hm ⊢; omega) hq₁
    refine ⟨q₁ + q₂, ?_⟩
    have he : h - (q₁ + q₂) * f = h - q₁ * f - q₂ * f := by rw [add_mul]; abel
    rw [he]
    refine hq₂.mono le_rfl ?_
    have hm0 : m ≤ 0 := by omega
    exact max_le (max_le (le_max_left _ _)
      (le_trans (by omega : m + n ≤ n) (le_max_right N n))) (le_max_right _ _)

lemma exists_reduce {f : SkewLaurent k} {n : ℤ} (hfs : SuppIn f 0 n) (hf0 : cf f 0 ≠ 0)
    (hfn : cf f n ≠ 0) (hn : 0 ≤ n) (h : SkewLaurent k) :
    ∃ q, SuppIn (h - q * f) 0 (n - 1) := by
  obtain ⟨m, N, hm, hN, hh⟩ : ∃ m N : ℤ, m ≤ 0 ∧ 0 ≤ N ∧ SuppIn h m N := by
    rcases eq_or_ne h 0 with rfl | hne
    · exact ⟨0, 0, le_rfl, le_rfl, suppIn_zero 0 0⟩
    · exact ⟨min (ord h) 0, max (deg h) 0, min_le_right _ _, le_max_right _ _,
        (suppIn_self hne).mono (min_le_left _ _) (le_max_left _ _)⟩
  obtain ⟨q₁, hq₁⟩ := reduce_bot hfs hf0 hn (-m).toNat m N h (by omega) hh
  obtain ⟨q₂, hq₂⟩ := reduce_top hfs hfn hn (max N n) (h - q₁ * f) hq₁
  refine ⟨q₁ + q₂, ?_⟩
  have he : h - (q₁ + q₂) * f = h - q₁ * f - q₂ * f := by rw [add_mul]; abel
  rw [he]; exact hq₂

/-- **Left division with remainder** in the skew Laurent ring, with the `width` as the size
function. -/
theorem exists_leftDiv (g : SkewLaurent k) (hg : g ≠ 0) (p : SkewLaurent k) :
    ∃ d r : SkewLaurent k, p = d * g + r ∧ (r = 0 ∨ width r < width g) := by
  set g₀ : SkewLaurent k := T (-(ord g)) * g with hg₀def
  have hT : (T (-(ord g)) : SkewLaurent k) ≠ 0 := T_ne_zero _
  have hg₀ : g₀ ≠ 0 := mul_ne_zero hT hg
  have hordg₀ : ord g₀ = 0 := by
    rw [hg₀def, ord_mul hT hg, ord_T]; omega
  have hdegg₀ : deg g₀ = (width g : ℤ) := by
    have h1 := ord_le_deg hg
    rw [hg₀def, deg_mul hT hg, deg_T]
    simp only [width]; omega
  set n : ℤ := (width g : ℤ) with hn
  have hns : SuppIn g₀ 0 n := by
    have := suppIn_self hg₀
    rw [hordg₀, hdegg₀] at this; exact this
  have hf0 : cf g₀ 0 ≠ 0 := by have := cf_ord_ne_zero hg₀; rwa [hordg₀] at this
  have hfn : cf g₀ n ≠ 0 := by have := cf_deg_ne_zero hg₀; rwa [hdegg₀] at this
  obtain ⟨q, hq⟩ := exists_reduce hns hf0 hfn (by positivity) p
  refine ⟨q * T (-(ord g)), p - q * g₀, ?_, ?_⟩
  · rw [mul_assoc, ← hg₀def]; abel
  · rcases eq_or_ne (p - q * g₀) 0 with h0 | h0
    · exact Or.inl h0
    · right
      have := hq.width_le
      have hwg : 0 < width g := by
        obtain ⟨j, hj⟩ := (zsupp_nonempty h0)
        have := hq j (mem_zsupp.1 hj)
        omega
      omega

instance : IsPrincipalIdealRing (SkewLaurent k) :=
  DartLean.isPrincipalIdealRing_of_leftDiv width (fun g hg p => exists_leftDiv g hg p)

/-! ### Decomposition into monomials -/

lemma cf_sum {ι : Type*} (s : Finset ι) (F : ι → SkewLaurent k) (m : ℤ) :
    cf (∑ i ∈ s, F i) m = ∑ i ∈ s, cf (F i) m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cf_add, ih]

@[simp] lemma Cc_add (a b : k) : (Cc (a + b) : SkewLaurent k) = Cc a + Cc b := by
  rw [Cc_def, Cc_def, Cc_def, single_add]

lemma Cc_sum {ι : Type*} (s : Finset ι) (F : ι → k) :
    (Cc (∑ i ∈ s, F i) : SkewLaurent k) = ∑ i ∈ s, Cc (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Cc_add, ih]

@[simp] lemma Cc_eq_zero_iff {a : k} : (Cc a : SkewLaurent k) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg (fun z => cf z 0) h
    simpa using this
  · rintro rfl; simp

lemma cf_Cc_mul_T (a : k) (j m : ℤ) :
    cf ((Cc a : SkewLaurent k) * T j) m = if m = j then a else 0 := by
  rw [← single_eq_Cc_mul_T, cf_single]

/-- A Laurent polynomial supported in `[0, n]` is the sum of its monomials. -/
lemma eq_sum_range {f : SkewLaurent k} {n : ℕ} (hf : SuppIn f 0 n) :
    f = ∑ j ∈ Finset.range (n + 1), (Cc (cf f j) : SkewLaurent k) * T (j : ℤ) := by
  classical
  refine ext_cf fun m => ?_
  rw [cf_sum]
  simp only [cf_Cc_mul_T]
  by_cases hm : 0 ≤ m ∧ m ≤ (n : ℤ)
  · obtain ⟨j₀, rfl⟩ : ∃ j₀ : ℕ, m = (j₀ : ℤ) := ⟨m.toNat, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro b _ hne
      rw [ite_eq_right]
      exact fun hc => hne (by exact_mod_cast hc.symm)
    · intro hc
      exact absurd (Finset.mem_range.2 (by exact_mod_cast (by omega : j₀ < n + 1))) hc
  · have h0 : cf f m = 0 := by by_contra hc; exact hm (hf m hc)
    rw [h0]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rw [ite_eq_right]
    intro hc
    rw [hc] at hm
    exact hm ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)⟩

/-! ### The one-dimensional modules `L ⧸ L(t - c)` -/

/-- The generator `t - c` of a maximal left ideal. -/
noncomputable def gen (c : k) : SkewLaurent k := T 1 - Cc c

lemma cf_gen (c : k) (m : ℤ) : cf (gen c) m = if m = 1 then 1 else (if m = 0 then -c else 0) := by
  rw [gen, cf_sub, cf_T, cf_Cc]
  by_cases h1 : m = 1
  · subst h1; norm_num
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h0 : m = 0 <;> simp [h0]

lemma suppIn_gen (c : k) : SuppIn (gen c) 0 1 := by
  intro m hm
  rw [cf_gen] at hm
  by_cases h1 : m = 1
  · omega
  · rw [ite_eq_right h1] at hm
    by_cases h0 : m = 0
    · omega
    · rw [ite_eq_right h0] at hm; exact absurd rfl hm

lemma gen_ne_zero (c : k) : (gen c : SkewLaurent k) ≠ 0 := by
  intro hc
  have h := cf_gen c 1 (k := k)
  rw [hc] at h; simp at h

lemma deg_gen (c : k) : deg (gen c) = 1 := by
  have h : cf (gen c) 1 ≠ 0 := by rw [cf_gen]; simp
  exact le_antisymm ((suppIn_gen c).deg_le (gen_ne_zero c)) (le_deg h)

lemma ord_gen {c : k} (hc : c ≠ 0) : ord (gen c) = 0 := by
  have h : cf (gen c) 0 ≠ 0 := by rw [cf_gen]; simpa using hc
  exact le_antisymm (ord_le h) ((suppIn_gen c).le_ord (gen_ne_zero c))

lemma width_gen {c : k} (hc : c ≠ 0) : width (gen c) = 1 := by
  simp [width, deg_gen, ord_gen hc]

lemma mem_span_singleton_iff {x y : SkewLaurent k} :
    x ∈ Ideal.span {y} ↔ ∃ u, u * y = x := by
  rw [Ideal.span, Submodule.mem_span_singleton]
  simp [smul_eq_mul]

/-- The `1`-cocycle `γ` recording the action of `tⁱ` on `L ⧸ L(t - c) ≅ k`. -/
noncomputable def gam (c : k) : ℕ → k
  | 0 => 1
  | (i + 1) => sg 1 (gam c i) * c

lemma gam_ne_zero {c : k} (hc : c ≠ 0) : ∀ i, gam c i ≠ 0
  | 0 => one_ne_zero
  | (i + 1) => by
      rw [gam]
      exact mul_ne_zero (by simpa using gam_ne_zero hc i) hc

/-- `tⁱ ≡ γᵢ` modulo `L(t - c)`. -/
lemma T_sub_Cc_gam_mem (c : k) : ∀ i : ℕ,
    (T (i : ℤ) : SkewLaurent k) - Cc (gam c i) ∈ Ideal.span {gen c}
  | 0 => by simp [gam]
  | (i + 1) => by
      have h1 : (T ((i : ℤ) + 1) : SkewLaurent k) - Cc (gam c (i + 1))
          = T 1 * (T (i : ℤ) - Cc (gam c i))
            + Cc (sg 1 (gam c i)) * gen c := by
        rw [gam, gen, mul_sub, mul_sub, T_mul_Cc, Cc_mul_Cc, T_mul_T]
        rw [show (1 : ℤ) + (i : ℤ) = (i : ℤ) + 1 by omega]
        abel
      have h2 : ((i : ℕ) + 1 : ℕ) = ((i : ℤ) + 1 : ℤ) := by push_cast; ring
      rw [show ((((i : ℕ) + 1 : ℕ) : ℤ)) = (i : ℤ) + 1 by push_cast; ring, h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (T_sub_Cc_gam_mem c i))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

/-- Multiplying a constant by `e` and reducing modulo `L(t - c)`: the result is the value at `a`
of the "twisted additive polynomial" attached to `e`. -/
lemma mul_Cc_sub_mem {e : SkewLaurent k} {d : ℕ} (he : SuppIn e 0 d) (c a : k) :
    e * Cc a - Cc (∑ j ∈ Finset.range (d + 1), cf e j * gam c j * sg (j : ℤ) a)
      ∈ Ideal.span {gen c} := by
  have hdecomp : e * Cc a
      = ∑ j ∈ Finset.range (d + 1), (Cc (cf e j * sg (j : ℤ) a) : SkewLaurent k) * T (j : ℤ) := by
    conv_lhs => rw [eq_sum_range he]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, T_mul_Cc, ← mul_assoc, Cc_mul_Cc]
  rw [hdecomp, Cc_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  have : (Cc (cf e j * sg (j : ℤ) a) : SkewLaurent k) * T (j : ℤ)
      - Cc (cf e j * gam c j * sg (j : ℤ) a)
      = Cc (cf e j * sg (j : ℤ) a) * (T (j : ℤ) - Cc (gam c j)) := by
    rw [mul_sub, Cc_mul_Cc]
    congr 2
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (T_sub_Cc_gam_mem c j)

lemma Cc_mem_span_gen_iff {c a : k} (hc : c ≠ 0) :
    (Cc a : SkewLaurent k) ∈ Ideal.span {gen c} ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨u, hu⟩ := mem_span_singleton_iff.1 h
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hu
      exact ha (Cc_eq_zero_iff.1 hu.symm)
    have hw := width_mul hu0 (gen_ne_zero c)
    rw [hu, Cc_def, width_single ha, width_gen hc] at hw
    omega
  · rintro rfl; simp

/-! ### Divisibility of proper cyclic modules -/

/-- The *twisted additive polynomial surjectivity* hypothesis: over a field with a Frobenius-like
twist, every nonzero twisted additive polynomial `∑ βⱼ σʲ(a)` takes every value. -/
def AdditiveSurjective (k : Type*) [Field k] [MulSemiringAction (Multiplicative ℤ) k] : Prop :=
  ∀ (β : ℕ → k) (d : ℕ), β d ≠ 0 → ∀ b : k, ∃ a : k,
    ∑ j ∈ Finset.range (d + 1), β j * sg (j : ℤ) a = b

/-- The *twisted additive polynomial root* hypothesis: a twisted additive polynomial with nonzero
constant and leading terms has a nonzero root, in the `γ`-twisted form used to split off a
right factor `t - c`. -/
def AdditiveRoot (k : Type*) [Field k] [MulSemiringAction (Multiplicative ℤ) k] : Prop :=
  ∀ (α : ℕ → k) (n : ℕ), 1 ≤ n → α 0 ≠ 0 → α n ≠ 0 →
    ∃ c : k, c ≠ 0 ∧ ∑ j ∈ Finset.range (n + 1), α j * gam c j = 0

/-- Every `L`-module `L ⧸ L(t - c)` is divisible: `e` acts surjectively for every `e ≠ 0`. -/
lemma exists_sub_mul_mem_span_gen (hAP : AdditiveSurjective k) {c : k} (hc : c ≠ 0)
    {e : SkewLaurent k} (he : e ≠ 0) (m : SkewLaurent k) :
    ∃ y, m - e * y ∈ Ideal.span {gen c} := by
  set r : ℤ := ord e with hr
  set e₀ : SkewLaurent k := T (-r) * e with he₀def
  have he₀ : e₀ ≠ 0 := mul_ne_zero (T_ne_zero _) he
  have horde₀ : ord e₀ = 0 := by rw [he₀def, ord_mul (T_ne_zero _) he, ord_T]; omega
  have hdege₀ : deg e₀ = (width e : ℤ) := by
    have h1 := ord_le_deg he
    rw [he₀def, deg_mul (T_ne_zero _) he, deg_T]
    simp only [width]; omega
  set d : ℕ := width e with hd
  have hes : SuppIn e₀ 0 d := by
    have := suppIn_self he₀; rw [horde₀, hdege₀] at this; exact this
  have hed : cf e₀ (d : ℤ) ≠ 0 := by have := cf_deg_ne_zero he₀; rwa [hdege₀] at this
  -- reduce `T (-r) * m` modulo `L (t - c)` to a constant
  have hgs : SuppIn (gen c) 0 1 := suppIn_gen c
  have hg0 : cf (gen c) 0 ≠ 0 := by rw [cf_gen]; simpa using hc
  have hg1 : cf (gen c) 1 ≠ 0 := by rw [cf_gen]; simp
  obtain ⟨q, hq⟩ := exists_reduce hgs hg0 hg1 zero_le_one (T (-r) * m)
  set b : k := cf (T (-r) * m - q * gen c) 0 with hb
  have hconst : T (-r) * m - q * gen c = Cc b := by
    refine ext_cf fun j => ?_
    rw [cf_Cc]
    by_cases h0 : j = 0
    · rw [ite_eq_left h0, h0, hb]
    · rw [ite_eq_right h0]
      by_contra hcc
      have := hq j hcc
      omega
  -- solve the additive polynomial equation
  obtain ⟨a, ha⟩ := hAP (fun j => cf e₀ j * gam c j) d
    (mul_ne_zero hed (gam_ne_zero hc d)) b
  refine ⟨Cc a, ?_⟩
  have key : T (-r) * (m - e * Cc a) ∈ Ideal.span {gen c} := by
    have h1 : T (-r) * (m - e * Cc a) = (T (-r) * m - q * gen c) - (e₀ * Cc a - Cc b)
        + q * gen c - Cc b := by
      rw [he₀def, mul_sub, mul_assoc]
      abel
    have h2 : e₀ * Cc a - Cc b ∈ Ideal.span {gen c} := by
      have := mul_Cc_sub_mem hes c a
      rwa [show (∑ j ∈ Finset.range (d + 1), cf e₀ j * gam c j * sg (j : ℤ) a) = b from ha] at this
    rw [h1, hconst]
    have : (Cc b : SkewLaurent k) - (e₀ * Cc a - Cc b) + q * gen c - Cc b
        = q * gen c - (e₀ * Cc a - Cc b) := by abel
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) h2
  have := Ideal.mul_mem_left (Ideal.span {gen c}) (T r) key
  rwa [← mul_assoc, T_mul_T, show r + -r = 0 by omega, T_zero, one_mul] at this

/-- **The key divisibility theorem.**  Every proper cyclic left module `L ⧸ L f` (`f ≠ 0`) is
divisible: for every `e ≠ 0` and every `m`, some `y` satisfies `m ≡ e y (mod L f)`. -/
theorem exists_sub_mul_mem_span (hAP : AdditiveSurjective k) (hAR : AdditiveRoot k) :
    ∀ (n : ℕ) (f : SkewLaurent k), f ≠ 0 → width f = n →
      ∀ e : SkewLaurent k, e ≠ 0 → ∀ m : SkewLaurent k, ∃ y, m - e * y ∈ Ideal.span {f} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hwf e he m
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · -- `f` is a unit
      obtain ⟨u, hu⟩ := isUnit_of_width_eq_zero hf (by omega)
      refine ⟨0, ?_⟩
      rw [mul_zero, sub_zero]
      exact mem_span_singleton_iff.2 ⟨m * ↑u⁻¹, by rw [mul_assoc, ← hu]; simp⟩
    · -- normalise `f` so that it is supported in `[0, n]`
      set f₀ : SkewLaurent k := T (-(ord f)) * f with hf₀def
      have hf₀ : f₀ ≠ 0 := mul_ne_zero (T_ne_zero _) hf
      have hordf₀ : ord f₀ = 0 := by rw [hf₀def, ord_mul (T_ne_zero _) hf, ord_T]; omega
      have hdegf₀ : deg f₀ = (n : ℤ) := by
        have h1 := ord_le_deg hf
        rw [hf₀def, deg_mul (T_ne_zero _) hf, deg_T, ← hwf]
        simp only [width]; omega
      have hspan : Ideal.span {f₀} = Ideal.span ({f} : Set (SkewLaurent k)) := by
        apply le_antisymm
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          exact mem_span_singleton_iff.2 ⟨T (-(ord f)), rfl⟩
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          refine mem_span_singleton_iff.2 ⟨T (ord f), ?_⟩
          rw [hf₀def, ← mul_assoc, T_mul_T, show ord f + -(ord f) = 0 by omega, T_zero, one_mul]
      have hfs : SuppIn f₀ 0 n := by
        have := suppIn_self hf₀; rw [hordf₀, hdegf₀] at this; exact this
      have hf0 : cf f₀ 0 ≠ 0 := by have := cf_ord_ne_zero hf₀; rwa [hordf₀] at this
      have hfn : cf f₀ (n : ℤ) ≠ 0 := by have := cf_deg_ne_zero hf₀; rwa [hdegf₀] at this
      -- split off a right factor `t - c`
      obtain ⟨c, hc, hroot⟩ := hAR (fun j => cf f₀ j) n hn1 (by simpa using hf0) hfn
      have hfmem : f₀ ∈ Ideal.span {gen c} := by
        have := mul_Cc_sub_mem hfs c 1
        simp only [sg_one_eq, mul_one] at this
        rw [hroot] at this
        simpa using this
      obtain ⟨h, hh⟩ := mem_span_singleton_iff.1 hfmem
      have hh0 : h ≠ 0 := by rintro rfl; rw [zero_mul] at hh; exact hf₀ hh.symm
      have hwf₀ : width f₀ = n := by simp only [width, hordf₀, hdegf₀]; omega
      have hwidth : width h + 1 = n := by
        have := width_mul hh0 (gen_ne_zero c)
        rw [hh, width_gen hc, hwf₀] at this
        omega
      -- divisibility of the simple quotient, then the inductive step
      obtain ⟨y₀, hy₀⟩ := exists_sub_mul_mem_span_gen hAP hc he m
      obtain ⟨z, hz⟩ := mem_span_singleton_iff.1 hy₀
      obtain ⟨w, hw⟩ := ih (width h) (by omega) h hh0 rfl e he z
      obtain ⟨v, hv⟩ := mem_span_singleton_iff.1 hw
      refine ⟨y₀ + w * gen c, ?_⟩
      rw [← hspan]
      refine mem_span_singleton_iff.2 ⟨v, ?_⟩
      calc v * f₀ = v * (h * gen c) := by rw [hh]
        _ = (v * h) * gen c := by rw [mul_assoc]
        _ = (z - e * w) * gen c := by rw [hv]
        _ = z * gen c - (e * w) * gen c := by rw [sub_mul]
        _ = (m - e * y₀) - e * (w * gen c) := by rw [hz, mul_assoc]
        _ = m - e * (y₀ + w * gen c) := by rw [mul_add]; abel

/-! ### Proper cyclic modules are injective -/

/-- Every nonzero quotient `L ⧸ I` is an injective `L`-module: `L` is a left principal ideal
domain, so Baer's criterion only has to be checked on principal left ideals, where it is exactly
the divisibility statement `exists_sub_mul_mem_span`. -/
theorem injective_quotient (hAP : AdditiveSurjective k) (hAR : AdditiveRoot k)
    {I : Ideal (SkewLaurent k)} (hI : I ≠ ⊥) :
    Module.Injective (SkewLaurent k) ((SkewLaurent k) ⧸ I) := by
  obtain ⟨f, hfI, hf⟩ := Submodule.ne_bot_iff I |>.1 hI
  have hsub : Ideal.span {f} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfI
  refine Module.Baer.injective ?_
  intro J φ
  obtain ⟨g, hgJ⟩ := (IsPrincipalIdealRing.principal J)
  rcases eq_or_ne g 0 with rfl | hg0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [hgJ] at hx
      simpa using hx
    subst hx0
    simp only [LinearMap.zero_apply]
    have : (⟨0, hx⟩ : J) = 0 := Subtype.ext rfl
    rw [this, map_zero]
  · have hgmem : g ∈ J := by rw [hgJ]; exact Ideal.subset_span rfl
    obtain ⟨m₀, hm₀⟩ := Submodule.Quotient.mk_surjective I (φ ⟨g, hgmem⟩)
    obtain ⟨y, hy⟩ := exists_sub_mul_mem_span hAP hAR (width f) f hf rfl g hg0 m₀
    refine ⟨LinearMap.toSpanSingleton _ _ (Submodule.Quotient.mk y : (SkewLaurent k) ⧸ I),
      fun x hx => ?_⟩
    have hkey : φ ⟨g, hgmem⟩ = g • (Submodule.Quotient.mk y : (SkewLaurent k) ⧸ I) := by
      rw [← hm₀]
      have : (Submodule.Quotient.mk (g * y) : (SkewLaurent k) ⧸ I)
          = g • (Submodule.Quotient.mk y : (SkewLaurent k) ⧸ I) := rfl
      rw [← this, Submodule.Quotient.eq]
      exact hsub hy
    have hx' : x ∈ Ideal.span ({g} : Set (SkewLaurent k)) := by rw [hgJ] at hx; exact hx
    obtain ⟨u, hux⟩ := mem_span_singleton_iff.1 hx'
    have hxe : (⟨x, hx⟩ : J) = u • ⟨g, hgmem⟩ := Subtype.ext hux.symm
    rw [hxe, map_smul, hkey, ← hux]
    simp [LinearMap.toSpanSingleton_apply, mul_smul]

/-- **`SkewLaurent k` is a left PCI ring** as soon as the twisted additive polynomial hypotheses
hold: every proper cyclic left module is injective. -/
theorem forall_proper_cyclic_injective (hAP : AdditiveSurjective k) (hAR : AdditiveRoot k) :
    ∀ I : Ideal (SkewLaurent k),
      ¬ Nonempty (((SkewLaurent k) ⧸ I) ≃ₗ[SkewLaurent k] SkewLaurent k) →
        Module.Injective (SkewLaurent k) ((SkewLaurent k) ⧸ I) := by
  intro I hI
  refine injective_quotient hAP hAR ?_
  rintro rfl
  exact hI ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩

/-! ### `SkewLaurent k` is not a division ring, hence not self-injective -/

/-- `t - 1` is not a unit, so `SkewLaurent k` is not a division ring. -/
lemma not_isUnit_gen_one : ¬ IsUnit (gen (1 : k)) := by
  intro h
  have := width_eq_zero_of_isUnit h
  rw [width_gen one_ne_zero] at this
  omega

/-- `SkewLaurent k` is not left self-injective: the map `L (t-1) → L`, `x (t-1) ↦ x`, does not
extend, since `t - 1` is not invertible. -/
theorem not_baer_self : ¬ Module.Baer (SkewLaurent k) (SkewLaurent k) := by
  intro hB
  set g : SkewLaurent k := gen 1 with hgdef
  have hg0 : g ≠ 0 := gen_ne_zero 1
  -- right multiplication by `g` is a left-linear injection `L → L`
  let rm : SkewLaurent k →ₗ[SkewLaurent k] SkewLaurent k :=
    { toFun := fun x => x * g
      map_add' := fun a b => by simp [add_mul]
      map_smul' := fun a b => by simp [mul_assoc] }
  have hrm : ∀ x, rm x = x * g := fun _ => rfl
  have hinj : Function.Injective rm := fun a b hab => by
    rw [hrm, hrm] at hab; exact mul_right_cancel₀ hg0 hab
  have hrange : LinearMap.range rm = Ideal.span {g} := by
    ext y
    simp only [LinearMap.mem_range, hrm, mem_span_singleton_iff]
  let e := LinearEquiv.ofInjective rm hinj
  let e' : (Ideal.span {g} : Ideal (SkewLaurent k)) ≃ₗ[SkewLaurent k] SkewLaurent k :=
    (LinearEquiv.ofEq _ _ hrange.symm).trans e.symm
  obtain ⟨φ', hφ'⟩ := hB (Ideal.span {g}) e'.toLinearMap
  have hgmem : g ∈ Ideal.span ({g} : Set (SkewLaurent k)) := Ideal.subset_span rfl
  have h1 : e' ⟨g, hgmem⟩ = 1 := by
    change e.symm _ = 1
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change (g : SkewLaurent k) = rm 1
    rw [hrm, one_mul]
  have h2 : φ' g = 1 := by
    have := hφ' g hgmem
    rw [this]; exact h1
  have h3 : g * φ' 1 = 1 := by
    have : φ' (g • (1 : SkewLaurent k)) = g • φ' 1 := map_smul φ' g 1
    simpa [h2] using this.symm
  have hc0 : φ' 1 ≠ 0 := by rintro hz; rw [hz, mul_zero] at h3; exact one_ne_zero h3.symm
  have := width_mul hg0 hc0
  rw [h3, width_one, hgdef, width_gen one_ne_zero] at this
  omega

end SkewLaurent

end DartLean
