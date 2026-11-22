module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Homogeneous components of a free algebra

`FA K σ = MonoidAlgebra K (FreeMonoid σ)` is graded by word length.  This file isolates the
projection `FA.hpart n` onto the degree-`n` part and the handful of facts about it needed to
identify the associated graded ring of the augmentation filtration with `FA K σ` itself:

* `FA.IsHomog x n` — every word occurring in `x` has length exactly `n`;
* `FA.hpart_mul` — `hpart (a + b) (x * y) = hpart a x * hpart b y` when `x` (resp. `y`) involves
  only words of length `≥ a` (resp. `≥ b`): the multiplication of the associated graded ring is
  the multiplication of `FA K σ`;
* `FA.hpart_mul_isHomog` — `hpart n (x * y) = hpart (n - b) x * y` for homogeneous `y` of
  degree `b ≤ n`, which is how a homogeneous relation is extracted from an inhomogeneous one.

These are the facts used in `DartLean/Slop/Rings/R_192/Order.lean` to transfer Cohn's weak
algorithm from `ℚ⟨X, Y⟩` to the *inverse* weak algorithm of the Magnus algebra `ℚ⟪X, Y⟫`.
-/

namespace DartLean

namespace FA

open MonoidAlgebra Finsupp

variable {K : Type*} [Field K] {σ : Type*}

/-! ### The degree-`n` projection -/

/-- The degree-`n` homogeneous component of an element of the free algebra: keep only the words
of length `n`. -/
noncomputable def hpart (n : ℕ) : FA K σ →ₗ[K] FA K σ where
  toFun f := .ofCoeff (Finsupp.filter (fun w => w.toList.length = n) f.coeff)
  map_add' f g := by ext w; by_cases h : w.toList.length = n <;> simp [h]
  map_smul' c f := by ext w; by_cases h : w.toList.length = n <;> simp [h]

@[simp] theorem coeff_hpart (n : ℕ) (f : FA K σ) (w : FreeMonoid σ) :
    (hpart n f).coeff w = if w.toList.length = n then f.coeff w else 0 := by
  simp [hpart, Finsupp.filter_apply]

theorem mem_support_hpart {n : ℕ} {f : FA K σ} {w : FreeMonoid σ}
    (hw : w ∈ (hpart n f).coeff.support) : w.toList.length = n ∧ w ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff, coeff_hpart] at hw
  by_cases h : w.toList.length = n
  · exact ⟨h, Finsupp.mem_support_iff.mpr (by simpa [h] using hw)⟩
  · simp [h] at hw

/-- `x` involves no word of length `n`. -/
def NoDeg (x : FA K σ) (n : ℕ) : Prop := ∀ w ∈ x.coeff.support, w.toList.length ≠ n

theorem hpart_eq_zero_iff {n : ℕ} {x : FA K σ} : hpart n x = 0 ↔ NoDeg x n := by
  constructor
  · intro h w hw hlen
    have := congrArg (fun z : FA K σ => z.coeff w) h
    simp only [coeff_hpart, hlen, ite_true] at this
    exact (Finsupp.mem_support_iff.mp hw) (by simpa using this)
  · intro h
    refine eq_zero_of_support_empty fun w hw => ?_
    obtain ⟨hlen, hws⟩ := mem_support_hpart hw
    exact h w hws hlen

/-- `x` is homogeneous of degree `n`: every word occurring in it has length exactly `n`. -/
def IsHomog (x : FA K σ) (n : ℕ) : Prop := ∀ w ∈ x.coeff.support, w.toList.length = n

theorem isHomog_hpart (n : ℕ) (x : FA K σ) : IsHomog (hpart n x) n :=
  fun _ hw => (mem_support_hpart hw).1

theorem hpart_eq_self {n : ℕ} {x : FA K σ} (hx : IsHomog x n) : hpart n x = x := by
  ext w
  rw [coeff_hpart]
  by_cases h : w.toList.length = n
  · simp [h]
  · simp only [h, ite_false]
    by_contra hcon
    exact h (hx w (Finsupp.mem_support_iff.mpr fun hz => hcon hz.symm))

theorem isHomog_zero (n : ℕ) : IsHomog (0 : FA K σ) n := by intro w hw; simp at hw

theorem lowDeg_of_isHomog {x : FA K σ} {n : ℕ} (hx : IsHomog x n) : LowDeg x n :=
  fun w hw => le_of_eq (hx w hw).symm

/-- A product of homogeneous elements is homogeneous, of the sum of the degrees. -/
theorem isHomog_mul {x y : FA K σ} {a b : ℕ} (hx : IsHomog x a) (hy : IsHomog y b) :
    IsHomog (x * y) (a + b) := by
  classical
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset x y hw)
  rw [FreeMonoid.toList_mul, List.length_append, hx u hu, hy v hv]

/-- Only words of length `n` matter to `hpart n`, so an element with no word of length `n`
is invisible to it. -/
theorem hpart_eq_zero_of_noDeg {n : ℕ} {x : FA K σ} (h : NoDeg x n) : hpart n x = 0 :=
  hpart_eq_zero_iff.mpr h

theorem hpart_eq_zero_of_lowDeg {m n : ℕ} {x : FA K σ} (hx : LowDeg x n) (hmn : m < n) :
    hpart m x = 0 :=
  hpart_eq_zero_iff.mpr fun w hw hlen => by have := hx w hw; omega

/-- Removing the degree-`n` part of an element that involves only words of length `≥ n` leaves
only words of length `≥ n + 1`. -/
theorem lowDeg_sub_hpart {n : ℕ} {x : FA K σ} (hx : LowDeg x n) :
    LowDeg (x - hpart n x) (n + 1) := by
  intro w hw
  have hcoeff : (x - hpart n x).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hws : w ∈ x.coeff.support := by
    refine Finsupp.mem_support_iff.mpr fun hz => hcoeff ?_
    have : (hpart n x).coeff w = 0 := by rw [coeff_hpart, hz]; simp
    simp [hz, this]
  have h1 := hx w hws
  by_cases h : w.toList.length = n
  · exfalso
    apply hcoeff
    have : (hpart n x).coeff w = x.coeff w := by rw [coeff_hpart, h]; simp
    simp [this]
  · omega

/-- **The graded multiplication.**  If `x` involves only words of length `≥ a` and `y` only
words of length `≥ b`, the degree-`(a + b)` part of `x * y` is the product of the leading
parts. -/
theorem hpart_mul {a b : ℕ} {x y : FA K σ} (hx : LowDeg x a) (hy : LowDeg y b) :
    hpart (a + b) (x * y) = hpart a x * hpart b y := by
  set x₀ := hpart a x with hx₀
  set y₀ := hpart b y with hy₀
  have hx' : LowDeg (x - x₀) (a + 1) := lowDeg_sub_hpart hx
  have hy' : LowDeg (y - y₀) (b + 1) := lowDeg_sub_hpart hy
  have hexp : x * y = x₀ * y₀ + (x₀ * (y - y₀) + ((x - x₀) * y₀ + (x - x₀) * (y - y₀))) := by
    noncomm_ring
  rw [hexp, map_add, map_add, map_add]
  have h1 : hpart (a + b) (x₀ * y₀) = x₀ * y₀ :=
    hpart_eq_self (isHomog_mul (isHomog_hpart a x) (isHomog_hpart b y))
  have h2 : hpart (a + b) (x₀ * (y - y₀)) = 0 :=
    hpart_eq_zero_of_lowDeg (lowDeg_mul (lowDeg_of_isHomog (isHomog_hpart a x)) hy') (by omega)
  have h3 : hpart (a + b) ((x - x₀) * y₀) = 0 :=
    hpart_eq_zero_of_lowDeg (lowDeg_mul hx' (lowDeg_of_isHomog (isHomog_hpart b y))) (by omega)
  have h4 : hpart (a + b) ((x - x₀) * (y - y₀)) = 0 :=
    hpart_eq_zero_of_lowDeg (lowDeg_mul hx' hy') (by omega)
  rw [h1, h2, h3, h4]
  simp

/-- Extracting a homogeneous relation: for homogeneous `y` of degree `b ≤ n`, the degree-`n`
part of `x * y` only sees the degree-`(n - b)` part of `x`. -/
theorem hpart_mul_isHomog {n b : ℕ} (hbn : b ≤ n) {x y : FA K σ} (hy : IsHomog y b) :
    hpart n (x * y) = hpart (n - b) x * y := by
  set x₀ := hpart (n - b) x with hx₀
  have hkey : NoDeg ((x - x₀) * y) n := by
    classical
    intro w hw hlen
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      Finset.mem_mul.mp (support_coeff_mul_subset (x - x₀) y hw)
    have hvlen := hy v hv
    have hulen : u.toList.length = n - b := by
      rw [FreeMonoid.toList_mul, List.length_append, hvlen] at hlen; omega
    have : hpart (n - b) (x - x₀) = 0 := by
      rw [map_sub, hx₀, hpart_eq_self (isHomog_hpart _ x), sub_self]
    exact (hpart_eq_zero_iff.mp this) u hu hulen
  have hexp : x * y = x₀ * y + (x - x₀) * y := by noncomm_ring
  have hhom : IsHomog (x₀ * y) n := by
    have h := isHomog_mul (isHomog_hpart (n - b) x) hy
    rwa [Nat.sub_add_cancel hbn] at h
  rw [hexp, map_add, hpart_eq_zero_of_noDeg hkey, add_zero, hpart_eq_self hhom]

/-- An element of degree `< n` has no degree-`n` part. -/
theorem hpart_eq_zero_of_degFn_lt {n : ℕ} {z : FA K σ} (h : degFn z < (n : WithBot ℕ)) :
    hpart n z = 0 := by
  refine hpart_eq_zero_iff.mpr fun w hw hlen => ?_
  have h1 : ((w.toList.length : ℕ) : WithBot ℕ) ≤ degFn z := le_degFn hw
  rw [hlen] at h1
  exact absurd (lt_of_le_of_lt h1 h) (lt_irrefl _)

/-! ### Degree of a homogeneous element -/

theorem degFn_of_isHomog {x : FA K σ} {n : ℕ} (hx : IsHomog x n) (hx0 : x ≠ 0) :
    degFn x = (n : WithBot ℕ) := by
  refine le_antisymm (degFn_le_iff.mpr fun w hw => le_of_eq (by rw [hx w hw])) ?_
  obtain ⟨w, hw⟩ := support_nonempty hx0
  have := le_degFn hw
  rwa [hx w hw] at this

end FA

end DartLean
