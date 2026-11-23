module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! # Weights on `B[Z, Z⁻¹]`, `B` a polynomial ring

Section 2 of M. Roitman, *On Mori domains and commutative rings with CC¹ II*, J. Pure Appl.
Algebra **61** (1989) 53–77, grades `E = B[Z, Z⁻¹]` by `w(f Zᵐ) = deg f + 2m` for homogeneous
`f ∈ B`.  Here:

* `Bge d` — polynomials all of whose monomials have degree `≥ d`;
* `W j` — elements of `E` all of whose monomials have weight `≥ j`, i.e. `x.coeff m ∈ Bge (j - 2m)`;
* `H j` — weight-homogeneous elements of weight `j`, and `comp j` the weight-`j` component.

The main result is `not_mem_W_mul`: the lowest weight is additive (`E` is a domain), which yields
Roitman's Lemmas 2.1, 2.2 and 2.6 (see `RoitmanLift.lean`).
-/

namespace DartLean

namespace R_100231

open MvPolynomial LaurentPolynomial

variable {σ K : Type*} [Field K]

/-! ### Degree filtration of `B` -/

/-- Polynomials all of whose monomials have total degree `≥ d`. -/
def Bge (d : ℤ) : Submodule K (MvPolynomial σ K) where
  carrier := {f | ∀ μ, f.coeff μ ≠ 0 → d ≤ (μ.degree : ℤ)}
  zero_mem' := fun μ h => (h (by simp)).elim
  add_mem' := fun {f g} hf hg μ h => by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hfμ : f.coeff μ = 0
    · exact hg μ (by simpa [hfμ] using h)
    · exact hf μ hfμ
  smul_mem' := fun c f hf μ h => hf μ (by
    rw [AddMonoidAlgebra.coeff_smul_apply] at h; exact right_ne_zero_of_mul h)

theorem mem_Bge {d : ℤ} {f : MvPolynomial σ K} :
    f ∈ Bge d ↔ ∀ μ, f.coeff μ ≠ 0 → d ≤ (μ.degree : ℤ) := Iff.rfl

theorem Bge_anti {d d' : ℤ} (h : d ≤ d') {f : MvPolynomial σ K} (hf : f ∈ Bge d') :
    f ∈ Bge d := mem_Bge.mpr fun μ hμ => h.trans (mem_Bge.mp hf μ hμ)

theorem mem_Bge_of_nonpos {d : ℤ} (h : d ≤ 0) (f : MvPolynomial σ K) : f ∈ Bge d :=
  mem_Bge.mpr fun _ _ => h.trans (Int.natCast_nonneg _)

theorem exists_of_coeff_mul_ne_zero {f g : MvPolynomial σ K} {μ : σ →₀ ℕ}
    (h : (f * g).coeff μ ≠ 0) :
    ∃ ν₁ ν₂, ν₁ + ν₂ = μ ∧ f.coeff ν₁ ≠ 0 ∧ g.coeff ν₂ ≠ 0 := by
  classical
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨⟨ν₁, ν₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨ν₁, ν₂, Finset.mem_antidiagonal.mp hmem, left_ne_zero_of_mul hne,
    right_ne_zero_of_mul hne⟩

theorem mul_mem_Bge {a b : ℤ} {f g : MvPolynomial σ K} (hf : f ∈ Bge a) (hg : g ∈ Bge b) :
    f * g ∈ Bge (a + b) := by
  refine mem_Bge.mpr fun μ hμ => ?_
  obtain ⟨ν₁, ν₂, rfl, h₁, h₂⟩ := exists_of_coeff_mul_ne_zero hμ
  have := add_le_add (mem_Bge.mp hf ν₁ h₁) (mem_Bge.mp hg ν₂ h₂)
  simpa [map_add] using this

theorem C_mem_Bge_zero (c : K) : (C c : MvPolynomial σ K) ∈ Bge 0 :=
  mem_Bge_of_nonpos le_rfl _

/-- Homogeneous polynomials of degree `d` (`d : ℤ`; only `0` for `d < 0`). -/
def Hd (d : ℤ) : Submodule K (MvPolynomial σ K) where
  carrier := {f | ∀ μ, f.coeff μ ≠ 0 → (μ.degree : ℤ) = d}
  zero_mem' := fun μ h => (h (by simp)).elim
  add_mem' := fun {f g} hf hg μ h => by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases hfμ : f.coeff μ = 0
    · exact hg μ (by simpa [hfμ] using h)
    · exact hf μ hfμ
  smul_mem' := fun c f hf μ h => hf μ (by
    rw [AddMonoidAlgebra.coeff_smul_apply] at h; exact right_ne_zero_of_mul h)

theorem mem_Hd {d : ℤ} {f : MvPolynomial σ K} :
    f ∈ Hd d ↔ ∀ μ, f.coeff μ ≠ 0 → (μ.degree : ℤ) = d := Iff.rfl

theorem mul_mem_Hd {a b : ℤ} {f g : MvPolynomial σ K} (hf : f ∈ Hd a) (hg : g ∈ Hd b) :
    f * g ∈ Hd (a + b) := by
  refine mem_Hd.mpr fun μ hμ => ?_
  obtain ⟨ν₁, ν₂, rfl, h₁, h₂⟩ := exists_of_coeff_mul_ne_zero hμ
  have h1 := mem_Hd.mp hf ν₁ h₁; have h2 := mem_Hd.mp hg ν₂ h₂
  simp only [map_add, Nat.cast_add]; omega

theorem Hd_le_Bge {d : ℤ} {f : MvPolynomial σ K} (hf : f ∈ Hd d) : f ∈ Bge d :=
  mem_Bge.mpr fun μ hμ => (mem_Hd.mp hf μ hμ).ge

/-- The degree-`d` homogeneous component, for `d : ℤ`. -/
noncomputable def hcZ (d : ℤ) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  if 0 ≤ d then homogeneousComponent d.toNat f else 0

theorem coeff_hcZ (d : ℤ) (f : MvPolynomial σ K) (μ : σ →₀ ℕ) :
    (hcZ d f).coeff μ = if (μ.degree : ℤ) = d then f.coeff μ else 0 := by
  unfold hcZ
  split_ifs with h1 h2 h2
  · rw [coeff_homogeneousComponent]; simp only [show μ.degree = d.toNat by omega, ite_true]
  · rw [coeff_homogeneousComponent]; simp only [show μ.degree ≠ d.toNat by omega, ite_false]
  · omega
  · rfl

theorem hcZ_add (d : ℤ) (f g : MvPolynomial σ K) : hcZ d (f + g) = hcZ d f + hcZ d g := by
  ext μ; simp only [coeff_hcZ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; split_ifs <;> simp

theorem hcZ_mem_Hd (d : ℤ) (f : MvPolynomial σ K) : hcZ d f ∈ Hd d := by
  refine mem_Hd.mpr fun μ hμ => ?_
  rw [coeff_hcZ] at hμ
  by_contra h; simp [h] at hμ

/-! ### Weights on `E = B[Z, Z⁻¹]` -/

/-- `E = B[Z, Z⁻¹]`. -/
abbrev E (σ K : Type*) [Field K] := LaurentPolynomial (MvPolynomial σ K)

/-- If every product of coefficients indexed by a pair summing to `m` lies in `S`, so does the
`m`-th coefficient of the product. -/
theorem coeff_mul_mem {R : Type*} [CommRing R] (S : AddSubgroup R) {x y : LaurentPolynomial R}
    {m : ℤ} (h : ∀ j₁ j₂, j₁ + j₂ = m → x.coeff j₁ * y.coeff j₂ ∈ S) :
    (x * y).coeff m ∈ S := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine sum_mem fun j₁ _ => sum_mem fun j₂ _ => ?_
  dsimp only
  split_ifs with hj
  · exact h j₁ j₂ hj
  · exact S.zero_mem

theorem lcoeff_T_mul {R : Type*} [CommRing R] (x : LaurentPolynomial R) (n m : ℤ) :
    (T n * x).coeff m = x.coeff (m - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply]; simp [neg_add_eq_sub]

theorem lcoeff_C {R : Type*} [CommRing R] (b : R) (m : ℤ) :
    (C b : LaurentPolynomial R).coeff m = if m = 0 then b else 0 := by
  classical
  rw [← single_eq_C]; simp

theorem coeff_toLaurent_neg {R : Type*} [CommRing R] (f : Polynomial R) {m : ℤ} (hm : m < 0) :
    (Polynomial.toLaurent f).coeff m = 0 := by
  by_contra h
  have : m ∈ (Polynomial.toLaurent f).coeff.support := Finsupp.mem_support_iff.mpr h
  rw [support_coeff_toLaurent] at this
  obtain ⟨k, -, hk⟩ := Finset.mem_map.mp this
  simp only [Nat.castEmbedding_apply] at hk
  omega

/-- Elements of weight `≥ j`. -/
def W (j : ℤ) : AddSubgroup (E σ K) where
  carrier := {x | ∀ m, x.coeff m ∈ Bge (j - 2 * m)}
  zero_mem' := fun m => by simp
  add_mem' := fun hx hy m => by
    rw [AddMonoidAlgebra.coeff_add]; exact add_mem (hx m) (hy m)
  neg_mem' := fun hx m => by rw [AddMonoidAlgebra.coeff_neg]; exact neg_mem (hx m)

theorem mem_W {j : ℤ} {x : E σ K} : x ∈ W j ↔ ∀ m, x.coeff m ∈ Bge (j - 2 * m) := Iff.rfl

/-- Weight-homogeneous elements of weight `j`. -/
def H (j : ℤ) : AddSubgroup (E σ K) where
  carrier := {x | ∀ m, x.coeff m ∈ Hd (j - 2 * m)}
  zero_mem' := fun m => by simp
  add_mem' := fun hx hy m => by
    rw [AddMonoidAlgebra.coeff_add]; exact add_mem (hx m) (hy m)
  neg_mem' := fun hx m => by rw [AddMonoidAlgebra.coeff_neg]; exact neg_mem (hx m)

theorem W_anti {j j' : ℤ} (h : j ≤ j') {x : E σ K} (hx : x ∈ W j') : x ∈ W j :=
  fun m => Bge_anti (by omega) (hx m)

theorem H_le_W {j : ℤ} {x : E σ K} (hx : x ∈ H j) : x ∈ W j := fun m => Hd_le_Bge (hx m)

theorem mul_mem_W {a b : ℤ} {x y : E σ K} (hx : x ∈ W a) (hy : y ∈ W b) : x * y ∈ W (a + b) :=
  fun m => coeff_mul_mem (Bge (σ := σ) (K := K) (a + b - 2 * m)).toAddSubgroup
    fun j₁ j₂ hj => Bge_anti (by omega) (mul_mem_Bge (hx j₁) (hy j₂))

theorem mul_mem_H {a b : ℤ} {x y : E σ K} (hx : x ∈ H a) (hy : y ∈ H b) : x * y ∈ H (a + b) := by
  intro m
  refine coeff_mul_mem (Hd (σ := σ) (K := K) (a + b - 2 * m)).toAddSubgroup fun j₁ j₂ hj => ?_
  have := mul_mem_Hd (hx j₁) (hy j₂)
  rwa [show a - 2 * j₁ + (b - 2 * j₂) = a + b - 2 * m by omega] at this

theorem T_mul_mem_W_iff {j k : ℤ} {x : E σ K} : T k * x ∈ W j ↔ x ∈ W (j - 2 * k) := by
  constructor
  · intro h m
    have := h (m + k)
    rwa [lcoeff_T_mul, add_sub_cancel_right, show j - 2 * (m + k) = j - 2 * k - 2 * m by ring]
      at this
  · intro h m
    rw [lcoeff_T_mul, show j - 2 * m = j - 2 * k - 2 * (m - k) by ring]
    exact h (m - k)

theorem C_mem_W_zero (b : MvPolynomial σ K) : (C b : E σ K) ∈ W 0 := by
  intro m
  rw [lcoeff_C]
  split_ifs with h
  · subst h; exact mem_Bge_of_nonpos (by simp) _
  · exact zero_mem _

theorem toLaurent_mem_W_zero (f : Polynomial (MvPolynomial σ K)) :
    (Polynomial.toLaurent f : E σ K) ∈ W 0 := by
  intro m
  rcases lt_or_ge m 0 with hm | hm
  · rw [coeff_toLaurent_neg f hm]; exact zero_mem _
  · exact mem_Bge_of_nonpos (by omega) _

/-- The weight-`j` component. -/
noncomputable def comp (j : ℤ) (x : E σ K) : E σ K :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite (fun m => hcZ (j - 2 * m) (x.coeff m))
    (by
      refine (x.coeff.support.finite_toSet).subset fun m hm => ?_
      simp only [Function.mem_support] at hm
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0; apply hm; rw [h0]; ext μ; simp [coeff_hcZ])

theorem coeff_comp (j : ℤ) (x : E σ K) (m : ℤ) :
    (comp j x).coeff m = hcZ (j - 2 * m) (x.coeff m) := by
  simp [comp, Finsupp.ofSupportFinite_coe]

theorem comp_add (j : ℤ) (x y : E σ K) : comp j (x + y) = comp j x + comp j y := by
  refine LaurentPolynomial.ext fun m => ?_
  simp [coeff_comp, AddMonoidAlgebra.coeff_add, hcZ_add]

theorem comp_mem_H (j : ℤ) (x : E σ K) : comp j x ∈ H j := fun m => by
  rw [coeff_comp]; exact hcZ_mem_Hd _ _

theorem comp_of_mem_H {j : ℤ} {x : E σ K} (hx : x ∈ H j) : comp j x = x := by
  refine LaurentPolynomial.ext fun m => ?_
  rw [coeff_comp]; ext μ
  rw [coeff_hcZ]
  split_ifs with h
  · rfl
  · by_contra hne; exact h (mem_Hd.mp (hx m) μ (by simpa using Ne.symm hne))

theorem comp_of_mem_W_succ {j : ℤ} {x : E σ K} (hx : x ∈ W (j + 1)) : comp j x = 0 := by
  refine LaurentPolynomial.ext fun m => ?_
  rw [coeff_comp]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  ext μ
  rw [coeff_hcZ]
  split_ifs with h
  · by_contra hne
    have := mem_Bge.mp (hx m) μ (by simpa using hne)
    omega
  · simp

theorem sub_comp_mem_W {j : ℤ} {x : E σ K} (hx : x ∈ W j) : x - comp j x ∈ W (j + 1) := by
  refine mem_W.mpr fun m => mem_Bge.mpr fun μ hμ => ?_
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_comp, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_hcZ] at hμ
  split_ifs at hμ with h
  · simp at hμ
  · have := mem_Bge.mp (hx m) μ (by simpa using hμ); omega

theorem mem_W_succ_of_comp_eq_zero {j : ℤ} {x : E σ K} (hx : x ∈ W j) (h0 : comp j x = 0) :
    x ∈ W (j + 1) := by
  have := sub_comp_mem_W hx
  rwa [h0, sub_zero] at this

/-- **Additivity of the lowest weight.**  If `x` has exact weight `a` and `y` exact weight `b`,
then `x y` has exact weight `a + b`. -/
theorem not_mem_W_mul {a b : ℤ} {x y : E σ K} (hx : x ∈ W a) (hx' : x ∉ W (a + 1))
    (hy : y ∈ W b) (hy' : y ∉ W (b + 1)) : x * y ∉ W (a + b + 1) := by
  intro hxy
  set cx := comp a x
  set cy := comp b y
  have hcx : cx ≠ 0 := fun h => hx' (mem_W_succ_of_comp_eq_zero hx h)
  have hcy : cy ≠ 0 := fun h => hy' (mem_W_succ_of_comp_eq_zero hy h)
  have hrx := sub_comp_mem_W hx
  have hry := sub_comp_mem_W hy
  have hdec : x * y = cx * cy + (cx * (y - cy) + (x - cx) * cy + (x - cx) * (y - cy)) := by ring
  have hrest : cx * (y - cy) + (x - cx) * cy + (x - cx) * (y - cy) ∈ W (a + b + 1) := by
    refine add_mem (add_mem ?_ ?_) ?_
    · have := mul_mem_W (H_le_W (comp_mem_H a x)) hry
      rwa [show a + (b + 1) = a + b + 1 by ring] at this
    · have := mul_mem_W hrx (H_le_W (comp_mem_H b y))
      rwa [show a + 1 + b = a + b + 1 by ring] at this
    · exact W_anti (by omega) (mul_mem_W hrx hry)
  have hc : comp (a + b) (x * y) = cx * cy := by
    rw [hdec, comp_add, comp_of_mem_W_succ hrest, add_zero,
      comp_of_mem_H (mul_mem_H (comp_mem_H a x) (comp_mem_H b y))]
  have := comp_of_mem_W_succ hxy
  rw [hc] at this
  exact mul_ne_zero hcx hcy this

theorem exists_not_mem_W {x : E σ K} (hx : x ≠ 0) : ∃ j : ℕ, x ∉ W j := by
  obtain ⟨m, hm⟩ : ∃ m, x.coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hx (LaurentPolynomial.ext (by simpa using h))
  obtain ⟨μ, hμ⟩ : ∃ μ, (x.coeff m).coeff μ ≠ 0 := by
    by_contra h; push Not at h; exact hm (MvPolynomial.ext _ _ (by simpa using h))
  refine ⟨(μ.degree + 2 * m + 1).toNat, fun hW => ?_⟩
  have := mem_Bge.mp (hW m) μ hμ
  omega

open Classical in
/-- The (exact) weight of a nonzero element of `W 0`. -/
noncomputable def wt (x : E σ K) : ℕ :=
  if h : ∃ a : ℕ, x ∉ W (a + 1) then Nat.find h else 0

theorem wt_spec {x : E σ K} (hx0 : x ∈ W 0) (hx : x ≠ 0) :
    x ∈ W (wt x) ∧ x ∉ W (wt x + 1) := by
  classical
  have hex : ∃ a : ℕ, x ∉ W (a + 1) := by
    obtain ⟨j, hj⟩ := exists_not_mem_W hx
    exact ⟨j, fun h => hj (W_anti (by omega) h)⟩
  have hwt : wt x = Nat.find hex := by unfold wt; simp only [hex, dite_true]
  rw [hwt]
  refine ⟨?_, by exact_mod_cast Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; exact_mod_cast hx0
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at this
    rwa [show ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = (Nat.find hex : ℕ) by omega] at this

/-- For nonzero `x, y ∈ W 0`: `x y ∈ W j ↔ j ≤ wt x + wt y`. -/
theorem mul_mem_W_iff {x y : E σ K} (hx0 : x ∈ W 0) (hx : x ≠ 0) (hy0 : y ∈ W 0) (hy : y ≠ 0)
    (j : ℤ) : x * y ∈ W j ↔ j ≤ (wt x : ℤ) + wt y := by
  obtain ⟨h1, h2⟩ := wt_spec hx0 hx
  obtain ⟨h3, h4⟩ := wt_spec hy0 hy
  constructor
  · intro h
    by_contra hlt
    exact not_mem_W_mul h1 h2 h3 h4 (W_anti (by omega) h)
  · intro h
    exact W_anti h (mul_mem_W h1 h3)

end R_100231

end DartLean
