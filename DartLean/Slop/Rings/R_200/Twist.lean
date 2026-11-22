module

public import DartLean.Slop.Rings.R_200.Support
public import Mathlib.Data.Rat.Floor

@[expose] public noncomputable section

/-! # `RING_000200`: coefficient twists of `F⟦Γ⟧`

For a ring automorphism `σ` of `F` and a function `θ : Γ → F`,
`twist σ θ (∑ a_g g) = ∑ θ(g) σ(a_g) g`.  It is additive, `σ`-semilinear and continuous
(`twist_hsum`); when `θ` is a character (`θ (g + h) = θ g * θ h`) it is multiplicative for the
(commutative) Hahn product (`twist_mul`).  If moreover `θ` is trivial on the generators
`p₂, q₂, …` (`θ (gen j) = 1`, `j ≥ 2`), it rescales Makar-Limanov's derivations:
`twist ∘ ∂/∂p₁ = θ(p₁⁻¹) · ∂/∂p₁ ∘ twist` and `twist ∘ ∂/∂q₁ = θ(q₁⁻¹) · ∂/∂q₁ ∘ twist`
(`twist_DN`), because every monomial of the weight `w b k` has `(p₁, q₁)`-exponent `(-1, 0)`
resp. `(0, -1)` (proved here by the recursion for `wP`, `wQ`).

Used with `σ = id` and `θ(g) = χ(e_{p₁}(g))` (`χ(1) = -1`) for the anti-automorphism
(`P_162.lean`), and with a conjugation `σ` for the involution.
-/

namespace DartLean.R_200

open HahnSeries Finset

variable {F : Type*} [Field F]

/-- `twist σ θ (∑ a_g g) = ∑ θ(g) σ(a_g) g`. -/
def twist (σ : F →+* F) (θ : Γ → F) (u : F⟦Γ⟧) : F⟦Γ⟧ where
  coeff g := θ g * σ (u.coeff g)
  isPWO_support' := u.isPWO_support.mono fun g hg => by
    intro h
    exact hg (by simp [show u.coeff g = 0 from h])

variable (σ : F →+* F) (θ : Γ → F)

@[simp] theorem coeff_twist (u : F⟦Γ⟧) (g : Γ) : (twist σ θ u).coeff g = θ g * σ (u.coeff g) :=
  rfl

theorem support_twist_subset (u : F⟦Γ⟧) : (twist σ θ u).support ⊆ u.support := fun g hg h =>
  hg (by simp [show u.coeff g = 0 from h])

theorem twist_add (u v : F⟦Γ⟧) : twist σ θ (u + v) = twist σ θ u + twist σ θ v := by
  ext g; simp [mul_add]

theorem twist_zero : twist σ θ 0 = 0 := by ext g; simp

theorem twist_smul (c : F) (u : F⟦Γ⟧) : twist σ θ (c • u) = σ c • twist σ θ u := by
  ext g; simp; ring

/-- `twist` as an additive map. -/
def twistHom : F⟦Γ⟧ →+ F⟦Γ⟧ where
  toFun := twist σ θ
  map_zero' := twist_zero σ θ
  map_add' := twist_add σ θ

theorem twist_sum {ι : Type*} (s : Finset ι) (u : ι → F⟦Γ⟧) :
    twist σ θ (∑ i ∈ s, u i) = ∑ i ∈ s, twist σ θ (u i) :=
  map_sum (twistHom σ θ) u s

theorem twist_single (g : Γ) (r : F) : twist σ θ (single g r) = single g (θ g * σ r) := by
  ext h
  by_cases hh : h = g
  · subst hh; simp
  · simp [coeff_single_of_ne hh]

/-- `twist` applied termwise to a summable family. -/
def twistFam {α : Type*} (s : SummableFamily Γ F α) : SummableFamily Γ F α where
  toFun a := twist σ θ (s a)
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono
    (Set.iUnion_mono fun a => support_twist_subset σ θ (s a))
  finite_co_support' g := (s.finite_co_support g).subset fun a ha h => ha (by
    change θ g * σ ((s a).coeff g) = 0
    rw [show (s a).coeff g = 0 from h, map_zero, mul_zero])

/-- Continuity of `twist`. -/
theorem twist_hsum {α : Type*} (s : SummableFamily Γ F α) :
    twist σ θ s.hsum = (twistFam σ θ s).hsum := by
  ext g
  simp only [coeff_twist, HahnSeries.SummableFamily.coeff_hsum]
  have h := AddMonoidHom.map_finsum σ.toAddMonoidHom (s.finite_co_support g)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h
  rw [h, mul_finsum]
  · rfl

theorem coeff_mul_both {x y : F⟦Γ⟧} {s t : Set Γ} (hs : s.IsPWO) (ht : t.IsPWO)
    (hx : x.support ⊆ s) (hy : y.support ⊆ t) (a : Γ) :
    (x * y).coeff a = ∑ ij ∈ Finset.antidiagonal hs ht a, x.coeff ij.1 * y.coeff ij.2 := by
  rw [coeff_mul_left' hs hx]
  refine Finset.sum_subset (fun ij hij => ?_) fun ij _ hij => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    exact Finset.mem_antidiagonal.2 ⟨h1, hy h2, h3⟩
  · obtain ⟨h1, -, h3⟩ := Finset.mem_antidiagonal.1 ‹_›
    have : y.coeff ij.2 = 0 := by
      by_contra hne
      exact hij (Finset.mem_antidiagonal.2 ⟨h1, hne, h3⟩)
    rw [this, mul_zero]

/-- A character twist is multiplicative for the Hahn product. -/
theorem twist_mul (hθ : ∀ g h, θ (g + h) = θ g * θ h) (u v : F⟦Γ⟧) :
    twist σ θ (u * v) = twist σ θ u * twist σ θ v := by
  ext g
  rw [coeff_twist, coeff_mul, coeff_mul_both u.isPWO_support v.isPWO_support
    (support_twist_subset σ θ u) (support_twist_subset σ θ v), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.1 hij
  rw [coeff_twist, coeff_twist, ← h, hθ, map_mul]
  ring

theorem twist_one (hθ0 : θ 0 = 1) : twist σ θ 1 = 1 := by
  rw [← single_zero_one, twist_single, hθ0, map_one, one_mul]

theorem twist_E (k : ℕ) (u : F⟦Γ⟧) : twist σ θ (E k u) = E k (twist σ θ u) := by
  ext g
  simp only [coeff_twist, coeff_E, map_mul, map_ratCast]
  ring

/-- The scalar by which `twist` rescales the derivation `D b`: `θ(p₁⁻¹)` for `b = false`,
`θ(q₁⁻¹)` for `b = true`. -/
def tw (θ : Γ → F) (b : Bool) : F := θ (-gen (if b then 1 else 0))

variable {σ θ}

theorem twist_wPQ (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (b : Bool) : ∀ i, twist σ θ (wP F b i) = tw θ b • wP F b i ∧
      twist σ θ (wQ F b i) = tw θ b • wQ F b i
  | 0 => by
    rw [wP_zero, wQ_zero]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, twist_single, twist_zero, smul_zero, and_true,
        map_one, mul_one, tw]
      rw [single_eq_smul]
    · simp only [↓reduceIte, twist_single, twist_zero, smul_zero, true_and, map_one, mul_one, tw]
      rw [single_eq_smul]
  | i + 1 => by
    obtain ⟨hP, hQ⟩ := twist_wPQ hθ hgen b i
    rw [wP_succ, wQ_succ, twist_mul σ θ hθ, twist_mul σ θ hθ, twist_add, hP, hQ, twist_single,
      twist_single, P, Q, hgen _ (by omega), hgen _ (by omega), map_one, mul_one, ← smul_add,
      mul_smul_comm, mul_smul_comm]
    exact ⟨rfl, rfl⟩

theorem twist_w (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (b : Bool) (k : ℕ) : twist σ θ (w F b k) = tw θ b • w F b k := by
  rw [w]
  split_ifs
  · exact (twist_wPQ hθ hgen b _).1
  · exact (twist_wPQ hθ hgen b _).2

/-- `twist ∘ D_b = tw θ b · D_b ∘ twist`. -/
theorem twist_DN (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (b : Bool) (N : ℕ) (u : F⟦Γ⟧) :
    twist σ θ (DN F b N u) = tw θ b • DN F b N (twist σ θ u) := by
  rw [DN_apply, DN_apply, twist_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [twist_mul σ θ hθ, twist_w hθ hgen, twist_E, smul_mul_assoc]

theorem twist_DN_pow (hθ : ∀ g h, θ (g + h) = θ g * θ h) (hgen : ∀ j, 2 ≤ j → θ (-gen j) = 1)
    (b : Bool) (N j : ℕ) (u : F⟦Γ⟧) :
    twist σ θ ((DN F b N ^ j) u) = tw θ b ^ j • (DN F b N ^ j) (twist σ θ u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, twist_DN hθ hgen, ih, map_smul, smul_smul, pow_succ',
      mul_apply_eq_comp]

end DartLean.R_200
