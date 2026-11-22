module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Galois.Sylow

@[expose] public section

/-!
# Real closed fields: `F(√-1)` is algebraically closed

* `isSumSq_map` — ring homomorphisms preserve sums of squares.
* `PolySumSq.isSumSq_eq_zero_or` — over a semireal field a nonzero sum of squares of polynomials
  has even degree and leading coefficient a sum of squares; `PolySumSq.mul_self_add_ne_zero`.
* `mem_adjoin_of_mul_self_eq` — if `α² ∈ F`, every element of `F⟮α⟯` is `a + bα`.
* `isAlgClosed_of_isRealClosed` — **algebraic FTA**: `F` real closed, `[L : F] = 2`, `i² = -1` in
  `L`; then `L` is algebraically closed (Sylow intermediate fields).
-/

noncomputable section

namespace DartLean
namespace ArtinSchreier

open Polynomial Module IntermediateField

/-- Ring homomorphisms preserve sums of squares. -/
theorem isSumSq_map {R S G : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [FunLike G R S]
    [RingHomClass G R S] (f : G) {s : R} (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => simpa using IsSumSq.sq_add (f a) ih

section Semireal

variable {F : Type*} [Field F] [IsSemireal F]

/-- In a semireal field, `a² + s ≠ 0` for `a ≠ 0` and `s` a sum of squares. -/
theorem mul_self_add_isSumSq_ne_zero {a s : F} (ha : a ≠ 0) (hs : IsSumSq s) :
    a * a + s ≠ 0 := by
  intro h
  apply IsSemireal.not_isSumSq_neg_one F
  have : (-1 : F) = s * (a⁻¹ * a⁻¹) := by
    field_simp
    linear_combination -h
  rw [this]
  exact hs.mul (IsSumSq.mul_self _)

namespace PolySumSq

private theorem step {g P : F[X]} (hg : g ≠ 0)
    (hP : P = 0 ∨ (Even P.natDegree ∧ IsSumSq P.leadingCoeff)) :
    g * g + P ≠ 0 ∧ Even (g * g + P).natDegree ∧ IsSumSq (g * g + P).leadingCoeff := by
  have hgg : g * g ≠ 0 := mul_ne_zero hg hg
  have hdg : (g * g).natDegree = g.natDegree + g.natDegree := natDegree_mul hg hg
  have hlg : (g * g).leadingCoeff = g.leadingCoeff * g.leadingCoeff := leadingCoeff_mul g g
  by_cases hP0 : P = 0
  · subst hP0
    simp only [add_zero, hdg, hlg]
    exact ⟨hgg, ⟨_, rfl⟩, IsSumSq.mul_self _⟩
  rcases hP with h | ⟨he, hl⟩
  · exact absurd h hP0
  rcases lt_trichotomy (g * g).degree P.degree with hlt | heq | hgt
  · have h1 := leadingCoeff_add_of_degree_lt hlt
    have h2 := natDegree_add_eq_right_of_degree_lt hlt
    refine ⟨fun h0 => ?_, h2 ▸ he, h1 ▸ hl⟩
    have : (g * g + P).leadingCoeff = 0 := by rw [h0, leadingCoeff_zero]
    exact (leadingCoeff_ne_zero.mpr hP0) (h1 ▸ this)
  · have hne : (g * g).leadingCoeff + P.leadingCoeff ≠ 0 := by
      rw [hlg]; exact mul_self_add_isSumSq_ne_zero (leadingCoeff_ne_zero.mpr hg) hl
    have h1 := leadingCoeff_add_of_degree_eq heq hne
    have h2 : (g * g + P).degree = (g * g).degree :=
      degree_add_eq_of_leadingCoeff_add_ne_zero hne |>.trans (max_eq_left heq.ge)
    have hne0 : g * g + P ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at h1; exact hne h1.symm
    refine ⟨hne0, ?_, ?_⟩
    · rw [natDegree_eq_of_degree_eq h2, hdg]; exact ⟨_, rfl⟩
    · rw [h1, hlg]; exact IsSumSq.sq_add _ hl
  · have h1 := leadingCoeff_add_of_degree_lt' hgt
    have h2 := natDegree_add_eq_left_of_degree_lt hgt
    refine ⟨fun h0 => ?_, ?_, ?_⟩
    · have : (g * g + P).leadingCoeff = 0 := by rw [h0, leadingCoeff_zero]
      exact (leadingCoeff_ne_zero.mpr hgg) (h1 ▸ this)
    · rw [h2, hdg]; exact ⟨_, rfl⟩
    · rw [h1, hlg]; exact IsSumSq.mul_self _

/-- Over a semireal field, a sum of squares of polynomials is zero or has even degree and a sum of
squares as leading coefficient. -/
theorem isSumSq_eq_zero_or {P : F[X]} (hP : IsSumSq P) :
    P = 0 ∨ (Even P.natDegree ∧ IsSumSq P.leadingCoeff) := by
  induction hP with
  | zero => exact Or.inl rfl
  | sq_add g _ ih =>
    by_cases hg : g = 0
    · simpa [hg] using ih
    · exact Or.inr (step hg ih).2

/-- Over a semireal field, `g² + P ≠ 0` for `g ≠ 0` and `P` a sum of squares of polynomials. -/
theorem mul_self_add_ne_zero {g P : F[X]} (hg : g ≠ 0) (hP : IsSumSq P) : g * g + P ≠ 0 :=
  (step hg (isSumSq_eq_zero_or hP)).1

end PolySumSq

end Semireal


/-- If every element of `L` is a square (and `2 ≠ 0`), every quadratic over `L` has a root. -/
theorem exists_isRoot_of_natDegree_eq_two {L : Type*} [Field L] [NeZero (2 : L)]
    (hsq : ∀ z : L, IsSquare z) {p : L[X]} (hp : p.natDegree = 2) : ∃ x, p.IsRoot x := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have ha : p.coeff 2 ≠ 0 := by
    rw [← hp]; exact leadingCoeff_ne_zero.mpr hp0
  obtain ⟨s, hs⟩ := hsq (discrim (p.coeff 2) (p.coeff 1) (p.coeff 0))
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, hs⟩
  refine ⟨x, ?_⟩
  rw [IsRoot, eval_eq_sum_range, hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination hx

/-- If `α² ∈ F`, every element of `F⟮α⟯` has the form `a + bα`. -/
theorem mem_adjoin_of_mul_self_eq {F L : Type*} [Field F] [Field L] [Algebra F L] {α : L} {e : F}
    (he : α * α = algebraMap F L e) {y : L} (hy : y ∈ F⟮α⟯) :
    ∃ a b : F, y = algebraMap F L a + algebraMap F L b * α := by
  have hint : IsIntegral F α :=
    ⟨X ^ 2 - C e, monic_X_pow_sub_C _ two_ne_zero, by simp [sq, he]⟩
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c + b * d * e, a * d + b * c, by
      simp only [map_add, map_mul]; linear_combination (algebraMap F L b * algebraMap F L d) * he⟩

section RealClosed

variable {F : Type*} [Field F] [IsRealClosed F]

theorem notMem_range_of_mul_self_eq_neg_one {L : Type*} [Field L] [Algebra F L] {i : L}
    (hi : i * i = -1) : i ∉ Set.range (algebraMap F L) := by
  rintro ⟨c, rfl⟩
  apply IsSemireal.not_isSumSq_neg_one F
  have : c * c = -1 := (algebraMap F L).injective (by simpa using hi)
  rw [← this]; exact IsSumSq.mul_self c

theorem adjoin_eq_top_of_finrank_eq_two {L : Type*} [Field L] [Algebra F L]
    (hL : finrank F L = 2) {i : L} (hi : i * i = -1) : F⟮i⟯ = ⊤ := by
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hL
  have hne : finrank F F⟮i⟯ ≠ 1 := by
    rw [Ne, IntermediateField.finrank_eq_one_iff]
    intro h
    have : i ∈ (⊥ : IntermediateField F L) := h ▸ mem_adjoin_simple_self F i
    exact notMem_range_of_mul_self_eq_neg_one hi (mem_bot.mp this)
  have hd : finrank F F⟮i⟯ ∣ 2 := hL ▸ Dvd.intro _ (finrank_mul_finrank F F⟮i⟯ L)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact absurd h hne
  · exact eq_of_le_of_finrank_eq le_top (by rw [h, finrank_top', hL])

/-- In `L = F(i)`, `F` real closed, every element is a square. -/
theorem isSquare_of_finrank_eq_two {L : Type*} [Field L] [Algebra F L]
    (hL : finrank F L = 2) {i : L} (hi : i * i = -1) (z : L) : IsSquare z := by
  have hz : z ∈ F⟮i⟯ := by rw [adjoin_eq_top_of_finrank_eq_two hL hi]; trivial
  obtain ⟨a, b, rfl⟩ := mem_adjoin_of_mul_self_eq (e := -1) (by simpa using hi) hz
  by_cases hb : b = 0
  · subst hb
    rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨algebraMap F L c, by simp [hc]⟩
    · refine ⟨algebraMap F L c * i, ?_⟩
      have h' := congrArg (algebraMap F L) hc
      simp only [map_neg, map_mul] at h'
      simp only [map_zero, zero_mul, add_zero]
      linear_combination -h' - (algebraMap F L c * algebraMap F L c) * hi
  have hN : IsSquare (a * a + b * b) := by
    rcases IsRealClosed.isSquare_or_isSquare_neg (a * a + b * b) with h | ⟨c, hc⟩
    · exact h
    · exfalso
      by_cases hc0 : c = 0
      · subst hc0
        exact mul_self_add_isSumSq_ne_zero hb (IsSumSq.mul_self a) (by linear_combination -hc)
      · exact mul_self_add_isSumSq_ne_zero hc0 (IsSumSq.sq_add a (IsSumSq.mul_self b))
          (by linear_combination -hc)
  obtain ⟨r, hr⟩ := hN
  have key : ∀ r c : F, a * a + b * b = r * r → (a + r) / 2 = c * c →
      IsSquare (algebraMap F L a + algebraMap F L b * i) := by
    intro r c hr hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hb
      have : b * b = 0 := by linear_combination hr + 2 * (r - a) * hc
      exact mul_self_eq_zero.mp this
    refine ⟨algebraMap F L c + algebraMap F L (b / (2 * c)) * i, ?_⟩
    have hd : b / (2 * c) * (2 * c) = b := div_mul_cancel₀ b (mul_ne_zero two_ne_zero hc0)
    have h1 : c * c - (b / (2 * c)) * (b / (2 * c)) = a := by
      have h4 : (c * c - (b / (2 * c)) * (b / (2 * c)) - a) * (4 * (c * c)) = 0 := by
        linear_combination (-(4 * (c * c) + 4 * ((a + r) / 2) - 4 * a)) * hc - hr -
          (b / (2 * c) * (2 * c) + b) * hd
      have := (mul_eq_zero.mp h4).resolve_right (mul_ne_zero (by norm_num) (mul_ne_zero hc0 hc0))
      linear_combination this
    have h2 : 2 * c * (b / (2 * c)) = b := by field_simp
    have h1' := congrArg (algebraMap F L) h1
    have h2' := congrArg (algebraMap F L) h2
    simp only [map_sub, map_mul, map_ofNat] at h1' h2'
    linear_combination -h1' - i * h2' -
      algebraMap F L (b / (2 * c)) * algebraMap F L (b / (2 * c)) * hi
  rcases IsRealClosed.isSquare_or_isSquare_neg ((a + r) / 2) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact key r c hr hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      apply hb
      have : b * b = 0 := by linear_combination hr - 2 * (r - a) * hc
      exact mul_self_eq_zero.mp this
    refine key (-r) (b / (2 * c)) (by linear_combination hr) ?_
    have hd : b / (2 * c) * (2 * c) = b := div_mul_cancel₀ b (mul_ne_zero two_ne_zero hc0)
    have h4 : ((a + -r) / 2 - b / (2 * c) * (b / (2 * c))) * (4 * (c * c)) = 0 := by
      linear_combination -2 * (a - r) * hc - hr - (b / (2 * c) * (2 * c) + b) * hd
    have := (mul_eq_zero.mp h4).resolve_right (mul_ne_zero (by norm_num) (mul_ne_zero hc0 hc0))
    linear_combination this

/-- A finite extension of odd degree of a real closed field is trivial. -/
theorem finrank_eq_one_of_odd (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E]
    (h : Odd (finrank F E)) : finrank F E = 1 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq F α).mp hα] at h ⊢
  have hirr := minpoly.irreducible (IsIntegral.of_finite F α)
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree h
  exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirr hx)

/-- A finite Galois extension of a real closed field has degree a power of two. -/
theorem exists_finrank_eq_two_pow (M : Type*) [Field M] [Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] : ∃ n, finrank F M = 2 ^ n := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (finrank_pos (R := F) (M := M)).ne'
  obtain ⟨E, hE⟩ := IsGalois.exists_intermediateField_finrank_pow_prime (K := F) (L := M)
    Nat.prime_two (n := k) ⟨m, hkm⟩
  have htower := finrank_mul_finrank F E M
  rw [hE, hkm, mul_comm] at htower
  have hEm : finrank F E = m := Nat.eq_of_mul_eq_mul_left (pow_pos two_pos k) htower
  refine ⟨k, ?_⟩
  rw [hkm, ← hEm, finrank_eq_one_of_odd E (hEm ▸ hm), mul_one]

/-- A finite Galois extension `M` of a real closed field `F` receiving `L = F(i)` is `L`. -/
theorem finrank_eq_two_of_algHom {L : Type*} [Field L] [Algebra F L] (hL : finrank F L = 2)
    {i : L} (hi : i * i = -1) (M : Type*) [Field M] [Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] (φ : L →ₐ[F] M) : finrank F M = 2 := by
  let _ : Algebra L M := φ.toRingHom.toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : FiniteDimensional L M := FiniteDimensional.right F L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois F L M
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨n, hn⟩ := exists_finrank_eq_two_pow (F := F) M
  have htower := finrank_mul_finrank F L M
  rw [hL, hn] at htower
  rcases n with _ | n
  · omega
  have hLM : finrank L M = 2 ^ n := by
    rw [pow_succ'] at htower
    exact Nat.eq_of_mul_eq_mul_left two_pos htower
  rcases n with _ | n
  · rw [hn]; rfl
  exfalso
  obtain ⟨E, hE⟩ := IsGalois.exists_intermediateField_finrank_pow_prime (K := L) (L := M)
    Nat.prime_two (n := n) (by rw [hLM]; exact pow_dvd_pow 2 n.le_succ)
  have h2 : finrank L E = 2 := by
    have htw := finrank_mul_finrank L E M
    rw [hE, hLM, pow_succ, mul_comm] at htw
    exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos n) htw
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L E
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq L α).mp hα
  rw [h2] at hdeg
  obtain ⟨x, hx⟩ := exists_isRoot_of_natDegree_eq_two (isSquare_of_finrank_eq_two hL hi) hdeg
  have := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible (IsIntegral.of_finite L α)) hx)
  exact absurd (hdeg.symm.trans this) (by norm_num)

universe u

/-- **Algebraic fundamental theorem of algebra.** If `F` is real closed and `L/F` is a quadratic
extension containing a square root `i` of `-1`, then `L` is algebraically closed. -/
theorem isAlgClosed_of_isRealClosed {L : Type u} [Field L] [Algebra F L] (hL : finrank F L = 2)
    {i : L} (hi : i * i = -1) : IsAlgClosed L := by
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hL
  refine IsAlgClosed.of_finiteDimensional_imp_finrank_eq_one L fun l _ _ _ => ?_
  let _ : Algebra F l := ((algebraMap L l).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L l := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F l := FiniteDimensional.trans F L l
  let f : l →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let M := normalClosure F l (AlgebraicClosure F)
  have : IsGalois F M := ⟨⟩
  let g : l →ₐ[F] M := f.codRestrict _ fun x => f.fieldRange_le_normalClosure ⟨x, rfl⟩
  have h2 := finrank_eq_two_of_algHom hL hi M (g.comp (IsScalarTower.toAlgHom F L l))
  have hle : finrank F l ≤ finrank F M :=
    LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective
  have htower := finrank_mul_finrank F L l
  have hpos : 0 < finrank L l := finrank_pos
  rw [hL] at htower
  omega

end RealClosed

end ArtinSchreier
end DartLean
