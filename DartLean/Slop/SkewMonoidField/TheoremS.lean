module

public import DartLean.Slop.SkewMonoidField.Basic
public import DartLean.Slop.RingProperties.P_73.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # `Z(_R R) = U` for `R = F ∗ M`

For every `M`-field `F` (no universality) and every `m ∈ S₀`, the left annihilator `l(m)` is an
essential left ideal of `R = F ∗ M`. Hence `U ≤ Z(_R R)`, with equality under left
cancellation, and `R` is **not left nonsingular** (`¬ P_73.left R`).

The colour argument is abstracted into `ColourFamilies M`: for `m ∈ S₀` and a nonempty finite
`E ⊆ S₀` (the support of `a`) there is a finite `B ⊆ M` and `n₀ ∈ E` such that

* (isolation) `b * n = b' * n₀` with `b, b' ∈ B`, `n ∈ E` forces `n = n₀`;
* (count) `#{b * n * m : b ∈ B, n ∈ E} < #{b * n₀ : b ∈ B}`.

Then for `a ∈ U` with support `E` the linear map `h ↦ (Σ_δ h_δ b_δ) a m` (one `b_δ ∈ B` per
monomial `δ = b_δ n₀`) goes from an `F`-space of dimension `#{b n₀}` to one of dimension
`#{b n m}`, so it has a nonzero kernel element `h`; isolation makes the coefficient of
`(Σ h_δ b_δ) a` at `δ` equal to `h_δ · b_δ(a_{n₀}) ≠ 0`. The atoms/colourings are only needed to *produce* such a `B`.
The case `a ∉ U` uses (U2) and the augmentation.
-/

open SkewMonoidAlgebra

namespace DartLean

namespace SkewMonoidField

open Classical in
/-- **Colour families** (abstract form of the colouring condition).
For `m ∈ S₀` and every nonempty finite `E ⊆ S₀` there are a finite `B ⊆ M` and `n₀ ∈ E` with

* `b * n = b' * n₀` (`b, b' ∈ B`, `n ∈ E`) ⟹ `n = n₀`, and
* `#{b * n * m : b ∈ B, n ∈ E} < #{b * n₀ : b ∈ B}`. -/
class ColourFamilies (M : Type*) [Monoid M] : Prop where
  exists_family : ∀ m : M, m ≠ 1 → ∀ E : Finset M, E.Nonempty → (∀ n ∈ E, n ≠ 1) →
    ∃ (B : Finset M) (n₀ : M), n₀ ∈ E ∧
      (∀ b ∈ B, ∀ b' ∈ B, ∀ n ∈ E, b * n = b' * n₀ → n = n₀) ∧
      ((B ×ˢ E).image fun p => p.1 * p.2 * m).card < (B.image (· * n₀)).card

open Classical in
/-- Indexed form of `ColourFamilies`, as colourings `c ↦ b_c` produce it: a
finite family `b : ι → M` (not necessarily injective) with the isolation property and the count
`#{b_c * n * m} < #{b_c * n₀}`. -/
theorem ColourFamilies.of_indexed {M : Type*} [Monoid M]
    (h : ∀ m : M, m ≠ 1 → ∀ E : Finset M, E.Nonempty → (∀ n ∈ E, n ≠ 1) →
      ∃ (ι : Type) (_ : Fintype ι) (b : ι → M) (n₀ : M), n₀ ∈ E ∧
        (∀ c c' : ι, ∀ n ∈ E, b c * n = b c' * n₀ → n = n₀) ∧
        ((Finset.univ ×ˢ E).image fun p : ι × M => b p.1 * p.2 * m).card <
          (Finset.univ.image fun c => b c * n₀).card) :
    ColourFamilies M := by
  refine ⟨fun m hm E hE hE1 => ?_⟩
  obtain ⟨ι, _, b, n₀, hn₀, hdist, hcard⟩ := h m hm E hE hE1
  refine ⟨Finset.univ.image b, n₀, hn₀, ?_, ?_⟩
  · intro x hx x' hx' n hn hxx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hx'
    exact hdist c c' n hn hxx
  · have h1 : ((Finset.univ.image b ×ˢ E).image fun p => p.1 * p.2 * m) =
        (Finset.univ ×ˢ E).image fun p : ι × M => b p.1 * p.2 * m := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨_, n, ⟨⟨c, rfl⟩, hn⟩, rfl⟩; exact ⟨c, n, hn, rfl⟩
      · rintro ⟨c, n, hn, rfl⟩; exact ⟨b c, n, ⟨⟨c, rfl⟩, hn⟩, rfl⟩
    have h2 : (Finset.univ.image b).image (· * n₀) = Finset.univ.image fun c => b c * n₀ := by
      rw [Finset.image_image]; rfl
    rw [h1, h2]
    exact hcard

variable {F : Type*} [Field F] {M : Type*} [Monoid M] [MulSemiringAction M F]

omit [Monoid M] [MulSemiringAction M F] in
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SkewMonoidAlgebra F M) (p : M) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add,
      Finsupp.add_apply, ih]

theorem single_eq_smul_single_one (b : M) (c : F) :
    (single b c : SkewMonoidAlgebra F M) = c • single b 1 := by
  rw [← single_one_mul_eq_smul, single_mul_single, one_mul, smul_one, mul_one]

/-- **The case `a ∈ U`**: the rank argument. -/
theorem exists_mul_ne_zero_of_mem_U [S0Ideal M] [ColourFamilies M] {m : M} (hm : m ≠ 1)
    {a : SkewMonoidAlgebra F M} (haU : a ∈ U F M) (ha : a ≠ 0) :
    ∃ b : SkewMonoidAlgebra F M, b * a ≠ 0 ∧ b * a * single m 1 = 0 := by
  classical
  have hE : a.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]; exact ha
  obtain ⟨B, n₀, hn₀, hdist, hcard⟩ :=
    ColourFamilies.exists_family m hm a.support hE (mem_U_iff_support.mp haU)
  set D := B.image (· * n₀) with hD
  set P := (B ×ˢ a.support).image (fun p => p.1 * p.2 * m) with hP
  have hs : ∀ δ : D, ∃ b ∈ B, b * n₀ = δ.val := fun δ => Finset.mem_image.mp δ.property
  choose s hsB hsδ using hs
  -- the coefficient matrix of `h ↦ (Σ_δ h_δ s_δ) a m` on the monomials `P`
  let K : Matrix P D F := fun p δ => (single (s δ) 1 * a * single m 1).coeff p.val
  have hker : LinearMap.ker (Matrix.mulVecLin K) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    convert hcard
  obtain ⟨h, hhker, hh0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hhker
  set y : SkewMonoidAlgebra F M := ∑ δ : D, single (s δ) (h δ) with hy
  refine ⟨y, ?_, ?_⟩
  · -- isolation: the coefficient of `y a` at `δ₀` is `h δ₀ · s δ₀ (a_{n₀}) ≠ 0`
    obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, h δ₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hh0 (funext hcon)
    intro hya
    have hc := congrArg (fun z => z.coeff δ₀.val) hya
    simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply, hy, Finset.sum_mul,
      coeff_finset_sum] at hc
    rw [Finset.sum_eq_single δ₀] at hc
    · rw [coeff_single_mul_eq_sum, Finset.sum_eq_single n₀] at hc
      · simp only [hsδ δ₀, ↓reduceIte] at hc
        exact mul_ne_zero hδ₀ (smul_ne_zero' _ (mem_support_iff.mp hn₀)) hc
      · intro n hn hne
        refine ite_eq_right_iff.mpr fun h' => absurd ?_ hne
        exact (hdist _ (hsB δ₀) _ (hsB δ₀) n hn (h'.trans (hsδ δ₀).symm))
      · intro h'; exact absurd hn₀ h'
    · intro δ _ hne
      rw [coeff_single_mul_eq_sum]
      refine Finset.sum_eq_zero fun n hn => ite_eq_right_iff.mpr fun h' => absurd ?_ hne
      have hn' : n = n₀ := hdist _ (hsB δ) _ (hsB δ₀) n hn (h'.trans (hsδ δ₀).symm)
      subst hn'
      exact Subtype.ext ((hsδ δ).symm.trans h')
    · intro h'; exact absurd (Finset.mem_univ δ₀) h'
  · -- `y a m = 0`: zero on `P` by the choice of `h`, zero off `P` by support
    have hexp : y * a * single m 1 = ∑ δ : D, h δ • (single (s δ) 1 * a * single m 1) := by
      rw [hy, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [single_eq_smul_single_one, smul_mul_assoc, smul_mul_assoc]
    ext p
    rw [hexp, coeff_finset_sum, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ P
    · have := congrFun hhker ⟨p, hp⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, K] at this
      rw [← this]
      exact Finset.sum_congr rfl fun δ _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun δ _ => ?_
      rw [notMem_support_iff.mp, mul_zero]
      intro hmem
      apply hp
      have h1 := support_mul _ _ hmem
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp h1
      obtain ⟨u₁, hu₁, n, hn, rfl⟩ := Finset.mem_mul.mp (support_mul _ _ hu)
      rw [Finset.mem_singleton.mp (support_single_subset hu₁),
        Finset.mem_singleton.mp (support_single_subset hv)]
      exact Finset.mem_image.mpr ⟨(s δ, n), Finset.mem_product.mpr ⟨hsB δ, hn⟩, rfl⟩

/-- **Elementwise form**: for `m ∈ S₀` and `a ≠ 0` there is `b` with
`b a ≠ 0` and `b a m = 0`. -/
theorem exists_mul_ne_zero_mul_single_eq_zero [S0Ideal M] [CommonLeftIdentity M]
    [ColourFamilies M] {m : M} (hm : m ≠ 1) {a : SkewMonoidAlgebra F M} (ha : a ≠ 0) :
    ∃ b : SkewMonoidAlgebra F M, b * a ≠ 0 ∧ b * a * single m 1 = 0 := by
  by_cases haU : a ∈ U F M
  · by_cases ham : a * single m 1 = 0
    · exact ⟨1, by rwa [one_mul], by rw [one_mul, ham]⟩
    · exact exists_mul_ne_zero_of_mem_U hm haU ha
  · -- case `a ∉ U`: `b = 1 - w` with `w` a left unit of `a m ∈ U` (U2)
    have ham : a * single m 1 ∈ U F M := (U F M).mul_mem_left a _ (single_mem_U hm 1)
    obtain ⟨w, hwU, hw⟩ := exists_leftUnit _ ham
    refine ⟨1 - w, fun h => haU ?_, by rw [mul_assoc, sub_mul, one_mul, hw, sub_self]⟩
    have := congrArg (aug F M) h
    rw [map_mul, map_sub, map_one, aug_eq_zero_of_mem_U hwU, sub_zero, one_mul,
      map_zero] at this
    exact mem_U.mpr this

/-- For every `m ∈ S₀`, the left annihilator `l(m)` is an essential
left ideal of `F ∗ M`, for every `M`-field `F`. -/
theorem isEssential_leftAnnihilator_single [S0Ideal M] [CommonLeftIdentity M]
    [ColourFamilies M] {m : M} (hm : m ≠ 1) :
    IsEssential (leftAnnihilator {(single m 1 : SkewMonoidAlgebra F M)}) :=
  isEssential_of_forall_exists_mul fun _ hx =>
    let ⟨b, h1, h2⟩ := exists_mul_ne_zero_mul_single_eq_zero hm hx
    ⟨b, h1, mem_leftAnnihilator_singleton.mpr h2⟩

/-- `U ≤ Z(_R R)`: every element of `U` is left singular. -/
theorem U_le_singularIdeal [S0Ideal M] [CommonLeftIdentity M] [ColourFamilies M] :
    U F M ≤ singularIdeal (SkewMonoidAlgebra F M) := by
  intro x hx
  rw [← sum_coeff_single x, Finsupp.sum]
  refine sum_mem fun n hn => ?_
  have hn1 : n ≠ 1 := mem_U_iff_support.mp hx n (by rwa [support_coeff] at hn)
  have hs : (single n 1 : SkewMonoidAlgebra F M) ∈ singularIdeal _ :=
    mem_singularIdeal.mpr (isEssential_leftAnnihilator_single hn1)
  have := (singularIdeal (SkewMonoidAlgebra F M)).mul_mem_left (single 1 (x.coeff n)) _ hs
  rwa [single_mul_single, one_mul, one_smul, mul_one] at this

/-- Elements outside `U` have zero left annihilator (left cancellation). -/
theorem eq_zero_of_mul_eq_zero_of_notMem_U [S0Ideal M] [IsLeftCancelMul M]
    {x b : SkewMonoidAlgebra F M} (hx : x ∉ U F M) (h : b * x = 0) : b = 0 := by
  have hc : aug F M x ≠ 0 := fun h' => hx (mem_U.mpr h')
  set c := aug F M x
  set w := 1 - single 1 c⁻¹ * x with hw
  have hwU : w ∈ U F M := by
    rw [mem_U, ← aug_apply, hw, map_sub, map_one, map_mul, aug_apply, coeff_single,
      Finsupp.single_eq_same, inv_mul_cancel₀ hc, sub_self]
  have hx' : x = single 1 c * (1 - w) := by
    rw [hw, sub_sub_cancel, ← mul_assoc, single_mul_single, one_mul, one_smul,
      mul_inv_cancel₀ hc, single_one_one, one_mul]
  have h1 : b * single 1 c = b * single 1 c * w := by
    have : b * single 1 c * (1 - w) = 0 := by rw [mul_assoc, ← hx', h]
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this
  have h2 := eq_zero_of_eq_mul_of_mem_U hwU h1
  calc b = b * single 1 c * single 1 c⁻¹ := by
        rw [mul_assoc, single_mul_single, one_mul, one_smul, mul_inv_cancel₀ hc, single_one_one,
          mul_one]
    _ = 0 := by rw [h2, zero_mul]

/-- **`Z(_R R) = U`**. -/
theorem singularIdeal_eq_U [S0Ideal M] [CommonLeftIdentity M] [ColourFamilies M]
    [IsLeftCancelMul M] : singularIdeal (SkewMonoidAlgebra F M) = U F M := by
  refine le_antisymm (fun x hx => ?_) U_le_singularIdeal
  by_contra hxU
  have hess := mem_singularIdeal.mp hx
  have hbot : leftAnnihilator {x} = ⊥ := by
    refine le_antisymm (fun b hb => ?_) bot_le
    exact (Submodule.mem_bot _).mpr
      (eq_zero_of_mul_eq_zero_of_notMem_U hxU (mem_leftAnnihilator_singleton.mp hb))
  rw [hbot] at hess
  exact hess ⊤ top_ne_bot (by rw [bot_inf_eq])

/-- **`F ∗ M` is not left nonsingular** (`¬ P_73.left`), for every `M`-field `F`:
`l(m)` is essential for any `m ∈ S₀`, and `S₀ ≠ ∅` by (M3). -/
theorem not_P_73_left [S0Ideal M] [CommonLeftIdentity M] [ColourFamilies M] :
    ¬ P_73.left (SkewMonoidAlgebra F M) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne_one (M := M)
  have := h (single m 1) (isEssential_leftAnnihilator_single hm)
  rw [single_eq_zero] at this
  exact one_ne_zero this

end SkewMonoidField

end DartLean
