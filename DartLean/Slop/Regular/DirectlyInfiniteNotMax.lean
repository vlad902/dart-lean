module

public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.Socle.InjectiveHullNoMaximal

@[expose] public section

/-! # Directly infinite regular self-injective rings are not max on the other side

Let `A` be a von Neumann regular, left self-injective ring that is not Dedekind finite.

* `exists_halved_corner_biorthogonal`: there are orthogonal idempotents `g₁, g₂` with
  `A g₁ ≅ A g₂` (via `a ∈ g₁ A g₂`, `b ∈ g₂ A g₁`), such that for `g = g₁ + g₂ ≠ 0` the corner
  `g A g` is regular, left self-injective and contains `x i`, `y i` (`i : ℕ`) with
  `x i * y j = δᵢⱼ`.  Goodearl's theorem on directly infinite rings
  (`CuntzRegular.exists_central_pInf`; *Von Neumann Regular Rings*, 10.16) gives a nonzero properly
  infinite idempotent `c`; then `g₁`, `g₂` are two orthogonal copies of `c` under `c`, and `g` is
  again properly infinite.
* `exists_halved_corner_not_P_148_right`: hence `g A g` is not a right max ring
  (`InjectiveNoMaximal.not_P_148_right_of_biorthogonal`).
* `P_148_right_corner`: right max passes to corners.
* `isDedekindFiniteMonoid_of_P_148_right`: a regular, left self-injective, right max ring is
  Dedekind finite.
-/

namespace DartLean

universe u

namespace InjectiveNoMaximal

open CuntzRegular SemiArtinianComparability

/-- A Cuntz pair gives an infinite biorthogonal family `x i * y j = δᵢⱼ`, namely
`x i = t₁ t₂ⁱ`, `y j = s₂ʲ s₁`. -/
theorem biorthogonal_of_cuntz {S : Type*} [Ring S] {s₁ s₂ t₁ t₂ : S} (h11 : t₁ * s₁ = 1)
    (h12 : t₁ * s₂ = 0) (h21 : t₂ * s₁ = 0) (h22 : t₂ * s₂ = 1) :
    ∀ i j : ℕ, t₁ * t₂ ^ i * (s₂ ^ j * s₁) = if i = j then 1 else 0 := by
  intro i
  induction i with
  | zero =>
    intro j
    cases j with
    | zero => simpa using h11
    | succ j =>
      rw [pow_zero, mul_one, pow_succ', mul_assoc, ← mul_assoc, h12, zero_mul]
      simp
  | succ i ih =>
    intro j
    cases j with
    | zero =>
      rw [pow_zero, one_mul, pow_succ, mul_assoc, mul_assoc, h21, mul_zero, mul_zero]
      simp
    | succ j =>
      rw [show t₁ * t₂ ^ (i + 1) * (s₂ ^ (j + 1) * s₁) =
          t₁ * t₂ ^ i * ((t₂ * s₂) * (s₂ ^ j * s₁)) by
        rw [pow_succ, pow_succ']; simp only [mul_assoc], h22, one_mul, ih j]
      simp

variable {A : Type u} [Ring A]

/-- The corner of a properly infinite idempotent contains an infinite biorthogonal family. -/
theorem exists_biorthogonal_corner_of_pInf {g : A} (hg : IsIdempotentElem g) (h : PInf g) :
    ∃ x y : ℕ → hg.Corner, ∀ i j, x i * y j = if i = j then 1 else 0 := by
  obtain ⟨s₁, s₂, t₁, t₂, hs1, hs1', hs2, hs2', ht1, ht1', ht2, ht2', h11, h12, h21, h22⟩ := h
  let mk (a : A) (h : g * a = a) (h' : a * g = a) : hg.Corner :=
    ⟨a, (Subsemigroup.mem_corner_iff hg).mpr ⟨h, h'⟩⟩
  exact ⟨_, _, biorthogonal_of_cuntz (s₁ := mk s₁ hs1 hs1') (s₂ := mk s₂ hs2 hs2')
    (t₁ := mk t₁ ht1 ht1') (t₂ := mk t₂ ht2 ht2') (Subtype.ext h11) (Subtype.ext h12)
    (Subtype.ext h21) (Subtype.ext h22)⟩

/-- **A directly infinite regular left self-injective ring has a nonzero corner `g A g`,
`g = g₁ + g₂` with `A g₁ ≅ A g₂`, that is regular, left self-injective and contains an infinite
biorthogonal family.** -/
theorem exists_halved_corner_biorthogonal (hreg : IsVonNeumannRegular A)
    (hinj : Module.Injective A A) (hdf : ¬ IsDedekindFiniteMonoid A) :
    ∃ (g₁ g₂ a b : A) (hg : IsIdempotentElem (g₁ + g₂)),
      IsIdempotentElem g₁ ∧ IsIdempotentElem g₂ ∧ g₁ * g₂ = 0 ∧ g₂ * g₁ = 0 ∧ g₁ + g₂ ≠ 0 ∧
      g₁ * a = a ∧ a * g₂ = a ∧ g₂ * b = b ∧ b * g₁ = b ∧ a * b = g₁ ∧ b * a = g₂ ∧
      IsVonNeumannRegular hg.Corner ∧ Module.Injective hg.Corner hg.Corner ∧
      ∃ x y : ℕ → hg.Corner, ∀ i j, x i * y j = if i = j then 1 else 0 := by
  obtain ⟨u, v, huv, hvu⟩ : ∃ u v : A, u * v = 1 ∧ v * u ≠ 1 := by
    by_contra! h
    exact hdf ⟨fun {a b} hab => h a b hab⟩
  obtain ⟨c, hc, -, hc0, -, s₁, s₂, t₁, t₂, hs1, hs1', hs2, hs2', ht1, ht1', ht2, ht2', h11, h12,
    h21, h22⟩ :=
    exists_central_pInf (Module.Baer.of_injective hinj) hreg (isCSRing_of_injective hinj)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
      (show IsIdempotentElem (1 : A) from mul_one _) Set.one_mem_center (one_mul u) (mul_one u)
      (one_mul v) (mul_one v) huv hvu
  -- products of the matrix units `sᵢ tⱼ`
  have key : ∀ {p q r s w : A}, q * r = w → p * w = p → p * q * (r * s) = p * s :=
    fun {p q r s w} h1 h2 => by rw [mul_assoc, ← mul_assoc q, h1, ← mul_assoc, h2]
  have key0 : ∀ {p q r s : A}, q * r = 0 → p * q * (r * s) = 0 :=
    fun {p q r s} h1 => by rw [mul_assoc, ← mul_assoc q, h1, zero_mul, mul_zero]
  have hg₁ : IsIdempotentElem (s₁ * t₁) := key h11 hs1'
  have hg₂ : IsIdempotentElem (s₂ * t₂) := key h22 hs2'
  have h12' : s₁ * t₁ * (s₂ * t₂) = 0 := key0 h12
  have h21' : s₂ * t₂ * (s₁ * t₁) = 0 := key0 h21
  have hg : IsIdempotentElem (s₁ * t₁ + s₂ * t₂) := by
    change (s₁ * t₁ + s₂ * t₂) * (s₁ * t₁ + s₂ * t₂) = _
    rw [add_mul, mul_add, mul_add, hg₁.eq, hg₂.eq, h12', h21', add_zero, zero_add]
  have hne : s₁ * t₁ + s₂ * t₂ ≠ 0 := fun h0 => hc0 <| by
    have h1 := congrArg (t₁ * · * s₁) h0
    simp only [mul_zero, zero_mul] at h1
    rw [mul_add, ← mul_assoc, ← mul_assoc, h11, h12, zero_mul, add_zero, ht1, h11] at h1
    exact h1
  -- `g ≤ c` embeds in `c`, which embeds in each half
  have hgc : Embeds (s₁ * t₁ + s₂ * t₂) c := Embeds.of_mul_eq hg hc (by
    rw [add_mul, mul_assoc, ht1', mul_assoc, ht2'])
  have he₁ : Embeds c (s₁ * t₁) :=
    ⟨t₁, s₁, ht1, by rw [← mul_assoc, h11, ht1], by rw [mul_assoc, h11, hs1'], hs1', h11⟩
  have he₂ : Embeds c (s₂ * t₂) :=
    ⟨t₂, s₂, ht2, by rw [← mul_assoc, h22, ht2], by rw [mul_assoc, h22, hs2'], hs2', h22⟩
  have hpi : PInf (s₁ * t₁ + s₂ * t₂) := PInf.of_embeds h12' h21'
    (by rw [mul_add, hg₁.eq, h12', add_zero]) (by rw [mul_add, hg₂.eq, h21', zero_add])
    (Embeds.trans' hgc he₁) (Embeds.trans' hgc he₂)
  exact ⟨s₁ * t₁, s₂ * t₂, s₁ * t₂, s₂ * t₁, hg, hg₁, hg₂, h12', h21', hne, key h11 hs1',
    key h22 hs1', key h22 hs2', key h11 hs2', key h22 hs1', key h11 hs2',
    Corner.isVonNeumannRegular hg hreg,
    SerialSemiprimeSI.injective_corner (isSemiprime_of_isVonNeumannRegular hreg) hinj hg,
    exists_biorthogonal_corner_of_pInf hg hpi⟩

/-- **A directly infinite regular left self-injective ring has a nonzero corner `g A g`,
`g = g₁ + g₂` with `A g₁ ≅ A g₂`, that is not a right max ring.** -/
theorem exists_halved_corner_not_P_148_right (hreg : IsVonNeumannRegular A)
    (hinj : Module.Injective A A) (hdf : ¬ IsDedekindFiniteMonoid A) :
    ∃ (g₁ g₂ a b : A) (hg : IsIdempotentElem (g₁ + g₂)),
      IsIdempotentElem g₁ ∧ IsIdempotentElem g₂ ∧ g₁ * g₂ = 0 ∧ g₂ * g₁ = 0 ∧ g₁ + g₂ ≠ 0 ∧
      g₁ * a = a ∧ a * g₂ = a ∧ g₂ * b = b ∧ b * g₁ = b ∧ a * b = g₁ ∧ b * a = g₂ ∧
      ¬ P_148.right hg.Corner := by
  obtain ⟨g₁, g₂, a, b, hg, h₁, h₂, h12, h21, hne, ha, ha', hb, hb', hab, hba, hregC, hinjC, x, y,
    hxy⟩ := exists_halved_corner_biorthogonal hreg hinj hdf
  have : Nontrivial hg.Corner := ⟨⟨1, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  exact ⟨g₁, g₂, a, b, hg, h₁, h₂, h12, h21, hne, ha, ha', hb, hb', hab, hba,
    not_P_148_right_of_biorthogonal hregC hinjC hxy⟩

/-- Corners of right max rings are right max (`MP_7_P_148` on the opposite ring). -/
theorem P_148_right_corner {e : A} (he : IsIdempotentElem e) (h : P_148.right A) :
    P_148.right he.Corner :=
  RingProperty.right_corner_of_MP_7 MP_7_P_148 he h

/-- **A von Neumann regular, left self-injective, right max ring is Dedekind finite.** -/
theorem isDedekindFiniteMonoid_of_P_148_right (hreg : IsVonNeumannRegular A)
    (hinj : Module.Injective A A) (hmax : P_148.right A) : IsDedekindFiniteMonoid A := by
  by_contra hdf
  obtain ⟨g₁, g₂, a, b, hg, -, -, -, -, -, -, -, -, -, -, -, hnot⟩ :=
    exists_halved_corner_not_P_148_right hreg hinj hdf
  exact hnot (P_148_right_corner hg hmax)

end InjectiveNoMaximal

end DartLean
