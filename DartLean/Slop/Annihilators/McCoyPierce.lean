module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy
public import DartLean.Slop.Distributive.DistributivePiRegularHelpers

@[expose] public section

universe u

namespace DartLean

/-! # McCoy rings from Pierce stalks with locally nilpotent radical -/

namespace McCoyPierce

open Polynomial AbelianSAMax
open scoped Pointwise

variable {R : Type u} [Ring R]

local notation "Z" => Subring.center R

/-- Words of length `n` over the image of a set are images of words over the set. -/
theorem exists_mem_pow_of_mem_image_pow {S : Type*} [Ring S] (q : R →+* S) {A : Set R} :
    ∀ (n : ℕ) {y : S}, y ∈ (q '' A) ^ n → ∃ z ∈ A ^ n, q z = y
  | 0, y, hy => by
    rw [pow_zero, Set.mem_one] at hy
    exact ⟨1, by simp, by simp [hy]⟩
  | n + 1, y, hy => by
    rw [pow_succ] at hy
    obtain ⟨a, ha, b, ⟨b', hb', rfl⟩, rfl⟩ := Set.mem_mul.mp hy
    obtain ⟨z, hz, rfl⟩ := exists_mem_pow_of_mem_image_pow q n ha
    exact ⟨z * b', by rw [pow_succ]; exact Set.mul_mem_mul hz hb', by rw [map_mul]⟩

/-- T-nilpotence of `J(R)` on either side makes `J(R)` locally nilpotent. -/
theorem isUnit_of_isUnit_mul_of_isUnit_mul {S : Type*} [Ring S] {a b : S} (h1 : IsUnit (a * b))
    (h2 : IsUnit (b * a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hr : a * (b * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have hl : (↑v⁻¹ * b) * a = 1 := by rw [mul_assoc, ← hv, Units.inv_mul]
  exact ⟨⟨a, b * ↑u⁻¹, hr, by rw [← left_inv_eq_right_inv hl hr]; exact hl⟩, rfl⟩

/-- In any ring, `a = a b a` makes `a b` and `b a` idempotent. -/
theorem isIdempotentElem_mul_of_eq {S : Type*} [Ring S] {a b : S} (h : a = a * b * a) :
    IsIdempotentElem (a * b) ∧ IsIdempotentElem (b * a) := by
  constructor
  · change a * b * (a * b) = a * b
    calc a * b * (a * b) = a * b * a * b := by simp only [mul_assoc]
      _ = a * b := by rw [← h]
  · change b * a * (b * a) = b * a
    calc b * a * (b * a) = b * (a * b * a) := by simp only [mul_assoc]
      _ = b * a := by rw [← h]

/-- A central idempotent of `R` maps to `0` or `1` in a Pierce stalk at a prime of the centre. -/
theorem mk_eq_zero_or_one (hab : P_40 R) {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsPrime) {e : R}
    (he : IsIdempotentElem e) :
    Ideal.Quotient.mk (pierceIdeal 𝔪) e = 0 ∨ Ideal.Quotient.mk (pierceIdeal 𝔪) e = 1 := by
  let ez : Z := ⟨e, Subring.mem_center_iff.mpr fun y => (hab e he y).symm⟩
  have hez : IsIdempotentElem ez := Subtype.ext he.eq
  by_cases hm : ez ∈ 𝔪
  · exact Or.inl (DistribPiReg.mk_eq_zero_of_mem (R := R) hez hm)
  · exact Or.inr (DistribPiReg.mk_eq_one_of_notMem (R := R) h𝔪 hez hm)

/-- **Step 2.** In a Pierce stalk of an Abelian, top regular ring with nil radical, every element
is a unit or the image of an element of `J(R)`. -/
theorem isUnit_or_mem_image (hab : P_40 R) (h31 : P_31 R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsPrime) (r : R) :
    IsUnit (Ideal.Quotient.mk (pierceIdeal 𝔪) r) ∨
      ∃ j ∈ Ring.jacobson R, Ideal.Quotient.mk (pierceIdeal 𝔪) r =
        Ideal.Quotient.mk (pierceIdeal 𝔪) j := by
  set q := Ideal.Quotient.mk (pierceIdeal 𝔪)
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hker : ∀ x ∈ RingHom.ker π, IsNilpotent x := fun x hx =>
    hnil x (by rwa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] at hx)
  have hmemJ : ∀ a b : R, π a = π b → a - b ∈ Ring.jacobson R := fun a b h =>
    Ideal.Quotient.eq.mp h
  obtain ⟨ybar, hy⟩ := h31 (π r)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
  obtain ⟨hid1, hid2⟩ := isIdempotentElem_mul_of_eq hy
  obtain ⟨e₁, he₁, hπ₁⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hker _
    ⟨r * y, map_mul π r y⟩ hid1
  obtain ⟨e₂, he₂, hπ₂⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hker _
    ⟨y * r, map_mul π y r⟩ hid2
  -- `r ≡ e₁ r` and `r ≡ r e₂` modulo `J`
  have hr₁ : r - e₁ * r ∈ Ring.jacobson R :=
    hmemJ _ _ (by rw [map_mul, hπ₁, ← hy])
  have hr₂ : r - r * e₂ ∈ Ring.jacobson R :=
    hmemJ _ _ (by rw [map_mul, hπ₂, ← mul_assoc, ← hy])
  have hu₁ : r * y - e₁ ∈ Ring.jacobson R := hmemJ _ _ (by rw [hπ₁, map_mul])
  have hu₂ : y * r - e₂ ∈ Ring.jacobson R := hmemJ _ _ (by rw [hπ₂, map_mul])
  rcases mk_eq_zero_or_one hab h𝔪 he₁ with h₁ | h₁
  · refine Or.inr ⟨_, hr₁, ?_⟩
    rw [map_sub, map_mul, h₁, zero_mul, sub_zero]
  rcases mk_eq_zero_or_one hab h𝔪 he₂ with h₂ | h₂
  · refine Or.inr ⟨_, hr₂, ?_⟩
    rw [map_sub, map_mul, h₂, mul_zero, sub_zero]
  refine Or.inl (isUnit_of_isUnit_mul_of_isUnit_mul (b := q y) ?_ ?_)
  · have : q r * q y = 1 + q (r * y - e₁) := by rw [map_sub, h₁, map_mul]; abel
    rw [this]
    exact (IsNilpotent.map (hnil _ hu₁) q).isUnit_one_add
  · have : q y * q r = 1 + q (y * r - e₂) := by rw [map_sub, h₂, map_mul]; abel
    rw [this]
    exact (IsNilpotent.map (hnil _ hu₂) q).isUnit_one_add

/-- The stalk at a maximal ideal of the centre is nontrivial. -/
theorem nontrivial_stalk {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsMaximal) : Nontrivial (R ⧸ pierceIdeal 𝔪) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  obtain ⟨e, -, hem, he0⟩ := DistribPiReg.exists_of_mk_eq_zero h𝔪 (z := (1 : R)) (by
    rw [map_one]; exact h.symm)
  rw [one_mul] at he0
  exact hem (by rw [show e = 0 from Subtype.ext he0]; exact 𝔪.zero_mem)

/-- **Step 3–4.** The Pierce stalks of an Abelian, top regular ring with locally nilpotent radical
are local with locally nilpotent radical, hence McCoy on both sides. -/
theorem stalk_P_156 (hab : P_40 R) (h31 : P_31 R)
    (hLN : ∀ G : Finset R, (∀ x ∈ G, x ∈ Ring.jacobson R) →
      ∃ N : ℕ, ∀ y ∈ (G : Set R) ^ N, y = 0)
    {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsMaximal) : P_156.left (R ⧸ pierceIdeal 𝔪) := by
  classical
  set q := Ideal.Quotient.mk (pierceIdeal 𝔪)
  have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
    intro x hx
    obtain ⟨N, hN⟩ := hLN {x} (by simpa using hx)
    exact ⟨N, hN _ (Set.pow_mem_pow (by simp))⟩
  have hdich := isUnit_or_mem_image hab h31 hnil h𝔪.isPrime
  have := nontrivial_stalk (R := R) h𝔪
  have : IsLocalRing (R ⧸ pierceIdeal 𝔪) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rcases hdich r with h | ⟨j, hj, hrj⟩
    · exact Or.inl h
    · refine Or.inr ?_
      rw [hrj, sub_eq_add_neg]
      exact ((hnil j hj).map q).neg.isUnit_one_add
  -- `J(stalk)` consists of images of `J(R)`
  have hlift : ∀ x ∈ Ring.jacobson (R ⧸ pierceIdeal 𝔪), ∃ j ∈ Ring.jacobson R, q j = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rcases hdich r with h | ⟨j, hj, hrj⟩
    · exact absurd h (RadicalShape.not_isUnit_of_mem_jacobson hx)
    · exact ⟨j, hj, hrj.symm⟩
  refine (LocalQuasiDuoMcCoy.P_156_and_right_of_locallyNilpotent fun G hG => ?_).1
  choose! j hj hqj using hlift
  obtain ⟨N, hN⟩ := hLN (G.image j) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hj y (hG y hy))
  refine ⟨N, fun y hy => ?_⟩
  have hGim : (G : Set (R ⧸ pierceIdeal 𝔪)) = q '' ((G.image j : Finset R) : Set R) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx
      exact ⟨j x, ⟨x, hx, rfl⟩, hqj x (hG x hx)⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hqj z (hG z hz)]
      exact hz
  rw [hGim] at hy
  obtain ⟨z, hz, rfl⟩ := exists_mem_pow_of_mem_image_pow q N hy
  rw [hN z hz, map_zero]

/-- Finitely many coefficients vanishing in a Pierce stalk are killed by one central idempotent
outside `𝔪`. -/
theorem exists_idem_mul_coeff_eq_zero {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsMaximal) (p : R[X])
    (hp : ∀ i, Ideal.Quotient.mk (pierceIdeal 𝔪) (p.coeff i) = 0) :
    ∃ e : Z, IsIdempotentElem e ∧ e ∉ 𝔪 ∧ ∀ i, p.coeff i * (e : R) = 0 := by
  classical
  have key : ∀ s : Finset ℕ, ∃ e : Z, IsIdempotentElem e ∧ e ∉ 𝔪 ∧
      ∀ i ∈ s, p.coeff i * (e : R) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, IsIdempotentElem.one, (Ideal.ne_top_iff_one _).mp h𝔪.ne_top, by simp⟩
    | insert a s _ ih =>
      obtain ⟨e, he, hem, hes⟩ := ih
      obtain ⟨f, hf, hfm, hfa⟩ := DistribPiReg.exists_of_mk_eq_zero h𝔪 (hp a)
      refine ⟨e * f, he.mul hf, fun h => (h𝔪.isPrime.mem_or_mem h).elim hem hfm, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Subring.coe_mul, show (e : R) * f = f * e from by
          rw [← Subring.coe_mul, ← Subring.coe_mul, mul_comm], ← mul_assoc, hfa, zero_mul]
      · rw [Subring.coe_mul, ← mul_assoc, hes i hi, zero_mul]
  obtain ⟨e, he, hem, hes⟩ := key (Finset.range (p.natDegree + 1))
  refine ⟨e, he, hem, fun i => ?_⟩
  by_cases hi : i ≤ p.natDegree
  · exact hes i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), zero_mul]

/-- **Pierce patching (left McCoy).**  A ring all of whose Pierce stalks (at maximal
ideals of the centre) are left McCoy is left McCoy.  (Abelianness is not needed here: only central
idempotents enter.) -/
theorem P_156_of_stalks
    (hst : ∀ 𝔪 : Ideal Z, 𝔪.IsMaximal → P_156.left (R ⧸ pierceIdeal 𝔪)) : P_156.left R := by
  intro f g hf hg hfg
  -- a stalk where `f` survives
  obtain ⟨𝔪, h𝔪, hf𝔪⟩ : ∃ 𝔪 : Ideal Z, 𝔪.IsMaximal ∧
      f.map (Ideal.Quotient.mk (pierceIdeal 𝔪)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hf ?_
    ext i
    rw [coeff_zero]
    refine DistribPiReg.eq_zero_of_forall_mk_eq_zero fun 𝔪 h𝔪 => ?_
    rw [← coeff_map, hcon 𝔪 h𝔪, coeff_zero]
  set q := Ideal.Quotient.mk (pierceIdeal 𝔪)
  have hne : ∀ e : Z, e ∉ 𝔪 → (e : R) ≠ 0 := fun e hem h0 =>
    hem (by rw [show e = 0 from Subtype.ext h0]; exact 𝔪.zero_mem)
  by_cases hg𝔪 : g.map q = 0
  · obtain ⟨e, -, hem, hge⟩ := exists_idem_mul_coeff_eq_zero h𝔪 g (fun i => by
      rw [← coeff_map, hg𝔪, coeff_zero])
    refine ⟨e, hne e hem, ?_⟩
    ext i
    rw [coeff_C_mul, coeff_zero, ← Subring.mem_center_iff.mp e.property, hge]
  · obtain ⟨s, hs, hsg⟩ := hst 𝔪 h𝔪 (f.map q) (g.map q) hf𝔪 hg𝔪
      (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero])
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨e, he, hem, hrge⟩ := exists_idem_mul_coeff_eq_zero h𝔪 (C r * g) (fun i => by
      rw [← coeff_map, Polynomial.map_mul, map_C, hsg, coeff_zero])
    refine ⟨r * e, fun h0 => hs ?_, ?_⟩
    · have := congrArg q h0
      rwa [map_mul, DistribPiReg.mk_eq_one_of_notMem h𝔪.isPrime he hem, mul_one, map_zero] at this
    · ext i
      have := hrge i
      rw [coeff_C_mul] at this
      rw [coeff_C_mul, coeff_zero, mul_assoc, ← Subring.mem_center_iff.mp e.property, ← mul_assoc,
        this]

/-- An Abelian ring with regular top and locally nilpotent Jacobson radical is left McCoy. -/
theorem P_156_left_of_locallyNilpotent (hab : P_40 R) (h31 : P_31 R)
    (hLN : ∀ G : Finset R, (∀ x ∈ G, x ∈ Ring.jacobson R) →
      ∃ N : ℕ, ∀ y ∈ (G : Set R) ^ N, y = 0) : P_156.left R :=
  P_156_of_stalks fun _ h𝔪 => stalk_P_156 hab h31 hLN h𝔪

end McCoyPierce
end DartLean
