module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.Socle.Socle
public import TauCeti.RingTheory.Jacobson.Semiprimary
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Noetherian.Orzech

@[expose] public section

/-! # The left socle of a left coherent right chain ring

Let `R` be a local ring whose right ideals form a chain, i.e. any two elements are comparable for
`∣` (`a ∣ b` means `b ∈ aR`).  If `R` is left coherent, its left socle `S` is finitely generated
(`CoherentChainSocle.fg_socle`).

Suppose `S` is not finitely generated, let `J` be the radical and `U = {c | S c = 0}`.

1. `J = x R`, `x y = 0 ↔ y ∈ S`, and `J` is not nilpotent.
2. If `l(c) ⊆ U`, then `S ∩ l(c)` is finitely generated (`fg_ker`): lifting `s ∈ S ∩ l(c)` along a
   presentation of `l(c)` and multiplying by `x` embeds the submodules of `S ∩ l(c)` in those of the
   radical quotient of the relation module.
3. If `S ∩ l(c)` or `S c` is finitely generated, then `S ∩ l(c)` is killed by `R c`
   (`ker_mul_eq_zero`): for a unit `u`, multiplication by `u` can only permute the kernel.
4. If `U` is prime, some `s₀ ∈ S` is killed by no nonzero ideal outside `U` (`exists_faithful`).
5. `U` is prime, and no nonzero `s ∈ S` has right annihilator inside `U`. This is direct if
   `U² = U`; otherwise `U³ = 0`, and `not_ann_le_of_nilpotent` applies.
6. By 3 and 4, `S ∩ l(c)` and `S c` are not finitely generated for `c ∈ r(s₀) ∖ U`, and then `S g`
   is not finitely generated for any `g ∉ U`. Step 2 and primeness give `t ∉ U` with `t² = 0`,
   `s₀ t = 0`. A factorization `t = w d` with `l(t) w` finitely generated inside `S` (`exists_factor`)
   leads to a contradiction with primeness (`false_of_factor`).
-/

namespace DartLean.CoherentChainSocle

variable {R : Type*} [Ring R]

/-- Kernel of right multiplication by `c` on a left ideal `S`. -/
abbrev ker (S : Ideal R) (c : R) : Ideal R := S ⊓ leftAnnihilator {c}

theorem mem_ker {S : Ideal R} {c s : R} : s ∈ ker S c ↔ s ∈ S ∧ s * c = 0 := by
  simp [ker]

/-- The left ideal `S c`. -/
abbrev img (S : Ideal R) (c : R) : Ideal R := Submodule.map (LinearMap.mulRight R c) S

theorem mem_img {S : Ideal R} {c y : R} : y ∈ img S c ↔ ∃ s ∈ S, s * c = y := by
  exact Submodule.mem_map

theorem fg_of_le {S N : Ideal R} [IsSemisimpleModule R S] (hN : N ≤ S) (hfg : N.FG)
    {N' : Ideal R} (h : N' ≤ N) : N'.FG := by
  have : IsSemisimpleModule R N := .of_injective _ (Submodule.inclusion_injective hN)
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hfg
  have : IsNoetherian R N := inferInstance
  have := isNoetherian_of_le h
  exact Module.Finite.iff_fg.mp inferInstance

section Local

variable [IsLocalRing R]

theorem unit_induction {p : R → Prop} (hu : ∀ u : Rˣ, p u) (ha : ∀ a b, p a → p b → p (a + b))
    (r : R) : p r := by
  rcases IsLocalRing.isUnit_or_mem_jacobson r with ⟨u, rfl⟩ | h
  · exact hu u
  · have h1 : IsUnit (1 + r) := by
      simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h 1
    obtain ⟨v, hv⟩ := h1
    have : r = (v : R) + ((-1 : Rˣ) : R) := by simp [hv]
    rw [this]
    exact ha _ _ (hu _) (hu _)

/-- Step 3. -/
theorem ker_mul_eq_zero (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {S : Ideal R} [S.IsTwoSided]
    [IsSemisimpleModule R S] {c : R} (h : (ker S c).FG ∨ (img S c).FG) {s : R}
    (hs : s ∈ S) (hsc : s * c = 0) (r : R) : s * r * c = 0 := by
  refine unit_induction (p := fun r => s * r * c = 0) (fun u => ?_)
    (fun a b ha hb => by rw [mul_add, add_mul, ha, hb, add_zero]) r
  rcases hc c (u * c) with ⟨z, hz⟩ | ⟨z, hz⟩
  · rw [mul_assoc, hz, ← mul_assoc, hsc, zero_mul]
  rcases h with h | h
  · have hss : IsSemisimpleModule R (ker S c) :=
      .of_injective _ (Submodule.inclusion_injective (inf_le_left : ker S c ≤ S))
    have : Module.Finite R (ker S c) := Module.Finite.iff_fg.mpr h
    let f : ker S c →ₗ[R] ker S c := (LinearMap.mulRight R (↑u⁻¹ : R)).restrict fun a ha => by
      obtain ⟨haS, hac⟩ := mem_ker.mp ha
      refine mem_ker.mpr ⟨S.mul_mem_right _ haS, ?_⟩
      simp only [LinearMap.mulRight_apply]
      rw [hz, ← mul_assoc, ← mul_assoc, mul_assoc a, Units.inv_mul, mul_one, hac, zero_mul]
    have hinj : Function.Injective f := fun a b hab => Subtype.ext <| by
      simpa [f] using congrArg Subtype.val hab
    obtain ⟨⟨a, ha⟩, hfa⟩ := IsArtinian.surjective_of_injective_endomorphism f hinj
      ⟨s, mem_ker.mpr ⟨hs, hsc⟩⟩
    have hfa : a * ↑u⁻¹ = s := congrArg Subtype.val hfa
    rw [← hfa, mul_assoc a, Units.inv_mul, mul_one]
    exact (mem_ker.mp ha).2
  · have hss : IsSemisimpleModule R (img S c) := by
      have : img S c ≤ S := fun y hy => by
        obtain ⟨a, ha, rfl⟩ := mem_img.mp hy
        exact S.mul_mem_right _ ha
      exact .of_injective _ (Submodule.inclusion_injective this)
    have : Module.Finite R (img S c) := Module.Finite.iff_fg.mpr h
    have key (a : R) : a * c * z = a * ↑u⁻¹ * c := by
      conv_rhs => rw [hz]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    let f : img S c →ₗ[R] img S c := (LinearMap.mulRight R z).restrict fun y hy => by
      obtain ⟨a, ha, rfl⟩ := mem_img.mp hy
      exact mem_img.mpr ⟨a * ↑u⁻¹, S.mul_mem_right _ ha, (key a).symm⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨a, ha, rfl⟩ := mem_img.mp hy
      refine ⟨⟨a * u * c, mem_img.mpr ⟨_, S.mul_mem_right _ ha, rfl⟩⟩, Subtype.ext ?_⟩
      change a * u * c * z = a * c
      rw [key, mul_assoc a, Units.mul_inv, mul_one]
    have hinj := IsNoetherian.injective_of_surjective_endomorphism f hsurj
    have h0 : (⟨s * u * c, mem_img.mpr ⟨_, S.mul_mem_right _ hs, rfl⟩⟩ : img S c) = 0 := by
      apply hinj
      refine Subtype.ext ?_
      change s * u * c * z = _
      rw [key, mul_assoc s, Units.mul_inv, mul_one, hsc, map_zero]
      rfl
    exact congrArg Subtype.val h0

omit [IsLocalRing R] in
/-- Step 4. -/
theorem exists_faithful (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {S : Ideal R} {U : Set R} {x : R}
    (hxS : ∀ y, x * y = 0 ↔ y ∈ S) (hSx : ∀ s ∈ S, ∃ y, s = x * y)
    (hU : ∀ c, c ∈ U ↔ ∀ s ∈ S, s * c = 0) (hS : ∃ s ∈ S, s ≠ 0)
    (hprime : ∀ a b, a ∉ U → b ∉ U → ∃ r, a * r * b ∉ U) :
    ∃ s ∈ S, ∀ c, c ∉ U → ∃ r, s * r * c ≠ 0 := by
  by_contra! h
  obtain ⟨s, hs, hs0⟩ := hS
  obtain ⟨q, rfl⟩ := hSx s hs
  have hnot {c : R} (hcU : c ∉ U) : ∃ s ∈ S, s * c ≠ 0 := by
    simpa [hU] using hcU
  obtain ⟨c₀, hc₀, h₀⟩ := h _ hs
  obtain ⟨s', hs', hs'0⟩ := hnot hc₀
  obtain ⟨c₁, hc₁, h₁⟩ := h s' hs'
  have hqc : q * c₀ ∈ S := (hxS _).mp (by simpa [mul_assoc] using h₀ 1)
  obtain ⟨c₂, hc₂, h₂⟩ := h _ hqc
  obtain ⟨r', hr'⟩ := hprime c₁ c₂ hc₁ hc₂
  have hq (r : R) : q * r * (c₁ * r' * c₂) = 0 := by
    rcases hc c₀ (r * c₁) with ⟨z, hz⟩ | ⟨z, hz⟩
    · calc q * r * (c₁ * r' * c₂) = q * (r * c₁) * r' * c₂ := by noncomm_ring
        _ = q * c₀ * (z * r') * c₂ := by rw [hz]; noncomm_ring
        _ = 0 := h₂ _
    · exact absurd (by rw [hz, ← mul_assoc, ← mul_assoc, h₁, zero_mul]) hs'0
  obtain ⟨s'', hs'', hne⟩ := hnot hr'
  rcases hc q s'' with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact hne (hq z)
  · refine hs0 ?_
    rw [← mul_assoc, (hxS _).mpr hs'', zero_mul]

omit [IsLocalRing R] in
/-- For `0 ≠ s ∈ S`, write `s = x q = q r`. -/
theorem exists_back (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {S : Ideal R} {x : R}
    (hxS : ∀ y, x * y = 0 ↔ y ∈ S) (hSx : ∀ s ∈ S, x ∣ s) {s : R} (hs : s ∈ S) (hs0 : s ≠ 0) :
    ∃ q r, x * q = s ∧ q * r = s ∧ s * r = 0 := by
  obtain ⟨q, hq⟩ := hSx s hs
  have hxs : x * s = 0 := (hxS s).mpr hs
  obtain ⟨r, hr⟩ : q ∣ s := (hc q s).resolve_right fun ⟨z, hz⟩ => hs0 <| by
    rw [hq, hz, ← mul_assoc, hxs, zero_mul]
  refine ⟨q, r, hq.symm, hr.symm, ?_⟩
  calc s * r = x * (q * r) := by rw [← mul_assoc, ← hq]
    _ = 0 := by rw [← hr, hxs]

/-- Products of `n` elements of `c R`. -/
def words (c : R) : ℕ → Set R
  | 0 => Set.univ
  | n + 1 => {y | ∃ z, ∃ p ∈ words c n, y = c * z * p}

omit [IsLocalRing R] in
/-- If `s = x q = q r` is nonzero in `S`, then `r` lies in no nilpotent right ideal `c R`. -/
theorem not_dvd_of_words (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {S : Ideal R} [S.IsTwoSided] {x : R}
    (hx : ∀ a, IsUnit a ∨ x ∣ a) (hxS : ∀ y, x * y = 0 ↔ y ∈ S) (hpow : ∀ n, x ^ n ∉ S)
    {s q r c : R} (hs : s ∈ S) (hs0 : s ≠ 0) (hq : x * q = s) (hr : q * r = s) {n : ℕ}
    (hn : ∀ p ∈ words c n, p = 0) : ¬ c ∣ r := by
  intro hcr
  have hxs : x * s = 0 := (hxS s).mpr hs
  have key (m : ℕ) : ∃ q r p, x ^ (m + 1) * q = s ∧ c ∣ r ∧ q * r = x * q ∧ p ∈ words c m ∧
      s = q * p := by
    induction m with
    | zero => exact ⟨q, r, r, by simpa using hq, hcr, hr.trans hq.symm, Set.mem_univ _, hr.symm⟩
    | succ m ih =>
      obtain ⟨q, r, p, hq, hcr, hqr, hp, hsp⟩ := ih
      obtain ⟨q', rfl⟩ : x ∣ q := (hx q).resolve_left fun ⟨u, hu⟩ => hpow (m + 1) <| by
        have : x ^ (m + 1) = s * ↑u⁻¹ := by rw [← hq, ← hu, mul_assoc, Units.mul_inv, mul_one]
        exact this ▸ S.mul_mem_right _ hs
      have hq' : x ^ (m + 1 + 1) * q' = s := by rw [pow_succ, mul_assoc, hq]
      obtain ⟨r', hr'⟩ : q' ∣ x * q' := (hc _ _).resolve_right fun ⟨z, hz⟩ => hs0 <| by
        rw [← hq', pow_succ', hz, mul_assoc, ← mul_assoc _ _ z, hq, ← mul_assoc, hxs, zero_mul]
      have hsub : x * q' * (r' - r) = 0 := by
        rw [mul_sub, hqr, mul_assoc, ← hr', sub_self]
      obtain ⟨a, ha⟩ : r ∣ r' - r := (hc _ _).resolve_right fun ⟨z, hz⟩ => hs0 <| by
        rw [← hq, pow_succ, mul_assoc, ← hqr, hz, ← mul_assoc (x * q'), hsub, zero_mul, mul_zero]
      obtain ⟨z, hz⟩ : c ∣ r' := by
        rw [← sub_add_cancel r' r, ha]
        exact dvd_add (hcr.mul_right a) hcr
      exact ⟨q', r', r' * p, hq', ⟨z, hz⟩, hr'.symm, ⟨z, p, hp, by rw [hz]⟩, by
        rw [← mul_assoc, ← hr', hsp]⟩
  obtain ⟨q, r, p, -, -, -, hp, hsp⟩ := key n
  exact hs0 (by rw [hsp, hn p hp, mul_zero])

omit [IsLocalRing R] in
/-- Step 5. -/
theorem prime_and_ann (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {S U : Ideal R} [S.IsTwoSided]
    [U.IsTwoSided] {x : R} (hx : ∀ a, IsUnit a ∨ x ∣ a) (hxS : ∀ y, x * y = 0 ↔ y ∈ S)
    (hSx : ∀ s ∈ S, x ∣ s) (hpow : ∀ n, x ^ n ∉ S) (hU : ∀ c, c ∈ U ↔ ∀ s ∈ S, s * c = 0)
    (hSU : S ≤ U) (hS : ∃ s ∈ S, s ≠ 0) (hq : ∀ q ∈ U, ∃ a ∉ U, a * q = 0) :
    (∀ a b, a ∉ U → b ∉ U → ∃ r, a * r * b ∉ U) ∧
      ∀ s ∈ S, s ≠ 0 → ∃ c ∉ U, s * c = 0 := by
  have hdvd {a u : R} (ha : a ∉ U) (hu : u ∈ U) : a ∣ u :=
    (hc a u).resolve_right fun ⟨z, hz⟩ => ha (hz ▸ U.mul_mem_right z hu)
  by_cases hUU : U * U = U
  · have hI (y : R) (hy : ∀ u ∈ U, ∀ v ∈ U, y * (u * v) = 0) (u : R) (hu : u ∈ U) :
        y * u = 0 := by
      rw [← hUU] at hu
      refine Submodule.smul_induction_on (p := fun u => y * u = 0) hu hy fun a b ha hb => ?_
      rw [mul_add, ha, hb, add_zero]
    have hZ (y : R) (hy : ∀ u ∈ U, y * u = 0) : y ∈ U := by
      by_contra hyU
      obtain ⟨s, hs, hs0⟩ := hS
      have := hI 1 (fun u hu v hv => by
        obtain ⟨z, rfl⟩ := hdvd hyU hu
        rw [one_mul, mul_assoc]
        exact hy _ (U.mul_mem_left z hv)) s (hSU hs)
      exact hs0 (by simpa using this)
    refine ⟨fun a b ha hb => ⟨1, fun hab => ?_⟩, fun s hs hs0 => ?_⟩
    · rw [mul_one] at hab
      obtain ⟨e, he, heab⟩ := hq _ hab
      refine he (hZ e (hI e fun u hu v hv => ?_))
      obtain ⟨z, rfl⟩ := hdvd ha hu
      obtain ⟨z', hz'⟩ := hdvd hb (U.mul_mem_left z hv)
      rw [mul_assoc a, hz', ← mul_assoc, ← mul_assoc, mul_assoc e, heab, zero_mul]
    · obtain ⟨q, r, hxq, hqr, hsr⟩ := exists_back hc hxS hSx hs hs0
      refine ⟨r, fun hr => hs0 ?_, hsr⟩
      rw [← hqr]
      refine hI q (fun u hu v hv => ?_) r hr
      have : q * u ∈ S := (hxS _).mp (by rw [← mul_assoc, hxq]; exact (hU u).mp hu s hs)
      rw [← mul_assoc]
      exact (hU v).mp hv _ this
  · have hU3 (w u v : R) (hw : w ∈ U) (hu : u ∈ U) (hv : v ∈ U) : w * u * v = 0 := by
      obtain ⟨q, hqU, hqq⟩ := Set.not_subset.mp fun h : (U : Set R) ⊆ (U * U : Ideal R) =>
        hUU (le_antisymm Ideal.mul_le_left h)
      obtain ⟨a, ha, haq⟩ := hq q hqU
      obtain ⟨z, rfl⟩ := hdvd ha hw
      have hm : z * u * v ∈ U * U := Ideal.mul_mem_mul (U.mul_mem_left z hu) hv
      obtain ⟨y, hy⟩ : q ∣ z * u * v :=
        (hc _ _).resolve_right fun ⟨y, hy⟩ => hqq (hy ▸ Ideal.mul_mem_right y _ hm)
      calc a * z * u * v = a * (z * u * v) := by noncomm_ring
        _ = 0 := by rw [hy, ← mul_assoc, haq, zero_mul]
    have hsemi (c : R) (hcU : c ∉ U) : ∃ r, c * r * c ∉ U := by
      by_contra! h
      obtain ⟨s, hs, hsc⟩ : ∃ s ∈ S, s * c ≠ 0 := by simpa [hU] using hcU
      have hs0 : s ≠ 0 := fun h => hsc (by rw [h, zero_mul])
      obtain ⟨q, r, hxq, hqr, hsr⟩ := exists_back hc hxS hSx hs hs0
      refine not_dvd_of_words hc hx hxS hpow hs hs0 hxq hqr (c := c) (n := 6) ?_ ?_
      · rintro _ ⟨z₁, _, ⟨z₂, _, ⟨z₃, _, ⟨z₄, _, ⟨z₅, _, ⟨z₆, p, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
          rfl⟩
        have := hU3 _ _ _ (h z₁) (U.mul_mem_left z₂ (h z₃))
          (U.mul_mem_left z₄ (U.mul_mem_right (z₆ * p) (h z₅)))
        rw [← this]
        noncomm_ring
      · exact (hc c r).resolve_right fun ⟨z, hz⟩ => hsc (by rw [hz, ← mul_assoc, hsr, zero_mul])
    refine ⟨fun a b ha hb => ?_, fun s hs hs0 => ?_⟩
    · by_contra! h
      rcases hc a b with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · obtain ⟨r, hr⟩ := hsemi _ hb
        exact hr (by simpa only [mul_assoc] using h (z * r))
      · obtain ⟨r, hr⟩ := hsemi _ ha
        exact hr (by simpa only [mul_assoc] using U.mul_mem_right z (h r))
    · obtain ⟨q, r, hxq, hqr, hsr⟩ := exists_back hc hxS hSx hs hs0
      refine ⟨r, fun hr => ?_, hsr⟩
      refine not_dvd_of_words hc hx hxS hpow hs hs0 hxq hqr (c := r) (n := 3) ?_ dvd_rfl
      rintro _ ⟨z₁, _, ⟨z₂, _, ⟨z₃, p, -, rfl⟩, rfl⟩, rfl⟩
      rw [← hU3 _ _ _ (U.mul_mem_right z₁ hr) (U.mul_mem_right z₂ hr)
        (U.mul_mem_right (z₃ * p) hr)]
      noncomm_ring

omit [IsLocalRing R] in
/-- The factorization in step 6. -/
theorem exists_factor (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {S U : Ideal R} [S.IsTwoSided]
    (hSU : S ≤ U) {t b s : R} (hfg : (leftAnnihilator {t}).FG) (hb : b ∉ U) (hbt : b * t = 0)
    (hs : s ∈ S) (hst : s * t ≠ 0) :
    ∃ w d, t = w * d ∧ t ∣ d ∧ (img (leftAnnihilator {t}) w).FG ∧
      img (leftAnnihilator {t}) w ≤ S := by
  classical
  obtain ⟨F, hF⟩ := hfg
  have key (F' : Finset R) (hF' : ∀ a ∈ F', a * t = 0) :
      ∃ w d, t = w * d ∧ (w = 1 ∨ s * d = 0) ∧ ∀ a ∈ F', s ∣ a * w := by
    induction F' using Finset.induction_on with
    | empty => exact ⟨1, t, by simp, .inl rfl, by simp⟩
    | insert a F' _ ih =>
      obtain ⟨w, d, htw, hd, hw⟩ := ih fun a ha => hF' a (Finset.mem_insert_of_mem ha)
      have hat := hF' a (Finset.mem_insert_self _ _)
      rcases hc s (a * w) with h | ⟨z, hz⟩
      · exact ⟨w, d, htw, hd, fun a' ha' => (Finset.mem_insert.mp ha').elim (· ▸ h) (hw a')⟩
      · obtain ⟨d', hd'⟩ : w * z ∣ t := (hc _ _).resolve_right fun ⟨y, hy⟩ => hst <| by
          rw [hz, mul_assoc a, hy, ← mul_assoc, hat, zero_mul, zero_mul]
        refine ⟨w * z, d', hd', .inr ?_, fun a' ha' => ?_⟩
        · rw [hz, mul_assoc a, mul_assoc, ← hd', hat]
        · rcases Finset.mem_insert.mp ha' with rfl | ha'
          · rw [← mul_assoc, ← hz]
          · rw [← mul_assoc]
            exact (hw a' ha').mul_right z
  obtain ⟨w, d, htw, hd, hw⟩ := key F fun a ha =>
    mem_leftAnnihilator_singleton.mp (hF ▸ Submodule.subset_span ha)
  have hwS : ∀ a ∈ F, a * w ∈ S := fun a ha => by
    obtain ⟨z, hz⟩ := hw a ha
    exact hz ▸ S.mul_mem_right z hs
  have hle : img (leftAnnihilator {t}) w ≤ S := by
    rw [← hF, img, Submodule.map_le_iff_le_comap]
    exact Submodule.span_le.mpr hwS
  have hsd : s * d = 0 := hd.resolve_left fun h1 => hb <| hSU <| hle <|
    mem_img.mpr ⟨b, mem_leftAnnihilator_singleton.mpr hbt, by rw [h1, mul_one]⟩
  exact ⟨w, d, htw, (hc _ _).resolve_right fun ⟨z, hz⟩ => hst (by
    rw [hz, ← mul_assoc, hsd, zero_mul]), Submodule.FG.map _ ⟨F, hF⟩, hle⟩

/-- End of step 6: with `t = w d`, `t ∣ d`, `t² = 0` and `l(t) = l(w)` modulo `U`, the set
`{z | p w ∉ U, p w z ∈ U for some p}` lies in `t R`, is stable under left units and is not in `U`. -/
theorem false_of_factor (hc : ∀ a b : R, a ∣ b ∨ b ∣ a) {U : Ideal R} [U.IsTwoSided]
    (hprime : ∀ a b, a ∉ U → b ∉ U → ∃ r, a * r * b ∉ U) {t w d : R} (ht : t ∉ U)
    (htt : t * t = 0) (htw : t = w * d) (htd : t ∣ d) (hv : ∀ v, v * t ∈ U → v * w ∈ U) :
    False := by
  have hwU : w ∉ U := fun h => ht (htw ▸ U.mul_mem_right d h)
  have htwU : t * w ∈ U := hv t (htt ▸ U.zero_mem)
  have hw2 (p : R) (h : p * w * w ∈ U) : p * w ∈ U := by
    have h1 : p * w * t ∈ U := by
      have := U.mul_mem_right d h
      rwa [mul_assoc (p * w), ← htw] at this
    obtain ⟨e, he⟩ := htd
    refine hv p ?_
    have := U.mul_mem_right e h1
    rwa [mul_assoc, mul_assoc, ← he, ← htw] at this
  -- the set `T` and its two properties
  let T (z : R) : Prop := ∃ p, p * w ∉ U ∧ p * w * z ∈ U
  have hTt {z : R} (hz : T z) : t * z = 0 := by
    obtain ⟨p, hp, hpz⟩ := hz
    obtain ⟨y, rfl⟩ : t ∣ z := (hc _ _).resolve_right fun ⟨y, hy⟩ => hp <| by
      have h1 : p * w * t ∈ U := by rw [hy, ← mul_assoc]; exact U.mul_mem_right y hpz
      exact hw2 p (hv _ h1)
    rw [← mul_assoc, htt, zero_mul]
  have hTu {y : R} (hy : T y) (u : Rˣ) : T (u * y) := by
    obtain ⟨p, hp, hpy⟩ := hy
    obtain ⟨y', rfl⟩ : w ∣ y := (hc _ _).resolve_right fun ⟨z, hz⟩ => hp <| hw2 p <| by
      
      have := U.mul_mem_right z hpy
      rwa [mul_assoc (p * w), ← hz] at this
    have hwJ : w ∈ Ring.jacobson R := (IsLocalRing.isUnit_or_mem_jacobson w).resolve_left
      fun ⟨v, hv⟩ => ht (by simpa [← hv, mul_assoc] using U.mul_mem_right (↑v⁻¹ : R) htwU)
    obtain ⟨v, hvw⟩ : IsUnit (1 - w * u) := by
      simpa [sub_eq_add_neg] using
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hwJ (-u)
    set P := p * w with hP
    have hPw : P * w ∉ U := fun h => hp (hw2 p h)
    have hcomm : (↑v⁻¹ : R) * (w * u) = w * u * ↑v⁻¹ := by
      have : Commute (v : R) (w * u) := by
        rw [hvw]; exact (Commute.one_left _).sub_left (Commute.refl _)
      exact this.units_inv_left
    set z := (↑u⁻¹ : R) * y' with hz
    have hy : w * u * z = w * y' := by rw [hz, mul_assoc w, Units.mul_inv_cancel_left]
    have h1 : P * (w * u) * z ∈ U := by rwa [mul_assoc P, hy]
    have h2 : P * (w * u) * ↑v⁻¹ * (z - w * y') ∈ U := by
      have : z - w * y' = v * z := by rw [hvw, sub_mul, one_mul, hy]
      rwa [this, mul_assoc, Units.inv_mul_cancel_left]
    rcases hc (z - w * y') z with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨P * ↑v⁻¹, fun h => ?_, ?_⟩
      · have h3 : P * (w * u) * ↑v⁻¹ ∈ U := by
          rw [mul_assoc, ← hcomm, ← mul_assoc, ← mul_assoc]
          exact U.mul_mem_right _ h
        refine hPw ?_
        have := U.mul_mem_right (↑u⁻¹ : R) (U.mul_mem_right (v : R) h3)
        rwa [mul_assoc _ (↑v⁻¹ : R), Units.inv_mul, mul_one, ← mul_assoc, mul_assoc _ (u : R),
          Units.mul_inv, mul_one] at this
      · have h3 : P * (w * u) * ↑v⁻¹ * z ∈ U := by
          rw [ha, ← mul_assoc]; exact U.mul_mem_right a h2
        have h4 := U.sub_mem h3 h2
        rw [← mul_sub, sub_sub_cancel, mul_assoc P, ← hcomm] at h4
        simpa only [mul_assoc] using h4
    · refine ⟨P, hPw, ?_⟩
      have h3 : P * (w * u) * (z - w * y') ∈ U := by
        rw [ha, ← mul_assoc]; exact U.mul_mem_right a h1
      have h4 := U.sub_mem h1 h3
      rw [← mul_sub, sub_sub_cancel] at h4
      simpa only [mul_assoc] using h4
  obtain ⟨r, hr⟩ := hprime t w ht hwU
  obtain ⟨y, hy⟩ : r * w ∣ t := (hc _ _).resolve_right fun ⟨y, hy⟩ => hr <| by
    rw [mul_assoc, hy, ← mul_assoc, htt, zero_mul]; exact U.zero_mem
  have hTy : T y := ⟨t * r, hr, by
    rw [mul_assoc t, mul_assoc t, ← hy, htt]; exact U.zero_mem⟩
  have hyU : y ∉ U := fun h => ht (hy ▸ U.mul_mem_left _ h)
  obtain ⟨r', hr'⟩ := hprime t y ht hyU
  refine hr' ?_
  have : t * r' * y = 0 := unit_induction (p := fun r => t * r * y = 0)
    (fun u => by rw [mul_assoc]; exact hTt (hTu hTy u))
    (fun a b ha hb => by rw [mul_add, add_mul, ha, hb, add_zero]) r'
  exact this ▸ U.zero_mem

/-- Step 1: the radical is `x R`, with the right annihilator of `x` equal to that of the radical. -/
theorem exists_radical_generator (hc : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (hJ : (Ring.jacobson R).FG) :
    ∃ x ∈ Ring.jacobson R, (∀ a ∈ Ring.jacobson R, x ∣ a) ∧
      ∀ y, x * y = 0 → ∀ j ∈ Ring.jacobson R, j * y = 0 := by
  classical
  obtain ⟨F, hF⟩ := id hJ
  have hFJ : ∀ a ∈ F, a ∈ Ring.jacobson R := fun a ha => hF ▸ Submodule.subset_span ha
  have h1 (F' : Finset R) (hF' : ∀ a ∈ F', a ∈ Ring.jacobson R) :
      ∃ x ∈ Ring.jacobson R, ∀ a ∈ F', x ∣ a := by
    induction F' using Finset.induction_on with
    | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | insert a F' _ ih =>
      obtain ⟨x, hx, hxF⟩ := ih fun b hb => hF' b (Finset.mem_insert_of_mem hb)
      rcases hc x a with h | h
      · exact ⟨x, hx, fun b hb => (Finset.mem_insert.mp hb).elim (· ▸ h) (hxF b)⟩
      · exact ⟨a, hF' a (Finset.mem_insert_self _ _), fun b hb =>
          (Finset.mem_insert.mp hb).elim (· ▸ dvd_rfl) fun hb => h.trans (hxF b hb)⟩
  obtain ⟨x, hx, hxF⟩ := h1 F hFJ
  have hxJ : ∀ a ∈ Ring.jacobson R, x ∣ a := by
    intro b hb
    by_contra hxb
    obtain ⟨c, hcx⟩ := (hc x b).resolve_left hxb
    have hcJ : c ∈ Ring.jacobson R := (IsLocalRing.isUnit_or_mem_jacobson c).resolve_left
      fun ⟨u, hu⟩ => hxb ⟨↑u⁻¹, by rw [hcx, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
    have hbot : Ring.jacobson R = ⊥ := by
      refine Submodule.FG.eq_bot_of_le_jacobson_smul hJ ?_
      conv_lhs => rw [← hF]
      refine Submodule.span_le.mpr fun a ha => ?_
      obtain ⟨z, rfl⟩ := hxF a ha
      rw [hcx, mul_assoc]
      exact Submodule.smul_mem_smul hb (Ideal.mul_mem_right z _ hcJ)
    exact hxb ((Submodule.mem_bot R).mp (hbot ▸ hb) ▸ dvd_zero x)
  refine ⟨x, hx, hxJ, ?_⟩
  -- the radical is generated by finitely many `x u` with `u` a unit
  let X : Set R := Set.range fun u : Rˣ => x * u
  have hXJ : Ideal.span X = Ring.jacobson R := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨u, rfl⟩
      exact Ideal.mul_mem_right _ _ hx
    · rw [← (Ideal.span X).ker_mkQ, LinearMap.le_ker_iff_map]
      refine Submodule.FG.eq_bot_of_le_jacobson_smul (Submodule.FG.map _ hJ) ?_
      rw [← Submodule.map_smul'']
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := hxJ a ha
      rcases IsLocalRing.isUnit_or_mem_jacobson r with ⟨u, rfl⟩ | hr
      · rw [(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u, rfl⟩ :
          x * u ∈ Ideal.span X) |> fun h => (h : (Ideal.span X).mkQ (x * u) = 0)]
        exact Submodule.zero_mem _
      · exact Submodule.mem_map_of_mem (Submodule.smul_mem_smul hx hr)
  obtain ⟨G, hGX, hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).mp
    (show (Ideal.span X).FG from hXJ ▸ hJ)
  have h2 (G' : Finset R) (hG' : ∀ a ∈ G', a ∈ X) :
      ∃ u : Rˣ, ∀ y, x * u * y = 0 → ∀ a ∈ G', a * y = 0 := by
    induction G' using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert a G' _ ih =>
      obtain ⟨u, hu⟩ := ih fun b hb => hG' b (Finset.mem_insert_of_mem hb)
      obtain ⟨u', rfl⟩ := hG' a (Finset.mem_insert_self _ _)
      by_cases h : ∀ y, x * u * y = 0 → x * u' * y = 0
      · exact ⟨u, fun y hy b hb => (Finset.mem_insert.mp hb).elim (· ▸ h y hy) (hu y hy b)⟩
      · push Not at h
        obtain ⟨y₀, h0, h0'⟩ := h
        refine ⟨u', fun y hy b hb => (Finset.mem_insert.mp hb).elim (· ▸ hy) (hu y ?_ b)⟩
        obtain ⟨z, rfl⟩ : y₀ ∣ y := (hc _ _).resolve_right fun ⟨z, hz⟩ => h0' <| by
          rw [hz, ← mul_assoc, hy, zero_mul]
        rw [← mul_assoc, h0, zero_mul]
  obtain ⟨u, hu⟩ := h2 G hGX
  have hkill (y : R) (hy : x * u * y = 0) (j : R) (hj : j ∈ Ring.jacobson R) : j * y = 0 := by
    have hle : Ring.jacobson R ≤ leftAnnihilator {y} := by
      rw [← hXJ, show Ideal.span X = Submodule.span R (G : Set R) from hG]
      exact Submodule.span_le.mpr fun a ha => mem_leftAnnihilator_singleton.mpr (hu y hy a ha)
    exact mem_leftAnnihilator_singleton.mp (hle hj)
  intro y hy j hj
  have := hkill (↑u⁻¹ * y) (by rw [mul_assoc, Units.mul_inv_cancel_left, hy]) (j * u)
    (Ideal.mul_mem_right _ _ hj)
  rwa [mul_assoc, Units.mul_inv_cancel_left] at this

omit [IsLocalRing R] in
/-- Step 2: the syzygy bound. -/
theorem fg_ker {S : Ideal R} [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {x : R}
    (hx : x ∈ Ring.jacobson R) (hxJ : ∀ a ∈ Ring.jacobson R, x ∣ a)
    (hxS : ∀ y, x * y = 0 ↔ y ∈ S) {c : R}
    (hfp : Module.FinitePresentation R (leftAnnihilator {c}))
    (hSL : ∀ s ∈ S, ∀ l, l * c = 0 → s * l = 0) : (ker S c).FG := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R (leftAnnihilator {c})
  let K := LinearMap.ker π
  have hK : K.FG := Module.FinitePresentation.fg_ker π hπ
  have : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  let Q := K ⧸ (Ring.jacobson R • (⊤ : Submodule R K))
  have : IsSemisimpleModule R Q :=
    TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) K
  have : IsNoetherian R Q := inferInstance
  have hπ0 (v : Fin n → R) (hv : ∀ i, v i ∈ S) : π v = 0 := by
    rw [pi_eq_sum_univ' v, map_sum]
    refine Finset.sum_eq_zero fun i _ => Subtype.ext ?_
    rw [map_smul]
    exact hSL _ (hv i) _ (mem_leftAnnihilator_singleton.mp (π _).property)
  let Φ (N : Submodule R (ker S c)) : Submodule R Q :=
    { carrier := {q | ∃ (y : Fin n → R) (h : x • y ∈ K),
        Submodule.Quotient.mk ⟨x • y, h⟩ = q ∧ ∃ m ∈ N, (m : R) = π y}
      zero_mem' := ⟨0, by simp, (Submodule.Quotient.mk_eq_zero _).mpr (by
        have : (⟨x • 0, by simp⟩ : K) = 0 := Subtype.ext (smul_zero x)
        exact this ▸ Submodule.zero_mem _), 0, N.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, h, rfl, m, hm, hmy⟩ ⟨y', h', rfl, m', hm', hmy'⟩
        refine ⟨y + y', by rw [smul_add]; exact K.add_mem h h', ?_, m + m', N.add_mem hm hm', by
          simp [hmy, hmy']⟩
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (smul_add _ _ _))
      smul_mem' := by
        rintro r _ ⟨y, h, rfl, m, hm, hmy⟩
        obtain ⟨r', hr'⟩ := hxJ (r * x) (Ideal.mul_mem_left _ r hx)
        have he : x • r' • y = r • x • y := by rw [smul_smul, smul_smul, hr']
        refine ⟨r' • y, by rw [he]; exact K.smul_mem r h, ?_, r' • m, N.smul_mem _ hm, by
          simp [hmy]⟩
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext he) }
  have hΦ (N N' : Submodule R (ker S c)) : Φ N ≤ Φ N' ↔ N ≤ N' := by
    refine ⟨fun h s hs => ?_, fun h q ⟨y, hy, hq, m, hm, hmy⟩ => ⟨y, hy, hq, m, h hm, hmy⟩⟩
    obtain ⟨hsS, hsc⟩ := mem_ker.mp s.property
    obtain ⟨y, hy⟩ := hπ ⟨s, mem_leftAnnihilator_singleton.mpr hsc⟩
    have hyK : x • y ∈ K := LinearMap.mem_ker.mpr <| by
      rw [map_smul, hy]
      exact Subtype.ext ((hxS _).mpr hsS)
    obtain ⟨y', hy', hq, m, hm, hmy⟩ := h ⟨y, hyK, rfl, s, hs, by rw [hy]⟩
    have hd := (Submodule.Quotient.eq _).mp hq
    have hform : ∀ k ∈ Ring.jacobson R • (⊤ : Submodule R K), ∃ k' : K, k = x • k' := by
      intro k hk
      refine Submodule.smul_induction_on hk (fun a ha k _ => ?_) ?_
      · obtain ⟨r, rfl⟩ := hxJ a ha
        exact ⟨r • k, mul_smul _ _ _⟩
      · rintro _ _ ⟨k, rfl⟩ ⟨k', rfl⟩
        exact ⟨k + k', (smul_add _ _ _).symm⟩
    obtain ⟨k, hk⟩ := hform _ hd
    have hk : x • y' - x • y = x • (k : Fin n → R) := congrArg Subtype.val hk
    have h0 : π (y' - y - k) = 0 := hπ0 _ fun i => (hxS _).mp <| by
      have := congrFun hk i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [mul_sub, mul_sub, this, sub_self]
    have hkK : π k = 0 := k.property
    rw [map_sub, map_sub, hkK, sub_zero, sub_eq_zero, hy] at h0
    have : s = m := Subtype.ext (by rw [hmy, h0])
    exact this ▸ hm
  have : WellFoundedGT (Submodule R (ker S c)) := (OrderEmbedding.ofMapLEIff Φ hΦ).wellFoundedGT
  have : IsNoetherian R (ker S c) := isNoetherian_iff.mpr this
  exact Module.Finite.iff_fg.mp inferInstance

/-- **The left socle of a left coherent local right chain ring is finitely generated.** Only
finite presentation of the left annihilators of elements is used. -/
theorem fg_socle (hc : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (hann : ∀ c : R, Module.FinitePresentation R (leftAnnihilator {c})) :
    (Ring.socle R).FG := by
  by_contra hfg
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr (T_96 (R := R) ‹_›).1
  set S := Ring.socle R with hSdef
  have hfga (c : R) : (leftAnnihilator {c}).FG := Module.Finite.iff_fg.mp inferInstance
  have hSJ (y : R) : y ∈ S ↔ ∀ j ∈ Ring.jacobson R, j * y = 0 := by
    rw [hSdef, socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal]
  have : S.IsTwoSided := ⟨fun {a} b ha => (hSJ _).mpr fun j hj => by
    rw [← mul_assoc, (hSJ a).mp ha j hj, zero_mul]⟩
  have : IsSemisimpleModule R S := isSemisimpleModule_socle R
  obtain ⟨s₁, hs₁, hs₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun h : S = ⊥ => hfg (h ▸ Submodule.fg_bot)
  have hJfg : (Ring.jacobson R).FG := by
    have : leftAnnihilator {s₁} = Ring.jacobson R := le_antisymm
      (fun a ha => (IsLocalRing.isUnit_or_mem_jacobson a).resolve_left fun hu =>
        hs₁0 (hu.mul_right_eq_zero.mp (mem_leftAnnihilator_singleton.mp ha)))
      fun a ha => mem_leftAnnihilator_singleton.mpr ((hSJ _).mp hs₁ a ha)
    exact this ▸ hfga s₁
  obtain ⟨x, hx, hxJ, hxy⟩ := exists_radical_generator hc hJfg
  have hxS (y : R) : x * y = 0 ↔ y ∈ S :=
    ⟨fun h => (hSJ y).mpr (hxy y h), fun h => (hSJ y).mp h x hx⟩
  have hunit (a : R) : IsUnit a ∨ x ∣ a :=
    (IsLocalRing.isUnit_or_mem_jacobson a).imp_right (hxJ a)
  have hpow (n : ℕ) : x ^ n ∉ S := by
    intro hn
    have hmem (m : ℕ) : ∀ a ∈ Ring.jacobson R ^ m, x ^ m ∣ a := by
      induction m with
      | zero => simp
      | succ m ih =>
        intro a ha
        rw [Ideal.IsTwoSided.pow_succ] at ha
        refine Submodule.smul_induction_on ha (fun j hj b hb => ?_) fun _ _ => dvd_add
        obtain ⟨r, rfl⟩ := hxJ j hj
        obtain ⟨z, hz⟩ := ih (r * b) (Ideal.mul_mem_left _ r hb)
        exact ⟨z, by rw [smul_eq_mul, mul_assoc, hz, pow_succ', mul_assoc]⟩
    have hnil : Ring.jacobson R ^ (n + 1) = ⊥ := by
      rw [Ideal.IsTwoSided.pow_succ, eq_bot_iff]
      refine Ideal.mul_le.mpr fun j hj b hb => ?_
      obtain ⟨z, rfl⟩ := hmem n b hb
      rw [← mul_assoc, (hSJ _).mp hn j hj, zero_mul]
      exact Submodule.zero_mem _
    have : IsSemiprimaryRing R := ⟨hss, n + 1, hnil⟩
    have : IsNoetherianRing R := IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg.mpr hJfg
    exact hfg (IsNoetherian.noetherian S)
  have hSJ' : S ≤ Ring.jacobson R := fun s hs =>
    (IsLocalRing.isUnit_or_mem_jacobson s).resolve_left fun ⟨u, hu⟩ => hpow 0 <| by
      have := S.mul_mem_right (↑u⁻¹ : R) hs
      rwa [← hu, Units.mul_inv, ← pow_zero x] at this
  have hSx (s : R) (hs : s ∈ S) : x ∣ s := hxJ s (hSJ' hs)
  let U := rightAnnihilatorIdeal S
  have hU (c : R) : c ∈ U ↔ ∀ s ∈ S, s * c = 0 := mem_rightAnnihilatorIdeal
  have : U.IsTwoSided := ⟨fun {a} b ha => (hU _).mpr fun s hs => by
    rw [← mul_assoc, (hU a).mp ha s hs, zero_mul]⟩
  have hSU : S ≤ U := fun c hc => (hU c).mpr fun s hs => (hSJ c).mp hc s (hSJ' hs)
  have hsyz (c : R) (h : ∀ a, a * c = 0 → a ∈ U) : (ker S c).FG :=
    fg_ker hx hxJ hxS (hann c) fun s hs l hl => (hU l).mp (h l hl) s hs
  have hq (q : R) (hq : q ∈ U) : ∃ a ∉ U, a * q = 0 := by
    by_contra! h
    refine hfg ?_
    have : ker S q = S := inf_eq_left.mpr fun s hs =>
      mem_leftAnnihilator_singleton.mpr ((hU q).mp hq s hs)
    exact this ▸ hsyz q fun a ha => by_contra fun haU => h a haU ha
  obtain ⟨hprime, hout⟩ :=
    prime_and_ann hc hunit hxS hSx hpow hU hSU ⟨s₁, hs₁, hs₁0⟩ hq
  obtain ⟨s₀, hs₀, hf⟩ := exists_faithful (U := U) hc hxS hSx hU ⟨s₁, hs₁, hs₁0⟩ hprime
  have h1U : (1 : R) ∉ U := fun h => hs₁0 (by simpa using (hU 1).mp h s₁ hs₁)
  have hs₀0 : s₀ ≠ 0 := fun h => by
    obtain ⟨r, hr⟩ := hf 1 h1U
    exact hr (by rw [h, zero_mul, zero_mul])
  have hA (c : R) (hcU : c ∉ U) (hsc : s₀ * c = 0) : ¬ ((ker S c).FG ∨ (img S c).FG) := by
    intro h
    obtain ⟨r, hr⟩ := hf c hcU
    exact hr (ker_mul_eq_zero hc h hs₀ hsc r)
  obtain ⟨c, hcU, hsc⟩ := hout s₀ hs₀ hs₀0
  have hB (g : R) (hg : g ∉ U) : ¬ (img S g).FG := by
    intro h
    rcases hc g c with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · refine hA _ hcU hsc (.inr ?_)
      have : img S (g * z) = Submodule.map (LinearMap.mulRight R z) (img S g) := by
        rw [img, img, ← Submodule.map_comp]
        congr 1
        ext
        simp
      exact this ▸ Submodule.FG.map _ h
    · exact hA _ hg (by rw [← mul_assoc, hsc, zero_mul]) (.inr h)
  have hann' (c : R) (hcU : c ∉ U) (hsc : s₀ * c = 0) : ∃ a ∉ U, a * c = 0 := by
    by_contra! h
    exact hA c hcU hsc (.inl (hsyz c fun a ha => by_contra fun haU => h a haU ha))
  obtain ⟨a, haU, hac⟩ := hann' c hcU hsc
  obtain ⟨r, hr⟩ := hprime c a hcU haU
  set t := c * r * a with ht
  have htt : t * t = 0 := by
    calc t * t = c * r * (a * c) * (r * a) := by rw [ht]; noncomm_ring
      _ = 0 := by rw [hac, mul_zero, zero_mul]
  obtain ⟨b, hbU, hbt⟩ := hann' t hr (by rw [ht, ← mul_assoc, ← mul_assoc, hsc, zero_mul, zero_mul])
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ S, s * t ≠ 0 := by simpa [hU] using hr
  obtain ⟨w, d, htw, htd, hVfg, hVS⟩ := exists_factor hc hSU (hfga t) hbU hbt hs hst
  refine false_of_factor hc hprime hr htt htw htd fun v hv => by_contra fun hvw => hB _ hvw ?_
  refine fg_of_le hVS hVfg fun y hy => ?_
  obtain ⟨l, hl, rfl⟩ := mem_img.mp hy
  refine mem_img.mpr ⟨l * v, mem_leftAnnihilator_singleton.mpr ?_, mul_assoc _ _ _⟩
  rw [mul_assoc]
  exact (hU _).mp hv l hl

end Local

end DartLean.CoherentChainSocle
