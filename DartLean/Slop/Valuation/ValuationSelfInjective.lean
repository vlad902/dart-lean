module

public import DartLean.Slop.Valuation.Kaplansky
public import DartLean.Slop.RingProperties.P_164.Def
public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

universe u

namespace DartLean

/-! # Self-injective valuation rings (Klatt–Levy, Theorem 2.3)

G. B. Klatt and L. S. Levy, *Pre-self-injective rings*, Trans. Amer. Math. Soc. 137 (1969),
407–419, Theorem 2.3 with Proposition 1.3, specialized to valuation rings `T` in which every
element is a unit or a zero divisor (`hud`; this gives Klatt–Levy's condition (1)
`ann ann (Tb) = Tb` by `Kaplansky.dvd_of_ann_le`, and holds in every rank-0 valuation ring):

* `baer_of_congruenceSolvable`: a maximal (`CongruenceSolvable`) such ring satisfies Baer's
  criterion, hence is self-injective;
* `congruenceSolvable_of_baer`: a self-injective such ring is maximal.

`unit_or_zeroDivisor_of_krullDimLE_zero` supplies `hud` for a nontrivial valuation ring of Krull
dimension `0` (Klatt–Levy (1.2): the maximal ideal is nil). -/

namespace ValuationSelfInjective

open Kaplansky

variable {T : Type u} [CommRing T] [PreValuationRing T]

/-- **Klatt–Levy Thm 2.3, (1) ∧ (2) ⟹ self-injective.** -/
theorem baer_of_congruenceSolvable (hud : ∀ x : T, IsUnit x ∨ ∃ y : T, y ≠ 0 ∧ x * y = 0)
    (hcs : CongruenceSolvable T) : Module.Baer T T := by
  classical
  intro I g
  have step1 : ∀ a : I, ∃ c : T, g a = c * (a : T) := by
    intro a
    have hdvd : (a : T) ∣ g a := by
      refine dvd_of_ann_le hud fun r hr => ?_
      have : g (r • a) = r • g a := g.map_smul r a
      rw [show r • a = 0 from Subtype.ext (by simpa using hr), map_zero, smul_eq_mul] at this
      exact this.symm
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c, by rw [hc, mul_comm]⟩
  choose c hc using step1
  have main : ∀ i j : I, (i : T) ∣ (j : T) → (c i - c j) * (j : T) = 0 := by
    rintro i j ⟨d, hd⟩
    have hji : (j : I) = d • i := Subtype.ext (by simpa [mul_comm] using hd)
    have h1 : g j = d * g i := by rw [hji, g.map_smul, smul_eq_mul]
    have h2 : c j * (j : T) = c i * (j : T) := by rw [← hc j, h1, hc i, hd]; ring
    linear_combination -h2
  have hpair : ∀ i j : I, ∃ x : T,
      x - c i ∈ annElem (i : T) ∧ x - c j ∈ annElem (j : T) := by
    intro i j
    rcases ValuationRing.dvd_total (i : T) (j : T) with hij | hij
    · exact ⟨c i, by simp, mem_annElem.mpr (main i j hij)⟩
    · exact ⟨c j, mem_annElem.mpr (main j i hij), by simp⟩
  obtain ⟨x, hx⟩ := hcs I (fun i => annElem (i : T)) c hpair
  refine ⟨LinearMap.toSpanSingleton T T x, fun a ha => ?_⟩
  have h1 := hx ⟨a, ha⟩
  simp only [mem_annElem, sub_mul] at h1
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, hc ⟨a, ha⟩]
  linear_combination h1

/-- **Klatt–Levy Thm 2.3, self-injective ⟹ maximal** (with condition (1) from `hud`). -/
theorem congruenceSolvable_of_baer (hud : ∀ x : T, IsUnit x ∨ ∃ y : T, y ≠ 0 ∧ x * y = 0)
    (hB : Module.Baer T T) : CongruenceSolvable T := by
  classical
  intro ι b r hpair
  have hp : ∀ i j, b i ≤ b j → r i - r j ∈ b j := by
    intro i j hij
    obtain ⟨x, hxi, hxj⟩ := hpair i j
    have := (b j).sub_mem hxj (hij hxi)
    rwa [show x - r j - (x - r i) = r i - r j by ring] at this
  by_cases hmin : ∃ i₀, ∀ i, b i₀ ≤ b i
  · obtain ⟨i₀, hi₀⟩ := hmin
    exact ⟨r i₀, fun i => hp i₀ i (hi₀ i)⟩
  simp only [not_exists, not_forall] at hmin
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  -- elements killing `b i` give the same products with all such `r i`
  have hwd : ∀ (a : T) (i k : ι), (∀ j ∈ b i, a * j = 0) → (∀ j ∈ b k, a * j = 0) →
      a * r i = a * r k := by
    intro a i k hi hk
    rcases DartLean.Kaplansky.ideal_le_total _ (b i) (b k) with h | h
    · have := hk _ (hp i k h)
      linear_combination this
    · have := hi _ (hp k i h)
      linear_combination -this
  -- two killers share a common index
  have hcommon : ∀ (a c : T) (i k : ι), (∀ j ∈ b i, a * j = 0) → (∀ j ∈ b k, c * j = 0) →
      ∃ δ, (∀ j ∈ b δ, a * j = 0) ∧ (∀ j ∈ b δ, c * j = 0) := by
    intro a c i k hi hk
    rcases DartLean.Kaplansky.ideal_le_total _ (b i) (b k) with h | h
    · exact ⟨i, hi, fun j hj => hk j (h hj)⟩
    · exact ⟨k, fun j hj => hi j (h hj), hk⟩
  let A : Ideal T :=
    { carrier := {a | ∃ i, ∀ j ∈ b i, a * j = 0}
      add_mem' := by
        rintro a c ⟨i, hi⟩ ⟨k, hk⟩
        obtain ⟨δ, ha, hc⟩ := hcommon a c i k hi hk
        exact ⟨δ, fun j hj => by rw [add_mul, ha j hj, hc j hj, add_zero]⟩
      zero_mem' := ⟨i₀, fun j _ => zero_mul j⟩
      smul_mem' := by
        rintro s a ⟨i, hi⟩
        exact ⟨i, fun j hj => by rw [smul_eq_mul, mul_assoc, hi j hj, mul_zero]⟩ }
  have hA : ∀ a : A, ∃ i, ∀ j ∈ b i, (a : T) * j = 0 := fun a => a.property
  choose idx hidx using hA
  let f : A →ₗ[T] T :=
    { toFun := fun a => (a : T) * r (idx a)
      map_add' := by
        intro a c
        obtain ⟨δ, ha, hc⟩ := hcommon a c _ _ (hidx a) (hidx c)
        have hac : ∀ j ∈ b δ, ((a : T) + c) * j = 0 := fun j hj => by
          rw [add_mul, ha j hj, hc j hj, add_zero]
        change ((a : T) + c) * r (idx (a + c)) = _
        have e1 := hwd ((a : T) + c) _ δ (hidx (a + c)) hac
        rw [e1, hwd _ _ δ (hidx a) ha, hwd _ _ δ (hidx c) hc]
        ring
      map_smul' := by
        intro s a
        have hsa : ∀ j ∈ b (idx a), (s * a) * j = 0 := fun j hj => by
          rw [mul_assoc, hidx a j hj, mul_zero]
        change (s * (a : T)) * r (idx (s • a)) = s * ((a : T) * r (idx a))
        have e1 := hwd (s * (a : T)) _ (idx a) (hidx (s • a)) hsa
        rw [e1]
        ring }
  obtain ⟨g, hg⟩ := hB A f
  refine ⟨g 1, fun i => ?_⟩
  have hgA : ∀ (a : T) (k : ι), (∀ j ∈ b k, a * j = 0) → a * (g 1 - r k) = 0 := by
    intro a k hk
    have haA : a ∈ A := ⟨k, hk⟩
    have h1 : g a = a * g 1 := by
      rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
    have h2 := hg a haA
    change g a = a * r (idx ⟨a, haA⟩) at h2
    rw [hwd a _ k (hidx ⟨a, haA⟩) hk] at h2
    linear_combination h1.symm.trans h2
  obtain ⟨k, hk⟩ := hmin i
  obtain ⟨t, hti, htk⟩ := Set.not_subset.mp hk
  have hki : b k ≤ b i := (DartLean.Kaplansky.ideal_le_total _ (b i) (b k)).resolve_left hk
  have hbk : b k ≤ Ideal.span {t} := by
    refine (DartLean.Kaplansky.ideal_le_total _ (Ideal.span {t}) (b k)).resolve_left fun h => htk ?_
    exact h (Ideal.mem_span_singleton_self t)
  have hdvd : t ∣ g 1 - r k := by
    refine dvd_of_ann_le hud fun s hs => ?_
    rw [mul_comm]
    refine (mul_comm _ _).trans (hgA s k fun j hj => ?_)
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp (hbk hj)
    rw [← mul_assoc, hs, zero_mul]
  obtain ⟨d, hd⟩ := hdvd
  have h1 : g 1 - r k ∈ b i := by rw [hd]; exact (b i).mul_mem_right d hti
  have := (b i).add_mem h1 (hp k i hki)
  rwa [show g 1 - r k + (r k - r i) = g 1 - r i by ring] at this

/-- In a nontrivial valuation ring of Krull dimension `0`, every element is a unit or a zero
divisor (Klatt–Levy (1.2): the maximal ideal is nil). -/
theorem unit_or_zeroDivisor_of_krullDimLE_zero [Nontrivial T] [Ring.KrullDimLE 0 T] (x : T) :
    IsUnit x ∨ ∃ y : T, y ≠ 0 ∧ x * y = 0 := by
  by_cases hx : IsUnit x
  · exact .inl hx
  right
  have hm : x ∈ IsLocalRing.maximalIdeal T := hx
  obtain ⟨n, hn⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr hm
  classical
  let m := Nat.find (⟨n, hn⟩ : ∃ n, x ^ n = 0)
  have hm0 : m ≠ 0 := by
    intro h0
    have := Nat.find_spec (⟨n, hn⟩ : ∃ n, x ^ n = 0)
    rw [show Nat.find (⟨n, hn⟩ : ∃ n, x ^ n = 0) = 0 from h0, pow_zero] at this
    exact one_ne_zero this
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨x ^ k, fun h => ?_, ?_⟩
  · exact Nat.find_min (⟨n, hn⟩ : ∃ n, x ^ n = 0) (show k < m by omega) h
  · rw [← pow_succ', show k + 1 = m from hk.symm]; exact Nat.find_spec (⟨n, hn⟩ : ∃ n, x ^ n = 0)

omit [PreValuationRing T] in
/-- Over a self-injective commutative ring every non-zero-divisor is a unit: `x ↦ 1` on `Tx`
extends to multiplication by some `s`, so `x s = 1`. -/
theorem unit_or_zeroDivisor_of_baer (hB : Module.Baer T T) (x : T) :
    IsUnit x ∨ ∃ y : T, y ≠ 0 ∧ x * y = 0 := by
  by_cases h : ∃ y : T, y ≠ 0 ∧ x * y = 0
  · exact .inr h
  left
  simp only [ne_eq, not_exists, not_and, not_imp_not] at h
  have hinj : Function.Injective (LinearMap.toSpanSingleton T T x) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact h y (by simpa [mul_comm] using hy)
  let e := LinearEquiv.ofInjective _ hinj
  obtain ⟨g, hg⟩ := hB _ e.symm.toLinearMap
  have hx : x ∈ LinearMap.range (LinearMap.toSpanSingleton T T x) := ⟨1, by simp⟩
  have h1 : e.symm ⟨x, hx⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext
    simp [e]
  have h2 : g x = x * g 1 := by rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
  rw [hg x hx, LinearEquiv.coe_toLinearMap, h1] at h2
  exact IsUnit.of_mul_eq_one (g 1) h2.symm

/-- **Klatt–Levy Thm 2.3, `⟹`**: a self-injective valuation ring is maximal (no dimension
hypothesis). -/
theorem congruenceSolvable_of_baer' (hB : Module.Baer T T) : CongruenceSolvable T :=
  congruenceSolvable_of_baer (unit_or_zeroDivisor_of_baer hB) hB

end ValuationSelfInjective

end DartLean
