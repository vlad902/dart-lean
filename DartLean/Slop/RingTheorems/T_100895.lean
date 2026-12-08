module

public import DartLean.Slop.QuasiFrobenius.FinitePInjQF
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.RingProperties.P_77.Meta
public import DartLean.Slop.RingProperties.P_81.Meta
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

universe u

/-! # `T_100895` — finite ∧ left serial ∧ left Kasch ⟹ quasi-Frobenius

**Proof.**  Serial, Kasch and self-injectivity are Morita invariant (`MP_8_P_77`, `MP_8_P_81`,
`MP_1_P_80`), so pass to a basic full corner `B = eRe`
(`FinitePInjQF.exists_basic_idempotent`): `B` is finite, left serial, left Kasch, and every
maximal left ideal `𝔪` of `B` is two-sided with `B/𝔪` a division ring.  By the counting criterion
`FinitePInjQF.baer` it suffices to show `|r(𝔪)| ≤ |B/𝔪|` for every maximal `𝔪`,
where `r(𝔪) = {y | 𝔪 y = 0}`.

Write `B = ⊕ᵢ fᵢ` with each `fᵢ` a uniserial left ideal, `1 = Σ eᵢ`, so `y = Σ y eᵢ` with
`y eᵢ ∈ fᵢ`.  Say `i ~ 𝔪` when `fᵢ ∩ r(𝔪) ≠ 0`.
1. *`i ~ 𝔪` for at most one `𝔪`*: two nonzero elements of `fᵢ` generate comparable left ideals,
   so some `u ≠ 0` has `𝔪 u = 𝔫 u = 0`, forcing `𝔪 = 𝔫`.
2. *Every `𝔪` has some `i ~ 𝔪`*: left Kasch gives `0 ≠ y ∈ r(𝔪)`, and some `y eᵢ ≠ 0`.
3. *At most `#Max` indices `i` are related to anything*: such `eᵢ ≠ 0` lies outside some maximal
   `𝔫ᵢ`, and `i ↦ 𝔫ᵢ` is injective because `eᵢ eⱼ = 0` and maximal two-sided ideals with division
   quotient are completely prime.
So `i ↦ (the 𝔪 with i ~ 𝔪)` is a bijection, `r(𝔪) ⊆ f_{i₀}` for the unique `i₀ ~ 𝔪`, and by
uniseriality of `f_{i₀}`, `r(𝔪) = B y₀` for any `0 ≠ y₀ ∈ r(𝔪)`; hence `|r(𝔪)| ≤ |B/𝔪|`.  A finite
left self-injective ring is QF.

Only "each indecomposable projective left module has simple socle" (left QF-2) is used from
serial.  The source argument (Pontryagin duality `Hom(-, ℚ/ℤ)` and counting `|Re_i| ≤ |E(T)|`) is
replaced by this socle-multiplicity count in the basic ring.  Uncited.
-/

namespace DartLean

namespace FiniteSerialKaschQF

open FinitePInjQF DirectSum

section Basic

variable {B : Type u} [Ring B]

/-- `u ≠ 0`, `𝔪 u = 0`, `x ∉ 𝔪` ⟹ `x u ≠ 0`. -/
theorem mul_ne_zero_of_not_mem {𝔪 : Ideal B} (h𝔪 : 𝔪.IsMaximal) {u : B} (hu : u ∈ rAnn 𝔪)
    (hu0 : u ≠ 0) {x : B} (hx : x ∉ 𝔪) : x * u ≠ 0 := by
  obtain ⟨w, m, hm, hwm⟩ := h𝔪.exists_inv hx
  intro h
  apply hu0
  calc u = (w * x + m) * u := by rw [hwm, one_mul]
    _ = 0 := by rw [add_mul, mul_assoc, h, mul_zero, hu m hm, add_zero]

variable (hQl : ∀ I : Ideal B, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I)

include hQl in
/-- Maximal two-sided ideals are completely prime. -/
theorem mul_not_mem {𝔫 : Ideal B} (h𝔫 : 𝔫.IsMaximal) {x y : B} (hx : x ∉ 𝔫) (hy : y ∉ 𝔫) :
    x * y ∉ 𝔫 := by
  obtain ⟨w, m, hm, hwm⟩ := h𝔫.exists_inv hy
  have hw : w ∉ 𝔫 := fun hw => h𝔫.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    rw [← hwm]; exact 𝔫.add_mem (hQl 𝔫 h𝔫 w hw y) hm))
  obtain ⟨v, m', hm', hvm⟩ := h𝔫.exists_inv hw
  have hvy : v - y ∈ 𝔫 := by
    have : v - y = v * m - m' * y := by
      have e1 : v = v * (w * y + m) := by rw [hwm, mul_one]
      have e2 : v * w = 1 - m' := by rw [← hvm]; abel
      calc v - y = v * (w * y + m) - y := by rw [← e1]
        _ = (v * w) * y + v * m - y := by noncomm_ring
        _ = v * m - m' * y := by rw [e2]; noncomm_ring
    rw [this]
    exact 𝔫.sub_mem (𝔫.mul_mem_left v hm) (hQl 𝔫 h𝔫 m' hm' y)
  have h1 : 1 - y * w ∈ 𝔫 := by
    have : 1 - y * w = m' - (y - v) * w := by
      have e2 : v * w = 1 - m' := by rw [← hvm]; abel
      calc 1 - y * w = 1 - (v * w) + (v - y) * w := by noncomm_ring
        _ = m' - (y - v) * w := by rw [e2]; noncomm_ring
    rw [this]
    refine 𝔫.sub_mem hm' (hQl 𝔫 h𝔫 _ ?_ w)
    have := 𝔫.neg_mem hvy
    rwa [neg_sub] at this
  intro hxy
  apply hx
  have : x = x * y * w + x * (1 - y * w) := by noncomm_ring
  rw [this]
  exact 𝔫.add_mem (hQl 𝔫 h𝔫 _ hxy w) (𝔫.mul_mem_left x h1)

variable (h77 : P_77.{u}.left B) (h81 : P_81.left B)

include hQl h77 h81 in
/-- **The counting step for serial Kasch rings**: in a finite left serial, left Kasch ring whose
maximal left ideals are two-sided, `|r(𝔪)| ≤ |B / 𝔪|` for every maximal left ideal `𝔪`. -/
theorem card_rAnn_le [Finite B] {I : Ideal B} (hI : I.IsMaximal) :
    Nat.card (rAnn I) ≤ I.toAddSubgroup.index := by
  classical
  obtain ⟨ι, f, hind, hsup, hchain⟩ := h77
  let : Decomposition f :=
    (isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup).chooseDecomposition
  set e : ι → B := fun i => idempotent f i with he
  have he_mem : ∀ i, e i ∈ f i := fun i => (decompose f 1 i).property
  have hmul_ne : ∀ {i j} {x : B}, x ∈ f i → i ≠ j → x * e j = 0 := fun {i j x} hx hij => by
    rw [he, ← decompose_eq_mul_idempotent]
    exact decompose_of_mem_ne f hx hij
  have hmul_same : ∀ {i} {x : B}, x ∈ f i → x * e i = x := fun {i x} hx => by
    rw [he, ← decompose_eq_mul_idempotent]
    exact decompose_of_mem_same f hx
  set s := (decompose f (1 : B)).support with hs
  have hsum : ∀ y : B, y = ∑ i ∈ s, y * e i := fun y => by
    rw [← Finset.mul_sum]
    conv_lhs => rw [← mul_one y, ← sum_support_decompose f (1 : B)]
    rfl
  -- comparability in a uniserial summand
  have hcomp : ∀ {i} {y z : B}, y ∈ f i → z ∈ f i → (∃ b, y = b * z) ∨ (∃ b, z = b * y) := by
    intro i y z hy hz
    rcases hchain i (Ideal.span {y}) (Ideal.span {z})
      ((Ideal.span_singleton_le_iff_mem _).mpr hy) ((Ideal.span_singleton_le_iff_mem _).mpr hz)
      with h | h
    · left
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
      exact ⟨b, hb.symm⟩
    · right
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
      exact ⟨b, hb.symm⟩
  -- `z ∈ r(𝔪)`, `y = b z ≠ 0` ⟹ `z ∈ B y`
  have hback : ∀ {𝔪 : Ideal B}, 𝔪.IsMaximal → ∀ {y z b : B}, z ∈ rAnn 𝔪 → y = b * z → y ≠ 0 →
      ∃ w, z = w * y := by
    intro 𝔪 h𝔪 y z b hz hyb hy0
    have hb : b ∉ 𝔪 := fun hb => hy0 (by rw [hyb]; exact hz b hb)
    obtain ⟨w, m, hm, hwm⟩ := h𝔪.exists_inv hb
    refine ⟨w, ?_⟩
    calc z = (w * b + m) * z := by rw [hwm, one_mul]
      _ = w * y := by rw [add_mul, hz m hm, add_zero, hyb, mul_assoc]
  -- the relation `i ~ 𝔪`
  let Rel : ι → Ideal B → Prop := fun i 𝔪 => ∃ y ∈ f i, y ≠ 0 ∧ y ∈ rAnn 𝔪
  -- (1) uniqueness
  have huniq : ∀ {i} {𝔪 𝔫 : Ideal B}, 𝔪.IsMaximal → 𝔫.IsMaximal → Rel i 𝔪 → Rel i 𝔫 →
      𝔪 = 𝔫 := by
    intro i 𝔪 𝔫 h𝔪 h𝔫 ⟨y, hyf, hy0, hy⟩ ⟨z, hzf, hz0, hz⟩
    obtain ⟨u, hu0, hu𝔪, hu𝔫⟩ : ∃ u : B, u ≠ 0 ∧ u ∈ rAnn 𝔪 ∧ u ∈ rAnn 𝔫 := by
      rcases hcomp hyf hzf with ⟨b, hb⟩ | ⟨b, hb⟩
      · refine ⟨y, hy0, hy, fun n hn => ?_⟩
        rw [hb, ← mul_assoc]; exact hz _ (hQl 𝔫 h𝔫 n hn b)
      · refine ⟨z, hz0, fun m hm => ?_, hz⟩
        rw [hb, ← mul_assoc]; exact hy _ (hQl 𝔪 h𝔪 m hm b)
    by_contra hne
    have : ¬ 𝔫 ≤ 𝔪 := fun hle => hne (h𝔫.eq_of_le h𝔪.ne_top hle).symm
    obtain ⟨x, hx𝔫, hx𝔪⟩ := Set.not_subset.mp this
    exact mul_ne_zero_of_not_mem h𝔪 hu𝔪 hu0 hx𝔪 (hu𝔫 x hx𝔫)
  -- (2) Kasch: every `𝔪` is related to some `i`
  have hkasch : ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → ∃ i, Rel i 𝔪 := by
    intro 𝔪 h𝔪
    obtain ⟨y, hy0, hy⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 h𝔪
    by_contra hno
    push Not at hno
    apply hy0
    rw [hsum y]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hne
    exact hno i ⟨y * e i, (f i).mul_mem_left y (he_mem i), hne, mul_mem_rAnn hy (e i)⟩
  -- the index set and the maximal ideals
  let S := {i : ι // ∃ 𝔪 : Ideal B, 𝔪.IsMaximal ∧ Rel i 𝔪}
  let M := {𝔪 : Ideal B // 𝔪.IsMaximal}
  have := finite_ideal (B := B)
  -- (3) `|S| ≤ |M|`
  have hτ : ∀ i : S, ∃ 𝔫 : M, e i.val ∉ 𝔫.val := by
    rintro ⟨i, 𝔪, -, y, hyf, hy0, -⟩
    have hspan : Ideal.span {1 - e i} ≠ ⊤ := by
      intro htop
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp
        ((Ideal.eq_top_iff_one _).mp htop)
      have hidem : IsIdempotentElem (e i) := isIdempotentElem_idempotent f i
      apply hy0
      rw [← hmul_same hyf]
      have : e i = 0 := by
        calc e i = w * (1 - e i) * e i := by rw [hw, one_mul]
          _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hidem.eq, sub_self, mul_zero]
      rw [this, mul_zero]
    obtain ⟨𝔫, h𝔫, hle⟩ := Ideal.exists_le_maximal _ hspan
    refine ⟨⟨𝔫, h𝔫⟩, fun hmem => h𝔫.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩
    have := 𝔫.add_mem (hle (Ideal.mem_span_singleton_self _)) hmem
    rwa [sub_add_cancel] at this
  choose τ hτ' using hτ
  have hτinj : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have h0 : e i.val * e j.val = 0 := hmul_ne (he_mem i.val) hne'
    have hj : e j.val ∉ (τ i).val := hij ▸ hτ' j
    exact mul_not_mem hQl (τ i).property (hτ' i) hj (h0 ▸ (τ i).val.zero_mem)
  have : Finite M := Subtype.finite
  have : Finite S := Finite.of_injective τ hτinj
  -- the bijection `ρ : S → M`
  have hρ : ∀ i : S, ∃ 𝔪 : M, Rel i.val 𝔪.val := fun ⟨i, 𝔪, h𝔪, hr⟩ => ⟨⟨𝔪, h𝔪⟩, hr⟩
  choose ρ hρ' using hρ
  have hρsurj : Function.Surjective ρ := by
    rintro ⟨𝔪, h𝔪⟩
    obtain ⟨i, hi⟩ := hkasch 𝔪 h𝔪
    exact ⟨⟨i, 𝔪, h𝔪, hi⟩, Subtype.ext (huniq (ρ _).property h𝔪 (hρ' _) hi)⟩
  have hρinj : Function.Injective ρ :=
    (hρsurj.bijective_of_nat_card_le (Nat.card_le_card_of_injective τ hτinj)).1
  -- `r(I) ⊆ f_{i₀}` for the unique `i₀ ~ I`
  obtain ⟨i₀, hi₀⟩ := hρsurj ⟨I, hI⟩
  obtain ⟨y₀, hy₀f, hy₀0, hy₀⟩ : Rel i₀.val I := by
    have := hρ' i₀; rw [hi₀] at this; exact this
  have hsub : ∀ y ∈ rAnn I, y ∈ f i₀.val := by
    intro y hy
    rw [hsum y]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases h0 : y * e j = 0
    · rw [h0]; exact (f i₀.val).zero_mem
    have hrel : Rel j I := ⟨y * e j, (f j).mul_mem_left y (he_mem j), h0, mul_mem_rAnn hy _⟩
    have hjS : ∃ 𝔪 : Ideal B, 𝔪.IsMaximal ∧ Rel j 𝔪 := ⟨I, hI, hrel⟩
    have : ρ ⟨j, hjS⟩ = ρ i₀ := by
      rw [hi₀]; exact Subtype.ext (huniq (ρ _).property hI (hρ' _) hrel)
    have hj : j = i₀.val := congrArg Subtype.val (hρinj this)
    rw [← hj]
    exact (f j).mul_mem_left y (he_mem j)
  -- `r(I) = B y₀`
  let g : B →+ B := AddMonoidHom.mulRight y₀
  have hker : g.ker = I.toAddSubgroup := by
    ext b
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← lAnn_eq_of_mem_rAnn hI hy₀ hy₀0]
    rfl
  have hle : rAnn I ≤ g.range := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact g.range.zero_mem
    rcases hcomp (hsub y hy) hy₀f with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨b, hb.symm⟩
    · obtain ⟨w, hw⟩ := hback hI hy hb hy₀0
      exact ⟨w, hw.symm⟩
  rw [← hker, AddSubgroup.index_ker]
  exact AddSubgroup.card_le_of_le hle

end Basic

variable {R : Type u} [Ring R]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **Finite ∧ left serial ∧ left Kasch ⟹ quasi-Frobenius.** -/
theorem P_19_of_finite_of_P_77_of_P_81 [Finite R] (h77 : P_77.{u}.left R) (h81 : P_81.left R) :
    P_19 R := by
  obtain ⟨e, he, hfull, hcomm⟩ := exists_basic_idempotent (R := R)
  have h77B : P_77.left he.Corner := MP_8_P_77 he hfull h77
  have h81B : P_81.left he.Corner := MP_8_P_81 he hfull h81
  have : Finite he.Corner := inferInstanceAs (Finite (Subsemigroup.corner e))
  have hinjB : Module.Injective he.Corner he.Corner :=
    Module.Baer.injective (baer fun I hI =>
      card_rAnn_le (quasiDuo_left_of_comm hcomm) h77B h81B hI)
  have hinjR : P_80.left R :=
    MP_1_P_80 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent he hfull)) hinjB
  exact ⟨(inferInstance : IsNoetherianRing R), hinjR⟩

end FiniteSerialKaschQF

variable {R : Type u} [Ring R]

/-- **T_100895** (matching `T_100895/LOG.yaml`, side codes `0:43 ∧ 2:77 ∧ 2:81 ⟹ 0:19`):
*finite ∧ left serial ∧ left Kasch ⟹ quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_100895 : P_43 R ∧ P_77.left R ∧ P_81.left R → P_19 R := fun ⟨h43, h77, h81⟩ =>
  haveI : Finite R := h43
  FiniteSerialKaschQF.P_19_of_finite_of_P_77_of_P_81 h77 h81

/-- **T_100895, mirror** (`0:43 ∧ 3:77 ∧ 3:81 ⟹ 0:19`). -/
theorem T_100895_right : P_43 R ∧ P_77.right R ∧ P_81.right R → P_19 R :=
  fun ⟨h43, h77, h81⟩ =>
    (SymmetricRingProperty.symmetric_iff' R P_19).mpr
      (T_100895 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_43).mp h43, h77, h81⟩)

end DartLean
