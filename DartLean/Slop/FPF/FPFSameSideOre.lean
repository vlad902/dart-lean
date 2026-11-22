module

public import DartLean.Slop.FPF.FPFSemiprimeOre
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingTheorems.T_224
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.Algebra.Ring.Subring.MulOpposite
public import DartLean.Slop.Regular.RegularCountablyGenerated

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime left FPF rings: the left Ore condition from the Pierce stalks

Left-handed, as everything in this repo.

Let `B` be semiprime and left FPF, `Q = Qˡ_max(B)`.  By Burgess's Theorem 1.3
(`FPFSemiprimeOre.exists_isRightDenom_mul_eq_one`) every `q ∈ Q` is a right fraction `c t⁻¹`
with `t ∈ B` a unit of `Q`; this gives the *right* Ore condition (T_100737).  The *left* Ore condition
asks for left fractions `t⁻¹ c`.  We prove a local-global criterion for it:

* `FPFSameSideOre.exists_of_local` — compactness of the Boolean space of central idempotents:
  for a property `P` of elements of `B` closed under sums and right multiplication by central
  elements, if near every maximal ideal `𝔪` of the centre some `t` with `P t` is left invertible
  in `Q` up to a central idempotent `z ∉ 𝔪`, then some `t` with `P t` is left invertible in `Q`.
* `FPFSameSideOre.StalkOre 𝔪` — the left Ore condition in the image `A` of `B` in the stalk
  `S = Q / I_𝔪`, for denominators that are units of `S`, with a left-cancellable multiplier.
* **`FPFSameSideOre.P_94_left_of_stalkOre`** — if `StalkOre 𝔪` holds at every maximal `𝔪`, `B`
  is left Ore.  (Write `q = c t⁻¹`; in the stalk, `u c = w t` gives `u q ≡ w`; a left-cancellable
  `u` is left invertible in the regular ring `S`, because every element of `S` is a right fraction;
  glue by compactness.)  This is the Lean form of the stalkwise criterion.

Sufficient local conditions:

* `FPFSameSideOre.stalk_domain` — if `B` is moreover **reduced**, the Pierce stalks are domains
  (Burgess 1984, Cor. 1.4): `a b = 0` gives `b' = b(1 - z)` with `a B b' = 0`; the central
  support `g` of the ideal `B a B` (Faith–Page 3.3B) separates `a` from `b'`.
* `FPFSameSideOre.stalkOre_of_isBezout` — reduced + **left Bezout**: a Bezout domain is Ore.
* `FPFSameSideOre.stalkOre_of_distrib` — reduced + **left distributive** (Stephenson's
  criterion `α c ∈ B t`, `(1 - α) t ∈ B c`).
* `FPFSameSideOre.stalkOre_of_P_51` — **PI** (semiprime need not be reduced): the image `A` is
  semiprime PI with ACC on left annihilators (it sits in the Noetherian ring `S`), hence of finite
  left uniform dimension (`PIRules.P_85_left_of_accAnn`), hence left Ore by Goldie's theorem
  (`Goldie.exists_ore`).  This replaces Herbera–Menal's route through Posner's theorem.
* `FPFSameSideOre.P_94_left_of_hasLeftDenoms` — if every `q ∈ Q` has
  left denominators `dᵢ` (`dᵢ q ∈ B`) with `∑ wᵢ dᵢ = 1` (`HasLeftDenoms`), `B` is left Ore
  (Goldie's regular element on the opposite of each stalk).  **Left semihereditary** supplies them
  (`exists_left_denoms`, Faith–Page 3.31A; T_100740).
-/

namespace FPFSameSideOre

open MaxLeftQuotientRing FlatEpi FPFQuot FPFSemiprimeOre

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-! ### Global right fractions and left invertibility on the stalk -/

/-- Burgess 1984, Thm 1.3 (left-handed), in fraction form: every `q ∈ Q` is `c t⁻¹` with `t ∈ B`
a unit of `Q`. -/
theorem exists_frac (hsp : P_11 B) (hfpf : P_79.{u}.left B) (q : Q) :
    ∃ t c : B, ∃ v : Q, q * ofRing t = ofRing c ∧ v * ofRing t = 1 ∧ ofRing t * v = 1 := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  obtain ⟨t, ⟨c, hc⟩, v, hv⟩ := exists_isRightDenom_mul_eq_one hsp hfpf q
  have : IsDedekindFiniteMonoid Q := FPFRegular.isDedekindFiniteMonoid
    (P_79_left_maxLeftQuotientRing hns hfpf) (isVonNeumannRegular hns) (injective hns)
  exact ⟨t, c, v, hc, hv, mul_eq_one_symm hv⟩

variable (𝔪 : Ideal (Subring.center B))

/-- An element of `B` that is left cancellable on the image of `B` in the stalk is left
invertible in the stalk. -/
theorem exists_left_inv_stalk (hsp : P_11 B) (hfpf : P_79.{u}.left B) {u : B}
    (hu : ∀ a : B, stalkπ 𝔪 (ofRing (u * a)) = 0 → stalkπ 𝔪 (ofRing a) = 0) :
    ∃ v : Q, stalkπ 𝔪 (v * ofRing u) = 1 := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  obtain ⟨y, hy⟩ := isVonNeumannRegular_stalk 𝔪 hns (stalkπ 𝔪 (ofRing u))
  obtain ⟨q', hq'⟩ := stalkπ_surjective 𝔪 (1 - y * stalkπ 𝔪 (ofRing u))
  obtain ⟨t, c, v, hc, -, htv⟩ := exists_frac hsp hfpf q'
  have h1 : stalkπ 𝔪 (ofRing (u * c)) = 0 := by
    rw [map_mul, map_mul, ← hc, map_mul, hq', ← mul_assoc, mul_sub, mul_one, ← mul_assoc, ← hy,
      sub_self, zero_mul]
  have h0 : stalkπ 𝔪 q' = 0 := by
    rw [show q' = ofRing c * v by rw [← hc, mul_assoc, htv, mul_one], map_mul, hu c h1, zero_mul]
  obtain ⟨y', rfl⟩ := stalkπ_surjective 𝔪 y
  refine ⟨y', ?_⟩
  rw [h0] at hq'
  rw [map_mul]
  exact (sub_eq_zero.mp hq'.symm).symm

/-! ### The criterion -/

/-- The **left Ore condition on the stalk** at `𝔪`, for denominators that are units of the
stalk, with a multiplier that is left cancellable on the image of `B`. -/
def StalkOre : Prop :=
  ∀ c t : B, (∃ v : Q, stalkπ 𝔪 (ofRing t) * stalkπ 𝔪 v = 1 ∧
      stalkπ 𝔪 v * stalkπ 𝔪 (ofRing t) = 1) →
    ∃ u w : B, stalkπ 𝔪 (ofRing (u * c)) = stalkπ 𝔪 (ofRing (w * t)) ∧
      ∀ a : B, stalkπ 𝔪 (ofRing (u * a)) = 0 → stalkπ 𝔪 (ofRing a) = 0

variable {𝔪} in
theorem eq_of_mul_center {X : Q} {z : Subring.center B} (h : X * ofCenter z = X) :
    X * ofCenter (1 - z) = 0 := by
  rw [map_sub, map_one, mul_sub, mul_one, h, sub_self]

/-- **Left denominators from the stalks**: if the stalk Ore condition holds at every maximal
ideal of the centre, every `q ∈ Q` has a left denominator `t ∈ B` (`t q ∈ B`) which is left
invertible in `Q`. -/
theorem exists_isLeftDenom (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (hst : ∀ 𝔪 : Ideal (Subring.center B), 𝔪.IsMaximal → StalkOre 𝔪) (q : Q) :
    ∃ t : B, (∃ c : B, ofRing t * q = ofRing c) ∧ ∃ v : Q, v * ofRing t = 1 := by
  refine exists_of_local (fun t => ∃ c : B, ofRing t * q = ofRing c) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [map_add, add_mul, hc, hd, map_add]⟩
  · rintro a ⟨c, hc⟩ z
    refine ⟨c * z, ?_⟩
    rw [map_mul, map_mul, ← ofCenter_apply, mul_assoc, ofCenter_comm, ← mul_assoc, hc]
  · intro 𝔪 h𝔪
    have := h𝔪.isPrime
    obtain ⟨t₀, c₀, v₀, hc₀, hv₀, htv₀⟩ := exists_frac hsp hfpf q
    obtain ⟨u, w, huw, hu⟩ := hst 𝔪 h𝔪 c₀ t₀
      ⟨v₀, by rw [← map_mul, htv₀, map_one], by rw [← map_mul, hv₀, map_one]⟩
    have h1 : stalkπ 𝔪 (ofRing u * q - ofRing w) = 0 := by
      have e1 : ofRing u * q = ofRing (u * c₀) * v₀ := by
        rw [map_mul, ← hc₀, mul_assoc, mul_assoc, htv₀, mul_one]
      have e2 : ofRing w = ofRing (w * t₀) * v₀ := by rw [map_mul, mul_assoc, htv₀, mul_one]
      rw [e1, e2, ← sub_mul, map_mul, map_sub, huw, sub_self, zero_mul]
    obtain ⟨z₁, hz₁, hz₁m, hq₁⟩ := (stalkπ_eq_zero_iff 𝔪 _).mp h1
    obtain ⟨v, hv⟩ := exists_left_inv_stalk 𝔪 hsp hfpf hu
    have h2 : stalkπ 𝔪 (v * ofRing u - 1) = 0 := by rw [map_sub, hv, map_one, sub_self]
    obtain ⟨z₂, hz₂, hz₂m, hq₂⟩ := (stalkπ_eq_zero_iff 𝔪 _).mp h2
    have hq₁' := eq_of_mul_center hq₁
    have hq₂' := eq_of_mul_center hq₂
    have hc12 := ofCenter_comm (1 - z₁) (ofCenter (1 - z₂))
    refine ⟨(1 - z₁) * (1 - z₂), ?_, ?_, u * (((1 - z₁) * (1 - z₂) : Subring.center B) : B),
      ⟨w * (((1 - z₁) * (1 - z₂) : Subring.center B) : B), ?_⟩, v, ?_⟩
    · linear_combination (1 - z₂) ^ 2 * hz₁ + (1 - z₁) * hz₂
    · intro hm
      rcases (inferInstance : 𝔪.IsPrime).mem_or_mem hm with h | h
      · exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr (by
          simpa using 𝔪.add_mem h hz₁m))
      · exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr (by
          simpa using 𝔪.add_mem h hz₂m))
    · have key1 : ofRing u * q * ofCenter (1 - z₁) = ofRing w * ofCenter (1 - z₁) := by
        rw [← sub_eq_zero, ← sub_mul]; exact hq₁'
      rw [map_mul, map_mul, ← ofCenter_apply, mul_assoc, ofCenter_comm, ← mul_assoc, map_mul,
        ← mul_assoc, key1, mul_assoc]
    · have key2 : v * ofRing u * ofCenter (1 - z₂) = ofCenter (1 - z₂) := by
        rw [← sub_eq_zero, ← sub_one_mul]; exact hq₂'
      rw [map_mul, ← ofCenter_apply, map_mul, hc12, ← mul_assoc v, ← mul_assoc (v * ofRing u), key2]

/-- **Stalkwise criterion** (left-handed): a semiprime left FPF ring whose Pierce stalks satisfy
the left Ore condition is left Ore. -/
theorem P_94_left_of_stalkOre (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (hst : ∀ 𝔪 : Ideal (Subring.center B), 𝔪.IsMaximal → StalkOre 𝔪) : P_94.left B := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  have : IsDedekindFiniteMonoid Q := FPFRegular.isDedekindFiniteMonoid
    (P_79_left_maxLeftQuotientRing hns hfpf) (isVonNeumannRegular hns) (injective hns)
  have key : ∀ (r : B) (s : nonZeroDivisors B), ∃ t : nonZeroDivisors B, ∃ c : B,
      (t : B) * r = c * s := by
    intro r s
    obtain ⟨e, a, -, hsum, hfix⟩ :=
      exists_idem_sum (isVonNeumannRegular hns) 1 fun _ => ofRing (s : B)
    have he : 1 - e = 0 := eq_zero_of_forall_mul_eq_zero (r := fun _ : Fin 1 => (s : B))
      (fun b hb => (mem_nonZeroDivisors_iff.mp s.property).2 b (hb 0))
      fun i => by rw [sub_mul, one_mul, hfix i, sub_self]
    have hsu : ofRing (s : B) * a 0 = 1 := by
      rw [Fin.sum_univ_one] at hsum
      rw [hsum]; exact (sub_eq_zero.mp he).symm
    have hus : a 0 * ofRing (s : B) = 1 := mul_eq_one_symm hsu
    obtain ⟨t, ⟨c, hc⟩, v, hv⟩ := exists_isLeftDenom hsp hfpf hst (ofRing r * a 0)
    have htv : ofRing t * v = 1 := mul_eq_one_symm hv
    refine ⟨⟨t, mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ofRing_injective ?_,
      fun y hy => ofRing_injective ?_⟩⟩, c, ofRing_injective ?_⟩
    · rw [map_zero, ← one_mul (ofRing y), ← hv, mul_assoc, ← map_mul, hy, map_zero, mul_zero]
    · rw [map_zero, ← mul_one (ofRing y), ← htv, ← mul_assoc, ← map_mul, hy, map_zero, zero_mul]
    · rw [map_mul, map_mul, ← hc, mul_assoc, mul_assoc, hus, mul_one]
  choose t c hc using key
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs => ⟨1, by
      have h0 : (r₁ - r₂) * (s : B) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := c
    oreDenom := t
    ore_eq := hc }⟩

/-! ### Reduced rings: the stalks are domains -/

theorem P_11_of_isReduced (hred : IsReduced B) : P_11 B := fun a ha =>
  hred.eq_zero a ⟨2, by rw [pow_two]; simpa using ha 1⟩

theorem ofRing_mul_ofCenter_eq_iff {b : B} {z : Subring.center B} :
    ofRing b * ofCenter z = ofRing b ↔ b * z = b := by
  rw [ofCenter_apply, ← map_mul]
  exact ofRing_injective.eq_iff

/-- **Burgess 1984, Cor. 1.4** (left-handed): the Pierce stalks of a reduced left FPF ring are
domains. -/
theorem stalk_domain (hred : IsReduced B) (hfpf : P_79.{u}.left B) [𝔪.IsPrime] (a b : B)
    (h : stalkπ 𝔪 (ofRing (a * b)) = 0) :
    stalkπ 𝔪 (ofRing a) = 0 ∨ stalkπ 𝔪 (ofRing b) = 0 := by
  have hsp := P_11_of_isReduced hred
  obtain ⟨z, hz, hzm, hq⟩ := (stalkπ_eq_zero_iff 𝔪 _).mp h
  rw [ofRing_mul_ofCenter_eq_iff] at hq
  set b' := b * (1 - (z : B)) with hb'
  have hab' : a * b' = 0 := by rw [hb', mul_sub, mul_one, mul_sub, ← mul_assoc, hq, sub_self]
  have hb'a : b' * a = 0 := DartLean.IsReduced.mul_eq_zero_comm hred hab'
  let T : Submodule B B := Submodule.span B (Set.range fun y : B => a * y)
  have hT : ∀ t ∈ T, ∀ r, t * r ∈ T := by
    intro t ht r
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact Submodule.subset_span ⟨y * r, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact T.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact T.add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact T.smul_mem c hx
  obtain ⟨g, hg, hgc, hTg, hgT⟩ := exists_central_of_twoSided hsp hfpf T hT
  have hbT : ∀ t ∈ T, ∀ x : B, b' * x * t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, rfl⟩ := hy
      intro x
      rw [← mul_assoc, (haveI := hred; DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero hb'a x), zero_mul]
    | zero => intro x; rw [mul_zero]
    | add p q _ _ hp hq => intro x; rw [mul_add, hp, hq, add_zero]
    | smul c p _ hp => intro x; rw [smul_eq_mul, ← mul_assoc, mul_assoc b' x c]; exact hp (x * c)
  have hb'g : b' * g = 0 := hgT _ (by rw [mul_assoc, hg]) fun t ht => by
    rw [mul_assoc, ← hgc t, ← mul_assoc]
    simpa using congrArg (· * g) (by simpa using hbT t ht 1 : b' * t = 0)
  let gc : Subring.center B := ⟨g, Subring.mem_center_iff.mpr fun x => hgc x⟩
  have hgc2 : gc * gc = gc := Subtype.ext hg
  by_cases hgm : gc ∈ 𝔪
  · left
    refine (stalkπ_eq_zero_iff 𝔪 _).mpr ⟨gc, hgc2, hgm, ?_⟩
    rw [ofRing_mul_ofCenter_eq_iff]
    exact hTg a (Submodule.subset_span ⟨1, mul_one a⟩)
  · right
    have h1g : 1 - gc ∈ 𝔪 := by
      refine ((inferInstance : 𝔪.IsPrime).mem_or_mem (?_ : gc * (1 - gc) ∈ 𝔪)).resolve_left hgm
      rw [mul_sub, mul_one, hgc2, sub_self]; exact 𝔪.zero_mem
    refine (stalkπ_eq_zero_iff 𝔪 _).mpr ⟨z + (1 - gc) - z * (1 - gc), join_idem hz
      (by linear_combination hgc2), 𝔪.sub_mem (𝔪.add_mem hzm h1g) (𝔪.mul_mem_left _ h1g), ?_⟩
    rw [ofRing_mul_ofCenter_eq_iff]
    have hgv : ((gc : Subring.center B) : B) = g := rfl
    push_cast
    rw [hgv]
    have : b * ((z : B) + (1 - g) - (z : B) * (1 - g)) = b - b' * g := by
      rw [hb']; noncomm_ring
    rw [this, hb'g, sub_zero]

/-- The stalk is trivial when the image of some unit vanishes. -/
theorem stalkOre_of_trivial {t : B} {v : Q} (htv : stalkπ 𝔪 (ofRing t) * stalkπ 𝔪 v = 1)
    (h0 : stalkπ 𝔪 (ofRing t) = 0) (c : B) :
    ∃ u w : B, stalkπ 𝔪 (ofRing (u * c)) = stalkπ 𝔪 (ofRing (w * t)) ∧
      ∀ a : B, stalkπ 𝔪 (ofRing (u * a)) = 0 → stalkπ 𝔪 (ofRing a) = 0 := by
  have h01 : (1 : (stalkIdeal 𝔪).ringCon.Quotient) = 0 := by rw [← htv, h0, zero_mul]
  have hall : ∀ x : (stalkIdeal 𝔪).ringCon.Quotient, x = 0 := fun x => by
    rw [← mul_one x, h01, mul_zero]
  exact ⟨0, 0, (hall _).trans (hall _).symm, fun a _ => hall _⟩

/-- **Reduced + left Bezout**: the stalk Ore condition (a Bezout domain is Ore). -/
theorem stalkOre_of_isBezout (hred : IsReduced B) (hfpf : P_79.{u}.left B) (hb : IsBezout B)
    [𝔪.IsPrime] : StalkOre 𝔪 := by
  rintro c t ⟨v, htv, -⟩
  set φ : B →+* (stalkIdeal 𝔪).ringCon.Quotient := (stalkπ 𝔪).comp ofRing with hφ
  have hφa : ∀ x, stalkπ 𝔪 (ofRing x) = φ x := fun _ => rfl
  simp only [hφa] at htv ⊢
  by_cases ht0 : φ t = 0
  · exact stalkOre_of_trivial 𝔪 htv ht0 c
  have hdom : ∀ a b : B, φ a * φ b = 0 → φ a = 0 ∨ φ b = 0 := fun a b h =>
    stalk_domain 𝔪 hred hfpf a b (by rw [map_mul, map_mul]; exact h)
  have hne1 : (1 : (stalkIdeal 𝔪).ringCon.Quotient) ≠ 0 := fun h => ht0 (by
    rw [← mul_one (φ t), h, mul_zero])
  obtain ⟨d, hd⟩ := (IsBezout.span_pair_isPrincipal c t).principal
  have hd' : Ideal.span {c, t} = Ideal.span {d} := hd
  have hc : c ∈ Ideal.span {d} := by rw [← hd']; exact Ideal.subset_span (by simp)
  have ht : t ∈ Ideal.span {d} := by rw [← hd']; exact Ideal.subset_span (by simp)
  have hdm : d ∈ Ideal.span {c, t} := by rw [hd']; exact Ideal.mem_span_singleton_self d
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hdm
  have hD : φ d ≠ 0 := fun h => ht0 (by rw [map_mul, h, mul_zero])
  have hY : φ y ≠ 0 := fun h => ht0 (by rw [map_mul, h, zero_mul])
  -- `1 = α x + β y` in the stalk
  have h1 : φ α * φ x + φ β * φ y = 1 := by
    have : φ (1 - α * x - β * y) * φ d = 0 := by
      rw [← map_mul, show (1 - α * x - β * y) * d = d - (α * (x * d) + β * (y * d)) by
        noncomm_ring, hαβ, sub_self, map_zero]
    have h0 := (hdom _ _ this).resolve_right hD
    rw [map_sub, map_sub, map_one, map_mul, map_mul] at h0
    rw [sub_sub, sub_eq_zero] at h0; exact h0.symm
  by_cases hu : φ (1 - x * α) = 0
  · -- `x α = 1`, hence `α x = 1`
    have hxa : φ x * φ α = 1 := by
      rw [map_sub, map_one, map_mul, sub_eq_zero] at hu; exact hu.symm
    have hax : φ α * φ x = 1 := by
      have : φ (α * x - 1) * φ α = 0 := by
        rw [map_sub, map_one, map_mul, sub_mul, mul_assoc, hxa, mul_one, one_mul, sub_self]
      rcases hdom _ _ this with h | h
      · rw [map_sub, map_one, map_mul, sub_eq_zero] at h; exact h
      · exact absurd (by rw [← hxa, h, mul_zero]) hne1
    refine ⟨y * α, 1, ?_, fun a ha => ?_⟩
    · simp only [map_mul, one_mul]
      rw [← mul_assoc, mul_assoc (φ y), hax, mul_one]
    · rw [map_mul] at ha
      refine (hdom _ _ ha).resolve_left fun h => hY ?_
      rw [← mul_one (φ y), ← hax, ← mul_assoc, ← map_mul, h, zero_mul]
  · refine ⟨1 - x * α, x * β, ?_, fun a ha => ?_⟩
    · simp only [map_mul, map_sub, map_one]
      rw [← mul_assoc, ← mul_assoc, mul_assoc (φ x) (φ β), ← sub_eq_iff_eq_add'.mpr h1.symm]
      noncomm_ring
    · rw [map_mul] at ha
      exact (hdom _ _ ha).resolve_left hu

/-- **Reduced + left distributive**: the stalk Ore condition. -/
theorem stalkOre_of_distrib (hred : IsReduced B) (hfpf : P_79.{u}.left B) (hd : P_104.left B)
    [𝔪.IsPrime] : StalkOre 𝔪 := by
  rintro c t ⟨v, htv, -⟩
  set φ : B →+* (stalkIdeal 𝔪).ringCon.Quotient := (stalkπ 𝔪).comp ofRing with hφ
  have hφa : ∀ x, stalkπ 𝔪 (ofRing x) = φ x := fun _ => rfl
  simp only [hφa] at htv ⊢
  by_cases ht0 : φ t = 0
  · exact stalkOre_of_trivial 𝔪 htv ht0 c
  have hdom : ∀ a b : B, φ a * φ b = 0 → φ a = 0 ∨ φ b = 0 := fun a b h =>
    stalk_domain 𝔪 hred hfpf a b (by rw [map_mul, map_mul]; exact h)
  obtain ⟨σ, h1, h2⟩ := T_224.stephenson hd c t
  obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp h2
  by_cases hσ : φ σ = 0
  · have htd : φ t = φ (d * c) := by
      rw [hd', map_mul, map_sub, map_one, hσ, sub_zero, one_mul]
    refine ⟨d, 1, by rw [one_mul, htd], fun a ha => ?_⟩
    rw [map_mul] at ha
    refine (hdom _ _ ha).resolve_left fun h => ht0 ?_
    rw [htd, map_mul, h, zero_mul]
  · refine ⟨σ, c', by rw [hc'], fun a ha => ?_⟩
    rw [map_mul] at ha
    exact (hdom _ _ ha).resolve_left hσ

/-! ### PI rings: Goldie's theorem on the stalk -/

/-- A subring of a left Noetherian ring has the ACC on left annihilators. -/
theorem wellFoundedGT_leftAnnihilatorPoset_subring {S : Type u} [Ring S] [IsNoetherianRing S]
    (A : Subring S) : WellFoundedGT (LeftAnnihilatorPoset A) := by
  let ρ : Ideal A → Set A := fun J => {x | ∀ j ∈ J, j * x = 0}
  let F : LeftAnnihilatorPoset A → Submodule S S := fun J =>
    leftAnnihilator ((fun x : A => (x : S)) '' ρ J.val)
  have hrec : ∀ J : LeftAnnihilatorPoset A, ∀ a : A, a ∈ J.val ↔ (a : S) ∈ F J := by
    rintro ⟨J, X, rfl⟩ a
    constructor
    · rintro ha _ ⟨x, hx, rfl⟩
      rw [← Subring.coe_mul, hx a ha, Subring.coe_zero]
    · intro ha y hy
      have hyρ : y ∈ ρ (leftAnnihilator X) := fun j hj => hj y hy
      exact Subtype.ext (by simpa using ha (y : S) ⟨y, hyρ, rfl⟩)
  have hmono : StrictMono F := by
    intro J₁ J₂ hlt
    have hle : ∀ x ∈ ρ J₂.val, x ∈ ρ J₁.val := fun x hx j hj => hx j (hlt.le hj)
    have hFle : F J₁ ≤ F J₂ := by
      intro s hs y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hs (x : S) ⟨x, hle x hx, rfl⟩
    refine lt_of_le_of_ne hFle fun heq => hlt.ne ?_
    apply Subtype.ext
    ext a
    rw [hrec J₁, hrec J₂, heq]
  have : WellFoundedGT (Submodule S S) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  exact hmono.wellFoundedGT

/-- **PI**: the stalk Ore condition, by Goldie's theorem on the image of `B` in the stalk. -/
theorem stalkOre_of_P_51 (hsp : P_11 B) (hfpf : P_79.{u}.left B) (hpi : P_51 B) [𝔪.IsPrime] :
    StalkOre 𝔪 := by
  rintro c t ⟨v, htv, hvt⟩
  have := isSemisimpleRing_stalk 𝔪 hsp hfpf
  set φ : B →+* (stalkIdeal 𝔪).ringCon.Quotient := (stalkπ 𝔪).comp ofRing with hφ
  have hφa : ∀ x, stalkπ 𝔪 (ofRing x) = φ x := fun _ => rfl
  simp only [hφa] at htv hvt ⊢
  let A := φ.range
  have hspA : P_11 A := by
    rintro ⟨_, r, rfl⟩ hy
    refine Subtype.ext (stalk_semiprime 𝔪 hsp hfpf r fun y => ?_)
    have := congrArg Subtype.val (hy ⟨φ y, y, rfl⟩)
    simpa [hφa] using this
  have hpiA : P_51 A := P51.P_51_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective hpi
  have haccA := wellFoundedGT_leftAnnihilatorPoset_subring A
  have hdimA : P_85.left A := PIRules.P_85_left_of_accAnn hspA hpiA
    (PIRules.accAnn_of_P_89_left (P_89_left_of_wellFoundedGT haccA))
  have hts : (⟨φ t, t, rfl⟩ : A) ∈ nonZeroDivisors A := by
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · have h := congrArg Subtype.val hy
      simp only [Subring.coe_mul, Subring.coe_zero] at h ⊢
      rw [← one_mul (y : (stalkIdeal 𝔪).ringCon.Quotient), ← hvt, mul_assoc, h, mul_zero]
    · have h := congrArg Subtype.val hy
      simp only [Subring.coe_mul, Subring.coe_zero] at h ⊢
      rw [← mul_one (y : (stalkIdeal 𝔪).ringCon.Quotient), ← htv, ← mul_assoc, h, zero_mul]
  obtain ⟨⟨u', hu'⟩, w', huw⟩ := Goldie.exists_ore hspA haccA hdimA ⟨φ c, c, rfl⟩ ⟨_, hts⟩
  obtain ⟨u, hu⟩ := u'.property
  obtain ⟨w, hw⟩ := w'.property
  refine ⟨u, w, ?_, fun a ha => ?_⟩
  · have := congrArg Subtype.val huw
    simp only [Subring.coe_mul] at this
    rw [map_mul, map_mul, hu, hw, this]
  · have h0 : u' * ⟨φ a, a, rfl⟩ = 0 := Subtype.ext (by
      simp only [Subring.coe_mul, Subring.coe_zero]; rw [← hu, ← map_mul]; exact ha)
    have := (mem_nonZeroDivisors_iff.mp hu').1 _ h0
    exact congrArg Subtype.val this

/-! ### Left semihereditary rings (Faith–Page 3.31A, left-handed) -/

/-- **Finitely many generators of the denominator ideal generate `Q`**: if every left
denominator `d` of `q` (`d q ∈ B`) is a `B`-combination of `g₀, …, g_{k-1}`, then
`∑ wᵢ gᵢ = 1` for some `wᵢ ∈ Q`.  The denominator ideal is dense, so the `gᵢ` have no common
right annihilator in the regular ring `Q`. -/
theorem exists_sum_eq_one_of_denoms (hns : IsLeftNonsingular B) (q : Q) {k : ℕ} (g : Fin k → B)
    (hg : ∀ d : B, (∃ c : B, ofRing d * q = ofRing c) → ∃ x : Fin k → B, d = ∑ i, x i * g i) :
    ∃ w : Fin k → Q, ∑ i, w i * ofRing (g i) = 1 := by
  have hann : ∀ y : Q, (∀ i, ofRing (g i) * y = 0) → y = 0 := by
    intro y hy
    obtain ⟨D, hD, hDq⟩ := exists_dense_mul_mem q
    refine eq_zero_of_forall_ofRing_mul_eq_zero hD fun d hd => ?_
    obtain ⟨x, hx⟩ := hg d (hDq d hd)
    rw [hx, map_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, mul_assoc, hy i, mul_zero]
  obtain ⟨E, a, -, hsum, hfix⟩ := exists_idem_sum
    (DartLean.isVonNeumannRegular_op (isVonNeumannRegular hns)) k
    fun i => MulOpposite.op (ofRing (g i))
  have h1 : 1 - E.unop = 0 := hann _ fun i => by
    have := congrArg MulOpposite.unop (hfix i)
    rw [MulOpposite.unop_mul, MulOpposite.unop_op] at this
    rw [mul_sub, mul_one, this, sub_self]
  have := congrArg MulOpposite.unop hsum
  rw [Finset.unop_sum] at this
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
  exact ⟨fun i => (a i).unop, by rw [this]; exact (sub_eq_zero.mp h1).symm⟩

/-- **Left denominators that generate `Q`** (Faith–Page 3.31A, left-handed): over a left
nonsingular left semihereditary ring with `B → Qˡ_max(B)` a flat epimorphism, every `q ∈ Q` has
finitely many left denominators `dᵢ` (`dᵢ q ∈ B`) with `∑ wᵢ dᵢ = 1` in `Q`.  The module
`B + B q` is projective (`FlatEpi.projective_span`), so the syzygies of `(1, q)` form a direct
summand of `B²`; their second coordinates are the denominator ideal `{d | d q ∈ B}`, which is
therefore finitely generated; it is dense, so its generators have no common right annihilator in
the regular ring `Q`. -/
theorem exists_left_denoms (hns : IsLeftNonsingular B) (h71 : P_71.left B) (hFE : IsFlatEpi B)
    (q : Q) : ∃ (k : ℕ) (d : Fin k → B) (w : Fin k → Q),
      (∀ i, ∃ c : B, ofRing (d i) * q = ofRing c) ∧ ∑ i, w i * ofRing (d i) = 1 := by
  classical
  let v : Fin 2 → Unit → Q := fun i _ => (![1, q] : Fin 2 → Q) i
  set N := Submodule.span B (Set.range v)
  have hP : Module.Projective B N := projective_span hns h71 hFE v
  have hv : ∀ i, v i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
  let f : (Fin 2 → B) →ₗ[B] N :=
    { toFun := fun x => ∑ i, x i • (⟨v i, hv i⟩ : N)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hfx : ∀ x : Fin 2 → B, (f x : Unit → Q) () = ofRing (x 0) + ofRing (x 1) * q := by
    intro x
    change (∑ i, x i • (⟨v i, hv i⟩ : N) : N).val () = _
    simp [Fin.sum_univ_two, v, smul_def]
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
    exact ⟨c, Subtype.ext (by
      change (∑ i, c i • (⟨v i, hv i⟩ : N) : N).val = y
      rw [← hc, Submodule.coe_sum]; rfl)⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f LinearMap.id hf
  let π : (Fin 2 → B) →ₗ[B] (Fin 2 → B) := LinearMap.id - σ ∘ₗ f
  have hfπ : ∀ x, f (π x) = 0 := fun x => by
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [← LinearMap.comp_apply f σ, hσ, LinearMap.id_apply, sub_self]
  have hπx : ∀ x, f x = 0 → π x = x := fun x hx => by
    simp only [π, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hx, map_zero,
      sub_zero]
  let e : Fin 2 → Fin 2 → B := fun i j => if i = j then 1 else 0
  let g : Fin 2 → B := fun i => π (e i) 1
  have hker : ∀ x : Fin 2 → B, f x = 0 → ofRing (x 1) * q = ofRing (-(x 0)) := fun x hx => by
    have := hfx x
    rw [hx] at this
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm, ← this]; rfl
  obtain ⟨w, hw⟩ := exists_sum_eq_one_of_denoms hns q g fun d ⟨b, hb⟩ => by
    let x : Fin 2 → B := ![-b, d]
    have hx0 : f x = 0 := Subtype.ext (funext fun _ => by
      rw [hfx]; simp [x, hb])
    have h1 : x = ∑ i, x i • e i := pi_eq_sum_univ x
    have h2 := congrFun (hπx x hx0) 1
    rw [h1, map_sum] at h2
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : ∑ i, x i * e i 1 = d := by simp [x, e]
    rw [h3] at h2
    exact ⟨x, h2.symm⟩
  exact ⟨2, g, w, fun i => ⟨_, hker _ (hfπ (e i))⟩, hw⟩

/-! ### Left denominators generating `Q` make `B` left Ore -/

/-- Every `q ∈ Q` has finitely many
left denominators `dᵢ` (`dᵢ q ∈ B`) with `∑ wᵢ dᵢ = 1` in `Q`. -/
def HasLeftDenoms (B : Type u) [Ring B] : Prop :=
  ∀ q : MaxLeftQuotientRing B, ∃ (k : ℕ) (d : Fin k → B) (w : Fin k → MaxLeftQuotientRing B),
    (∀ i, ∃ c : B, ofRing (d i) * q = ofRing c) ∧ ∑ i, w i * ofRing (d i) = 1

/-- **Common left denominators** for finitely many elements of `Q`. -/
theorem exists_common_left_denoms (hden : HasLeftDenoms B) : ∀ {m : ℕ} (z : Fin m → Q), ∃ (ι : Type) (_ : Fintype ι) (d : ι → B)
      (w : ι → Q), (∀ j i, ∃ c : B, ofRing (d i) * z j = ofRing c) ∧
        ∑ i, w i * ofRing (d i) = 1 := by
  intro m
  induction m with
  | zero => exact fun z => ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun j => j.elim0,
      by simp⟩
  | succ m ih =>
    intro z
    obtain ⟨ι, _, d, w, hd, hsum⟩ := ih fun j => z j.castSucc
    choose k e u he hsum' using fun i =>
      hden (ofRing (d i) * z (Fin.last m))
    refine ⟨(i : ι) × Fin (k i), inferInstance, fun p => e p.1 p.2 * d p.1,
      fun p => w p.1 * u p.1 p.2, fun j p => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · obtain ⟨c, hc⟩ := he p.1 p.2
        exact ⟨c, by rw [map_mul, mul_assoc, hc]⟩
      · obtain ⟨c, hc⟩ := hd j p.1
        exact ⟨e p.1 p.2 * c, by rw [map_mul, mul_assoc, hc, map_mul]⟩
    · rw [Fintype.sum_sigma]
      calc ∑ i, ∑ l, w i * u i l * ofRing (e i l * d i)
          = ∑ i, w i * (∑ l, u i l * ofRing (e i l)) * ofRing (d i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_mul]; simp only [mul_assoc]
        _ = 1 := by simp only [hsum', mul_one, hsum]

/-- **The stalk Ore condition from left denominators**, by Goldie's regular element
(`LocalGoldie.exists_left_inv`) on the opposite of the stalk. -/
theorem stalkOre_of_hasLeftDenoms (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (hden : HasLeftDenoms B) [𝔪.IsPrime] : StalkOre 𝔪 := by
  rintro c t ⟨v, htv, hvt⟩
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  have := isSemisimpleRing_stalk 𝔪 hsp hfpf
  set S := (stalkIdeal 𝔪).ringCon.Quotient
  set φ : B →+* S := (stalkπ 𝔪).comp ofRing with hφ
  have hφa : ∀ x, stalkπ 𝔪 (ofRing x) = φ x := fun _ => rfl
  simp only [hφa] at htv hvt ⊢
  let A : Subring S := φ.range
  let A' : Subring Sᵐᵒᵖ := A.op
  have hreg' : IsVonNeumannRegular Sᵐᵒᵖ :=
    DartLean.isVonNeumannRegular_op (isVonNeumannRegular_stalk 𝔪 hns)
  have hspA' : ∀ a ∈ A', (∀ y ∈ A', a * y * a = 0) → a = 0 := by
    intro a ha hy
    obtain ⟨r, hr⟩ := ha
    apply MulOpposite.unop_injective
    rw [← hr, MulOpposite.unop_zero]
    refine stalk_semiprime 𝔪 hsp hfpf r fun y => ?_
    have h := congrArg MulOpposite.unop (hy (MulOpposite.op (φ y)) ⟨y, rfl⟩)
    rw [MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_op, ← hr,
      MulOpposite.unop_zero, ← mul_assoc] at h
    change φ (r * y * r) = 0
    rw [map_mul, map_mul]; exact h
  have hden' : ∀ (m : ℕ) (z : Fin m → Sᵐᵒᵖ), ∃ (ι : Type) (_ : Fintype ι) (a : ι → Sᵐᵒᵖ)
      (w : ι → Sᵐᵒᵖ), (∀ i, a i ∈ A') ∧ (∀ j i, z j * a i ∈ A') ∧ ∑ i, a i * w i = 1 := by
    intro m z
    choose zq hzq using fun j => stalkπ_surjective 𝔪 (z j).unop
    obtain ⟨ι, hι, d, w, hd, hsum⟩ := exists_common_left_denoms hden zq
    refine ⟨ι, hι, fun i => MulOpposite.op (φ (d i)), fun i => MulOpposite.op (stalkπ 𝔪 (w i)),
      fun i => ⟨d i, rfl⟩, fun j i => ?_, ?_⟩
    · obtain ⟨c', hc'⟩ := hd j i
      change (z j * MulOpposite.op (φ (d i))).unop ∈ A
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← hzq j]
      exact ⟨c', by rw [← hφa, ← hc', map_mul]; rfl⟩
    · rw [show (1 : Sᵐᵒᵖ) = MulOpposite.op (stalkπ 𝔪 (∑ i, w i * ofRing (d i))) by
        rw [hsum, map_one, MulOpposite.op_one], map_sum, Finset.op_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MulOpposite.op_mul]; rfl
  set qb := stalkπ 𝔪 (ofRing c * v) with hqb
  let J : Set Sᵐᵒᵖ := {x | x.unop ∈ A ∧ x.unop * qb ∈ A}
  have hJ : LocalGoldie.IsRightAIdeal A' J :=
    { subset := fun _ hx => hx.1
      zero_mem := ⟨by simp, by simp⟩
      add_mem := fun {x y} hx hy => ⟨by rw [MulOpposite.unop_add]; exact A.add_mem hx.1 hy.1,
        by rw [MulOpposite.unop_add, add_mul]; exact A.add_mem hx.2 hy.2⟩
      mul_mem := fun {x a} hx ha => ⟨by rw [MulOpposite.unop_mul]; exact A.mul_mem ha hx.1,
        by rw [MulOpposite.unop_mul, mul_assoc]; exact A.mul_mem ha hx.2⟩ }
  obtain ⟨k, d, w, hd, hsum⟩ := hden (ofRing c * v)
  obtain ⟨c', ⟨⟨u, hu⟩, ⟨w₀, hw₀⟩⟩, w', hw'⟩ := LocalGoldie.exists_left_inv hreg' hspA' hden' hJ
    (fun i => MulOpposite.op (φ (d i))) (fun i => MulOpposite.op (stalkπ 𝔪 (w i)))
    (fun i => ⟨⟨d i, rfl⟩, by
      obtain ⟨c'', hc''⟩ := hd i
      exact ⟨c'', by rw [MulOpposite.unop_op, hqb, ← hφa, ← hc'', map_mul]; rfl⟩⟩)
    (by
      rw [show (1 : Sᵐᵒᵖ) = MulOpposite.op (stalkπ 𝔪 (∑ i, w i * ofRing (d i))) by
        rw [hsum, map_one, MulOpposite.op_one], map_sum, Finset.op_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MulOpposite.op_mul]; rfl)
  have hr : φ u * w'.unop = 1 := by
    rw [hu, ← MulOpposite.unop_mul, hw', MulOpposite.unop_one]
  have hl : w'.unop * φ u = 1 := mul_eq_one_symm hr
  refine ⟨u, w₀, ?_, fun a ha => ?_⟩
  · rw [map_mul, map_mul, hw₀, ← hu, hqb, map_mul, hφa, mul_assoc, mul_assoc, hvt, mul_one]
  · rw [← one_mul (φ a), ← hl, mul_assoc, ← map_mul, ha, mul_zero]

/-- A semiprime left FPF ring in which every `q ∈ Qˡ_max`
has left denominators generating `Q` is left Ore. -/
theorem P_94_left_of_hasLeftDenoms (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (hden : HasLeftDenoms B) : P_94.left B :=
  P_94_left_of_stalkOre hsp hfpf fun 𝔪 h𝔪 =>
    have := h𝔪.isPrime
    stalkOre_of_hasLeftDenoms 𝔪 hsp hfpf hden

/-- **Faith–Page 3.31A / Burgess 1984, Thm 1.8 (i)** (left-handed): a semiprime left
semihereditary left FPF ring is left Ore. -/
theorem P_94_left_of_P_71_left (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h71 : P_71.left B) :
    P_94.left B :=
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  P_94_left_of_hasLeftDenoms hsp hfpf (exists_left_denoms hns h71 (isFlatEpi hns hfpf))

/-! ### Left coherent rings -/

/-- **Left coherent** rings have left denominators generating `Q` (left-handed).  By Burgess's
Theorem 1.3 write `q t = c` with `t ∈ B` a unit of `Q` (`Q` is Dedekind-finite).  Right
multiplication by `t` maps `B + B q` onto the left ideal `B t + B c`, which is finitely presented,
so the syzygies `{(r, d) | r t + d c = 0} = {(r, d) | r + d q = 0}` are finitely generated; their
second coordinates generate the denominator ideal `{d | d q ∈ B}`
(`exists_sum_eq_one_of_denoms`). -/
theorem hasLeftDenoms_of_P_87_left (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (h87 : P_87.left B) : HasLeftDenoms B := by
  intro q
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  obtain ⟨t, ⟨c, hc⟩, v, hv⟩ := FPFSemiprimeOre.exists_isRightDenom_mul_eq_one hsp hfpf q
  have : IsDedekindFiniteMonoid Q := FPFRegular.isDedekindFiniteMonoid
    (P_79_left_maxLeftQuotientRing hns hfpf) (isVonNeumannRegular hns) (injective hns)
  have htv : ofRing t * v = 1 := mul_eq_one_symm hv
  let g : Fin 2 → B := ![t, c]
  set I : Ideal B := Submodule.span B (Set.range g)
  have hg : ∀ i, g i ∈ I := fun i => Submodule.subset_span ⟨i, rfl⟩
  have : Module.FinitePresentation B I := h87 I (Submodule.fg_span (Set.finite_range g))
  let ψ : (Fin 2 → B) →ₗ[B] I :=
    { toFun := fun x => ∑ i, x i • (⟨g i, hg i⟩ : I)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hψ : ∀ x, (ψ x : B) = x 0 * t + x 1 * c := fun x => by
    change ((∑ i, x i • (⟨g i, hg i⟩ : I) : I) : B) = _
    simp [Fin.sum_univ_two, g]
  have hψs : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
    exact ⟨r, Subtype.ext (by
      change ((∑ i, r i • (⟨g i, hg i⟩ : I) : I) : B) = y
      rw [← hr, Submodule.coe_sum]; rfl)⟩
  -- `(r, d) ∈ ker ψ ↔ r + d q = 0`, since `t` is a unit of `Q`
  have hker : ∀ x : Fin 2 → B, ψ x = 0 ↔ ofRing (x 0) + ofRing (x 1) * q = 0 := fun x => by
    have e1 : ofRing (x 0 * t + x 1 * c) = (ofRing (x 0) + ofRing (x 1) * q) * ofRing t := by
      rw [map_add, map_mul, map_mul, ← hc, add_mul, mul_assoc]
    constructor
    · intro h
      have h0 : ofRing (x 0 * t + x 1 * c) = 0 := by
        rw [← hψ, h]; simp
      rw [e1] at h0
      rw [← mul_one (ofRing (x 0) + ofRing (x 1) * q), ← htv, ← mul_assoc, h0, zero_mul]
    · intro h
      refine Subtype.ext ?_
      rw [hψ]
      apply ofRing_injective
      rw [e1, h, zero_mul, ZeroMemClass.coe_zero, map_zero]
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.FinitePresentation.fg_ker ψ hψs)
  have hsk : ∀ j, ψ (s j) = 0 := fun j => by
    rw [← LinearMap.mem_ker, ← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨w, hw⟩ := exists_sum_eq_one_of_denoms hns q (fun j => s j 1) fun d ⟨b, hb⟩ => by
    have hx : (![-b, d] : Fin 2 → B) ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, hker]
      simp [hb]
    rw [← hs] at hx
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hx
    refine ⟨r, ?_⟩
    have := congrFun hr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa using this.symm
  refine ⟨k, fun j => s j 1, w, fun j => ⟨-(s j 0), ?_⟩, hw⟩
  have := (hker (s j)).mp (hsk j)
  rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]; exact this

/-- **Semiprime left coherent left FPF ⟹ left Ore** (left-handed; this project's entry T_100752). -/
theorem P_94_left_of_P_87_left (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h87 : P_87.left B) :
    P_94.left B :=
  P_94_left_of_hasLeftDenoms hsp hfpf (hasLeftDenoms_of_P_87_left hsp hfpf h87)

end FPFSameSideOre

end DartLean
