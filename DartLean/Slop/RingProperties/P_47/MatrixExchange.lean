module

public import DartLean.Slop.Regular.AraExchange
public import DartLean.Slop.Regular.CleanMatrix
public import DartLean.Slop.Regular.ExchangeElem


/-!
# Matrix rings over an exchange ring are exchange

This file closes `MP_2_P_47` (and hence `MP_1 P_47`): if `R` is an exchange (suitable) ring then
so is `Mₙ(R)`.  Nicholson (*Lifting idempotents and exchange rings*, Trans. AMS **229** (1977),
Corollary 2.6) states this as a corollary of two module-theoretic inputs — Warfield's theorem
(his Theorem 2.1: `End M` is suitable iff `M` has the finite exchange property) and
Crawley–Jónsson (the finite exchange property is closed under finite direct sums) — and remarks
that "it would be of interest to see a direct ring-theoretic proof".

The development here is that direct ring-theoretic proof: **every module occurring in the two
inputs is a principal left ideal `S ∙ e` of one fixed ring `S`**, so the whole argument can be
run with idempotents and left ideals, on top of the elementwise refinement lemma
`DartLean.AraExchange.exchange₂_ofCorner` (Warfield's forward direction, already in
`DartLean/Slop/Regular/AraExchange.lean`).

## Contents

* `CornerExchangeR` / `CornerExchangeL` — the (right/left) exchange condition of the corner ring
  `eSe`, spelled elementwise so that no corner *type* has to be carried around.
* `CornerRep` — a concrete presentation of `eSe` as (an isomorphic copy of) a ring `T`, with the
  two transfers `CornerRep.cornerExchangeR` and `CornerRep.isExchange`.
* `CornerExchangeR.ofEquivIdem` — **(P2)** transfer along equivalent idempotents (`p ~ q`).
* `refine₂` — **(P3)** Crawley–Jónsson for two summands: if `m = m₁ + m₂` with both corners
  exchange, then `S ∙ m` can be exchanged into any two-term decomposition of `S ∙ g`.
* `cornerExchangeL_of_split` — **(P4)** Warfield's converse (Nicholson's Theorem 2.1, (2) ⟹ (3)):
  if `w + w' = 1` with `w ~ w'` and `w = m₁ + m₂` with both corners exchange, then the corner
  `wSw` is an exchange ring.
* `IsExchange.matrix_sum` / `IsExchange.matrix` — the matrix instantiation and the induction.
-/

@[expose] public section

universe u v

namespace DartLean

namespace MatrixExchange

open AraExchange

variable {S : Type u} [Ring S]

/-! ## The exchange condition of a corner, elementwise -/

/-- **The (right-handed) exchange condition of the corner ring `eSe`**, written elementwise:
whenever `a + b = e` with `a, b ∈ eSe` there are `x, y ∈ eSe` with `a*x`, `b*y` idempotent and
`a*x + b*y = e`.  For `e = 1` this is `IsExchange S`. -/
def CornerExchangeR (e : S) : Prop :=
  ∀ a b : S, e * a * e = a → e * b * e = b → a + b = e →
    ∃ x y : S, e * x * e = x ∧ e * y * e = y ∧
      a * x * (a * x) = a * x ∧ b * y * (b * y) = b * y ∧ a * x + b * y = e

/-- **The left-handed exchange condition of the corner ring `eSe`**, elementwise. -/
def CornerExchangeL (e : S) : Prop :=
  ∀ a b : S, e * a * e = a → e * b * e = b → a + b = e →
    ∃ x y : S, e * x * e = x ∧ e * y * e = y ∧
      x * a * (x * a) = x * a ∧ y * b * (y * b) = y * b ∧ x * a + y * b = e

/-! ### Basic corner algebra -/

section CornerAlgebra

variable {e a : S}

theorem mul_left_of_mem (he : e * e = e) (h : e * a * e = a) : e * a = a := by
  conv_lhs => rw [← h, ← mul_assoc, ← mul_assoc, he]
  exact h

theorem mul_right_of_mem (he : e * e = e) (h : e * a * e = a) : a * e = a := by
  conv_lhs => rw [← h, mul_assoc, he]
  exact h

theorem mem_of_mul (h₁ : e * a = a) (h₂ : a * e = a) : e * a * e = a := by
  rw [h₁, h₂]

end CornerAlgebra

/-! ## Presenting a corner by a ring

A `CornerRep T S e` exhibits the corner ring `eSe` as an isomorphic copy of `T`, but records only
the raw data needed for the two transfers below; no `Subtype` bundling is involved. -/

/-- **A presentation of the corner `eSe` by a ring `T`**: an injective additive multiplicative map
`T → S` with image exactly `eSe` and sending `1` to `e`. -/
structure CornerRep (T : Type v) [Ring T] (S : Type u) [Ring S] (e : S) where
  /-- The embedding of `T` onto the corner `eSe`. -/
  map : T → S
  map_add : ∀ x y, map (x + y) = map x + map y
  map_mul : ∀ x y, map (x * y) = map x * map y
  map_one : map 1 = e
  inj : Function.Injective map
  surj : ∀ z : S, e * z * e = z → ∃ t, map t = z

namespace CornerRep

variable {T : Type v} [Ring T] {e : S} (Φ : CornerRep T S e)

include Φ

theorem idem : e * e = e := by
  have h := Φ.map_mul 1 1
  rw [one_mul, Φ.map_one] at h
  exact h.symm

theorem mem (t : T) : e * Φ.map t * e = Φ.map t := by
  have h : Φ.map 1 * Φ.map t * Φ.map 1 = Φ.map t := by
    rw [← Φ.map_mul, ← Φ.map_mul, one_mul, mul_one]
  rwa [Φ.map_one] at h

theorem map_sub (x y : T) : Φ.map (x - y) = Φ.map x - Φ.map y :=
  eq_sub_of_add_eq (by rw [← Φ.map_add, sub_add_cancel])

theorem map_zero : Φ.map 0 = 0 := by
  simpa using Φ.map_sub 0 0

/-- **Transfer, forwards**: if `T` is an exchange ring then the corner `eSe` satisfies the
elementwise right-handed exchange condition. -/
theorem cornerExchangeR (hT : IsExchange T) : CornerExchangeR e := by
  intro a b ha hb hab
  obtain ⟨α, rfl⟩ := Φ.surj a ha
  obtain ⟨β, rfl⟩ := Φ.surj b hb
  have hαβ : α + β = 1 := Φ.inj (by rw [Φ.map_add, hab, Φ.map_one])
  obtain ⟨r, s, hr, hs, hsum⟩ := hT α β hαβ
  refine ⟨Φ.map r, Φ.map s, Φ.mem r, Φ.mem s, ?_, ?_, ?_⟩
  · rw [← Φ.map_mul, ← Φ.map_mul, hr.eq]
  · rw [← Φ.map_mul, ← Φ.map_mul, hs.eq]
  · rw [← Φ.map_mul, ← Φ.map_mul, ← Φ.map_add, hsum, Φ.map_one]

/-- **Transfer, backwards**: if the corner `eSe` satisfies the elementwise *left*-handed exchange
condition then `T` is an exchange ring.  (Left-handed witnesses are turned into DART's
right-handed ones by Nicholson's symmetry theorem, packaged in this repo as
`ExchangeElem.isExchange_of_forall_isSuitableElem`.) -/
theorem isExchange (h : CornerExchangeL e) : IsExchange T := by
  apply ExchangeElem.isExchange_of_forall_isSuitableElem
  intro α
  have hmem := Φ.mem α
  have hmem' := Φ.mem (1 - α)
  obtain ⟨x, y, hx, hy, hxa, hyb, hsum⟩ :=
    h (Φ.map α) (Φ.map (1 - α)) hmem hmem' (by rw [← Φ.map_add, add_sub_cancel, Φ.map_one])
  obtain ⟨r, hr⟩ := Φ.surj x hx
  obtain ⟨s, hs⟩ := Φ.surj y hy
  subst hr; subst hs
  have hra : IsIdempotentElem (r * α) := by
    apply Φ.inj
    rw [Φ.map_mul, Φ.map_mul]
    exact hxa
  have hsum' : r * α + s * (1 - α) = 1 := by
    apply Φ.inj
    rw [Φ.map_add, Φ.map_mul, Φ.map_mul, Φ.map_one]
    exact hsum
  exact ExchangeElem.isSuitableElem_of_left_witnesses hra rfl (eq_sub_of_add_eq' hsum').symm

end CornerRep

/-! ## (P2) Transfer along equivalent idempotents

If `p ~ q` in the Murray–von Neumann sense — `x ∈ pSq`, `y ∈ qSp`, `xy = p`, `yx = q` — then
`z ↦ x z y` is a ring isomorphism `qSq ≅ pSp`, so the exchange condition of the corner transfers.
-/

/-- Conjugating an idempotent of `qSq` by an equivalence `x y` of idempotents. -/
private theorem conj_idem {q x y Z : S} (hyx : y * x = q) (hqZ : q * Z = Z) (hZ : Z * Z = Z) :
    x * Z * y * (x * Z * y) = x * Z * y := by
  have h1 : x * Z * y * (x * Z * y) = x * (Z * ((y * x) * Z)) * y := by noncomm_ring
  rw [h1, hyx, hqZ, hZ]

/-- **(P2)** The elementwise corner exchange condition transfers along equivalent idempotents. -/
theorem CornerExchangeR.ofEquivIdem {p q x y : S}
    (hpx : p * x = x) (hxq : x * q = x) (hqy : q * y = y) (hyp : y * p = y)
    (hxy : x * y = p) (hyx : y * x = q) (H : CornerExchangeR q) : CornerExchangeR p := by
  intro a b ha hb hab
  have hp : p * p = p := by
    rw [← hxy]
    calc x * y * (x * y) = x * (y * x) * y := by noncomm_ring
      _ = x * q * y := by rw [hyx]
      _ = x * y := by rw [hxq]
  have hq : q * q = q := by
    rw [← hyx]
    calc y * x * (y * x) = y * (x * y) * x := by noncomm_ring
      _ = y * p * x := by rw [hxy]
      _ = y * x := by rw [hyp]
  have hpa : p * a = a := mul_left_of_mem hp ha
  have hpb : p * b = b := mul_left_of_mem hp hb
  have hA : q * (y * a * x) * q = y * a * x := by
    calc q * (y * a * x) * q = (q * y) * a * (x * q) := by noncomm_ring
      _ = y * a * x := by rw [hqy, hxq]
  have hB : q * (y * b * x) * q = y * b * x := by
    calc q * (y * b * x) * q = (q * y) * b * (x * q) := by noncomm_ring
      _ = y * b * x := by rw [hqy, hxq]
  have hABsum : y * a * x + y * b * x = q := by
    calc y * a * x + y * b * x = y * (a + b) * x := by noncomm_ring
      _ = (y * p) * x := by rw [hab]
      _ = q := by rw [hyp, hyx]
  obtain ⟨X, Y, hX, hY, hAX, hBY, hsum⟩ := H _ _ hA hB hABsum
  have hqAX : q * (y * a * x * X) = y * a * x * X := by
    have h := mul_left_of_mem hq hA
    calc q * (y * a * x * X) = (q * (y * a * x)) * X := by noncomm_ring
      _ = y * a * x * X := by rw [h]
  have hqBY : q * (y * b * x * Y) = y * b * x * Y := by
    have h := mul_left_of_mem hq hB
    calc q * (y * b * x * Y) = (q * (y * b * x)) * Y := by noncomm_ring
      _ = y * b * x * Y := by rw [h]
  have hkeyA : x * (y * a * x * X) * y = a * (x * X * y) := by
    calc x * (y * a * x * X) * y = (x * y) * a * (x * X * y) := by noncomm_ring
      _ = p * a * (x * X * y) := by rw [hxy]
      _ = a * (x * X * y) := by rw [hpa]
  have hkeyB : x * (y * b * x * Y) * y = b * (x * Y * y) := by
    calc x * (y * b * x * Y) * y = (x * y) * b * (x * Y * y) := by noncomm_ring
      _ = p * b * (x * Y * y) := by rw [hxy]
      _ = b * (x * Y * y) := by rw [hpb]
  refine ⟨x * X * y, x * Y * y, ?_, ?_, ?_, ?_, ?_⟩
  · calc p * (x * X * y) * p = (p * x) * X * (y * p) := by noncomm_ring
      _ = x * X * y := by rw [hpx, hyp]
  · calc p * (x * Y * y) * p = (p * x) * Y * (y * p) := by noncomm_ring
      _ = x * Y * y := by rw [hpx, hyp]
  · rw [← hkeyA]; exact conj_idem hyx hqAX hAX
  · rw [← hkeyB]; exact conj_idem hyx hqBY hBY
  · rw [← hkeyA, ← hkeyB]
    have h : x * (y * a * x * X) * y + x * (y * b * x * Y) * y
        = x * (y * a * x * X + y * b * x * Y) * y := by noncomm_ring
    rw [h, hsum, hxq, hxy]

/-! ## The bridge to `AraExchange.exchange₂_ofCorner`

`exchange₂_ofCorner` asks for right suitability of the single element `m t m` *inside* the corner
`mSm`; that is exactly one instance of `CornerExchangeR m`. -/

/-- The hypothesis of `AraExchange.exchange₂_ofCorner`, manufactured from `CornerExchangeR m`. -/
theorem witnesses_of_cornerExchangeR {m t : S} (hm : m * m = m) (H : CornerExchangeR m) :
    ∃ e r s : S, e * e = e ∧ m * e = e ∧ e * m = e ∧ m * r * m = r ∧ m * s * m = s ∧
      e = m * t * m * r ∧ m - e = (m - m * t * m) * s := by
  have ha : m * (m * t * m) * m = m * t * m := by
    calc m * (m * t * m) * m = (m * m) * t * (m * m) := by noncomm_ring
      _ = m * t * m := by rw [hm]
  have hmmm : m * m * m = m := by rw [mul_assoc, hm, hm]
  have hb : m * (m - m * t * m) * m = m - m * t * m := by
    have h : m * (m - m * t * m) * m = m * m * m - m * (m * t * m) * m := by noncomm_ring
    rw [h, ha, hmmm]
  obtain ⟨x, y, hx, hy, hax, hby, hsum⟩ := H _ _ ha hb (by abel)
  have hma : m * (m * t * m) = m * t * m := mul_left_of_mem hm ha
  have hxm : x * m = x := mul_right_of_mem hm hx
  refine ⟨m * t * m * x, x, y, hax, ?_, ?_, hx, hy, rfl, ?_⟩
  · calc m * (m * t * m * x) = (m * (m * t * m)) * x := by noncomm_ring
      _ = m * t * m * x := by rw [hma]
  · calc m * t * m * x * m = m * t * m * (x * m) := by noncomm_ring
      _ = m * t * m * x := by rw [hxm]
  · exact (eq_sub_of_add_eq' hsum).symm

/-! ## (P3) Crawley–Jónsson for two summands

If `m = m₁ + m₂` is a sum of two orthogonal idempotents whose corners are exchange rings, then the
left ideal `S ∙ m` can be exchanged into any two-term decomposition `S ∙ g = S ∙ t₁ ⊕ S ∙ t₂`.

This is Crawley–Jónsson's closure of the finite exchange property under finite direct sums, in
the only case needed here.  The proof is theirs: exchange `S ∙ m₁` first, push `S ∙ m₂` into the
complement along the projection — the image is `S ∙ b` for the explicit idempotent
`b = c₂ m₂ c₂`, and `b ~ m₂`, so its corner is exchange by `CornerExchangeR.ofEquivIdem` — and
exchange that. -/

/-- **(P3)** The exchange refinement for a summand split into two pieces with exchange corners. -/
theorem refine₂ {m₁ m₂ g t₁ t₂ : S}
    (hm₁ : m₁ * m₁ = m₁) (hm₂ : m₂ * m₂ = m₂) (h₁₂ : m₁ * m₂ = 0) (h₂₁ : m₂ * m₁ = 0)
    (H₁ : CornerExchangeR m₁) (H₂ : CornerExchangeR m₂)
    (hg : g * g = g) (hm₁g : m₁ * g = m₁) (hm₂g : m₂ * g = m₂)
    (ht₁ : t₁ * t₁ = t₁) (ht₂ : t₂ * t₂ = t₂) (ht₁₂ : t₁ * t₂ = 0) (ht₂₁ : t₂ * t₁ = 0)
    (hsum : t₁ + t₂ = g) :
    ∃ r₁ r₂ : S, r₁ * r₁ = r₁ ∧ r₂ * r₂ = r₂ ∧ r₁ * r₂ = 0 ∧ r₂ * r₁ = 0 ∧
      t₁ * r₁ = r₁ ∧ r₁ * t₁ = r₁ ∧ t₂ * r₂ = r₂ ∧ r₂ * t₂ = r₂ ∧
      (Ideal.span {m₁ + m₂} : Ideal S) ⊓ Ideal.span {r₁ + r₂} = ⊥ ∧
      (Ideal.span {m₁ + m₂} : Ideal S) ⊔ Ideal.span {r₁ + r₂} = Ideal.span {g} := by
  -- first exchange: push `S ∙ m₁` into `S ∙ t₁ ⊕ S ∙ t₂`
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁q₂, hq₂q₁, ht₁q₁, hq₁t₁, ht₂q₂, hq₂t₂, hinf₁, hsup₁⟩ :=
    exchange₂_ofCorner (witnesses_of_cornerExchangeR (t := t₁) hm₁ H₁) hg hm₁ hm₁g ht₁ ht₂
      ht₁₂ ht₂₁ hsum
  have hq : (q₁ + q₂) * (q₁ + q₂) = q₁ + q₂ := add_idem_of_ortho hq₁ hq₂ hq₁q₂ hq₂q₁
  -- the projection idempotents of the splitting `S ∙ g = S ∙ m₁ ⊕ S ∙ (q₁ + q₂)`
  obtain ⟨c₁, c₂, hc₁, hc₂, -, -, hcsum, -, -, hXc, hYc⟩ := exists_ortho_of_dec hg hinf₁ hsup₁
  have hc₁m₁ : c₁ * m₁ = c₁ := by
    refine (mem_span_idem hm₁).mp ?_
    rw [hXc]; exact Ideal.mem_span_singleton_self c₁
  have hc₂q : c₂ * (q₁ + q₂) = c₂ := by
    refine (mem_span_idem hq).mp ?_
    rw [hYc]; exact Ideal.mem_span_singleton_self c₂
  have hc₂def : c₂ = g - c₁ := by rw [← hcsum]; abel
  -- the pushed copy of `m₂`
  have hm₂c₂m₂ : m₂ * c₂ * m₂ = m₂ := by
    have h0 : m₂ * c₁ * m₂ = 0 := by
      calc m₂ * c₁ * m₂ = m₂ * (c₁ * m₁) * m₂ := by rw [hc₁m₁]
        _ = m₂ * c₁ * (m₁ * m₂) := by noncomm_ring
        _ = 0 := by rw [h₁₂, mul_zero]
    have h1 : m₂ * g * m₂ = m₂ := by rw [hm₂g, hm₂]
    have h2 : m₂ * c₂ * m₂ = m₂ * g * m₂ - m₂ * c₁ * m₂ := by rw [hc₂def]; noncomm_ring
    rw [h2, h0, h1, sub_zero]
  have hb : (c₂ * m₂ * c₂) * (c₂ * m₂ * c₂) = c₂ * m₂ * c₂ := by
    have h : (c₂ * m₂ * c₂) * (c₂ * m₂ * c₂) = c₂ * (m₂ * (c₂ * c₂) * m₂) * c₂ := by noncomm_ring
    rw [h, hc₂, hm₂c₂m₂]
  have hbc₂ : (c₂ * m₂ * c₂) * c₂ = c₂ * m₂ * c₂ := by rw [mul_assoc, hc₂]
  have hbq : (c₂ * m₂ * c₂) * (q₁ + q₂) = c₂ * m₂ * c₂ := by
    calc (c₂ * m₂ * c₂) * (q₁ + q₂) = c₂ * m₂ * (c₂ * (q₁ + q₂)) := by noncomm_ring
      _ = c₂ * m₂ * c₂ := by rw [hc₂q]
  have Hb : CornerExchangeR (c₂ * m₂ * c₂) := by
    refine CornerExchangeR.ofEquivIdem (q := m₂) (x := c₂ * m₂) (y := m₂ * c₂) ?_ ?_ ?_ ?_ ?_ ?_ H₂
    · calc (c₂ * m₂ * c₂) * (c₂ * m₂) = c₂ * (m₂ * (c₂ * c₂) * m₂) := by noncomm_ring
        _ = c₂ * m₂ := by rw [hc₂, hm₂c₂m₂]
    · rw [mul_assoc, hm₂]
    · rw [← mul_assoc, hm₂]
    · calc (m₂ * c₂) * (c₂ * m₂ * c₂) = (m₂ * (c₂ * c₂) * m₂) * c₂ := by noncomm_ring
        _ = m₂ * c₂ := by rw [hc₂, hm₂c₂m₂]
    · calc (c₂ * m₂) * (m₂ * c₂) = c₂ * (m₂ * m₂) * c₂ := by noncomm_ring
        _ = c₂ * m₂ * c₂ := by rw [hm₂]
    · calc (m₂ * c₂) * (c₂ * m₂) = m₂ * (c₂ * c₂) * m₂ := by noncomm_ring
        _ = m₂ := by rw [hc₂, hm₂c₂m₂]
  -- second exchange, inside `S ∙ (q₁ + q₂)`
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁r₂, hr₂r₁, hq₁r₁, hr₁q₁, hq₂r₂, hr₂q₂, hinf₂, hsup₂⟩ :=
    exchange₂_ofCorner (witnesses_of_cornerExchangeR (t := q₁) hb Hb) hq hb hbq hq₁ hq₂ hq₁q₂
      hq₂q₁ rfl
  -- `S ∙ m₁ ⊕ S ∙ b = S ∙ (m₁ + m₂)`
  have hm₂val : m₂ * c₁ + m₂ * c₂ = m₂ := by
    calc m₂ * c₁ + m₂ * c₂ = m₂ * (c₁ + c₂) := by noncomm_ring
      _ = m₂ * g := by rw [hcsum]
      _ = m₂ := hm₂g
  have hbval : c₂ * m₂ * c₂ = c₂ * m₂ - c₂ * m₂ * c₁ := by
    have h : c₂ * m₂ * c₂ = c₂ * (m₂ * g) - c₂ * m₂ * c₁ := by rw [hc₂def]; noncomm_ring
    rw [h, hm₂g]
  have hspanb : (Ideal.span {m₁} : Ideal S) ⊔ Ideal.span {c₂ * m₂ * c₂}
      = Ideal.span {m₁ + m₂} := by
    rw [← sup_span_of_ortho hm₁ hm₂ h₁₂ h₂₁]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : c₂ * m₂ - c₂ * m₂ * c₁ ∈
          (Ideal.span {m₁} : Ideal S) ⊔ Ideal.span {m₂} := by
        refine Submodule.sub_mem _ (Submodule.mem_sup_right ((mem_span_idem hm₂).mpr ?_))
          (Submodule.mem_sup_left ((mem_span_idem hm₁).mpr ?_))
        · rw [mul_assoc, hm₂]
        · calc c₂ * m₂ * c₁ * m₁ = c₂ * m₂ * (c₁ * m₁) := by noncomm_ring
            _ = c₂ * m₂ * c₁ := by rw [hc₁m₁]
      rwa [← hbval] at hmem
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : m₂ * c₁ + m₂ * c₂ ∈
          (Ideal.span {m₁} : Ideal S) ⊔ Ideal.span {c₂ * m₂ * c₂} := by
        refine Submodule.add_mem _ (Submodule.mem_sup_left ((mem_span_idem hm₁).mpr ?_))
          (Submodule.mem_sup_right ((mem_span_idem hb).mpr ?_))
        · calc m₂ * c₁ * m₁ = m₂ * (c₁ * m₁) := by noncomm_ring
            _ = m₂ * c₁ := by rw [hc₁m₁]
        · calc m₂ * c₂ * (c₂ * m₂ * c₂) = (m₂ * (c₂ * c₂) * m₂) * c₂ := by noncomm_ring
            _ = m₂ * c₂ := by rw [hc₂, hm₂c₂m₂]
      rwa [hm₂val] at hmem
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁r₂, hr₂r₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hq₁r₁]
    rw [← mul_assoc, ht₁q₁, hq₁r₁]
  · conv_lhs => rw [← hr₁q₁]
    rw [mul_assoc, hq₁t₁, hr₁q₁]
  · conv_lhs => rw [← hq₂r₂]
    rw [← mul_assoc, ht₂q₂, hq₂r₂]
  · conv_lhs => rw [← hr₂q₂]
    rw [mul_assoc, hq₂t₂, hr₂q₂]
  · rw [← hspanb]
    exact inf_sup_bot_left (by rw [hsup₂]; exact hinf₁) hinf₂
  · rw [← hspanb, sup_assoc, hsup₂]
    exact hsup₁

/-! ## (P4) Warfield's converse

Nicholson's Theorem 2.1, (2) ⟹ (3) [Trans. AMS **229** (1977), p. 274], written out in `S`.

Setting: `w + w' = 1` are orthogonal idempotents that are *equivalent* (`uv = w`, `vu = w'`), so
`S = S ∙ w ⊕ S ∙ w'` is "`M ⊕ M`" for `M = S ∙ w`.  Given `a + b = w` in the corner `wSw` — i.e.
two endomorphisms of `M` summing to the identity — the graph `θ = a + bu` and its retraction
`σ = w + v` give an idempotent `p = σθ` with `S ∙ p ≅ M`, split by `pᵢ = σ mᵢ θ` into two pieces
equivalent to `m₁, m₂`.  Exchanging `S ∙ p` past `S ∙ w ⊕ S ∙ w'` (that is `refine₂`) produces
`r₁ ≤ w`, `r₂ ≤ w'` with `S = S ∙ p ⊕ S ∙ (r₁ + r₂)`, and the inverse of the induced isomorphism
`S ∙ (r₁ + r₂) ≅ M` — right multiplication by `δ = η d₂` with `η = w - u` — is exactly the pair of
witnesses that left suitability of `wSw` asks for. -/

/-- **(P4)** Warfield's converse: the corner `wSw` is an exchange ring. -/
theorem cornerExchangeL_of_split {w w' u v m₁ m₂ : S}
    (hw : w * w = w) (hw' : w' * w' = w') (hww' : w * w' = 0) (hw'w : w' * w = 0)
    (hsum : w + w' = 1)
    (hwu : w * u = u) (huw' : u * w' = u) (hw'v : w' * v = v) (hvw : v * w = v)
    (huv : u * v = w) (hvu : v * u = w')
    (hm₁ : m₁ * m₁ = m₁) (hm₂ : m₂ * m₂ = m₂) (h₁₂ : m₁ * m₂ = 0) (h₂₁ : m₂ * m₁ = 0)
    (hmsum : m₁ + m₂ = w)
    (H₁ : CornerExchangeR m₁) (H₂ : CornerExchangeR m₂) :
    CornerExchangeL w := by
  -- basic relations among `w, w', u, v`
  have hwv : w * v = 0 := by rw [← hw'v, ← mul_assoc, hww', zero_mul]
  have huw : u * w = 0 := by rw [← huw', mul_assoc, hw'w, mul_zero]
  have hw'u : w' * u = 0 := by rw [← hwu, ← mul_assoc, hw'w, zero_mul]
  have huu : u * u = 0 := by
    calc u * u = (u * w') * u := by rw [huw']
      _ = u * (w' * u) := by noncomm_ring
      _ = 0 := by rw [hw'u, mul_zero]
  have hm₁w : m₁ * w = m₁ := by rw [← hmsum, mul_add, hm₁, h₁₂, add_zero]
  have hwm₁ : w * m₁ = m₁ := by rw [← hmsum, add_mul, hm₁, h₂₁, add_zero]
  have hm₂w : m₂ * w = m₂ := by rw [← hmsum, mul_add, hm₂, h₂₁, zero_add]
  have hwm₂ : w * m₂ = m₂ := by rw [← hmsum, add_mul, hm₂, h₁₂, zero_add]
  intro a b ha hb hab
  have hwa : w * a = a := mul_left_of_mem hw ha
  have haw : a * w = a := mul_right_of_mem hw ha
  have hwb : w * b = b := mul_left_of_mem hw hb
  have hbw : b * w = b := mul_right_of_mem hw hb
  have hbeq : b = w - a := by rw [← hab]; abel
  have hw'a : w' * a = 0 := by
    calc w' * a = w' * (w * a) := by rw [hwa]
      _ = (w' * w) * a := by noncomm_ring
      _ = 0 := by rw [hw'w, zero_mul]
  -- the graph `θ`, its retraction `σ`, the projection `p` and the complement `η`
  have hwθ : w * (a + b * u) = a + b * u := by
    calc w * (a + b * u) = w * a + (w * b) * u := by noncomm_ring
      _ = a + b * u := by rw [hwa, hwb]
  have hσw : (w + v) * w = w + v := by rw [add_mul, hw, hvw]
  have hav : a * v = 0 := by
    calc a * v = (a * w) * v := by rw [haw]
      _ = a * (w * v) := by noncomm_ring
      _ = 0 := by rw [hwv, mul_zero]
  have hθσ : (a + b * u) * (w + v) = w := by
    calc (a + b * u) * (w + v) = a * w + a * v + b * (u * w) + b * (u * v) := by noncomm_ring
      _ = a + b := by rw [haw, hav, huw, huv, mul_zero, hbw]; abel
      _ = w := hab
  have hp : (w + v) * (a + b * u) * ((w + v) * (a + b * u)) = (w + v) * (a + b * u) := by
    calc (w + v) * (a + b * u) * ((w + v) * (a + b * u))
        = (w + v) * ((a + b * u) * (w + v)) * (a + b * u) := by noncomm_ring
      _ = ((w + v) * w) * (a + b * u) := by rw [hθσ]
      _ = (w + v) * (a + b * u) := by rw [hσw]
  have hη : (w - u) * (w - u) = w - u := by
    calc (w - u) * (w - u) = w * w - w * u - u * w + u * u := by noncomm_ring
      _ = w - u := by rw [hw, hwu, huw, huu]; abel
  have hησ : (w - u) * (w + v) = 0 := by
    calc (w - u) * (w + v) = w * w + w * v - u * w - u * v := by noncomm_ring
      _ = 0 := by rw [hw, hwv, huw, huv]; abel
  have hηp : (w - u) * ((w + v) * (a + b * u)) = 0 := by
    calc (w - u) * ((w + v) * (a + b * u)) = ((w - u) * (w + v)) * (a + b * u) := by noncomm_ring
      _ = 0 := by rw [hησ, zero_mul]
  have hηw : (w - u) * w = w := by rw [sub_mul, hw, huw, sub_zero]
  have hwη : w * (w - u) = w - u := by rw [mul_sub, hw, hwu]
  have hθw : (a + b * u) * w = a := by rw [add_mul, haw, mul_assoc, huw, mul_zero, add_zero]
  have hpw : (w + v) * (a + b * u) * w = a + v * a := by
    calc (w + v) * (a + b * u) * w = (w + v) * ((a + b * u) * w) := by noncomm_ring
      _ = (w + v) * a := by rw [hθw]
      _ = a + v * a := by rw [add_mul, hwa]
  -- the two pieces of `p`
  have hpidem : ∀ m : S, m * m = m → m * w = m → w * m = m →
      ((w + v) * m * (a + b * u)) * ((w + v) * m * (a + b * u))
        = (w + v) * m * (a + b * u) := by
    intro m hmm hmw hwm
    calc ((w + v) * m * (a + b * u)) * ((w + v) * m * (a + b * u))
        = (w + v) * m * ((a + b * u) * (w + v)) * m * (a + b * u) := by noncomm_ring
      _ = (w + v) * (m * (w * m)) * (a + b * u) := by rw [hθσ]; noncomm_ring
      _ = (w + v) * m * (a + b * u) := by rw [hwm, hmm]
  have hp₁ := hpidem m₁ hm₁ hm₁w hwm₁
  have hp₂ := hpidem m₂ hm₂ hm₂w hwm₂
  have hortho : ∀ m n : S, m * n = 0 → w * n = n →
      ((w + v) * m * (a + b * u)) * ((w + v) * n * (a + b * u)) = 0 := by
    intro m n hmn hwn
    calc ((w + v) * m * (a + b * u)) * ((w + v) * n * (a + b * u))
        = (w + v) * m * ((a + b * u) * (w + v)) * n * (a + b * u) := by noncomm_ring
      _ = (w + v) * (m * (w * n)) * (a + b * u) := by rw [hθσ]; noncomm_ring
      _ = 0 := by rw [hwn, hmn]; simp
  have hp₁p₂ := hortho m₁ m₂ h₁₂ hwm₂
  have hp₂p₁ := hortho m₂ m₁ h₂₁ hwm₁
  have hpsum : (w + v) * m₁ * (a + b * u) + (w + v) * m₂ * (a + b * u)
      = (w + v) * (a + b * u) := by
    calc (w + v) * m₁ * (a + b * u) + (w + v) * m₂ * (a + b * u)
        = (w + v) * (m₁ + m₂) * (a + b * u) := by noncomm_ring
      _ = (w + v) * (w * (a + b * u)) := by rw [hmsum]; noncomm_ring
      _ = (w + v) * (a + b * u) := by rw [hwθ]
  have hpcorner : ∀ m : S, m * m = m → m * w = m → w * m = m →
      CornerExchangeR m → CornerExchangeR ((w + v) * m * (a + b * u)) := by
    intro m hmm hmw hwm Hm
    refine CornerExchangeR.ofEquivIdem (q := m) (x := (w + v) * m) (y := m * (a + b * u))
      ?_ ?_ ?_ ?_ ?_ ?_ Hm
    · calc ((w + v) * m * (a + b * u)) * ((w + v) * m)
          = (w + v) * m * ((a + b * u) * (w + v)) * m := by noncomm_ring
        _ = (w + v) * (m * (w * m)) := by rw [hθσ]; noncomm_ring
        _ = (w + v) * m := by rw [hwm, hmm]
    · calc ((w + v) * m) * m = (w + v) * (m * m) := by noncomm_ring
        _ = (w + v) * m := by rw [hmm]
    · calc m * (m * (a + b * u)) = (m * m) * (a + b * u) := by noncomm_ring
        _ = m * (a + b * u) := by rw [hmm]
    · calc (m * (a + b * u)) * ((w + v) * m * (a + b * u))
          = m * ((a + b * u) * (w + v)) * m * (a + b * u) := by noncomm_ring
        _ = (m * (w * m)) * (a + b * u) := by rw [hθσ]; noncomm_ring
        _ = m * (a + b * u) := by rw [hwm, hmm]
    · calc ((w + v) * m) * (m * (a + b * u)) = (w + v) * (m * m) * (a + b * u) := by noncomm_ring
        _ = (w + v) * m * (a + b * u) := by rw [hmm]
    · calc (m * (a + b * u)) * ((w + v) * m) = m * ((a + b * u) * (w + v)) * m := by noncomm_ring
        _ = m * (w * m) := by rw [hθσ]; noncomm_ring
        _ = m := by rw [hwm, hmm]
  -- exchange `S ∙ p` past `S ∙ w ⊕ S ∙ w'`
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁r₂, hr₂r₁, hwr₁, hr₁w, hw'r₂, hr₂w', hinf, hsup'⟩ :=
    refine₂ hp₁ hp₂ hp₁p₂ hp₂p₁ (hpcorner m₁ hm₁ hm₁w hwm₁ H₁) (hpcorner m₂ hm₂ hm₂w hwm₂ H₂)
      (one_mul (1 : S)) (mul_one _) (mul_one _) hw hw' hww' hw'w hsum
  rw [hpsum] at hinf hsup'
  have hr : (r₁ + r₂) * (r₁ + r₂) = r₁ + r₂ := add_idem_of_ortho hr₁ hr₂ hr₁r₂ hr₂r₁
  obtain ⟨d₁, d₂, hd₁, hd₂, hd₁d₂, -, hdsum, -, -, hXd, hYd⟩ :=
    exists_ortho_of_dec (one_mul (1 : S)) hinf hsup'
  have hd₁p : d₁ * ((w + v) * (a + b * u)) = d₁ := by
    refine (mem_span_idem hp).mp ?_
    rw [hXd]; exact Ideal.mem_span_singleton_self d₁
  have hpd₁ : (w + v) * (a + b * u) * d₁ = (w + v) * (a + b * u) := by
    refine (mem_span_idem hd₁).mp ?_
    rw [← hXd]; exact Ideal.mem_span_singleton_self _
  have hr₁d₂ : r₁ * d₂ = r₁ := by
    refine (mem_span_idem hd₂).mp ?_
    rw [← hYd]
    exact (mem_span_idem hr).mpr (by rw [mul_add, hr₁, hr₁r₂, add_zero])
  have hr₂d₂ : r₂ * d₂ = r₂ := by
    refine (mem_span_idem hd₂).mp ?_
    rw [← hYd]
    exact (mem_span_idem hr).mpr (by rw [mul_add, hr₂r₁, hr₂, zero_add])
  have hd₂r : d₂ * (r₁ + r₂) = d₂ := by
    refine (mem_span_idem hr).mp ?_
    rw [hYd]; exact Ideal.mem_span_singleton_self d₂
  -- the four transport identities
  have K1 : ∀ x : S, x * w = x → x * (1 - (w + v) * (a + b * u)) * w = x * b := by
    intro x hxw
    have hxv : x * v = 0 := by
      calc x * v = (x * w) * v := by rw [hxw]
        _ = x * (w * v) := by noncomm_ring
        _ = 0 := by rw [hwv, mul_zero]
    calc x * (1 - (w + v) * (a + b * u)) * w
        = x * w - x * ((w + v) * (a + b * u) * w) := by noncomm_ring
      _ = x * w - x * (a + v * a) := by rw [hpw]
      _ = x * w - x * a - (x * v) * a := by noncomm_ring
      _ = x * (w - a) := by rw [hxv]; noncomm_ring
      _ = x * b := by rw [hbeq]
  have K2 : ∀ x : S, x * w' = x → x * (1 - (w + v) * (a + b * u)) * w = -(x * (v * a)) := by
    intro x hxw'
    have hxw : x * w = 0 := by
      calc x * w = (x * w') * w := by rw [hxw']
        _ = x * (w' * w) := by noncomm_ring
        _ = 0 := by rw [hw'w, mul_zero]
    have hxa : x * a = 0 := by
      calc x * a = (x * w') * a := by rw [hxw']
        _ = x * (w' * a) := by noncomm_ring
        _ = 0 := by rw [hw'a, mul_zero]
    calc x * (1 - (w + v) * (a + b * u)) * w
        = x * w - x * ((w + v) * (a + b * u) * w) := by noncomm_ring
      _ = x * w - x * (a + v * a) := by rw [hpw]
      _ = x * w - x * a - x * (v * a) := by noncomm_ring
      _ = -(x * (v * a)) := by rw [hxw, hxa]; abel
  have K3 : ∀ y : S, y * ((w + v) * (a + b * u)) = 0 → y * (w - u) = y := by
    intro y hy
    have hyσ : y * (w + v) = 0 := by
      calc y * (w + v) = y * ((w + v) * w) := by rw [hσw]
        _ = y * ((w + v) * ((a + b * u) * (w + v))) := by rw [hθσ]
        _ = (y * ((w + v) * (a + b * u))) * (w + v) := by noncomm_ring
        _ = 0 := by rw [hy, zero_mul]
    have hyw : y * w + y * v = 0 := by rw [← mul_add]; exact hyσ
    have hyv : y * v = -(y * w) := eq_neg_of_add_eq_zero_right hyw
    have hyu : (y * w) * u = y * u := by
      calc (y * w) * u = y * (w * u) := by noncomm_ring
        _ = y * u := by rw [hwu]
    have hyw' : y * w' = -(y * u) := by
      calc y * w' = y * (v * u) := by rw [hvu]
        _ = (y * v) * u := by noncomm_ring
        _ = (-(y * w)) * u := by rw [hyv]
        _ = -((y * w) * u) := by noncomm_ring
        _ = -(y * u) := by rw [hyu]
    calc y * (w - u) = y * w - y * u := by noncomm_ring
      _ = y * w + y * w' := by rw [hyw']; abel
      _ = y * (w + w') := by noncomm_ring
      _ = y := by rw [hsum, mul_one]
  have K4 : (w - u) * d₂ * (1 - (w + v) * (a + b * u)) = w - u := by
    have h1 : (w - u) * d₁ * ((w + v) * (a + b * u)) = (w - u) * d₁ := by
      calc (w - u) * d₁ * ((w + v) * (a + b * u))
          = (w - u) * (d₁ * ((w + v) * (a + b * u))) := by noncomm_ring
        _ = (w - u) * d₁ := by rw [hd₁p]
    have h2 : (w - u) * d₁ + (w - u) * d₂ * ((w + v) * (a + b * u)) = 0 := by
      calc (w - u) * d₁ + (w - u) * d₂ * ((w + v) * (a + b * u))
          = (w - u) * d₁ * ((w + v) * (a + b * u))
            + (w - u) * d₂ * ((w + v) * (a + b * u)) := by rw [h1]
        _ = (w - u) * ((d₁ + d₂) * ((w + v) * (a + b * u))) := by noncomm_ring
        _ = 0 := by rw [hdsum, one_mul]; exact hηp
    calc (w - u) * d₂ * (1 - (w + v) * (a + b * u))
        = (w - u) * d₂ - (w - u) * d₂ * ((w + v) * (a + b * u)) := by noncomm_ring
      _ = (w - u) * d₂ + (w - u) * d₁ := by rw [eq_neg_of_add_eq_zero_left h2]; abel
      _ = (w - u) * (d₁ + d₂) := by noncomm_ring
      _ = w - u := by rw [hdsum, mul_one]
  have K5 : ∀ x : S, x * d₂ = x →
      x * (1 - (w + v) * (a + b * u)) * w * ((w - u) * d₂) = x := by
    intro x hxd₂
    have hz : (x * (1 - (w + v) * (a + b * u))) * ((w + v) * (a + b * u)) = 0 := by
      calc (x * (1 - (w + v) * (a + b * u))) * ((w + v) * (a + b * u))
          = x * ((w + v) * (a + b * u))
            - x * (((w + v) * (a + b * u)) * ((w + v) * (a + b * u))) := by noncomm_ring
        _ = 0 := by rw [hp, sub_self]
    have hzη := K3 _ hz
    have hxpd₂ : x * ((w + v) * (a + b * u)) * d₂ = 0 := by
      have h : x * ((w + v) * (a + b * u)) * d₁ = x * ((w + v) * (a + b * u)) := by
        calc x * ((w + v) * (a + b * u)) * d₁
            = x * ((w + v) * (a + b * u) * d₁) := by noncomm_ring
          _ = x * ((w + v) * (a + b * u)) := by rw [hpd₁]
      calc x * ((w + v) * (a + b * u)) * d₂ = (x * ((w + v) * (a + b * u)) * d₁) * d₂ := by rw [h]
        _ = x * ((w + v) * (a + b * u)) * (d₁ * d₂) := by noncomm_ring
        _ = 0 := by rw [hd₁d₂, mul_zero]
    calc x * (1 - (w + v) * (a + b * u)) * w * ((w - u) * d₂)
        = (x * (1 - (w + v) * (a + b * u))) * (w * (w - u)) * d₂ := by noncomm_ring
      _ = (x * (1 - (w + v) * (a + b * u))) * (w - u) * d₂ := by rw [hwη]
      _ = (x * (1 - (w + v) * (a + b * u))) * d₂ := by rw [hzη]
      _ = x * d₂ - x * ((w + v) * (a + b * u)) * d₂ := by noncomm_ring
      _ = x := by rw [hxpd₂, hxd₂, sub_zero]
  -- the witnesses
  have hδ₁w : (w - u) * d₂ * r₁ * w = (w - u) * d₂ * r₁ := by
    calc (w - u) * d₂ * r₁ * w = (w - u) * d₂ * (r₁ * w) := by noncomm_ring
      _ = (w - u) * d₂ * r₁ := by rw [hr₁w]
  have hδ₂w' : (w - u) * d₂ * r₂ * w' = (w - u) * d₂ * r₂ := by
    calc (w - u) * d₂ * r₂ * w' = (w - u) * d₂ * (r₂ * w') := by noncomm_ring
      _ = (w - u) * d₂ * r₂ := by rw [hr₂w']
  have hδsum : (w - u) * d₂ * r₁ + (w - u) * d₂ * r₂ = (w - u) * d₂ := by
    calc (w - u) * d₂ * r₁ + (w - u) * d₂ * r₂ = (w - u) * (d₂ * (r₁ + r₂)) := by noncomm_ring
      _ = (w - u) * d₂ := by rw [hd₂r]
  have hCondA : (w - u) * d₂ * r₁ * b - (w - u) * d₂ * r₂ * (v * a) = w := by
    have e1 := K1 _ hδ₁w
    have e2 := K2 _ hδ₂w'
    have e3 : (w - u) * d₂ * r₁ * (1 - (w + v) * (a + b * u)) * w
        + (w - u) * d₂ * r₂ * (1 - (w + v) * (a + b * u)) * w = w := by
      calc (w - u) * d₂ * r₁ * (1 - (w + v) * (a + b * u)) * w
            + (w - u) * d₂ * r₂ * (1 - (w + v) * (a + b * u)) * w
          = ((w - u) * d₂ * r₁ + (w - u) * d₂ * r₂) * (1 - (w + v) * (a + b * u)) * w := by
            noncomm_ring
        _ = (w - u) * d₂ * (1 - (w + v) * (a + b * u)) * w := by rw [hδsum]
        _ = (w - u) * w := by rw [K4]
        _ = w := hηw
    rw [e1, e2, ← sub_eq_add_neg] at e3
    exact e3
  have hCondB1 : r₁ * b * ((w - u) * d₂) = r₁ := by
    have e := K5 r₁ hr₁d₂
    rwa [K1 r₁ hr₁w] at e
  have hCondB2 : r₂ * (v * a) * ((w - u) * d₂) = -r₂ := by
    have e := K5 r₂ hr₂d₂
    rw [K2 r₂ hr₂w'] at e
    calc r₂ * (v * a) * ((w - u) * d₂) = -(-(r₂ * (v * a)) * ((w - u) * d₂)) := by noncomm_ring
      _ = -r₂ := by rw [e]
  have hδ₁bδ₁ : (w - u) * d₂ * r₁ * b * ((w - u) * d₂ * r₁) = (w - u) * d₂ * r₁ := by
    calc (w - u) * d₂ * r₁ * b * ((w - u) * d₂ * r₁)
        = (w - u) * d₂ * (r₁ * b * ((w - u) * d₂)) * r₁ := by noncomm_ring
      _ = (w - u) * d₂ * r₁ * r₁ := by rw [hCondB1]
      _ = (w - u) * d₂ * r₁ := by rw [mul_assoc, hr₁]
  have hδ₂vaδ₂ : (w - u) * d₂ * r₂ * (v * a) * ((w - u) * d₂ * r₂)
      = -((w - u) * d₂ * r₂) := by
    calc (w - u) * d₂ * r₂ * (v * a) * ((w - u) * d₂ * r₂)
        = (w - u) * d₂ * (r₂ * (v * a) * ((w - u) * d₂)) * r₂ := by noncomm_ring
      _ = (w - u) * d₂ * (-r₂) * r₂ := by rw [hCondB2]
      _ = -((w - u) * d₂ * (r₂ * r₂)) := by noncomm_ring
      _ = -((w - u) * d₂ * r₂) := by rw [hr₂]
  have hxa : (-((w - u) * d₂ * r₂ * v)) * a = -((w - u) * d₂ * r₂ * (v * a)) := by noncomm_ring
  refine ⟨-((w - u) * d₂ * r₂ * v), (w - u) * d₂ * r₁, ?_, ?_, ?_, ?_, ?_⟩
  · calc w * (-((w - u) * d₂ * r₂ * v)) * w = -((w * (w - u)) * d₂ * r₂ * (v * w)) := by
          noncomm_ring
      _ = -((w - u) * d₂ * r₂ * v) := by rw [hwη, hvw]
  · calc w * ((w - u) * d₂ * r₁) * w = (w * (w - u)) * d₂ * (r₁ * w) := by noncomm_ring
      _ = (w - u) * d₂ * r₁ := by rw [hwη, hr₁w]
  · rw [hxa]
    calc (-((w - u) * d₂ * r₂ * (v * a))) * (-((w - u) * d₂ * r₂ * (v * a)))
        = ((w - u) * d₂ * r₂ * (v * a) * ((w - u) * d₂ * r₂)) * (v * a) := by noncomm_ring
      _ = (-((w - u) * d₂ * r₂)) * (v * a) := by rw [hδ₂vaδ₂]
      _ = -((w - u) * d₂ * r₂ * (v * a)) := by noncomm_ring
  · calc (w - u) * d₂ * r₁ * b * ((w - u) * d₂ * r₁ * b)
        = ((w - u) * d₂ * r₁ * b * ((w - u) * d₂ * r₁)) * b := by noncomm_ring
      _ = (w - u) * d₂ * r₁ * b := by rw [hδ₁bδ₁]
  · rw [hxa]
    calc -((w - u) * d₂ * r₂ * (v * a)) + (w - u) * d₂ * r₁ * b
        = (w - u) * d₂ * r₁ * b - (w - u) * d₂ * r₂ * (v * a) := by abel
      _ = w := hCondA

/-! ## The matrix instantiation

Everything above is applied inside `S = Mₖ(T)` for `k = (l ⊕ m) ⊕ (l ⊕ m)`: the two halves
`w = diag(1,0)` and `w' = diag(0,1)` are equivalent idempotents summing to `1`, and `w` splits
further as `m₁ + m₂` whose corners are `M_l(T)` and `M_m(T)`. -/

section Matrices

variable {T : Type u} [Ring T] {l m : Type} [Fintype l] [Fintype m]

open Matrix in
/-- An element of the corner of `diag(1,0)` is block-diagonal with only a top-left block. -/
theorem fromBlocks_toBlocks₁₁ [DecidableEq l] (Y : Matrix (l ⊕ m) (l ⊕ m) T)
    (h : fromBlocks (1 : Matrix l l T) 0 0 0 * Y * fromBlocks (1 : Matrix l l T) 0 0 0 = Y) :
    fromBlocks Y.toBlocks₁₁ 0 0 (0 : Matrix m m T) = Y := by
  rw [← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h
  simp only [one_mul, Matrix.zero_mul, add_zero, mul_one, Matrix.one_mul, Matrix.mul_zero,
    Matrix.mul_one, zero_mul, mul_zero, Matrix.fromBlocks_inj, true_and] at h
  obtain ⟨h12, h21, h22⟩ := h
  exact Matrix.ext_iff_blocks.mpr ⟨rfl, h12, h21, h22⟩

open Matrix in
/-- An element of the corner of `diag(0,1)` is block-diagonal with only a bottom-right block. -/
theorem fromBlocks_toBlocks₂₂ [DecidableEq m] (Y : Matrix (l ⊕ m) (l ⊕ m) T)
    (h : fromBlocks 0 0 0 (1 : Matrix m m T) * Y * fromBlocks 0 0 0 (1 : Matrix m m T) = Y) :
    fromBlocks (0 : Matrix l l T) 0 0 Y.toBlocks₂₂ = Y := by
  rw [← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h
  simp only [one_mul, Matrix.zero_mul, add_zero, mul_one, Matrix.one_mul, Matrix.mul_zero,
    Matrix.mul_one, zero_mul, mul_zero, zero_add, Matrix.fromBlocks_inj, and_true] at h
  obtain ⟨h11, h12, h21⟩ := h
  exact Matrix.ext_iff_blocks.mpr ⟨h11, h12, h21, rfl⟩

variable (T l m)

open Matrix in
/-- The top half `diag(1, 0)` of `M_{(l⊕m)⊕(l⊕m)}(T)`. -/
abbrev topIdem [DecidableEq l] [DecidableEq m] : Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T :=
  fromBlocks 1 0 0 0

open Matrix in
/-- The bottom half `diag(0, 1)`. -/
abbrev botIdem [DecidableEq l] [DecidableEq m] : Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T :=
  fromBlocks 0 0 0 1

open Matrix in
/-- The top-left corner `diag(diag(1,0), 0)` of the top half. -/
abbrev topLeftIdem [DecidableEq l] [DecidableEq m] :
    Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T :=
  fromBlocks (fromBlocks 1 0 0 0) 0 0 0

open Matrix in
/-- The bottom-right corner `diag(diag(0,1), 0)` of the top half. -/
abbrev topRightIdem [DecidableEq l] [DecidableEq m] :
    Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T :=
  fromBlocks (fromBlocks 0 0 0 1) 0 0 0

variable {T l m}

open Matrix in
/-- The corner of `diag(1,0)` is `M_{l⊕m}(T)`. -/
def cornerRepTop [DecidableEq l] [DecidableEq m] :
    CornerRep (Matrix (l ⊕ m) (l ⊕ m) T) (Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T)
      (topIdem T l m) where
  map A := fromBlocks A 0 0 0
  map_add A B := by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks]
  map_mul A B := by rw [Matrix.fromBlocks_multiply]; simp
  map_one := by rfl
  inj A B h := by simpa [Matrix.fromBlocks_inj] using h
  surj z hz := ⟨z.toBlocks₁₁, fromBlocks_toBlocks₁₁ z (by exact hz)⟩

open Matrix in
/-- The corner of `diag(diag(1,0), 0)` is `M_l(T)`. -/
def cornerRepTopLeft [DecidableEq l] [DecidableEq m] :
    CornerRep (Matrix l l T) (Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T)
      (topLeftIdem T l m) where
  map A := fromBlocks (fromBlocks A 0 0 0) 0 0 0
  map_add A B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks]
  map_mul A B := by simp [Matrix.fromBlocks_multiply]
  map_one := by simp
  inj A B h := by simpa [Matrix.fromBlocks_inj] using h
  surj z hz := by
    have e1 : topIdem T l m * topLeftIdem T l m = topLeftIdem T l m := by
      simp [Matrix.fromBlocks_multiply]
    have e2 : topLeftIdem T l m * topIdem T l m = topLeftIdem T l m := by
      simp [Matrix.fromBlocks_multiply]
    have hw : topIdem T l m * z * topIdem T l m = z := by
      rw [← hz]
      calc topIdem T l m * (topLeftIdem T l m * z * topLeftIdem T l m) * topIdem T l m
          = (topIdem T l m * topLeftIdem T l m) * z * (topLeftIdem T l m * topIdem T l m) := by
            noncomm_ring
        _ = topLeftIdem T l m * z * topLeftIdem T l m := by rw [e1, e2]
    obtain ⟨A, hA⟩ : ∃ A : Matrix (l ⊕ m) (l ⊕ m) T, fromBlocks A 0 0 0 = z :=
      ⟨z.toBlocks₁₁, fromBlocks_toBlocks₁₁ z (by exact hw)⟩
    subst hA
    have hinner : fromBlocks (1 : Matrix l l T) 0 0 0 * A * fromBlocks (1 : Matrix l l T) 0 0 0
        = A := by
      have h : fromBlocks (fromBlocks (1 : Matrix l l T) 0 0 0) 0 0 0 * fromBlocks A 0 0 0
          * fromBlocks (fromBlocks (1 : Matrix l l T) 0 0 0) 0 0 0 = fromBlocks A 0 0 0 := hz
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
      simpa [Matrix.fromBlocks_inj] using h
    exact ⟨A.toBlocks₁₁, by rw [fromBlocks_toBlocks₁₁ A hinner]⟩

open Matrix in
/-- The corner of `diag(diag(0,1), 0)` is `M_m(T)`. -/
def cornerRepTopRight [DecidableEq l] [DecidableEq m] :
    CornerRep (Matrix m m T) (Matrix ((l ⊕ m) ⊕ (l ⊕ m)) ((l ⊕ m) ⊕ (l ⊕ m)) T)
      (topRightIdem T l m) where
  map A := fromBlocks (fromBlocks 0 0 0 A) 0 0 0
  map_add A B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks]
  map_mul A B := by simp [Matrix.fromBlocks_multiply]
  map_one := by simp
  inj A B h := by simpa [Matrix.fromBlocks_inj] using h
  surj z hz := by
    have e1 : topIdem T l m * topRightIdem T l m = topRightIdem T l m := by
      simp [Matrix.fromBlocks_multiply]
    have e2 : topRightIdem T l m * topIdem T l m = topRightIdem T l m := by
      simp [Matrix.fromBlocks_multiply]
    have hw : topIdem T l m * z * topIdem T l m = z := by
      rw [← hz]
      calc topIdem T l m * (topRightIdem T l m * z * topRightIdem T l m) * topIdem T l m
          = (topIdem T l m * topRightIdem T l m) * z * (topRightIdem T l m * topIdem T l m) := by
            noncomm_ring
        _ = topRightIdem T l m * z * topRightIdem T l m := by rw [e1, e2]
    obtain ⟨A, hA⟩ : ∃ A : Matrix (l ⊕ m) (l ⊕ m) T, fromBlocks A 0 0 0 = z :=
      ⟨z.toBlocks₁₁, fromBlocks_toBlocks₁₁ z (by exact hw)⟩
    subst hA
    have hinner : fromBlocks 0 0 0 (1 : Matrix m m T) * A * fromBlocks 0 0 0 (1 : Matrix m m T)
        = A := by
      have h : fromBlocks (fromBlocks 0 0 0 (1 : Matrix m m T)) 0 0 0 * fromBlocks A 0 0 0
          * fromBlocks (fromBlocks 0 0 0 (1 : Matrix m m T)) 0 0 0 = fromBlocks A 0 0 0 := hz
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
      simpa [Matrix.fromBlocks_inj] using h
    exact ⟨A.toBlocks₂₂, by rw [fromBlocks_toBlocks₂₂ A hinner]⟩

open Matrix in
/-- **Two blocks glue.**  If `M_l(T)` and `M_m(T)` are exchange rings then so is `M_{l⊕m}(T)`. -/
theorem isExchange_sum [DecidableEq l] [DecidableEq m]
    (h₁ : IsExchange (Matrix l l T)) (h₂ : IsExchange (Matrix m m T)) :
    IsExchange (Matrix (l ⊕ m) (l ⊕ m) T) := by
  refine cornerRepTop.isExchange ?_
  refine cornerExchangeL_of_split (w' := botIdem T l m)
    (u := fromBlocks 0 1 0 0) (v := fromBlocks 0 0 1 0)
    (m₁ := topLeftIdem T l m) (m₂ := topRightIdem T l m)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (cornerRepTopLeft.cornerExchangeR h₁) (cornerRepTopRight.cornerExchangeR h₂)
  all_goals
    first
      | simp [Matrix.fromBlocks_multiply]
      | (ext i j
         rcases i with i | i <;> rcases j with j | j <;>
           simp [fromBlocks, Matrix.one_apply]
         done)
      | (ext i j
         rcases i with i | i <;> rcases j with j | j <;>
           rcases i with i | i <;> rcases j with j | j <;>
             simp [fromBlocks, Matrix.one_apply])

end Matrices

end MatrixExchange

/-- Transport of the exchange condition along a ring isomorphism. -/
theorem IsExchange.of_ringEquiv {A B : Type u} [Ring A] [Ring B] (h : IsExchange A)
    (e : A ≃+* B) : IsExchange B :=
  IsExchange.surjective h e.toRingHom e.surjective

/-- **`MP_2` for `P_47`: matrix rings over an exchange ring are exchange.**

Induction on `n`, splitting `Fin (n+1) ≃ Fin n ⊕ Fin 1` and gluing the two blocks with
`MatrixExchange.isExchange_sum` (Nicholson's Corollary 2.6 for this decomposition, proved from
Warfield's two directions and Crawley–Jónsson entirely inside `M_{(Fin n ⊕ Fin 1)²}(R)`). -/
theorem IsExchange.matrix {R : Type u} [Ring R] (hR : IsExchange R) :
    ∀ n : ℕ, 0 < n → IsExchange (Matrix (Fin n) (Fin n) R) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      exact hR.of_ringEquiv matrixFin1Equiv.symm
    · have hone : IsExchange (Matrix (Fin 1) (Fin 1) R) := hR.of_ringEquiv matrixFin1Equiv.symm
      have hsum := MatrixExchange.isExchange_sum (l := Fin n) (m := Fin 1) (ih hnpos) hone
      exact hsum.of_ringEquiv (Matrix.reindexRingEquiv R finSumFinEquiv)

end DartLean
