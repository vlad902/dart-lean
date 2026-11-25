module

public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingTheorems.T_166
public import DartLean.Slop.RingTheorems.T_100229

@[expose] public section

universe u

namespace DartLean

/-! # `T_101354` — distributive (L) ∧ continuous (R) ⟹ principally injective (R)

**Source.**  No published source is known.  Puninski–Wisbauer–Yousif, *On p-injective rings*,
Glasgow Math. J. 37 (1995), Lemma 1.1(3), is the local case.

**Proof** (mirrored: `S := Rᵐᵒᵖ` is left continuous, and its *right* ideals form a distributive
lattice; we show `l(a) ⊆ l(b) ⟹ b ∈ aS`, `P_95_iff`).

* Right distributivity of `S` gives Stephenson's criterion (`criterion`): for all `a, b` there is
  `s` with `b s ∈ aS` and `a (1 - s) ∈ bS` (apply distributivity to `aS ∩ (bS + (a - b)S)`).
  Distributivity also makes every idempotent central (`T_166`).
* Utumi (`isSemiregularRing_of_isCSRing_of_isC2`, `isEssential_leftAnnihilator_of_mem_jacobson_of_p92`):
  for every `y` there is an idempotent `g = w y` with `y (1 - g)` having essential left
  annihilator; and `1 - z` is a unit when `l(z)` is essential (C2).
* For a central idempotent `g = w t` also `t w g = g` (`mul_mul_eq_of_central`, via Dedekind
  finiteness of Abelian rings).

Let `l(a) ⊆ l(b)`, `b s = a x`, `a t = b y` (`t = 1 - s`).  Take `g = w t`, `h = w' y` as above.
1. `z = t (1 - g)` has essential `l(z)`, `1 - z` is a unit and `(1 - g)(1 - z) = s (1 - g)`, so
   `b (1 - g) = a x (1 - g) (1 - z)⁻¹`.
2. `b h = b y w' h = a t w' h`.
3. `k = g (1 - h)`: `a k = a t w g (1 - h) = b d'` with `d' = y (1 - h) w g`, `l(d')` essential.
   If `b k ≠ 0`, some `r b k ≠ 0` has `r b k d' = 0`; but `r b k d' = r a k = (r k) a`, so
   `r k ∈ l(a) ⊆ l(b)` and `r b k = 0`.  Hence `b k = 0`.
4. `b = b (1 - g) + b h g + b k ∈ aS`.

The dual rule (`T_101354_left`, left continuous ∧ right distributive ⟹ left P-injective) is the
same argument for `S := R`. -/

namespace DistribContPInj

open MulOpposite

variable {S : Type u} [Ring S]

/-- **Stephenson's criterion** for a left distributive ring: for all `a, b` there is `s` with
`s b ∈ R a` and `(1 - s) a ∈ R b`. -/
theorem criterion (h : P_104.left S) (a b : S) :
    ∃ s x y : S, s * b = x * a ∧ (1 - s) * a = y * b := by
  have hd : ∀ I J K : Ideal S, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := h
  have ha : a ∈ Ideal.span {a} ⊓ (Ideal.span {b} ⊔ Ideal.span {a - b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have hmem : b + (a - b) ∈ Ideal.span {b} ⊔ Ideal.span {a - b} :=
      Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)
    rwa [add_sub_cancel] at hmem
  rw [hd] at ha
  obtain ⟨p, ⟨hpa, hpb⟩, q, ⟨hqa, hqab⟩, hpq⟩ := Submodule.mem_sup.mp ha
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hqab
  obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton'.mp hqa
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hpb
  refine ⟨s, s - x', y - s, ?_, ?_⟩
  · rw [sub_mul, hx']; noncomm_ring
  · have : p = a - s * (a - b) := eq_sub_of_add_eq hpq
    rw [sub_mul y s b, hy, this]; noncomm_ring

/-- The criterion of `R`, read in `Rᵐᵒᵖ`. -/
theorem criterion_op {T : Type u} [Ring T]
    (h : ∀ a b : T, ∃ s x y : T, s * b = x * a ∧ (1 - s) * a = y * b) (a b : Tᵐᵒᵖ) :
    ∃ s x y : Tᵐᵒᵖ, b * s = a * x ∧ a * (1 - s) = b * y := by
  obtain ⟨s, x, y, h1, h2⟩ := h (unop a) (unop b)
  exact ⟨op s, op x, op y, unop_injective (by simpa using h1),
    unop_injective (by simpa using h2)⟩

/-- The criterion of `Rᵐᵒᵖ`, read in `R`. -/
theorem criterion_unop {T : Type u} [Ring T]
    (h : ∀ a b : Tᵐᵒᵖ, ∃ s x y : Tᵐᵒᵖ, s * b = x * a ∧ (1 - s) * a = y * b) (a b : T) :
    ∃ s x y : T, b * s = a * x ∧ a * (1 - s) = b * y := by
  obtain ⟨s, x, y, h1, h2⟩ := h (op a) (op b)
  exact ⟨unop s, unop x, unop y, op_injective (by simpa using h1),
    op_injective (by simpa using h2)⟩

variable (hab : ∀ e : S, IsIdempotentElem e → ∀ x : S, e * x = x * e)
include hab

/-- An Abelian ring is Dedekind-finite. -/
theorem mul_eq_one_symm {u v : S} (h : u * v = 1) : v * u = 1 := by
  have hid : IsIdempotentElem (v * u) := by
    change v * u * (v * u) = v * u
    rw [mul_assoc, ← mul_assoc u, h, one_mul]
  have h1 : u * (v * u) = u := by rw [← mul_assoc, h, one_mul]
  calc v * u = v * u * (u * v) := by rw [h, mul_one]
    _ = (v * u * u) * v := by simp only [mul_assoc]
    _ = (u * (v * u)) * v := by rw [hab _ hid u]
    _ = 1 := by rw [h1, h]

/-- In an Abelian ring, `w t = g` with `g` idempotent gives `t w g = g`. -/
theorem mul_mul_eq_of_central {g w t : S} (hg : IsIdempotentElem g) (hwt : w * t = g) :
    t * w * g = g := by
  have hc : ∀ x, g * x = x * g := hab g hg
  have hgg : g * g = g := hg.eq
  have h1g : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hgg, sub_self]
  have hg1 : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hgg, sub_self]
  have hc' : ∀ x, (1 - g) * x = x * (1 - g) := fun x => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have hvu : (w * g + (1 - g)) * (t * g + (1 - g)) = 1 := by
    have e1 : w * g * (t * g) = g := by
      rw [mul_assoc, ← mul_assoc g, hc t, mul_assoc, hgg, ← mul_assoc, hwt, hgg]
    have e2 : w * g * (1 - g) = 0 := by rw [mul_assoc, hg1, mul_zero]
    have e3 : (1 - g) * (t * g) = 0 := by rw [← mul_assoc, hc', mul_assoc, h1g, mul_zero]
    have e4 : (1 - g) * (1 - g) = 1 - g := hg.one_sub.eq
    rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]; abel
  have huv := mul_eq_one_symm hab hvu
  have hvg : (w * g + (1 - g)) * g = w * g := by
    rw [add_mul, mul_assoc, hgg, h1g, add_zero]
  have q1 : t * g * (w * g) = t * w * g := by
    rw [mul_assoc t g, ← mul_assoc g w g, hc w, mul_assoc w g g, hgg, ← mul_assoc]
  have q2 : (1 - g) * (w * g) = 0 := by rw [← mul_assoc, hc' w, mul_assoc, h1g, mul_zero]
  calc t * w * g = (t * g + (1 - g)) * (w * g) := by rw [add_mul, q1, q2, add_zero]
    _ = (t * g + (1 - g)) * (w * g + (1 - g)) * g := by rw [mul_assoc, hvg]
    _ = g := by rw [huv, one_mul]

omit hab in
/-- Elements with essential left annihilator: the C2 unit lemma, right-inverse form. -/
theorem exists_mul_eq_one (hC2 : IsC2Ring S) {z : S}
    (hz : IsEssential (leftAnnihilator {z})) : ∃ u : S, (1 - z) * u = 1 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_isEssential_of_isC2 hC2 hz
  exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv]⟩

/-- **Core (mirrored).**  A left continuous Abelian ring satisfying the right-hand Stephenson
criterion is left P-injective, elementwise. -/
theorem core (hD : ∀ a b : S, ∃ s x y : S, b * s = a * x ∧ a * (1 - s) = b * y)
    (h92 : P_92.left S) (a b : S) (hl : ∀ x : S, x * a = 0 → x * b = 0) :
    ∃ c : S, b = a * c := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff S).mp h92
  have hsr := isSemiregularRing_of_isCSRing_of_isC2 hcs hC2
  obtain ⟨s, x, y, h1, h2⟩ := hD a b
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - s := ⟨_, rfl⟩
  rw [← ht] at h2
  have hs' : 1 - t = s := by rw [ht, sub_sub_cancel]
  obtain ⟨g, hg, hgt, hgJ⟩ := hsr t
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hgt
  obtain ⟨h, hh, hhy, hhJ⟩ := hsr y
  obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton'.mp hhy
  have hgc : ∀ z, g * z = z * g := hab g hg
  have hhc : ∀ z, h * z = z * h := hab h hh
  have hgg : g * g = g := hg.eq
  have hhh : h * h = h := hh.eq
  have hgc' : ∀ z, (1 - g) * z = z * (1 - g) := fun z => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hgc]
  have hhc' : ∀ z, (1 - h) * z = z * (1 - h) := fun z => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hhc]
  -- step 1: `b (1 - g) ∈ aS`
  have hzess : IsEssential (leftAnnihilator {t * (1 - g)}) :=
    isEssential_leftAnnihilator_of_mem_jacobson_of_p92 h92 hgJ
  obtain ⟨u, hu⟩ := exists_mul_eq_one hC2 hzess
  have e1 : (1 - g) * (1 - t * (1 - g)) = s * (1 - g) := by
    have : (1 - g) * (t * (1 - g)) = t * (1 - g) := by
      rw [← mul_assoc, hgc', mul_assoc, hg.one_sub.eq]
    rw [mul_sub, mul_one, this, ← hs', sub_mul, one_mul]
  have p1 : b * (1 - g) = a * (x * (1 - g) * u) := by
    calc b * (1 - g) = b * ((1 - g) * ((1 - t * (1 - g)) * u)) := by rw [hu, mul_one]
      _ = b * s * (1 - g) * u := by rw [← mul_assoc (1 - g), e1]; simp only [mul_assoc]
      _ = a * (x * (1 - g) * u) := by rw [h1]; simp only [mul_assoc]
  -- step 2: `b h ∈ aS`
  have hyw : y * w' * h = h := mul_mul_eq_of_central hab hh hw'
  have p2 : b * h = a * (t * w' * h) := by
    calc b * h = b * (y * w' * h) := by rw [hyw]
      _ = b * y * w' * h := by simp only [mul_assoc]
      _ = a * (t * w' * h) := by rw [← h2]; simp only [mul_assoc]
  -- step 3: `b k = 0` for `k = g (1 - h)`
  have htw : t * w * g = g := mul_mul_eq_of_central hab hg hw
  set k := g * (1 - h) with hk
  have hk2 : IsIdempotentElem k := by
    change g * (1 - h) * (g * (1 - h)) = g * (1 - h)
    rw [mul_assoc, ← mul_assoc (1 - h), ← hgc, mul_assoc, hh.one_sub.eq, ← mul_assoc, hgg]
  have hkc : ∀ z, k * z = z * k := hab k hk2
  set d' := y * (1 - h) * (w * g) with hd'
  have hdess : IsEssential (leftAnnihilator {d'}) :=
    isEssential_leftAnnihilator_mul_right
      (isEssential_leftAnnihilator_of_mem_jacobson_of_p92 h92 hhJ) _
  have hak : a * k = b * d' := by
    calc a * k = a * (t * w * g) * (1 - h) := by rw [htw, hk, mul_assoc]
      _ = a * t * (w * g * (1 - h)) := by simp only [mul_assoc]
      _ = b * y * ((1 - h) * (w * g)) := by rw [h2, hhc' (w * g)]
      _ = b * d' := by rw [hd']; simp only [mul_assoc]
  have hak' : a * k = b * k * d' := by
    calc a * k = a * k * k := by rw [mul_assoc, hk2.eq]
      _ = b * (d' * k) := by rw [hak, mul_assoc]
      _ = b * k * d' := by rw [← hkc d']; simp only [hk, mul_assoc]
  have p3 : b * k = 0 := by
    by_contra hbk
    have hspan : (Ideal.span {b * k} : Ideal S) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hdess _ hspan)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
    have hz1' : r * (b * k) * d' = 0 := mem_leftAnnihilator_singleton.mp hz1
    have hrk : r * k * a = 0 := by
      calc r * k * a = r * (a * k) := by rw [mul_assoc, hkc]
        _ = 0 := by rw [hak', ← hz1']; simp only [mul_assoc]
    apply hz0
    calc r * (b * k) = r * k * b := by rw [mul_assoc, hkc]
      _ = 0 := hl _ hrk
  -- step 4: assemble
  refine ⟨x * (1 - g) * u + t * w' * h * g, ?_⟩
  have hbg : b * g = a * (t * w' * h * g) := by
    calc b * g = b * h * g + b * k := by
          rw [hk, mul_sub, mul_one, mul_sub, mul_assoc b h g, hhc g]; abel
      _ = a * (t * w' * h * g) := by rw [p3, add_zero, p2]; simp only [mul_assoc]
  calc b = b * (1 - g) + b * g := by rw [mul_sub, mul_one]; abel
    _ = _ := by rw [p1, hbg, mul_add]

end DistribContPInj

open DistribContPInj in
/-- Left-handed (dual) form: left continuous ∧ right distributive ⟹ left P-injective. -/
theorem T_101354_left (R : Type u) [Ring R] : P_104.right R ∧ P_92.left R → P_95.left R := by
  rintro ⟨h104, h92⟩
  have h40 : P_40 R := T_166 (Or.inr h104)
  refine (P_95_iff R).mpr fun a b hl => ?_
  exact core h40 (criterion_unop (criterion (S := Rᵐᵒᵖ) h104)) h92 a b hl

open DistribContPInj in
/-- **T_101354**: distributive (L) ∧ continuous (R) ⟹ principally injective (R) (side codes
`2 ∧ 3 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T_101354 (R : Type u) [Ring R] : P_104.left R ∧ P_92.right R → P_95.right R := by
  rintro ⟨h104, h92⟩
  have h40 : P_40 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P_40).mp (T_166 (Or.inl h104))
  refine (P_95_iff Rᵐᵒᵖ).mpr fun a b hl => ?_
  exact core h40 (criterion_op (criterion h104)) h92 a b hl

end DartLean
