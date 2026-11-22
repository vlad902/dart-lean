module

public import DartLean.Slop.RingTheorems.T_101051
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.Annihilators.ArmendarizAbelian
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_77.Def

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_101110` — semiperfect ∧ Armendariz ∧ right P-injective ⟹ left serial

Write `l(·)`, `r(·)` for left and right annihilators.  Right P-injectivity (`P_95.right`) says,
elementwise, that `r(a) ⊆ r(b)` forces `b ∈ R a` (`DartLean.exists_eq_mul_of_rightAnn_le`).

**Proof.**
1. *Linear Armendariz separation* (`ArmendarizDual.mul_eq_zero_of_linear`, from `T_101051`).  Let
   `v y = 0` and `u z = 0`.  Then (a) `u y = c v z` forces `u y = 0`, (b) `v z = c u y` forces
   `v z = 0`, and (c) `u y r = v z s` forces `u y r = 0`, i.e. `u y R ∩ v z R = 0`.
2. *LPI.*  If `a R ∩ b R = 0` then `(a + b) x = 0` forces `a x = 0`, so right P-injectivity gives
   `a = c (a + b)`, i.e. `(1 - c) a = c b`.
3. *Local corner.*  Let `e` be a central local idempotent and `u, v ∈ R e` with `u ∉ R v`,
   `v ∉ R u`.  Right P-injectivity gives `z ∈ r(u)` with `v z ≠ 0` and `y ∈ r(v)` with
   `u y ≠ 0`.  Put `a = u y`, `b = v z` (both in `R e`); step 1(c) gives `a R ∩ b R = 0`, step 2
   gives `c`.  In the local corner `e R e`, either `e c` is invertible, so `b ∈ R a` and step 1(b)
   gives `b = 0`, or `e - e c` is invertible, so `a ∈ R b` and step 1(a) gives `a = 0`.  Either
   way a contradiction: the principal left ideals inside `R e` form a chain, hence so do all left
   ideals inside `R e` (`ArmendarizPInj.le_total`).
4. Semiperfect gives `1 = e₁ + ⋯ + eₙ` with orthogonal local idempotents; Armendariz rings are
   Abelian (`P155.commute_of_P_155`), so the `eᵢ` are central, and `R = ⨁ R eᵢ` is left serial.

The argument stays inside `R` and never forms the factor rings `eᵢ R`.

**Citation.**  None: own proof; not stated in the literature on Armendariz P-injective rings.
-/

namespace ArmendarizPInj

variable {R : Type u} [Ring R]

/-- **Local-corner lemma.**  In an Armendariz, right P-injective ring, let `e` be a central local
idempotent.  For `u, v ∈ R e`, either `u ∈ R v` or `v ∈ R u`. -/
theorem mem_span_or_mem_span (h155 : P_155 R) (hp : P_95.right R) {e : R}
    (he : IsLocalIdempotent e) (hcen : ∀ r : R, e * r = r * e) {u v : R} (hu : u * e = u)
    (hv : v * e = v) : u ∈ Ideal.span {v} ∨ v ∈ Ideal.span {u} := by
  by_contra hcon
  push Not at hcon
  obtain ⟨huv, hvu⟩ := hcon
  have hmemspan : ∀ {x w : R}, x ∉ Ideal.span {w} → ∃ t : R, w * t = 0 ∧ x * t ≠ 0 := by
    intro x w hx
    by_contra hall
    push Not at hall
    obtain ⟨c, hc⟩ := DartLean.exists_eq_mul_of_rightAnn_le hp hall
    exact hx (Ideal.mem_span_singleton'.mpr ⟨c, hc.symm⟩)
  obtain ⟨z, huz, hvz⟩ := hmemspan hvu
  obtain ⟨y, hvy, huy⟩ := hmemspan huv
  set a := u * y with ha
  set b := v * z with hb
  have hidem := he.isIdempotentElem
  -- step 1(a), 1(b): `a ∈ R b ⟹ a = 0`, `b ∈ R a ⟹ b = 0`
  have hA : ∀ c : R, a = c * b → a = 0 := fun c hc => by
    refine ArmendarizDual.mul_eq_zero_of_linear h155 (p := u) (q := c * v) (u := -z) (v := y)
      (by rw [mul_neg, huz, neg_zero]) (by rw [mul_assoc, hvy, mul_zero]) ?_
    rw [mul_neg, ← sub_eq_add_neg, mul_assoc, ← hb, ← ha, hc, sub_self]
  have hB : ∀ c : R, b = c * a → b = 0 := fun c hc => by
    refine ArmendarizDual.mul_eq_zero_of_linear h155 (p := v) (q := c * u) (u := -y) (v := z)
      (by rw [mul_neg, hvy, neg_zero]) (by rw [mul_assoc, huz, mul_zero]) ?_
    rw [mul_neg, ← sub_eq_add_neg, mul_assoc, ← hb, ← ha, hc, sub_self]
  -- step 1(c): `a R ∩ b R = 0`
  have hC : ∀ r s : R, a * r = b * s → a * r = 0 := fun r s hrs => by
    have := ArmendarizDual.mul_eq_zero_of_linear h155 (p := u) (q := v) (u := -(z * s))
      (v := y * r) (by rw [mul_neg, ← mul_assoc, huz, zero_mul, neg_zero])
      (by rw [← mul_assoc, hvy, zero_mul]) (by
        rw [mul_neg, ← mul_assoc, ← mul_assoc, ← ha, ← hb, hrs, add_neg_cancel])
    rwa [← mul_assoc] at this
  -- step 2: `a = c (a + b)`
  obtain ⟨c, hc⟩ := DartLean.exists_eq_mul_of_rightAnn_le hp (a := a + b) (b := a) fun x hx => by
    refine hC x (-x) ?_
    rw [add_mul] at hx
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left hx
  have hcb : c * b = a - c * a := by
    have h' := hc
    rw [mul_add] at h'
    rw [eq_sub_iff_add_eq, add_comm]
    exact h'.symm
  -- `a, b ∈ R e`
  have hae : e * a = a := by rw [hcen, ha, mul_assoc, ← hcen y, ← mul_assoc, hu]
  have hbe : e * b = b := by rw [hcen, hb, mul_assoc, ← hcen z, ← mul_assoc, hv]
  set d := e * c with hd
  have hed : e * d = d := by rw [hd, ← mul_assoc, hidem.eq]
  have hde : d * e = d := by rw [hd, mul_assoc, ← hcen c, ← mul_assoc, hidem.eq]
  have hdb : d * b = c * b := by rw [hd, hcen, mul_assoc, hbe]
  have hda : d * a = c * a := by rw [hd, hcen, mul_assoc, hae]
  rcases he.mem_jacobson_or_isUnit d hed hde with hJ | ⟨β, -, -, -, hβ⟩
  · obtain ⟨β, -, -, -, hβ⟩ := exists_corner_inv_sub_of_mem_jacobson hidem hed hde hJ
    refine huy (hA (β * c) ?_)
    calc a = e * a := hae.symm
      _ = β * (e - d) * a := by rw [hβ]
      _ = β * (e * a - d * a) := by rw [mul_assoc, sub_mul]
      _ = β * c * b := by rw [hae, hda, mul_assoc, hcb]
  · refine hvz (hB (β * (1 - c)) ?_)
    calc b = e * b := hbe.symm
      _ = β * d * b := by rw [hβ]
      _ = β * (1 - c) * a := by rw [mul_assoc, hdb, hcb, mul_assoc, sub_mul, one_mul]

/-- In an Armendariz, right P-injective ring, the left ideals inside `R e`, for a central local
idempotent `e`, form a chain. -/
theorem le_total (h155 : P_155 R) (hp : P_95.right R) {e : R} (he : IsLocalIdempotent e)
    (hcen : ∀ r : R, e * r = r * e) {N N' : Ideal R} (hN : N ≤ Ideal.span {e})
    (hN' : N' ≤ Ideal.span {e}) : N ≤ N' ∨ N' ≤ N := by
  have hmem : ∀ x : R, x ∈ Ideal.span {e} ↔ x * e = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem
  by_cases hle : N ≤ N'
  · exact Or.inl hle
  right
  obtain ⟨j, hjN, hjN'⟩ := Set.not_subset.mp hle
  intro k hk
  rcases mem_span_or_mem_span h155 hp he hcen ((hmem j).mp (hN hjN)) ((hmem k).mp (hN' hk))
    with h | h
  · exact absurd ((Ideal.span_singleton_le_iff_mem N').mpr hk h) hjN'
  · exact (Ideal.span_singleton_le_iff_mem N).mpr hjN h

/-- **Semiperfect ∧ Armendariz ∧ right P-injective ⟹ left serial.** -/
theorem P_77_left (h25 : P_25 R) (h155 : P_155 R) (hp : P_95.right R) : P_77.left R := by
  obtain ⟨n, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  exact PIRSerial.P_77_left_of_completeOrthogonalIdempotents hc fun i N N' hN hN' =>
    le_total h155 hp (hloc i) (fun r => P155.commute_of_P_155 h155 (hloc i).isIdempotentElem r)
      hN hN'

end ArmendarizPInj

variable {R : Type u} [Ring R]

/-- **T_101110**: semiperfect ∧ Armendariz ∧ right P-injective ⟹ left serial. -/
@[dart_ring_theorem]
theorem T_101110 : P_25 R ∧ P_155 R ∧ P_95.right R → P_77.left R :=
  fun ⟨h25, h155, hp⟩ => ArmendarizPInj.P_77_left h25 h155 hp

/-- Mirror of `T_101110`: semiperfect ∧ Armendariz ∧ left P-injective ⟹ right serial. -/
theorem T_101110_right : P_25 R ∧ P_155 R ∧ P_95.left R → P_77.right R :=
  fun ⟨h25, h155, hp⟩ => T_101110 (R := Rᵐᵒᵖ)
    ⟨P_25.symmetric h25, P_155.symmetric h155, (RingProperty.left_iff_right_op R).mp hp⟩

end DartLean
