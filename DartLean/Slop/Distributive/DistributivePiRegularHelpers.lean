module

public import DartLean.RingProperties.P_36.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.Socle.AbelianSemiArtinianMax

@[expose] public section

universe u

namespace DartLean

/-! # π-regular left distributive rings: Pierce stalks are left chain rings with nil radical

Engine of `T_101011` (π-regular ∧ left distributive ⟹ symmetric) and `T_101012` (π-regular ∧
left distributive ⟹ right P-injective).

## The local case (`DistribPiReg.ChainNil`)

`ChainNil S`: every element of `S` is a unit or nilpotent, and principal left ideals are
comparable (`x ∈ S y` or `y ∈ S x`).  A left chain ring with nil Jacobson radical is `ChainNil`
(`ChainNil.of_P_76_left_of_P_22`).  In a `ChainNil` ring:

* (**U2**) `x r ∈ S x` (`ChainNil.exists_mul_eq`), and `a w = w' a` with `w'` a unit when `w` is a
  unit and `a ≠ 0` (`ChainNil.exists_unit_mul_eq`).
* (**H**, Hölder) if `x y ≠ 0 ≠ y x` then `x y = w y x` with `w` a unit
  (`ChainNil.exists_unit_of_ne_zero`).  If `x y = c y x` with `c` nilpotent: either `c ∈ S e²` for
  a nilpotent `e`, and then `x` and `y` sit between consecutive powers of `e`
  (`e^{m+1} = p x`, `e^{n+1} = q y`, `p, q` nilpotent) which squeezes `x y ∈ S e^{m+n+2} ⊆ N · x y`,
  so `x y = 0`; or every nilpotent lies in `S c`, every nonzero element is a unit times a power
  of `c`, and `x y`, `y x` are unit multiples of the same power of `c`, so `(w - c) y x = 0`.
* (**Rev**) `x y = 0 ⟹ y x = 0` (`ChainNil.mul_eq_zero_swap`): if `x s = 0 ≠ s x` then `s = r x`
  with `x r = 0 ≠ r x` (by H), so `y ∈ S x^k` for every `k`.
* Hence `S` is symmetric (`ChainNil.P_36`) and satisfies `l(r(a)) = S a`
  (`ChainNil.exists_eq_mul`): if `r(a) ⊆ r(b)` and `b ∉ S a` then `a = c b` with `c` nilpotent,
  and `y = c^k` with `k` maximal such that `c^k b ≠ 0` lies in `r(a) ∖ r(b)`.

These are the local statements "left chain ∧ nil `J` ⟹ symmetric / right P-injective"
(`P_36_of_P_76_left_of_P_22`, `P_95_right_of_P_76_left_of_P_22`).

## Pierce stalks

`R` left distributive is Abelian (`P_40_of_distrib`).  For a maximal ideal `𝔪` of the centre the
stalk is `R ⧸ AbelianSAMax.pierceIdeal 𝔪`.  If `R` is π-regular, `a^n y a^n = a^n` makes
`e = a^n y = y a^n` a central idempotent; on the stalk `e ↦ 1` (`a` a unit) or `e ↦ 0` (`a`
nilpotent).  Left distributivity passes to the stalk, and Stephenson's criterion
(`exists_mul_mem_span_of_distrib`) with "unit or nilpotent" makes principal left ideals
comparable: every stalk is `ChainNil` (`chainNil_stalk`).  Facts are patched from the stalks by
compactness of the Boolean spectrum (`patch`: a join-closed family of central idempotents that
meets the complement of every maximal ideal contains `1`).
-/

namespace DistribPiReg

/-- In a left chain ring every `t ∉ J(R)` has a left inverse (`span {t}` and a maximal left ideal
avoiding `t` are comparable). -/
theorem exists_mul_eq_one_of_P_76_left {R : Type u} [Ring R] (h76 : P_76.left R) {t : R}
    (ht : t ∉ Ring.jacobson R) : ∃ s : R, s * t = 1 := by
  have hspan : Ideal.span {t} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf] at ht
    push Not at ht
    obtain ⟨M', hM', htM'⟩ := ht
    have hM'' : Ideal.IsMaximal (M' : Ideal R) := ⟨hM'⟩
    have htM : t ∈ M := hle (Ideal.mem_span_singleton_self t)
    rcases h76 M M' with h | h
    · exact htM' (hM.eq_of_le hM''.ne_top h ▸ htM)
    · exact htM' ((hM''.eq_of_le hM.ne_top h).symm ▸ htM)
  exact Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp hspan)

section Generic

variable {S : Type u} [Ring S]

theorem one_eq_zero_of_isUnit_of_isNilpotent {x : S} (hu : IsUnit x) (hn : IsNilpotent x) :
    (1 : S) = 0 := by
  obtain ⟨n, hn⟩ := hn
  have h : IsUnit (x ^ n) := hu.pow n
  rw [hn] at h
  exact (isUnit_zero_iff.mp h).symm

theorem isNilpotent_of_one_eq_zero (h : (1 : S) = 0) (z : S) : IsNilpotent z :=
  ⟨1, by rw [pow_one, ← mul_one z, h, mul_zero]⟩

theorem one_eq_zero_of_mul_eq_one_left {t x : S} (htx : t * x = 1) (hn : IsNilpotent x) :
    (1 : S) = 0 := by
  obtain ⟨n, hn⟩ := hn
  have key : ∀ k : ℕ, t ^ k * x ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc t, htx, one_mul, ih]
  rw [← key n, hn, mul_zero]

theorem one_eq_zero_of_mul_eq_one_right {t x : S} (hxt : x * t = 1) (hn : IsNilpotent x) :
    (1 : S) = 0 := by
  obtain ⟨n, hn⟩ := hn
  have key : ∀ k : ℕ, x ^ k * t ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc x, hxt, one_mul, ih]
  rw [← key n, hn, zero_mul]

/-- `z = j z` with `j` nilpotent forces `z = 0`. -/
theorem eq_zero_of_eq_mul {j z : S} (hj : IsNilpotent j) (h : z = j * z) : z = 0 := by
  obtain ⟨n, hn⟩ := hj
  have key : ∀ k : ℕ, z = j ^ k * z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, ← h, ← ih]
  rw [key n, hn, zero_mul]

/-- `x = s x r` with `s` nilpotent forces `x = 0`. -/
theorem eq_zero_of_eq_mul_mul {s x r : S} (hs : IsNilpotent s) (h : x = s * x * r) : x = 0 := by
  obtain ⟨n, hn⟩ := hs
  have key : ∀ k : ℕ, x = s ^ k * x * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x = s ^ k * x * r ^ k := ih
        _ = s ^ k * (s * x * r) * r ^ k := by rw [← h]
        _ = s ^ (k + 1) * x * r ^ (k + 1) := by rw [pow_succ, pow_succ']; noncomm_ring
  rw [key n, hn, zero_mul, zero_mul]

end Generic

/-- A "stalk-like" ring: every element is a unit or nilpotent, and principal left ideals are
comparable. -/
structure ChainNil (S : Type u) [Ring S] : Prop where
  unit_or_nil : ∀ x : S, IsUnit x ∨ IsNilpotent x
  chain : ∀ x y : S, (∃ r, x = r * y) ∨ (∃ r, y = r * x)

namespace ChainNil

variable {S : Type u} [Ring S] (H : ChainNil S)
include H

theorem isUnit_of_not_isNilpotent {x : S} (hx : ¬ IsNilpotent x) : IsUnit x :=
  (H.unit_or_nil x).resolve_right hx

theorem nil_mul_left {x : S} (hx : IsNilpotent x) (r : S) : IsNilpotent (r * x) := by
  rcases H.unit_or_nil (r * x) with hu | hn
  · obtain ⟨t, ht⟩ : ∃ t, t * (r * x) = 1 := ⟨↑hu.unit⁻¹, hu.val_inv_mul⟩
    exact isNilpotent_of_one_eq_zero
      (one_eq_zero_of_mul_eq_one_left (t := t * r) (by rw [mul_assoc, ht]) hx) _
  · exact hn

theorem nil_mul_right {x : S} (hx : IsNilpotent x) (r : S) : IsNilpotent (x * r) := by
  rcases H.unit_or_nil (x * r) with hu | hn
  · obtain ⟨t, ht⟩ : ∃ t, (x * r) * t = 1 := ⟨↑hu.unit⁻¹, hu.mul_val_inv⟩
    exact isNilpotent_of_one_eq_zero
      (one_eq_zero_of_mul_eq_one_right (t := r * t) (by rw [← mul_assoc, ht]) hx) _
  · exact hn

theorem nil_add {a b : S} (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a + b) := by
  rcases H.unit_or_nil (a + b) with hu | hn
  · set w := hu.unit
    have hw : (↑w⁻¹ : S) * (a + b) = 1 := hu.val_inv_mul
    have h1 : IsUnit (1 - (↑w⁻¹ : S) * a) := (H.nil_mul_left ha _).isUnit_one_sub
    have h2 : 1 - (↑w⁻¹ : S) * a = ↑w⁻¹ * b := by rw [← hw, mul_add, add_sub_cancel_left]
    rw [h2] at h1
    exact isNilpotent_of_one_eq_zero
      (one_eq_zero_of_isUnit_of_isNilpotent h1 (H.nil_mul_left hb _)) _
  · exact hn

theorem isUnit_sub {w c : S} (hw : IsUnit w) (hc : IsNilpotent c) : IsUnit (w - c) := by
  have h : w - c = w * (1 - ↑hw.unit⁻¹ * c) := by
    rw [mul_sub, mul_one, ← mul_assoc, hw.mul_val_inv, one_mul]
  rw [h]
  exact hw.mul (H.nil_mul_left hc _).isUnit_one_sub

/-- (**U2**) `x r ∈ S x`. -/
theorem exists_mul_eq (x r : S) : ∃ s, x * r = s * x := by
  rcases H.chain (x * r) x with h | ⟨s, hs⟩
  · exact h
  · by_cases hsn : IsNilpotent s
    · have hx : x = 0 := eq_zero_of_eq_mul_mul hsn (by rw [mul_assoc]; exact hs)
      exact ⟨0, by rw [hx, zero_mul, zero_mul]⟩
    · have hu := H.isUnit_of_not_isNilpotent hsn
      refine ⟨↑hu.unit⁻¹, ?_⟩
      conv_rhs => rw [hs]
      rw [← mul_assoc, hu.val_inv_mul, one_mul]

/-- `S a · S b ⊆ S (a b)`. -/
theorem mul_mem_of {z w a b : S} (hz : ∃ s, z = s * a) (hw : ∃ t, w = t * b) :
    ∃ q, z * w = q * (a * b) := by
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨t, rfl⟩ := hw
  obtain ⟨t', ht'⟩ := H.exists_mul_eq a t
  exact ⟨s * t', by rw [mul_assoc, ← mul_assoc a, ht']; noncomm_ring⟩

/-- (**U2**, units) `a w = w' a` with `w'` a unit. -/
theorem exists_unit_mul_eq {a w : S} (ha : a ≠ 0) (hw : IsUnit w) :
    ∃ w', IsUnit w' ∧ a * w = w' * a := by
  obtain ⟨w', hw'⟩ := H.exists_mul_eq a w
  by_cases hn : IsNilpotent w'
  · exfalso
    obtain ⟨v, hv⟩ := H.exists_mul_eq a (↑hw.unit⁻¹)
    apply ha
    refine eq_zero_of_eq_mul (H.nil_mul_right hn v) ?_
    calc a = a * w * ↑hw.unit⁻¹ := by rw [mul_assoc, hw.mul_val_inv, mul_one]
      _ = w' * (a * ↑hw.unit⁻¹) := by rw [hw', mul_assoc]
      _ = w' * v * a := by rw [hv, mul_assoc]
  · exact ⟨w', H.isUnit_of_not_isNilpotent hn, hw'⟩

/-- `x ∉ S z` gives `z = p x` with `p` nilpotent. -/
theorem exists_nil_mul {x z : S} (hn : ¬ ∃ s, x = s * z) : ∃ p, IsNilpotent p ∧ z = p * x := by
  rcases H.chain z x with ⟨p, hp⟩ | h
  · refine ⟨p, ?_, hp⟩
    by_contra hpn
    have hu := H.isUnit_of_not_isNilpotent hpn
    exact hn ⟨↑hu.unit⁻¹, by rw [hp, ← mul_assoc, hu.val_inv_mul, one_mul]⟩
  · exact absurd h hn

omit H in
/-- The `e`-adic depth of a nonzero element. -/
theorem exists_depth {e x : S} (he : IsNilpotent e) (hx : x ≠ 0) :
    ∃ m, (∃ s, x = s * e ^ m) ∧ ¬ ∃ s, x = s * e ^ (m + 1) := by
  classical
  obtain ⟨N, hN⟩ := he
  have hex : ∃ k, ¬ ∃ s, x = s * e ^ (k + 1) := ⟨N, by
    rintro ⟨s, hs⟩
    rw [pow_succ, hN, zero_mul, mul_zero] at hs
    exact hx hs⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hs
  · rw [h0]; exact ⟨x, by rw [pow_zero, mul_one]⟩
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨_, hs⟩
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at this
    rw [hk]; exact this

/-- The core of Lemma **H**: `x y = c y x` with `x y ≠ 0 ≠ y x` forces `c` to be a unit. -/
theorem isUnit_of_mul_eq {x y c : S} (hxy : x * y ≠ 0) (hyx : y * x ≠ 0)
    (hc : x * y = c * (y * x)) : IsUnit c := by
  by_contra hcu
  have hcn : IsNilpotent c := (H.unit_or_nil c).resolve_left hcu
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hxy
  by_cases hA : ∃ e r : S, IsNilpotent e ∧ c = r * (e * e)
  · -- Hölder squeeze
    obtain ⟨e, r, hen, hcr⟩ := hA
    obtain ⟨m, hxm, hxm1⟩ := exists_depth hen hx0
    obtain ⟨n, hyn, hyn1⟩ := exists_depth hen hy0
    obtain ⟨p, hpn, hp⟩ := H.exists_nil_mul hxm1
    obtain ⟨q, hqn, hq⟩ := H.exists_nil_mul hyn1
    -- upper bound
    have hyx' : ∃ s, y * x = s * (e ^ n * e ^ m) := H.mul_mem_of hyn hxm
    obtain ⟨g, hg⟩ := H.mul_mem_of ⟨r, hcr⟩ hyx'
    have hpow : e * e * (e ^ n * e ^ m) = e ^ (m + 1) * e ^ (n + 1) := by
      rw [← sq, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [← hc, hpow, hp, hq] at hg
    -- lower bound
    obtain ⟨q', hq'⟩ := H.exists_mul_eq x q
    have hg' : x * y = (g * p * q') * (x * y) := by
      conv_lhs => rw [hg]
      calc g * (p * x * (q * y)) = g * p * (x * q) * y := by noncomm_ring
        _ = g * p * q' * (x * y) := by rw [hq']; noncomm_ring
    exact hxy (eq_zero_of_eq_mul (H.nil_mul_right (H.nil_mul_left hpn g) q') hg')
  · -- discrete case: every nilpotent lies in `S c`
    push Not at hA
    have hJ : ∀ w : S, IsNilpotent w → ∃ s, w = s * c := by
      intro w hw
      rcases H.chain w c with h | ⟨t, ht⟩
      · exact h
      · by_cases htn : IsNilpotent t
        · exfalso
          rcases H.chain t w with ⟨α, hα⟩ | ⟨β, hβ⟩
          · exact hA w α hw (by rw [ht, hα, mul_assoc])
          · obtain ⟨β', hβ'⟩ := H.exists_mul_eq t β
            exact hA t β' htn (by rw [ht, hβ, ← mul_assoc, hβ', mul_assoc])
        · have hu := H.isUnit_of_not_isNilpotent htn
          exact ⟨↑hu.unit⁻¹, by rw [ht, ← mul_assoc, hu.val_inv_mul, one_mul]⟩
    have hform : ∀ z : S, z ≠ 0 → ∃ (m : ℕ) (u : S), IsUnit u ∧ z = u * c ^ m := by
      intro z hz
      obtain ⟨m, ⟨α, hα⟩, hm1⟩ := exists_depth hcn hz
      refine ⟨m, α, ?_, hα⟩
      by_contra hαu
      obtain ⟨s, hs⟩ := hJ α ((H.unit_or_nil α).resolve_left hαu)
      exact hm1 ⟨s, by rw [hα, hs, mul_assoc, ← pow_succ']⟩
    obtain ⟨i, u, hu, hxu⟩ := hform x hx0
    obtain ⟨j, v, hv, hyv⟩ := hform y hy0
    have hci : c ^ i ≠ 0 := by rintro h; rw [h, mul_zero] at hxu; exact hx0 hxu
    have hcj : c ^ j ≠ 0 := by rintro h; rw [h, mul_zero] at hyv; exact hy0 hyv
    obtain ⟨v', hv', hv'e⟩ := H.exists_unit_mul_eq hci hv
    obtain ⟨u', hu', hu'e⟩ := H.exists_unit_mul_eq hcj hu
    have hxy' : x * y = (u * v') * c ^ (i + j) := by
      rw [hxu, hyv, pow_add]
      calc u * c ^ i * (v * c ^ j) = u * (c ^ i * v) * c ^ j := by noncomm_ring
        _ = u * v' * (c ^ i * c ^ j) := by rw [hv'e]; noncomm_ring
    have hyx' : y * x = (v * u') * c ^ (i + j) := by
      rw [hxu, hyv, add_comm, pow_add]
      calc v * c ^ j * (u * c ^ i) = v * (c ^ j * u) * c ^ i := by noncomm_ring
        _ = v * u' * (c ^ j * c ^ i) := by rw [hu'e]; noncomm_ring
    have hV : IsUnit (v * u') := hv.mul hu'
    have hW : x * y = (u * v' * ↑hV.unit⁻¹) * (y * x) := by
      rw [hyx', hxy', ← mul_assoc, mul_assoc (u * v'), hV.val_inv_mul, mul_one]
    have hWu : IsUnit (u * v' * ↑hV.unit⁻¹) := (hu.mul hv').mul hV.unit⁻¹.isUnit
    have h0 : (u * v' * ↑hV.unit⁻¹ - c) * (y * x) = 0 := by
      rw [sub_mul, ← hW, ← hc, sub_self]
    have hsub := H.isUnit_sub hWu hcn
    exact hyx (by
      rw [← one_mul (y * x), ← hsub.val_inv_mul, mul_assoc, h0, mul_zero])

/-- (**H**) `x y ≠ 0 ≠ y x` gives `x y = w y x` with `w` a unit. -/
theorem exists_unit_of_ne_zero {x y : S} (hxy : x * y ≠ 0) (hyx : y * x ≠ 0) :
    ∃ w, IsUnit w ∧ x * y = w * (y * x) := by
  rcases H.chain (x * y) (y * x) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨c, H.isUnit_of_mul_eq hxy hyx hc, hc⟩
  · have hu := H.isUnit_of_mul_eq hyx hxy hc
    exact ⟨↑hu.unit⁻¹, hu.unit⁻¹.isUnit, by rw [hc, ← mul_assoc, hu.val_inv_mul, one_mul]⟩

/-- (**Rev**) A `ChainNil` ring is reversible. -/
theorem mul_eq_zero_swap {x y : S} (h : x * y = 0) : y * x = 0 := by
  by_contra hyx
  rcases H.unit_or_nil x with hxu | ⟨N, hN⟩
  · apply hyx
    have : y = 0 := by rw [← one_mul y, ← hxu.val_inv_mul, mul_assoc, h, mul_zero]
    rw [this, zero_mul]
  have key : ∀ k : ℕ, ∀ s : S, x * s = 0 → s * x ≠ 0 → ∃ t, s = t * x ^ k := by
    intro k
    induction k with
    | zero => exact fun s _ _ => ⟨s, by rw [pow_zero, mul_one]⟩
    | succ k ih =>
      intro s hxs hsx
      have hx0 : x ≠ 0 := by rintro rfl; simp at hsx
      have hs0 : s ≠ 0 := by rintro rfl; simp at hsx
      rcases H.chain x s with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso
        have hsr : s * r ≠ 0 := by
          intro h0; apply hsx; rw [hr, ← mul_assoc, h0, zero_mul]
        obtain ⟨w, -, hw⟩ := H.exists_unit_of_ne_zero hsr (by rwa [← hr])
        apply hsx
        rw [hr, ← mul_assoc, hw, ← hr, mul_assoc, hxs, mul_zero]
      · by_cases hxr : x * r = 0
        · obtain ⟨t, ht⟩ := ih r hxr (by rwa [← hr])
          exact ⟨t, by rw [hr, ht, mul_assoc, ← pow_succ]⟩
        · exfalso
          obtain ⟨w, hw, hwe⟩ := H.exists_unit_of_ne_zero hxr (by rwa [← hr])
          rw [← hr] at hwe
          have h1 : w * (s * x) = 0 := by
            rw [← mul_assoc, ← hwe, mul_assoc, ← hr, hxs]
          apply hsx
          rw [← one_mul (s * x), ← hw.val_inv_mul, mul_assoc, h1, mul_zero]
  obtain ⟨t, ht⟩ := key N y h hyx
  apply hyx
  rw [ht, hN, mul_zero, zero_mul]

/-- `x y = w y x` with `w` a unit, for all `x, y`. -/
theorem exists_unit_mul_comm (x y : S) : ∃ w, IsUnit w ∧ x * y = w * (y * x) := by
  by_cases hxy : x * y = 0
  · exact ⟨1, isUnit_one, by rw [hxy, H.mul_eq_zero_swap hxy, mul_zero]⟩
  · exact H.exists_unit_of_ne_zero hxy fun h => hxy (H.mul_eq_zero_swap h)

/-- A `ChainNil` ring is symmetric. -/
theorem P_36 : P_36 S := by
  intro a b c habc
  obtain ⟨w, hw, hbc⟩ := H.exists_unit_mul_comm b c
  by_cases ha : a = 0
  · rw [ha, zero_mul, zero_mul]
  obtain ⟨w', hw', haw⟩ := H.exists_unit_mul_eq ha hw
  have h1 : w' * (a * c * b) = 0 := by
    calc w' * (a * c * b) = (w' * a) * (c * b) := by noncomm_ring
      _ = a * (b * c) := by rw [← haw, hbc]; noncomm_ring
      _ = 0 := by rw [← mul_assoc, habc]
  rw [← one_mul (a * c * b), ← hw'.val_inv_mul, mul_assoc, h1, mul_zero]

/-- A `ChainNil` ring satisfies `l(r(a)) = S a`. -/
theorem exists_eq_mul {a b : S} (hab : ∀ z : S, a * z = 0 → b * z = 0) : ∃ r, b = r * a := by
  classical
  by_contra hn
  have hb0 : b ≠ 0 := fun h => hn ⟨0, by rw [h, zero_mul]⟩
  obtain ⟨c, hcn, hc⟩ := H.exists_nil_mul hn
  obtain ⟨N, hN⟩ := hcn
  have hex : ∃ k, c ^ (k + 1) * b = 0 := ⟨N, by rw [pow_succ, hN, zero_mul, zero_mul]⟩
  set K := Nat.find hex
  have hK : c ^ (K + 1) * b = 0 := Nat.find_spec hex
  have hK0 : c ^ K * b ≠ 0 := by
    rcases Nat.eq_zero_or_eq_succ_pred K with h0 | hs
    · rw [h0, pow_zero, one_mul]; exact hb0
    · obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨_, hs⟩
      have := Nat.find_min hex (show k < K by omega)
      rw [hk]; exact this
  obtain ⟨w, hw, hbw⟩ := H.exists_unit_mul_comm b (c ^ K)
  obtain ⟨t, ht⟩ := H.exists_mul_eq c w
  have hay : a * c ^ K = 0 := by
    rw [hc, mul_assoc, hbw, ← mul_assoc, ht, mul_assoc, ← mul_assoc c, ← pow_succ', hK,
      mul_zero]
  apply hK0
  have := hab _ hay
  rw [hbw] at this
  rw [← one_mul (c ^ K * b), ← hw.val_inv_mul, mul_assoc, this, mul_zero]

omit H in
/-- A left chain ring with nil Jacobson radical is `ChainNil`. -/
theorem of_P_76_left_of_P_22 (h76 : P_76.left S) (h22 : P_22 S) : ChainNil S where
  unit_or_nil x := by
    by_cases hx : x ∈ Ring.jacobson S
    · exact Or.inr (h22 x hx)
    · left
      obtain ⟨s, hs⟩ := exists_mul_eq_one_of_P_76_left h76 hx
      have hsJ : s ∉ Ring.jacobson S := fun h =>
        h22 s h |> fun hn => by
          have h1 := one_eq_zero_of_mul_eq_one_right hs hn
          exact hx (by rw [← mul_one x, h1, mul_zero]; exact Submodule.zero_mem _)
      obtain ⟨t, ht⟩ := exists_mul_eq_one_of_P_76_left h76 hsJ
      have htx : t = x := by rw [← mul_one t, ← hs, ← mul_assoc, ht, one_mul]
      rw [htx] at ht
      exact ⟨⟨x, s, ht, hs⟩, rfl⟩
  chain x y := by
    rcases h76 (Ideal.span {x}) (Ideal.span {y}) with h | h
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self x))
      exact Or.inl ⟨r, hr.symm⟩
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self y))
      exact Or.inr ⟨r, hr.symm⟩

end ChainNil

/-- **Local form of T_101010**: a left chain ring with nil Jacobson radical is symmetric. -/
theorem P_36_of_P_76_left_of_P_22 {S : Type u} [Ring S] (h76 : P_76.left S) (h22 : P_22 S) :
    P_36 S :=
  (ChainNil.of_P_76_left_of_P_22 h76 h22).P_36

/-- Right P-injectivity from `l(r(a)) = R a`. -/
theorem P_95_right_of_forall_exists_eq_mul {S : Type u} [Ring S]
    (h : ∀ a b : S, (∀ x : S, a * x = 0 → b * x = 0) → ∃ c : S, b = c * a) : P_95.right S := by
  refine (P_95_iff Sᵐᵒᵖ).mpr fun a b hab => ?_
  obtain ⟨c, hc⟩ := h a.unop b.unop fun x hx => by
    have : MulOpposite.op x * a = 0 := by
      apply MulOpposite.unop_injective; simpa using hx
    simpa using congrArg MulOpposite.unop (hab _ this)
  exact ⟨MulOpposite.op c, MulOpposite.unop_injective (by simpa using hc)⟩

/-- **Local form of T_101009**: a left chain ring with nil Jacobson radical is right
P-injective. -/
theorem P_95_right_of_P_76_left_of_P_22 {S : Type u} [Ring S] (h76 : P_76.left S)
    (h22 : P_22 S) : P_95.right S :=
  P_95_right_of_forall_exists_eq_mul fun _ _ hab =>
    (ChainNil.of_P_76_left_of_P_22 h76 h22).exists_eq_mul hab

/-! ### Pierce stalks -/

section Pierce

open AbelianSAMax

variable {R : Type u} [Ring R]

local notation "Z" => Subring.center R

/-- **Compactness of the Boolean spectrum.**  A family of central idempotents containing `0`,
closed under joins, and meeting the complement of every maximal ideal of the centre
contains `1`. -/
theorem patch (Q : Z → Prop) (hidem : ∀ e, Q e → IsIdempotentElem e) (h0 : Q 0)
    (hjoin : ∀ e f, Q e → Q f → Q (e + f - e * f))
    (hloc : ∀ 𝔪 : Ideal Z, 𝔪.IsMaximal → ∃ e, Q e ∧ e ∉ 𝔪) : Q 1 := by
  classical
  have hfin : ∀ F : Finset Z, ↑F ⊆ {e | Q e} → ∃ e, Q e ∧ ∀ f ∈ F, f * e = f := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨0, h0, by simp⟩
    | insert f F hf ih =>
      intro hFE
      obtain ⟨e, he, hFe⟩ := ih fun x hx => hFE (Finset.mem_insert_of_mem hx)
      have hfE : Q f := hFE (Finset.mem_insert_self f F)
      refine ⟨e + f - e * f, hjoin e f he hfE, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have := (hidem _ hfE).eq
        linear_combination (1 - e) * this
      · have := hFe x hx
        linear_combination (1 - f) * this
  by_cases h1 : (1 : Z) ∈ Ideal.span {e | Q e}
  · obtain ⟨F, hFE, hF⟩ := Submodule.mem_span_finite_of_mem_span h1
    obtain ⟨e, he, hFe⟩ := hfin F hFE
    have key : ∀ y ∈ Submodule.span Z (↑F : Set Z), y * e = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hFe x hx
      | zero => rw [zero_mul]
      | add x y _ _ hx hy => rw [add_mul, hx, hy]
      | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx]
    have he1 : e = 1 := by simpa using key 1 hF
    rwa [he1] at he
  · obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
    obtain ⟨e, he, hem⟩ := hloc 𝔪 h𝔪
    exact absurd (hle (Ideal.subset_span he)) hem

theorem mk_eq_zero_of_mem {𝔪 : Ideal Z} {e : Z} (he : IsIdempotentElem e) (hm : e ∈ 𝔪) :
    Ideal.Quotient.mk (pierceIdeal 𝔪) (e : R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr ⟨e, hm, he, by rw [← Subring.coe_mul, he.eq]⟩

theorem mk_eq_one_of_notMem {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsPrime) {e : Z} (he : IsIdempotentElem e)
    (hm : e ∉ 𝔪) : Ideal.Quotient.mk (pierceIdeal 𝔪) (e : R) = 1 := by
  have h1 : 1 - e ∈ 𝔪 := by
    refine (h𝔪.mem_or_mem (?_ : e * (1 - e) ∈ 𝔪)).resolve_left hm
    rw [mul_sub, mul_one, he.eq, sub_self]; exact 𝔪.zero_mem
  have h2 : Ideal.Quotient.mk (pierceIdeal 𝔪) (1 - (e : R)) = 0 := by
    simpa using mk_eq_zero_of_mem (R := R) he.one_sub h1
  rw [map_sub, map_one, sub_eq_zero] at h2
  exact h2.symm

/-- An element vanishing on the stalk at `𝔪` is killed by a central idempotent outside `𝔪`. -/
theorem exists_of_mk_eq_zero {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsMaximal) {z : R}
    (h : Ideal.Quotient.mk (pierceIdeal 𝔪) z = 0) :
    ∃ e : Z, IsIdempotentElem e ∧ e ∉ 𝔪 ∧ z * (e : R) = 0 := by
  obtain ⟨g, hg𝔪, hg, hzg⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h
  refine ⟨1 - g, hg.one_sub, fun hm => h𝔪.ne_top ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using 𝔪.add_mem hm hg𝔪
  · push_cast
    rw [mul_sub, mul_one, hzg, sub_self]

/-- The Pierce stalks of `R` separate points. -/
theorem eq_zero_of_forall_mk_eq_zero {z : R}
    (h : ∀ 𝔪 : Ideal Z, 𝔪.IsMaximal → Ideal.Quotient.mk (pierceIdeal 𝔪) z = 0) : z = 0 := by
  have := patch (fun e : Z => IsIdempotentElem e ∧ z * (e : R) = 0) (fun _ h => h.1)
    ⟨IsIdempotentElem.zero, by simp⟩
    (fun e f ⟨he, hze⟩ ⟨hf, hzf⟩ => ⟨he.add_sub_mul hf, by
      push_cast
      simp only [mul_sub, mul_add, hze, hzf, ← mul_assoc, zero_mul, sub_self, add_zero]⟩)
    (fun 𝔪 h𝔪 => by
      obtain ⟨e, he, hm, hze⟩ := exists_of_mk_eq_zero h𝔪 (h 𝔪 h𝔪)
      exact ⟨e, ⟨he, hze⟩, hm⟩)
  simpa using this.2

/-- **The stalks of a π-regular Abelian ring are "unit or nilpotent".** -/
theorem isUnit_or_isNilpotent_stalk (h46 : P_46 R) (hab : P_40 R) {𝔪 : Ideal Z}
    (h𝔪 : 𝔪.IsPrime) (x : R ⧸ pierceIdeal 𝔪) : IsUnit x ∨ IsNilpotent x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, n, hn, h⟩ := h46 a
  set π := Ideal.Quotient.mk (pierceIdeal 𝔪)
  have he : IsIdempotentElem (a ^ n * y) := by
    change a ^ n * y * (a ^ n * y) = a ^ n * y
    rw [← mul_assoc, h]
  have hf : IsIdempotentElem (y * a ^ n) := by
    change y * a ^ n * (y * a ^ n) = y * a ^ n
    rw [mul_assoc, ← mul_assoc (a ^ n), h]
  have hce := hab _ he
  have hcf := hab _ hf
  have hef : a ^ n * y = y * a ^ n := by
    have h1 : a ^ n * y = y * a ^ n * (a ^ n * y) := by
      calc a ^ n * y = a ^ n * y * (a ^ n * y) := he.eq.symm
        _ = a ^ n * (y * a ^ n) * y := by noncomm_ring
        _ = y * a ^ n * a ^ n * y := by rw [← hcf (a ^ n)]
        _ = y * a ^ n * (a ^ n * y) := by noncomm_ring
    have h2 : y * a ^ n = a ^ n * y * (y * a ^ n) := by
      calc y * a ^ n = y * a ^ n * (y * a ^ n) := hf.eq.symm
        _ = y * (a ^ n * y) * a ^ n := by noncomm_ring
        _ = a ^ n * y * y * a ^ n := by rw [← hce y]
        _ = a ^ n * y * (y * a ^ n) := by noncomm_ring
    calc a ^ n * y = y * a ^ n * (a ^ n * y) := h1
      _ = a ^ n * y * (y * a ^ n) := (hce _).symm
      _ = y * a ^ n := h2.symm
  set ez : Z := ⟨a ^ n * y, Subring.mem_center_iff.mpr fun z => (hce z).symm⟩
  have hez : IsIdempotentElem ez := Subtype.ext he.eq
  by_cases hm : ez ∈ 𝔪
  · right
    refine ⟨n, ?_⟩
    have h0 : π (a ^ n * y) = 0 := mk_eq_zero_of_mem hez hm
    rw [← map_pow, ← h, map_mul, h0, zero_mul]
  · left
    have h1 : π (a ^ n * y) = 1 := mk_eq_one_of_notMem h𝔪 hez hm
    have h2 : π (y * a ^ n) = 1 := by rw [← hef]; exact h1
    rw [← isUnit_pow_iff hn.ne', ← map_pow]
    rw [map_mul] at h1 h2
    exact ⟨⟨π (a ^ n), π y, h1, h2⟩, rfl⟩

/-- **Every Pierce stalk of a π-regular left distributive ring is `ChainNil`.** -/
theorem chainNil_stalk (h46 : P_46 R) (hd : P_104.left R) {𝔪 : Ideal Z} (h𝔪 : 𝔪.IsPrime) :
    ChainNil (R ⧸ pierceIdeal 𝔪) := by
  have hun := isUnit_or_isNilpotent_stalk h46 (P_40_of_distrib hd) h𝔪
  have hdS : P_104.left (R ⧸ pierceIdeal 𝔪) :=
    PIRDistributive.P_104_left_of_surjective _ Ideal.Quotient.mk_surjective hd
  refine ⟨hun, fun x y => ?_⟩
  obtain ⟨c, hcy, hcx⟩ := exists_mul_mem_span_of_distrib hdS x y
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hcy
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hcx
  rcases hun c with hu | hn
  · exact Or.inr ⟨↑hu.unit⁻¹ * s, by rw [mul_assoc, hs, ← mul_assoc, hu.val_inv_mul, one_mul]⟩
  · have hu := hn.isUnit_one_sub
    exact Or.inl ⟨↑hu.unit⁻¹ * t, by rw [mul_assoc, ht, ← mul_assoc, hu.val_inv_mul, one_mul]⟩

/-- **π-regular ∧ left distributive ⟹ symmetric.** -/
theorem P_36_of_P_46_of_P_104_left (h46 : P_46 R) (hd : P_104.left R) : P_36 R := by
  intro a b c habc
  refine eq_zero_of_forall_mk_eq_zero fun 𝔪 h𝔪 => ?_
  have H := chainNil_stalk h46 hd h𝔪.isPrime
  have := H.P_36 (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) (Ideal.Quotient.mk _ c)
    (by rw [← map_mul, ← map_mul, habc, map_zero])
  rwa [← map_mul, ← map_mul] at this

/-- **π-regular ∧ left distributive ⟹ `l(r(a)) = R a`.** -/
theorem exists_eq_mul_of_P_46_of_P_104_left (h46 : P_46 R) (hd : P_104.left R) {a b : R}
    (hab : ∀ z : R, a * z = 0 → b * z = 0) : ∃ r, b = r * a := by
  have hcen : ∀ (e : Z) (x : R), (e : R) * x = x * e := fun e x =>
    (Subring.mem_center_iff.mp e.property x).symm
  have := patch (fun e : Z => IsIdempotentElem e ∧ ∃ r, b * (e : R) = r * a) (fun _ h => h.1)
    ⟨IsIdempotentElem.zero, 0, by simp⟩
    (fun e f ⟨he, r, hr⟩ ⟨hf, s, hs⟩ => ⟨he.add_sub_mul hf, r + s - r * f, by
      push_cast
      simp only [mul_sub, mul_add, ← mul_assoc, hr, hs, sub_mul, add_mul]
      rw [mul_assoc r a, ← hcen f a, ← mul_assoc]⟩)
    (fun 𝔪 h𝔪 => by
      set π := Ideal.Quotient.mk (pierceIdeal 𝔪)
      have H := chainNil_stalk h46 hd h𝔪.isPrime
      obtain ⟨r', hr'⟩ := H.exists_eq_mul (a := π a) (b := π b) fun z hz => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul] at hz
        obtain ⟨e, he, hm, hze⟩ := exists_of_mk_eq_zero h𝔪 hz
        have hb := hab (z * e) (by rw [← mul_assoc, hze])
        have h1 := mk_eq_one_of_notMem h𝔪.isPrime he hm
        calc π b * π z = π b * π z * π (e : R) := by rw [h1, mul_one]
          _ = 0 := by rw [← map_mul, ← map_mul, mul_assoc, hb, map_zero]
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
      have h0 : π (b - r * a) = 0 := by rw [map_sub, map_mul, hr', sub_self]
      obtain ⟨e, he, hm, hze⟩ := exists_of_mk_eq_zero h𝔪 h0
      refine ⟨e, ⟨he, r * e, ?_⟩, hm⟩
      rw [sub_mul, sub_eq_zero] at hze
      rw [hze, mul_assoc, mul_assoc, hcen])
  obtain ⟨-, r, hr⟩ := this
  exact ⟨r, by simpa using hr⟩

end Pierce

end DistribPiReg

end DartLean
