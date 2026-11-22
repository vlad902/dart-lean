module

public import DartLean.Slop.Regular.AraStableRange
public import DartLean.Slop.Regular.ExchangeElem
public import DartLean.Slop.RingTheorems.T_470
public import DartLean.Slop.RingTheorems.T_471
public import DartLean.Slop.RingProperties.P_158.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100278` — an exchange ring has stable range 1 iff it is IC

**Citation** (`T_100278/CITE.yaml`): D. Khurana and T. Y. Lam, *Rings with internal
cancellation*, J. Algebra 284 (2005), Theorem 6.5: for an exchange ring, stable range 1 ⟺ IC.
The theorem is exactly the entry.

Proof.  (⟹) holds in every ring: stable range 1 ⟹ UGP (`T_470`) ⟹ IC (`T_471`).
(⟸) IC makes every regular element unit-regular (`regUReg_of_P_158`).  Camillo–Yu's Theorem 3
(`AraStableRange.isStableRange1_of_forall_regular_unitRegular`) then gives stable range 1; that
file assumes strong π-regularity, but only uses it to produce Nicholson's left exchange witnesses
(`g² = g ∈ Rc`, `1 - g ∈ R(1 - c)`), which every element of an exchange ring has
(`ExchangeElem.isSuitableElem_of_isExchange`).  The two Camillo–Yu steps are restated below with
that witness condition as the hypothesis. -/

variable {R : Type u} [Ring R]

/-- IC forces every von Neumann regular element of `R` to be unit-regular (Khurana–Lam). -/
theorem regUReg_of_P_158 (h : P_158 R) : P158.RegUReg R := by
  have h0 : P158.ICMod R R := h
  have h2 : P158.RegUReg Rᵐᵒᵖ :=
    P158.RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h0.regUReg_end
  exact P158.RegUReg.of_mulEquiv (MulEquiv.opOp R).symm h2.op

namespace T100278

/-- **Camillo–Yu, Lemma 2**, with the left-witness condition as hypothesis: it is enough to
verify the stable-range-1 condition when the complementary element is an idempotent. -/
theorem isStableRange1_of_idempotent
    (W : ∀ c : R, ∃ g r s : R, g * g = g ∧ g = r * c ∧ 1 - g = s * (1 - c))
    (hid : ∀ a e x : R, e * e = e → x * a + e = 1 → ∃ y : R, IsUnit (a + y * e)) :
    IsStableRange1 R := by
  intro a b x hx
  obtain ⟨g, r, s, hgg, hgr, hgs⟩ := W (x * a)
  have hb : 1 - x * a = b := by rw [← hx]; abel
  rw [hb] at hgs
  have hee : (1 - g) * (1 - g) = 1 - g := by
    calc (1 - g) * (1 - g) = 1 - g - g + g * g := by noncomm_ring
      _ = 1 - g := by rw [hgg]; abel
  have hxg : (r * x) * a + (1 - g) = 1 := by rw [mul_assoc, ← hgr]; abel
  obtain ⟨y, hy⟩ := hid a (1 - g) (r * x) hee hxg
  rw [hgs, ← mul_assoc] at hy
  exact ⟨y * s, hy⟩

/-- **Camillo–Yu, Theorem 3**, with the left-witness condition as hypothesis: if every regular
element is unit-regular, `R` has stable range 1. -/
theorem isStableRange1_of_forall_regular_unitRegular
    (W : ∀ c : R, ∃ g r s : R, g * g = g ∧ g = r * c ∧ 1 - g = s * (1 - c))
    (hUR : ∀ a b : R, a * b * a = a → ∃ u v : R, u * v = 1 ∧ v * u = 1 ∧ a * u * a = a) :
    IsStableRange1 R := by
  refine isStableRange1_of_idempotent W ?_
  intro a e x hee hxe
  have hxa : x * a = 1 - e := by rw [← hxe]; abel
  have hxa' : x * (a - a * e) = 1 - e := by
    calc x * (a - a * e) = x * a - (x * a) * e := by noncomm_ring
      _ = (1 - e) - (1 - e) * e := by rw [hxa]
      _ = (1 - e) - (e - e * e) := by noncomm_ring
      _ = 1 - e := by rw [hee]; abel
  have hx' : x * (a - a * e) + e = 1 := by rw [hxa']; abel
  have hreg : (a - a * e) * x * (a - a * e) = a - a * e := by
    calc (a - a * e) * x * (a - a * e) = (a - a * e) * (x * (a - a * e)) := by noncomm_ring
      _ = (a - a * e) * (1 - e) := by rw [hxa']
      _ = a - a * e - (a * e - a * (e * e)) := by noncomm_ring
      _ = a - a * e := by rw [hee]; abel
  obtain ⟨u, v, huv, hvu, haua⟩ := hUR (a - a * e) x hreg
  obtain ⟨y, hy⟩ := AraStableRange.exists_isUnit_add_mul_of_unitRegular hee hx' hreg huv hvu haua
  refine ⟨y - a, ?_⟩
  have hrw : a + (y - a) * e = (a - a * e) + y * e := by noncomm_ring
  rw [hrw]
  exact hy

/-- Every element of an exchange ring has Nicholson's left witnesses. -/
theorem left_witnesses_of_isExchange (hex : IsExchange R) (c : R) :
    ∃ g r s : R, g * g = g ∧ g = r * c ∧ 1 - g = s * (1 - c) := by
  obtain ⟨g, r, s, hg, hgr, hgs⟩ :=
    (ExchangeElem.isSuitableElem_of_isExchange hex c).exists_left_witnesses
  exact ⟨g, r, s, hg.eq, hgr, hgs⟩

/-- **Khurana–Lam, Theorem 6.5 (⟸)**: an exchange IC ring has stable range 1. -/
theorem P_27_of_P_47_of_P_158 (hex : P_47 R) (hic : P_158 R) : P_27 R := by
  refine isStableRange1_of_forall_regular_unitRegular (left_witnesses_of_isExchange hex) ?_
  intro a b hab
  obtain ⟨u, hu⟩ := regUReg_of_P_158 hic a ⟨b, hab⟩
  exact ⟨u, ↑u⁻¹, u.mul_inv, u.inv_mul, hu⟩

end T100278

/-- **T_100278** (Khurana–Lam, Thm. 6.5): *for an exchange ring, stable range 1 ⟺ IC*. -/
@[dart_ring_theorem]
theorem T_100278 :
    P_47 R ∧ P_27 R ↔ P_47 R ∧ P_158 R :=
  and_congr_right_iff.mpr fun hc0 => (show P_47 R → (P_27 R ↔ P_158 R) from fun hex =>
  ⟨fun h => T_471 (T_470 h).1, T100278.P_27_of_P_47_of_P_158 hex⟩) hc0

end DartLean
