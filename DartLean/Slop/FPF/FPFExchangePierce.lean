module

public import DartLean.Slop.FPF.FPFExchangeBoundedIndex
public import DartLean.Slop.FPF.FPFExchangeBezoutHelpers

@[expose] public section

/-! # Pierce stalks of a regular ring whose idempotents have full central support -/

namespace DartLean.ExchangePierce

universe u

variable {B : Type u} [Ring B]

local notation "Z" => Subring.center B

private theorem comm (z : Z) (x : B) : x * z.val = z.val * x :=
  Semigroup.mem_center_iff.mp z.property x

/-- The two-sided ideal of elements killed by a central idempotent away from `m`. -/
def stalkIdeal (m : Ideal Z) : TwoSidedIdeal B :=
  TwoSidedIdeal.mk' {q | ∃ z : Z, z * z = z ∧ z ∈ m ∧ q * z.val = q}
    ⟨0, by simp, m.zero_mem, by simp⟩
    (fun {x y} ⟨z, hz, hm, hx⟩ ⟨w, hw, hn, hy⟩ =>
      ⟨z + w - z * w, FPFSemiprimeOre.join_idem hz hw,
        m.sub_mem (m.add_mem hm hn) (m.mul_mem_left _ hn), by
          change (x + y) * (z.val + w.val - z.val * w.val) = x + y
          rw [add_mul]
          congr 1
          · rw [mul_sub, mul_add, ← mul_assoc, hx, add_sub_cancel_right]
          · rw [show z.val + w.val - z.val * w.val =
                w.val + z.val - w.val * z.val by rw [comm w z.val, add_comm z.val]]
            rw [mul_sub, mul_add, ← mul_assoc, hy, add_sub_cancel_right]⟩)
    (fun {x} ⟨z, hz, hm, hx⟩ => ⟨z, hz, hm, by rw [neg_mul, hx]⟩)
    (fun {x y} ⟨z, hz, hm, hy⟩ => ⟨z, hz, hm, by rw [mul_assoc, hy]⟩)
    (fun {x y} ⟨z, hz, hm, hx⟩ => ⟨z, hz, hm, by rw [mul_assoc, comm z y, ← mul_assoc, hx]⟩)

/-- The map to one Pierce stalk. -/
def stalkπ (m : Ideal Z) : B →+* (stalkIdeal m).ringCon.Quotient :=
  (stalkIdeal m).ringCon.mk'

theorem stalkπ_surjective (m : Ideal Z) : Function.Surjective (stalkπ m) :=
  RingCon.mk'_surjective _

theorem stalkπ_eq_zero_iff (m : Ideal Z) (x : B) :
    stalkπ m x = 0 ↔ ∃ z : Z, z * z = z ∧ z ∈ m ∧ x * z.val = x := by
  have h : stalkπ m x = 0 ↔ x ∈ stalkIdeal m := by
    rw [TwoSidedIdeal.mem_iff, ← RingCon.eq]
    rfl
  rw [h, stalkIdeal, TwoSidedIdeal.mem_mk']
  rfl

theorem stalkπ_of_mem (m : Ideal Z) {z : Z} (hz : z * z = z) (hm : z ∈ m) : stalkπ m z.val = 0 :=
  (stalkπ_eq_zero_iff m _).mpr ⟨z, hz, hm, congrArg Subtype.val hz⟩

theorem stalkπ_of_notMem (m : Ideal Z) [m.IsPrime] {z : Z} (hz : z * z = z)
    (hm : z ∉ m) : stalkπ m z.val = 1 := by
  have h₁ : (1 - z) * (1 - z) = 1 - z := (show IsIdempotentElem z from hz).one_sub.eq
  have hm₁ : 1 - z ∈ m := by
    apply ((inferInstance : m.IsPrime).mem_or_mem (?_ : z * (1 - z) ∈ m)).resolve_left hm
    rw [mul_sub, mul_one, hz, sub_self]
    exact m.zero_mem
  have h := stalkπ_of_mem m h₁ hm₁
  change stalkπ m (1 - z.val) = 0 at h
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

/-- Stalkwise equality holds on some central idempotent outside the maximal ideal. -/
theorem exists_central_equal (m : Ideal Z) [m.IsMaximal] {x y : B} (h : stalkπ m x = stalkπ m y) :
    ∃ z : Z, z * z = z ∧ z ∉ m ∧ z.val * x = z.val * y := by
  have hzero : stalkπ m (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨z, hz, hm, hfix⟩ := (stalkπ_eq_zero_iff m _).mp hzero
  refine ⟨1 - z, (show IsIdempotentElem z from hz).one_sub.eq, fun h₁ => (inferInstance : m.IsMaximal).ne_top ?_, ?_⟩
  · have hsum := m.add_mem h₁ hm
    rw [sub_add_cancel] at hsum
    exact m.eq_top_of_isUnit_mem hsum isUnit_one
  · change (1 - z.val) * x = (1 - z.val) * y
    have hz' : z.val * (x - y) = x - y := (comm z _).symm.trans hfix
    apply sub_eq_zero.mp
    rw [← mul_sub, sub_mul, one_mul, hz', sub_self]

/-- Every stalk of a biregular ring with bounded nilpotence index is semisimple.
The central generators make each nonzero stalk simple. -/
theorem stalk_semisimple (m : Ideal Z) [m.IsMaximal]
    (hreg : IsVonNeumannRegular B)
    (hfull : ∀ b : B, ∃ z : Z, z * z = z ∧ z.val * b = b ∧ z.val ∈ TwoSidedIdeal.span {b})
    {n : ℕ} (hbound : ∀ b : B, IsNilpotent b → b ^ n = 0) :
    IsSimpleRing (stalkIdeal m).ringCon.Quotient ∧
      IsSemisimpleRing (stalkIdeal m).ringCon.Quotient := by
  let S := (stalkIdeal m).ringCon.Quotient
  let p := stalkπ m
  have hsurj := stalkπ_surjective m
  have he : ¬ (0 : S) = 1 := by
    intro h
    obtain ⟨z, -, hm, hz⟩ := (stalkπ_eq_zero_iff m 1).mp (by rw [map_one, h])
    have h₁ : z = 1 := Subtype.ext (by change z.val = 1; simpa only [one_mul] using hz)
    exact (inferInstance : m.IsMaximal).ne_top (m.eq_top_of_isUnit_mem (h₁ ▸ hm) isUnit_one)
  have : Nontrivial S := ⟨⟨0, 1, he⟩⟩
  have hSreg : IsVonNeumannRegular S := by
    intro x
    obtain ⟨b, rfl⟩ := hsurj x
    obtain ⟨c, hc⟩ := hreg b
    exact ⟨p c, by simpa only [map_mul] using congrArg p hc⟩
  have hsimple : IsSimpleRing S := IsSimpleRing.of_eq_bot_or_eq_top fun I =>
    or_iff_not_imp_left.mpr fun hI => by
      obtain ⟨x, hx, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
      obtain ⟨b, rfl⟩ := hsurj x
      obtain ⟨z, hz, hzb, hzspan⟩ := hfull b
      have hzm : z ∉ m := fun hm => hx0 (show p b ∈ (⊥ : TwoSidedIdeal S) from by
        have h := congrArg p hzb
        rw [map_mul, stalkπ_of_mem m hz hm, zero_mul] at h
        rw [← h]
        exact TwoSidedIdeal.zero_mem _)
      have hz1 := stalkπ_of_notMem m hz hzm
      have hle : TwoSidedIdeal.span {b} ≤ I.comap p :=
        TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
      exact I.eq_top (hz1 ▸ (show p z.val ∈ I from hle hzspan))
  have hs : P_47 B := ExchangeElem.isExchange_of_forall_isSuitableElem fun a =>
    let ⟨b, hb⟩ := hreg (a - a * a)
    ExchangeElem.isSuitableElem_of_regular hb.symm
  refine ⟨hsimple, ?_⟩
  apply JacobsonMU.isSemisimpleRing_of_bound
  · intro x hx
    obtain ⟨y, hy⟩ := hSreg x
    refine ⟨y, ?_, ?_⟩
    · change x * y * (x * y) = x * y
      rw [← mul_assoc, ← hy]
    · intro h
      exact hx (by rw [hy, h, zero_mul])
  · intro e hec hcomm
    have he' : e ∈ TwoSidedIdeal.span ({e} : Set S) := TwoSidedIdeal.subset_span rfl
    by_cases h : e = 0
    · exact Or.inl h
    · right
      have htop : TwoSidedIdeal.span ({e} : Set S) = ⊤ :=
        (eq_bot_or_eq_top (TwoSidedIdeal.span ({e} : Set S))).resolve_left (fun h₀ => h (by simpa [h₀] using he'))
      let I : TwoSidedIdeal S := TwoSidedIdeal.mk' {a | e * a = a}
        (by simp) (fun {a b} ha hb => by
          change e * (a + b) = a + b
          rw [mul_add, show e * a = a from ha, show e * b = b from hb])
        (fun {a} ha => by
          change e * -a = -a
          rw [mul_neg, show e * a = a from ha])
        (fun {a b} hb => by
          change e * (a * b) = a * b
          rw [← mul_assoc, hcomm a, mul_assoc, show e * b = b from hb])
        (fun {a b} ha => by
          change e * (a * b) = a * b
          rw [← mul_assoc, show e * a = a from ha])
      have hmem (x : S) : x ∈ I ↔ e * x = x := by
        change x ∈ (I : Set S) ↔ _
        dsimp only [I]
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
        rfl
      have hle : TwoSidedIdeal.span {e} ≤ I :=
        TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ((hmem e).mpr hec.eq))
      have h₁ : (1 : S) ∈ I := hle (htop ▸ TwoSidedIdeal.mem_top S)
      exact (mul_one e).symm.trans ((hmem 1).mp h₁)
  · exact ⟨n, fun _ _ _ σ => ExchangeBoundedIndex.card_le_of_sys hs p hsurj hbound σ⟩

private theorem glue_mul (z w : Z) (hz : z * z = z) (hw : w * w = w)
    (hzw : z * w = 0) (a b c d : B) :
    (z.val * a + w.val * b) * (z.val * c + w.val * d) =
      z.val * (a * c) + w.val * (b * d) := by
  have hz' : z.val * z.val = z.val := congrArg Subtype.val hz
  have hw' : w.val * w.val = w.val := congrArg Subtype.val hw
  have hzw' : z.val * w.val = 0 := congrArg Subtype.val hzw
  have hwz' : w.val * z.val = 0 := congrArg Subtype.val ((mul_comm w z).trans hzw)
  have move (u v : Z) (x y : B) : u.val * x * (v.val * y) = (u.val * v.val) * (x * y) := by
    calc
      _ = u.val * (x * v.val) * y := by noncomm_ring
      _ = _ := by rw [comm v x]; noncomm_ring
  rw [add_mul, mul_add, mul_add, move, move, move, move, hz', hzw', hwz', hw',
    zero_mul, zero_mul, add_zero, zero_add]

/-- Equations expressing cyclic generation can be patched from central stalks when the
coefficient ring maps onto all central idempotents. -/
theorem exists_generator_equations {R : Type u} [Ring R] (f : R →+* B)
    (hcenter : ∀ z : Z, z * z = z → z.val ∈ f.range) (x : B)
    (hloc : ∀ m : Ideal Z, m.IsMaximal → ∃ a b c d : R,
      stalkπ m (f c * (f a + f b * x)) = 1 ∧
      stalkπ m (f d * (f a + f b * x)) = stalkπ m x) :
    ∃ a b c d : R, f c * (f a + f b * x) = 1 ∧ f d * (f a + f b * x) = x := by
  classical
  let Good : Set Z := {z | z * z = z ∧ ∃ a b c d : R,
    z.val * (f c * (f a + f b * x)) = z.val ∧
    z.val * (f d * (f a + f b * x)) = z.val * x}
  have htop : (1 : Z) ∈ Good := FPFExchBez.one_mem_of_local Good (fun _ hz => hz.1)
    ⟨by simp, 0, 0, 0, 0, by simp, by simp⟩ ?_ ?_
  · obtain ⟨-, a, b, c, d, h₁, h₂⟩ := htop
    exact ⟨a, b, c, d, by simpa only [OneMemClass.coe_one, one_mul] using h₁,
      by simpa only [OneMemClass.coe_one, one_mul] using h₂⟩
  · intro z hz w hw
    obtain ⟨hz', a, b, c, d, h₁, h₂⟩ := hz
    obtain ⟨hw', a', b', c', d', h₁', h₂'⟩ := hw
    obtain ⟨k, hk, hsum⟩ := FPFExchBez.join_pieces hz' hw'
    let v := w * (1 - z)
    have hv (r s : R) : v.val * (f r * (f s + f b' * x)) =
        (1 - z.val) * (w.val * (f r * (f s + f b' * x))) := by
      change w.val * (1 - z.val) * _ = _
      rw [mul_sub, sub_mul, mul_one, sub_mul, ← mul_assoc, comm z w.val, mul_assoc, one_mul]
      rw [mul_assoc]
    obtain ⟨r, hr⟩ := hcenter z hz'
    obtain ⟨s, hs⟩ := hcenter v k
    let blend (a b : R) := r * a + s * b
    have hm (a b : R) : f (blend a b) = z.val * f a + v.val * f b := by
      simp only [blend, map_add, map_mul, hr, hs]
    have hV : f (blend a a') + f (blend b b') * x =
        z.val * (f a + f b * x) + v.val * (f a' + f b' * x) := by
      rw [hm, hm]
      noncomm_ring
    have hj : (z + w - z * w).val = z.val + v.val := congrArg Subtype.val hsum
    refine ⟨FPFSemiprimeOre.join_idem hz' hw', blend a a', blend b b', blend c c', blend d d', ?_, ?_⟩
    · have h₃ : v.val * (f c' * (f a' + f b' * x)) = v.val := by
        rw [hv, h₁']
        change (1 - z.val) * w.val = w.val * (1 - z.val)
        rw [sub_mul, mul_sub, one_mul, mul_one, comm z w.val]
      rw [hj, hm, hV, glue_mul z v hz' k hk, h₁, h₃]
      change (z + v).val * (z + v).val = (z + v).val
      exact congrArg Subtype.val (hsum ▸ FPFSemiprimeOre.join_idem hz' hw')
    · have h₄ : v.val * (f d' * (f a' + f b' * x)) = v.val * x := by
        rw [hv, h₂']
        change (1 - z.val) * (w.val * x) = w.val * (1 - z.val) * x
        rw [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, comm z w.val]
      rw [hj, hm, hV, glue_mul z v hz' k hk, h₂, h₄, ← add_mul, ← mul_assoc]
      have hsum' : (z.val + v.val) * (z.val + v.val) = z.val + v.val :=
        congrArg Subtype.val (hsum ▸ FPFSemiprimeOre.join_idem hz' hw')
      rw [hsum']
  · intro m hm
    have := hm
    obtain ⟨a, b, c, d, h₁, h₂⟩ := hloc m hm
    obtain ⟨z, hz, hzm, h₁'⟩ := exists_central_equal m (h₁.trans (map_one _).symm)
    obtain ⟨w, hw, hwm, h₂'⟩ := exists_central_equal m h₂
    have hus : z * w ∉ m := fun hm' => ((inferInstance : m.IsPrime).mem_or_mem hm').elim hzm hwm
    have hu : (z * w) * (z * w) = z * w := by
      rw [mul_mul_mul_comm, hz, hw]
    refine ⟨z * w, ⟨hu, a, b, c, d, ?_, ?_⟩, hus⟩
    · change z.val * w.val * _ = z.val * w.val
      rw [comm w z.val, mul_assoc, h₁', mul_one]
    · change z.val * w.val * _ = z.val * w.val * x
      rw [mul_assoc, h₂', ← mul_assoc]

end DartLean.ExchangePierce
