module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Minimal left ideals of a left continuous ring

Let `R` be left continuous (left CS + left C2, `P_92.left`) and `R k` a minimal left ideal.

* `ContMinSym.exists_local` — `R k` is essential in `R e` for a **local** idempotent `e`: `R e` is
  uniform (every nonzero `y ∈ R e` has `k ∈ R y`), and if `a ∈ eRe` has right multiplication
  injective on `R e`, C2 makes `R a ≅ R e` a summand, which by uniformity is all of `R e`.  One of
  `a`, `e - a` has this injectivity.
* `ContMinSym.exists_mul_mul_eq` (**CONT-MINSYM**) — `k R` is a minimal right ideal:
  `k x ≠ 0 ⟹ k ∈ k x R`.  Here `k J = 0` (`ContKasch.socle_mul_jacobson`), so `e x ∉ J`;
  semiprimeness of `J` gives `e x r e ∉ J`, which is invertible in the local corner `eRe`.
* `ContMinSym.isMinElt_of_ann` (**CONT-RL**) — `0 ≠ a ∈ r l(k)` generates a minimal left ideal.

Hence for a left continuous ring, left mininjectivity reduces to: whenever `R k`, `R b` are
minimal, `l(k) ⊆ l(b)`, and `kR`, `bR` are minimal right ideals, `b ∈ kR`
(`ContMinSym.P_179_left_of_P_92`).  Three right-side conditions force this: right CS
(`P_110.right`, `T_101898`), simple right socle (`P_98.right`, `T_101899`), right simple-injective
(`P_107.right`, `T_101900`).

The arguments transcribe Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003: Lemma 2.1
(mininjectivity elementwise, mirrored), Theorem 1.26 (Utumi: `J = Z_l` for a continuous ring,
used through `ContKasch.socle_mul_jacobson`), Proposition 1.30 (summands of continuous modules are
continuous, used here only as the uniform-corner argument).
-/

namespace ContMinSym

open ContKasch

variable {R : Type u} [Ring R]

/-- In a left CS, left C2 ring a minimal left ideal `R k` is essential in `R e` for a local
idempotent `e` (with `k e = k`). -/
theorem exists_local (hcs : IsCSRing R) (hC2 : IsC2Ring R) {k : R} (hk : IsMinElt k) :
    ∃ e : R, IsLocalIdempotent e ∧ k * e = k := by
  obtain ⟨D, ⟨D', hD⟩, hkD⟩ := hcs (Ideal.span {k})
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hmemE : ∀ y : R, y ∈ Ideal.span {e} ↔ y * e = y :=
    fun y => TauCeti.mem_span_singleton_iff_mul_eq_self he
  have hke : k * e = k := (hmemE k).mp (hkD.1 (Ideal.mem_span_singleton_self k))
  -- `R e` is uniform: every nonzero `y ∈ R e` has `k ∈ R y`.
  have hU : ∀ y : R, y * e = y → y ≠ 0 → ∃ v : R, v * y = k := by
    intro y hye hy0
    have hle : Ideal.span {y} ≤ Ideal.span {e} := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact (hmemE y).mpr hye
    have hne := hkD.2 _ hle (fun h0 => hy0 (Ideal.span_singleton_eq_bot.mp h0))
    have heq := (hk.isAtom.le_iff.mp
      (inf_le_left : Ideal.span {k} ⊓ Ideal.span {y} ≤ _)).resolve_left hne
    have hk_le : Ideal.span {k} ≤ Ideal.span {y} := heq ▸ inf_le_right
    exact Ideal.mem_span_singleton'.mp (hk_le (Ideal.mem_span_singleton_self k))
  have he0 : e ≠ 0 := fun h0 => hk.1 (by rw [← hke, h0, mul_zero])
  -- A corner element with right multiplication injective on `R e` is left invertible.
  have key : ∀ c : R, e * c = c → c * e = c → (∀ w ∈ Ideal.span {e}, w * c = 0 → w = 0) →
      ∃ b : R, e * b = b ∧ b * e = b ∧ b * c = e := by
    intro c hec hce hinj
    obtain ⟨I', hI'⟩ := KaschCS.isCompl_of_inj hC2 he hinj
    rw [hec] at hI'
    obtain ⟨g, hg, hgeq⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI'
    have hgmem : g ∈ Ideal.span {c} := by rw [hgeq]; exact Ideal.mem_span_singleton_self g
    have hcmem : c ∈ Ideal.span {g} := by rw [← hgeq]; exact Ideal.mem_span_singleton_self c
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hgmem
    have hcg : c * g = c := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hcmem
    have hge : g * e = g := by rw [← hs, mul_assoc, hce]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact he0 (hinj e (Ideal.mem_span_singleton_self e) (mul_zero e))
    have hg0 : g ≠ 0 := fun h0 => hc0 (by rw [← hcg, h0, mul_zero])
    have hz : e - e * g = 0 := by
      by_contra hz
      obtain ⟨v, hv⟩ := hU (e - e * g) (by rw [sub_mul, he.eq, mul_assoc, hge]) hz
      obtain ⟨w, hw⟩ := hU g hge hg0
      apply hk.1
      have h1 : k * g = k := by rw [← hw, mul_assoc, hg.eq]
      have h2 : k * g = 0 := by
        rw [← hv, mul_assoc, sub_mul, mul_assoc, hg.eq, sub_self, mul_zero]
      rw [← h1, h2]
    refine ⟨e * s * e, by rw [← mul_assoc, ← mul_assoc, he.eq],
      by rw [mul_assoc, he.eq], ?_⟩
    rw [mul_assoc, hec, mul_assoc, hs]
    exact (sub_eq_zero.mp hz).symm
  refine ⟨e, isLocalIdempotent_of_leftInv_dichotomy he he0 ?_, hke⟩
  intro a hea hae
  by_cases hinj : ∀ w ∈ Ideal.span {e}, w * a = 0 → w = 0
  · exact Or.inl (key a hea hae hinj)
  · refine Or.inr (key (e - a) (by rw [mul_sub, he.eq, hea]) (by rw [sub_mul, he.eq, hae]) ?_)
    push Not at hinj
    obtain ⟨u, hu, hua, hu0⟩ := hinj
    obtain ⟨v, hv⟩ := hU u ((hmemE u).mp hu) hu0
    have hka : k * a = 0 := by rw [← hv, mul_assoc, hua, mul_zero]
    intro w hw hwa
    by_contra hw0
    obtain ⟨v', hv'⟩ := hU w ((hmemE w).mp hw) hw0
    have hkea : k * (e - a) = 0 := by rw [← hv', mul_assoc, hwa, mul_zero]
    apply hk.1
    rw [mul_sub, hke, hka, sub_zero] at hkea
    exact hkea

/-- In a left CS, left C2 ring, if `R k` is a minimal left ideal then
`k R` is a minimal right ideal: `k x ≠ 0 ⟹ k = k x c` for some `c`. -/
theorem exists_mul_mul_eq (hcs : IsCSRing R) (hC2 : IsC2Ring R) {k x : R} (hk : IsMinElt k)
    (hkx : k * x ≠ 0) : ∃ c : R, k * x * c = k := by
  obtain ⟨e, he, hke⟩ := exists_local hcs hC2 hk
  have hkJ : ∀ j ∈ Ring.jacobson R, k * j = 0 := fun j hj =>
    socle_mul_jacobson hcs hC2 hk.mem_socle hj
  have hexJ : e * x ∉ Ring.jacobson R := fun h => hkx (by rw [← hke, mul_assoc, hkJ _ h])
  have hr : ∃ r : R, e * x * r * (e * x) ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    exact hexJ (mem_jacobson_of_forall_mul_mul hcon)
  obtain ⟨r, hr⟩ := hr
  set w := e * x * r * e with hw
  have hwJ : w ∉ Ring.jacobson R := fun h => hr (by
    have := Ideal.mul_mem_right x _ h
    rwa [hw, mul_assoc (e * x * r) e x] at this)
  have hew : e * w = w := by
    rw [hw, ← mul_assoc, ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have hwe : w * e = w := by rw [hw, mul_assoc, he.isIdempotentElem.eq]
  rcases he.mem_jacobson_or_isUnit w hew hwe with h | ⟨b, -, -, hwb, -⟩
  · exact absurd h hwJ
  refine ⟨r * e * b, ?_⟩
  calc k * x * (r * e * b) = k * e * x * r * e * b := by rw [hke]; simp only [mul_assoc]
    _ = k * w * b := by rw [hw]; simp only [mul_assoc]
    _ = k := by rw [mul_assoc, hwb, hke]

/-- If `R k` is a minimal left ideal and `0 ≠ a ∈ r l(k)`, then `R a` is a minimal left ideal
too. -/
theorem isMinElt_of_ann {k a : R} (hk : IsMinElt k) (ha0 : a ≠ 0)
    (hann : ∀ t : R, t * k = 0 → t * a = 0) : IsMinElt a := by
  refine ⟨ha0, fun t ht => ?_⟩
  have htk : t * k ≠ 0 := fun h => ht (hann t h)
  obtain ⟨u, hu⟩ := hk.2 t htk
  refine ⟨u, ?_⟩
  have h := hann (1 - u * t) (by rw [sub_mul, one_mul, mul_assoc, hu, sub_self])
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [← mul_assoc]; exact h.symm

/-- **Reduction.**  A left continuous ring is left mininjective as soon as `b ∈ k R` whenever
`R k`, `R b` are minimal left ideals with `l(k) ⊆ l(b)` and `k R`, `b R` are minimal right ideals. -/
theorem P_179_left_of_P_92 (h92 : P_92.left R)
    (H : ∀ k b : R, IsMinElt k → IsMinElt b → (∀ t : R, t * k = 0 → t * b = 0) →
      (∀ x : R, k * x ≠ 0 → ∃ c, k * x * c = k) → (∀ x : R, b * x ≠ 0 → ∃ c, b * x * c = b) →
      ∃ c : R, b = k * c) :
    P_179.left R := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).mp h92
  rw [P_179_left_iff_elementwise]
  intro k hk b hb
  have hk0 : k ≠ 0 := fun h0 => hk.1 (by rw [h0, Ideal.span_singleton_eq_bot])
  have hkm : IsMinElt k := isMinElt_of_isAtom hk (Ideal.mem_span_singleton_self k) hk0
  by_cases hb0 : b = 0
  · exact ⟨0, by rw [hb0, mul_zero]⟩
  have hbm := isMinElt_of_ann hkm hb0 hb
  exact H k b hkm hbm hb (fun x hx => exists_mul_mul_eq hcs hC2 hkm hx)
    (fun x hx => exists_mul_mul_eq hcs hC2 hbm hx)

/-! ### Translating minimal right ideals to `Rᵐᵒᵖ` -/

theorem op_mul_op (a b : R) : op a * op b = op (b * a) := (op_mul b a).symm

/-- `k R` minimal right ideal, elementwise ⟹ `op k` generates a minimal left ideal of `Rᵐᵒᵖ`. -/
theorem isMinElt_op {k : R} (hk0 : k ≠ 0) (h : ∀ x : R, k * x ≠ 0 → ∃ c, k * x * c = k) :
    IsMinElt (op k) := by
  refine ⟨fun h => hk0 (op_injective (h.trans op_zero.symm)), fun t ht => ?_⟩
  have hkt : k * t.unop ≠ 0 := fun h0 => ht (by rw [← op_unop t, op_mul_op, h0, op_zero])
  obtain ⟨c, hc⟩ := h _ hkt
  exact ⟨op c, by rw [← op_unop t, op_mul_op, op_mul_op, hc]⟩

/-- Membership in a principal left ideal of `Rᵐᵒᵖ`, read in `R`. -/
theorem mem_span_op_iff {k b : R} :
    op b ∈ (Ideal.span {op k} : Ideal Rᵐᵒᵖ) ↔ ∃ c : R, b = k * c := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.unop, ?_⟩
    have := congrArg unop hc
    simpa using this.symm
  · rintro ⟨c, rfl⟩
    exact ⟨op c, op_mul_op _ _⟩

/-- Two minimal right ideals `k R`, `b R` with `b ∉ k R` meet in `0` (in `Rᵐᵒᵖ`). -/
theorem disjoint_span_op {k b : R} (hb : ∀ x : R, b * x ≠ 0 → ∃ c, b * x * c = b)
    (hbk : ¬ ∃ c : R, b = k * c) :
    Disjoint (Ideal.span {op k} : Ideal Rᵐᵒᵖ) (Ideal.span {op b}) := by
  rw [Submodule.disjoint_def]
  intro z hzk hzb
  obtain ⟨s, rfl⟩ : ∃ s : R, z = op s := ⟨z.unop, rfl⟩
  by_contra hs0
  obtain ⟨x, hx⟩ := mem_span_op_iff.mp hzk
  obtain ⟨y, hy⟩ := mem_span_op_iff.mp hzb
  have hby : b * y ≠ 0 := fun h0 => hs0 (by rw [hy, h0, op_zero])
  obtain ⟨c, hc⟩ := hb y hby
  exact hbk ⟨x * c, by rw [← hc, ← hy, hx, mul_assoc]⟩

/-! ### The three right-side conditions -/

/-- Right CS. -/
theorem mem_of_P_110_right (h110 : P_110.right R) {k b : R} (hk : IsMinElt k)
    (hann : ∀ t : R, t * k = 0 → t * b = 0) (hb : ∀ x : R, b * x ≠ 0 → ∃ c, b * x * c = b) :
    ∃ c : R, b = k * c := by
  by_cases hb0 : b = 0
  · exact ⟨0, by rw [hb0, mul_zero]⟩
  have h110' : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ D : Ideal Rᵐᵒᵖ, (∃ D' : Ideal Rᵐᵒᵖ, IsCompl D D') ∧ IsEssentialIn I D := h110
  obtain ⟨D, ⟨D', hD⟩, hkD⟩ := h110' (Ideal.span {op k})
    (fun h0 => hk.1 (op_injective (by rw [Ideal.span_singleton_eq_bot.mp h0, op_zero])))
  obtain ⟨f', hf', rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  obtain ⟨f, rfl⟩ : ∃ f : R, f' = op f := ⟨f'.unop, rfl⟩
  have hff : f * f = f := by
    have := congrArg unop hf'.eq
    simpa using this
  have hkf : f * k = k := by
    have := (TauCeti.mem_span_singleton_iff_mul_eq_self hf').mp
      (hkD.1 (Ideal.mem_span_singleton_self (op k)))
    rw [op_mul_op] at this
    exact op_injective this
  have hbf : f * b = b := by
    have := hann (1 - f) (by rw [sub_mul, one_mul, hkf, sub_self])
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  have hle : (Ideal.span {op b} : Ideal Rᵐᵒᵖ) ≤ Ideal.span {op f} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      TauCeti.mem_span_singleton_iff_mul_eq_self hf', op_mul_op, hbf]
  have hne := hkD.2 _ hle
    (fun h0 => hb0 (op_injective (by rw [Ideal.span_singleton_eq_bot.mp h0, op_zero])))
  by_contra hbk
  exact hne (disjoint_iff.mp (disjoint_span_op hb hbk))

/-- Simple right socle. -/
theorem mem_of_P_98_right (h98 : P_98.right R) {k b : R} (hk : IsMinElt k)
    (hkr : ∀ x : R, k * x ≠ 0 → ∃ c, k * x * c = k) (hbm : IsMinElt b)
    (hb : ∀ x : R, b * x ≠ 0 → ∃ c, b * x * c = b) :
    ∃ c : R, b = k * c := by
  have h98' : IsSimpleModule Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) := h98
  rw [isSimpleModule_iff_isAtom] at h98'
  have hkA := (isMinElt_op hk.1 hkr).isAtom
  have heq := (h98'.le_iff.mp (fun _ hx => le_socle_of_isAtom hkA hx)).resolve_left hkA.1
  have hbS : op b ∈ Ring.socle Rᵐᵒᵖ := (isMinElt_op hbm.1 hb).mem_socle
  rw [← heq] at hbS
  exact mem_span_op_iff.mp hbS

/-- Right simple-injective. -/
theorem mem_of_P_107_right (h107 : P_107.right R) {k b : R} (hk : IsMinElt k)
    (hkr : ∀ x : R, k * x ≠ 0 → ∃ c, k * x * c = k)
    (hann : ∀ t : R, t * k = 0 → t * b = 0) (hb : ∀ x : R, b * x ≠ 0 → ∃ c, b * x * c = b) :
    ∃ c : R, b = k * c := by
  by_contra hbk
  have hb0 : b ≠ 0 := fun h0 => hbk ⟨0, by rw [h0, mul_zero]⟩
  set P : Ideal Rᵐᵒᵖ := Ideal.span {op k} with hP
  set Q : Ideal Rᵐᵒᵖ := Ideal.span {op b} with hQ
  have hdisj : Disjoint P Q := disjoint_span_op hb hbk
  -- identity on `P`, zero on `Q`, glued on `P ⊔ Q`
  let F : Rᵐᵒᵖ →ₗ.[Rᵐᵒᵖ] Rᵐᵒᵖ := ⟨P, P.subtype⟩
  let G : Rᵐᵒᵖ →ₗ.[Rᵐᵒᵖ] Rᵐᵒᵖ := ⟨Q, 0⟩
  have hFG : ∀ (x : F.domain) (y : G.domain), (x : Rᵐᵒᵖ) = y → F x = G y := by
    intro x y hxy
    have hx0 : (x : Rᵐᵒᵖ) = 0 :=
      (Submodule.disjoint_def.mp hdisj) _ x.property (hxy ▸ y.property)
    change (x : Rᵐᵒᵖ) = 0
    exact hx0
  let H := F.sup G hFG
  have hHval : ∀ (x : P) (y : Q) (z : H.domain), (x : Rᵐᵒᵖ) + y = z → H z = x := by
    intro x y z hz
    have := LinearPMap.sup_apply hFG x y z hz
    rw [this]
    change (x : Rᵐᵒᵖ) + 0 = x
    rw [add_zero]
  have hrange : LinearMap.range H.toFun = P := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp z.property
      change H z ∈ P
      rw [hHval ⟨x, hx⟩ ⟨y, hy⟩ z hxy]
      exact hx
    · intro x hx
      refine ⟨⟨x, Submodule.mem_sup_left hx⟩, ?_⟩
      exact hHval ⟨x, hx⟩ 0 _ (by simp)
  have hsimple : IsSimpleModule Rᵐᵒᵖ (LinearMap.range H.toFun) := by
    rw [isSimpleModule_iff_isAtom, hrange]
    exact (isMinElt_op hk.1 hkr).isAtom
  have h107' : ∀ (T : Ideal Rᵐᵒᵖ) (f : T →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ),
      IsSimpleModule Rᵐᵒᵖ (LinearMap.range f) → IdealHomExtension.Extends f := h107
  obtain ⟨g, hg⟩ := h107' H.domain H.toFun hsimple
  have hg1 : ∀ x : Rᵐᵒᵖ, g x = x * g 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hk' : g (op k) = op k :=
    (hg (op k) (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))).trans
      (hHval ⟨op k, Ideal.mem_span_singleton_self _⟩ 0 _ (by simp))
  have hb' : g (op b) = 0 :=
    (hg (op b) (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))).trans
      (hHval 0 ⟨op b, Ideal.mem_span_singleton_self _⟩ _ (by simp))
  set c : R := (g 1).unop with hc
  have hck : c * k = k := by
    rw [hg1, ← op_unop (g 1), op_mul_op] at hk'
    exact op_injective hk'
  have hcb : c * b = 0 := by
    rw [hg1, ← op_unop (g 1), op_mul_op] at hb'
    exact op_injective (by rw [hb', op_zero])
  have h := hann (1 - c) (by rw [sub_mul, one_mul, hck, sub_self])
  rw [sub_mul, one_mul, hcb, sub_zero] at h
  exact hb0 h

end ContMinSym

end DartLean
