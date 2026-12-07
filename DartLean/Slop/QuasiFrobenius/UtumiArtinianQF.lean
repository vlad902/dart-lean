module

public import DartLean.Slop.Injectivity.IkedaDuality
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Utumi: a two-sided Artinian, two-sided continuous ring is quasi-Frobenius

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003), §4.3, p. 88 (Utumi).

The proof here does not go through mininjectivity/Kasch; it feeds the abstract duality count
`IkedaDuality.galois_eq` directly.  Write `l`/`r` for one-sided annihilators, `J = J(R)`,
`Sl`/`Sr` for the left/right socles.  Only *semiperfect + continuous on both sides* is used for the
cover lemmas; two-sided Artinian is used only to have finite length on both sides.

* `exists_mul_eq_of_mem_socle` — in a left CS + left C2 ring, for a local idempotent `f`, every
  nonzero `y ∈ R f` generates all of `Sl f`: `z f ∈ R y` for `z ∈ Sl` (`R f` is uniform).
* `exists_eq_mul` — semiperfect + continuous both sides: for local `e` and `a, b ∈ r(J)`, `a ≠ 0`,
  `e a = a`: `e b ∈ a R`.  (`r(J) ⊆ Sl ⊆ l(J) ⊆ Sr`, the middle step being `Sl J = 0`, then
  uniformity of `e R` on the right.)
* `rAnn_wcovBy` / `lAnn_wcovBy` — `K ⋖ L` left ideals ⟹ `r(L) ⩿ r(K)`, and dually.  Replace the
  generator `t` of `L/K` by `t' = e t` for a local `e` with `(1 - e) t ∈ K`; then `J t' ⊆ K`, so
  `t' r(K) ⊆ e R ∩ r(J)`, which is "uniform" by `exists_eq_mul`.  (Dieudonné's criterion: the
  dual of every simple module is zero or simple.)
* `isLeftDualRing_of_continuous` / `isRightDualRing_of_continuous` / `P_19_of_continuous`.
* `isFiniteLength_op_of_rAnn_wcovBy` — chain transfer: left Artinian + `r(-)` sends covers to weak
  covers ⟹ `R_R` finite length; hence `isArtinianRing_op_of_continuous` (left Artinian + continuous
  both sides ⟹ right Artinian).
-/

namespace UtumiQF

open IkedaDuality ContKasch

variable {R : Type u} [Ring R]

/-- **`R f` is uniform, socle form** (left CS + C2, `f` local): for nonzero `y ∈ R f` and any `z` in
the left socle, `z f ∈ R y`. -/
theorem exists_mul_eq_of_mem_socle (hcs : IsCSRing R) (hC2 : IsC2Ring R) {f y z : R}
    (hf : IsLocalIdempotent f) (hy0 : y ≠ 0) (hyf : y * f = y) (hz : z ∈ Ring.socle R) :
    ∃ s : R, z * f = s * y := by
  have hle : Ring.socle R ≤ Submodule.comap (LinearMap.toSpanSingleton R R f) (Ideal.span {y}) := by
    refine TauCeti.socle_le fun p hp => fun k hk => ?_
    have hat : IsAtom p := isSimpleModule_iff_isAtom.mp hp
    simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    by_cases hkf : k * f = 0
    · rw [hkf]; exact zero_mem _
    have hk0 : k ≠ 0 := fun h0 => hkf (by rw [h0, zero_mul])
    have hmin : IsMinElt (k * f) := (isMinElt_of_isAtom hat hk hk0).mul_right hkf
    obtain ⟨v, hv⟩ := exists_mul_eq_of_isMinElt hcs hC2 hf hmin
      (by rw [mul_assoc, hf.isIdempotentElem.eq]) hy0 hyf
    exact Ideal.mem_span_singleton'.mpr ⟨v, hv⟩
  have := hle hz
  simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at this
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp this
  exact ⟨s, hs.symm⟩

/-- **The dual of a simple right module is zero or simple**, elementwise: in a semiperfect ring
that is continuous on both sides, for a local idempotent `e` and `a, b` killed on the left by `J`
with `a ≠ 0`, `e a = a`, one has `e b ∈ a R`. -/
theorem exists_eq_mul (hR : IsSemiperfectRing R) (hl : P_92.toPred R) (hr : P_92.toPred Rᵐᵒᵖ)
    {e a b : R} (he : IsLocalIdempotent e) (ha0 : a ≠ 0) (hea : e * a = a)
    (hbJ : ∀ j ∈ Ring.jacobson R, j * b = 0) : ∃ c : R, e * b = a * c := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
  have hbS : b ∈ Ring.socle R :=
    rightAnnihilatorIdeal_jacobson_le_socle R (mem_rightAnnihilatorIdeal.mpr hbJ)
  have hbop : op b ∈ Ring.socle Rᵐᵒᵖ :=
    Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr fun j hj => socle_mul_jacobson hl.1 hl.2 hbS hj
  obtain ⟨s, hs⟩ := exists_mul_eq_of_mem_socle hr.1 hr.2 (KaschCS.isLocalIdempotent_op he)
    (y := op a) (fun h0 => ha0 (op_injective (h0.trans op_zero.symm)))
    (by rw [← op_mul, hea]) hbop
  exact ⟨s.unop, op_injective (by rw [op_mul, op_mul, op_unop]; exact hs)⟩

/-- `1 - s j` is a unit for `j ∈ J`. -/
theorem isUnit_one_sub_mul {s j : R} (hj : j ∈ Ring.jacobson R) : IsUnit (1 - s * j) := by
  simpa [sub_eq_add_neg] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-s)

/-- `1 - j s` is a unit for `j ∈ J`. -/
theorem isUnit_one_sub_mul' {s j : R} (hj : j ∈ Ring.jacobson R) : IsUnit (1 - j * s) := by
  have h := isUnit_one_sub_mul (s := op s) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  have : (1 - op s * op j : Rᵐᵒᵖ) = op (1 - j * s) := by simp
  rw [this] at h
  exact h.unop

/-- **Annihilator–cover setup** (left-annihilator form): if `R` is semiperfect and the elementwise
condition `hEM` "the dual of a simple right module is zero or simple" holds, then left annihilators
turn covers of right ideals into weak covers.  This is the common core of `lAnn_wcovBy` and of the
`EQCond`-based variant in `Divisibility.PIRSerial`. -/
theorem lAnn_wcovBy_of (hR : IsSemiperfectRing R)
    (hEM : ∀ (ε : Rᵐᵒᵖ) (a b : Rᵐᵒᵖ), IsLocalIdempotent ε → a ≠ 0 → ε * a = a →
      (∀ j ∈ Ring.jacobson Rᵐᵒᵖ, j * b = 0) → ∃ c : Rᵐᵒᵖ, ε * b = a * c)
    {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') : lAnn T' ⩿ lAnn T := by
  refine ⟨lAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htT, htK⟩ := exists_mem_notMem_of_lt h.lt
  have hsmul : ∀ {x : R} (r : R), x ∈ T' → x * r ∈ T' := fun r hx => by
    have := T'.smul_mem (op r) hx
    rwa [MulOpposite.smul_eq_mul_unop, unop_op] at this
  -- the annihilator of `t + T` is a maximal right ideal, i.e. a maximal ideal of `Rᵐᵒᵖ`
  let m : Ideal Rᵐᵒᵖ := Submodule.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ R t) T
  have hmem : ∀ r : Rᵐᵒᵖ, r ∈ m ↔ t * r.unop ∈ T := fun r => by
    simp [m, LinearMap.toSpanSingleton_apply, MulOpposite.smul_eq_mul_unop]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => htK (by simpa using (hmem 1).mp h1), fun I r hmI hrm hrI => ?_⟩
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy_op h (hsmul r.unop htT)
      ((hmem r).not.mp hrm) htT
    have h1 : 1 - op s * r ∈ m := (hmem _).mpr (by
      simp only [unop_sub, unop_one, unop_mul, unop_op]
      rw [mul_sub, mul_one, ← mul_assoc, sub_eq_iff_eq_add.mpr hs]; exact hk)
    simpa using I.add_mem (hmI h1) (I.mul_mem_left (op s) hrI)
  obtain ⟨ε, he, h1e, -⟩ := exists_local_of_isMaximal (isSemiperfectRing_op hR) hm
  set e := ε.unop with hedef
  have hee : e * e = e := by
    rw [hedef, ← unop_mul, he.isIdempotentElem.eq]
  have h1et : t * (1 - e) ∈ T := by simpa using (hmem _).mp h1e
  set t' := t * e with ht'
  have ht'T : t' ∈ T' := hsmul e htT
  have ht'K : t' ∉ T := fun h0 => htK (by
    simpa [mul_sub, ht'] using T.add_mem h1et h0)
  have hJt : ∀ j ∈ Ring.jacobson R, t' * j ∈ T := by
    intro j hj
    by_contra hjt
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy_op h (hsmul j ht'T) hjt ht'T
    obtain ⟨u, hu⟩ := isUnit_one_sub_mul' (s := s) hj
    have hut : t' * (u : R) = k := by
      rw [hu, mul_sub, mul_one, ← mul_assoc]; exact sub_eq_iff_eq_add.mpr hs
    exact ht'K (by
      have := T.smul_mem (op (↑u⁻¹ : R)) (hut ▸ hk : t' * (u : R) ∈ T)
      rwa [MulOpposite.smul_eq_mul_unop, unop_op, mul_assoc, Units.mul_inv, mul_one] at this)
  have key : ∀ w ∈ lAnn T, w * t' = 0 → w ∈ lAnn T' := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy_op h ht'T ht'K hx
    rw [mul_add, hw k hk, ← mul_assoc, htw, zero_mul, zero_add]
  obtain ⟨y, hyN, hyL⟩ := exists_mem_notMem_of_lt hLN
  have hyK : y ∈ lAnn T := hNK.le hyN
  have hty : y * t' ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := hEM ε (op (y * t')) (op (z * t')) he
    (fun h0 => hty (op_injective (h0.trans op_zero.symm)))
    (by
      apply unop_injective
      rw [unop_mul, unop_op, ← hedef, ht', mul_assoc, mul_assoc, hee])
    fun j hj => by
      apply unop_injective
      have hj' : j.unop ∈ Ring.jacobson R :=
        TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hj)
      rw [unop_mul, unop_op, unop_zero, mul_assoc, hz _ (hJt _ hj')]
  have hc' : z * t' = c.unop * (y * t') := by
    have := congrArg unop hc
    rw [unop_mul, unop_mul, unop_op, unop_op, ← hedef, ht', mul_assoc, mul_assoc, hee] at this
    rw [ht']; exact this
  have hyc : c.unop * y ∈ N := N.smul_mem _ hyN
  have hzyc : z - c.unop * y ∈ lAnn T' := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [sub_mul, hc', mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

variable (hR : IsSemiperfectRing R) (hl : P_92.toPred R) (hr : P_92.toPred Rᵐᵒᵖ)
include hR hl hr

/-- **Continuous both sides: right annihilators turn covers of left ideals into weak covers.** -/
theorem rAnn_wcovBy {K L : Ideal R} (h : K ⋖ L) : rAnn L ⩿ rAnn K := by
  refine ⟨rAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htL, htK⟩ := exists_mem_notMem_of_lt h.lt
  -- the annihilator of `t + K` is a maximal left ideal
  let m : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R t) K
  have hmem : ∀ r, r ∈ m ↔ r * t ∈ K := fun r => by
    simp [m, LinearMap.toSpanSingleton_apply]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => htK (by simpa using (hmem 1).mp h1), fun I r hmI hrm hrI => ?_⟩
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy h (L.mul_mem_left r htL)
      ((hmem r).not.mp hrm) htL
    have h1 : 1 - s * r ∈ m := (hmem _).mpr (by
      rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add.mpr hs]; exact hk)
    simpa using I.add_mem (hmI h1) (I.mul_mem_left s hrI)
  obtain ⟨e, he, h1e, -⟩ := exists_local_of_isMaximal hR hm
  have h1et : (1 - e) * t ∈ K := (hmem _).mp h1e
  set t' := e * t with ht'
  have ht'L : t' ∈ L := L.mul_mem_left e htL
  have ht'K : t' ∉ K := fun h0 => htK (by
    simpa [sub_mul, ht'] using K.add_mem h1et h0)
  have hJt : ∀ j ∈ Ring.jacobson R, j * t' ∈ K := by
    intro j hj
    by_contra hjt
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy h (L.mul_mem_left j ht'L) hjt ht'L
    obtain ⟨u, hu⟩ := isUnit_one_sub_mul (s := s) hj
    have hut : (u : R) * t' = k := by
      rw [hu, sub_mul, one_mul, mul_assoc]; exact sub_eq_iff_eq_add.mpr hs
    exact ht'K (by
      have := K.mul_mem_left (↑u⁻¹ : R) (hut ▸ hk : (u : R) * t' ∈ K)
      rwa [← mul_assoc, Units.inv_mul, one_mul] at this)
  have key : ∀ w ∈ rAnn K, t' * w = 0 → w ∈ rAnn L := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy h ht'L ht'K hx
    rw [add_mul, hw k hk, mul_assoc, htw, mul_zero, add_zero]
  obtain ⟨y, hyN, hyL⟩ := exists_mem_notMem_of_lt hLN
  have hyK : y ∈ rAnn K := hNK.le hyN
  have hty : t' * y ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := exists_eq_mul hR hl hr he hty
    (by rw [ht', ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq])
    (b := t' * z) fun j hj => by rw [← mul_assoc, hz _ (hJt j hj)]
  have hc' : t' * z = t' * y * c := by
    rw [← hc, ht', ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have hyc : y * c ∈ N := by
    have := N.smul_mem (op c) hyN
    rwa [MulOpposite.smul_eq_mul_unop, unop_op] at this
  have hzyc : z - y * c ∈ rAnn L := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [mul_sub, hc', mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- **Continuous both sides: left annihilators turn covers of right ideals into weak covers.** -/
theorem lAnn_wcovBy {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') : lAnn T' ⩿ lAnn T := by
  have hl' : P_92.toPred Rᵐᵒᵖᵐᵒᵖ := P_92.well_defined (RingEquiv.opOp R) hl
  exact lAnn_wcovBy_of hR
    (fun ε a b he ha0 hea hbJ =>
      exists_eq_mul (isSemiperfectRing_op hR) hr hl' he ha0 hea hbJ) h

omit hR hl hr

/-- **`l(r(L)) = L`** for every left ideal of a two-sided Artinian, two-sided continuous ring
(more precisely: finite length on both sides, semiperfect, continuous on both sides). -/
theorem isLeftDualRing_of_continuous [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hl : P_92.toPred R) (hr : P_92.toPred Rᵐᵒᵖ) : IsLeftDualRing R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  intro L
  exact galois_eq (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
    (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
    (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
    rAnn lAnn (fun _ _ h => rAnn_wcovBy hR hl hr h) (fun _ _ h => lAnn_wcovBy hR hl hr h)
    rAnn_bot rAnn_top lAnn_bot lAnn_top le_lAnn_rAnn L

/-- **`r(l(T)) = T`** for every right ideal of a two-sided Artinian, two-sided continuous ring. -/
theorem isRightDualRing_of_continuous [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hl : P_92.toPred R) (hr : P_92.toPred Rᵐᵒᵖ) : IsRightDualRing R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  intro T
  exact galois_eq (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
    (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
    (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
    lAnn rAnn (fun _ _ h => lAnn_wcovBy hR hl hr h) (fun _ _ h => rAnn_wcovBy hR hl hr h)
    lAnn_bot lAnn_top rAnn_bot rAnn_top le_rAnn_lAnn T

/-- **Utumi**: a left and right Artinian, left and right continuous ring is quasi-Frobenius. -/
theorem P_19_of_continuous [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hl : P_92.left R) (hr : P_92.right R) : P_19 R :=
  P_19_of_isNoetherianRing_of_dual inferInstance
    (isLeftDualRing_iff.mpr (isLeftDualRing_of_continuous hl hr))
    (isRightDualRing_iff.mpr (isRightDualRing_of_continuous hl hr))

/-! ### Left Artinian suffices (chain transfer) -/

open Order in
/-- **Chain transfer.**  If `R` is left Artinian and right annihilators send covers of left ideals
to weak covers, then `R_R` is Artinian and Noetherian: a composition series of `_R R` maps to a
chain `0 = r(R) ⩿ ⋯ ⩿ r(0) = R` of right ideals (`IkedaDuality.height_add_height_mono`). -/
theorem isFiniteLength_op_of_rAnn_wcovBy [IsArtinianRing R]
    (h : ∀ K L : Ideal R, K ⋖ L → rAnn L ⩿ rAnn K) :
    IsArtinian Rᵐᵒᵖ R ∧ IsNoetherian Rᵐᵒᵖ R := by
  have hmono := height_add_height_mono (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
    (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
    rAnn h ⊥ ⊤ bot_le
  simp only [rAnn_bot, rAnn_top, height_bot, zero_add, add_zero] at hmono
  have hfin : Module.length Rᵐᵒᵖ R ≠ ⊤ := by
    rw [Module.length_eq_height]
    exact ne_top_of_le_ne_top (by rw [← Module.length_eq_height]; exact Module.length_ne_top)
      hmono
  have := Module.length_ne_top_iff.mp hfin
  exact isFiniteLength_iff_isNoetherian_isArtinian.mp this |>.symm

/-- Right Artinian from Artinian `R_R`. -/
theorem isArtinianRing_op_of_isArtinian (h : IsArtinian Rᵐᵒᵖ R) : IsArtinianRing Rᵐᵒᵖ :=
  isArtinian_of_linearEquiv (unopLinearEquiv R).symm

/-- **Left Artinian + continuous on both sides ⟹ right Artinian.** -/
theorem isArtinianRing_op_of_continuous [IsArtinianRing R] (hl : P_92.toPred R)
    (hr : P_92.toPred Rᵐᵒᵖ) : IsArtinianRing Rᵐᵒᵖ :=
  isArtinianRing_op_of_isArtinian (isFiniteLength_op_of_rAnn_wcovBy
    fun _ _ h => rAnn_wcovBy IsSemiprimaryRing.isSemiperfectRing hl hr h).1

end UtumiQF

end DartLean
