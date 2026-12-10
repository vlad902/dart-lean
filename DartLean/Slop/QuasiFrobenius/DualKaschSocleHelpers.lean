module

public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.RingTheorems.T_100168
public import DartLean.Slop.Socle.LoewyLength
public import DartLean.Slop.QuasiFrobenius.UtumiArtinianQF

@[expose] public section

universe u

namespace DartLean

/-! # Right dual rings: essential left socle and left Kasch (Yousif–Zhou 2003)

Engines of `T_100909` and `T_100910`, after M. F. Yousif, Y. Zhou, *Pseudo-Frobenius rings:
characterizations and questions*, Comm. Algebra 31 (2003) 4473–4484, Corollaries 11 and 17.

* `exists_mul_ne_zero_mul_jacobson` — **right dual ⟹ `l(J)` essential as a left ideal**
  (Y. Zhou, J. Aust. Math. Soc. 73 (2002), Thm 3.2(2)), elementwise: every `a ≠ 0` has
  `ra ≠ 0` with `raJ = 0`.  No other hypothesis.
* `exists_mul_ne_zero_jacobson_mul` — **right dual ∧ left Kasch ⟹ `J ⊆ Z_r`**: every `j ∈ J` has
  essential right annihilator.
* `P_101_left_of_P_91_right_of_P_81_left` — right dual ∧ left Kasch ⟹ essential left socle.
* `P_81_left_of_P_24_of_rightAnn` — the counting half of `MinInjKasch.P_81_left_of_P_25` with the
  semiperfect input replaced by its only use: every maximal right ideal is `r(k)` for a minimal
  left ideal `Rk`.
* `P_81_left_of_P_24_of_P_91_right_of_P_95_right` — semilocal ∧ right dual ∧ right P-injective ⟹
  left Kasch.
-/

namespace DualKaschSocle

open MulOpposite MinInjKasch SimpleInjectiveQF

variable {R : Type u} [Ring R]

/-- **Right dual ⟹ `l(J)` is essential in `_RR`** (Zhou 2002, Thm 3.2(2)), elementwise.  If
`l(aJ) = l(a)` then right duality at the right ideal `aJ` gives `a ∈ rl(aJ) = aJ`, so `a = aj`
with `j ∈ J`, and `a = 0` (Nakayama). -/
theorem exists_mul_ne_zero_mul_jacobson (h91 : P_91.right R) {a : R} (ha : a ≠ 0) :
    ∃ r : R, r * a ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, r * a * j = 0 := by
  set J := Ring.jacobson R
  by_contra hcon
  push Not at hcon
  -- the right ideal `aJ`, as a left ideal of `Rᵐᵒᵖ`
  set B : Ideal Rᵐᵒᵖ := Ideal.span {x | ∃ j ∈ J, x = op (a * j)}
  have hB : ∀ x ∈ B, ∃ j ∈ J, x.unop = a * j := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨j, hj, rfl⟩
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨j₁, hj₁, h₁⟩ := hx
      obtain ⟨j₂, hj₂, h₂⟩ := hy
      exact ⟨j₁ + j₂, J.add_mem hj₁ hj₂, by rw [unop_add, h₁, h₂, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨j, hj, h⟩ := hx
      refine ⟨j * r.unop, J.mul_mem_right _ hj, ?_⟩
      rw [smul_eq_mul, unop_mul, h, mul_assoc]
  have hmem : op a ∈ ((B : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) := by
    rw [← h91 B]
    intro y hy
    have : y.unop * a = 0 := by
      by_contra hne
      obtain ⟨j, hj, hne'⟩ := hcon y.unop hne
      apply hne'
      have := hy (op (a * j)) (Ideal.subset_span ⟨j, hj, rfl⟩)
      have := congrArg unop this
      simpa [mul_assoc] using this
    rw [← op_unop y, ← op_mul, this, op_zero]
  obtain ⟨j, hj, hja⟩ := hB _ hmem
  have h0 : a * (1 - j) = 0 := by rw [mul_sub, mul_one, ← hja, unop_op, sub_self]
  obtain ⟨u, hu⟩ := UtumiQF.isUnit_one_sub_mul (s := 1) hj
  rw [one_mul] at hu
  apply ha
  calc a = a * (1 - j) * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    _ = 0 := by rw [h0, zero_mul]

/-- **Right dual ∧ left Kasch ⟹ `J ⊆ Z_r`**, elementwise: for `j ∈ J` and `y ≠ 0` some `ys ≠ 0`
has `j y s = 0`.  Otherwise `yR ∩ r(j) = 0`; the left ideal `L = Rj + l(y)` then has
`r(L) = r(j) ∩ rl(yR) = r(j) ∩ yR = 0`, so `L = R` (left Kasch: a proper `L` lies in a maximal
`m`, and `r(m) ≠ 0`).  Then `1 = cj + z` with `zy = 0`, and `y = (1 - cj)⁻¹ z y = 0`. -/
theorem exists_mul_ne_zero_jacobson_mul (h91 : P_91.right R) (h81 : P_81.left R)
    {j : R} (hj : j ∈ Ring.jacobson R) {y : R} (hy : y ≠ 0) :
    ∃ s : R, y * s ≠ 0 ∧ j * (y * s) = 0 := by
  by_contra hcon
  push Not at hcon
  set L : Ideal R := Ideal.span {j} ⊔ leftAnnihilator ({y} : Set R)
  have hL : L = ⊤ := by
    by_contra hL
    obtain ⟨m, hm, hLm⟩ := Ideal.exists_le_maximal L hL
    obtain ⟨k, hk, hkm⟩ := exists_kasch_elem h81 hm
    have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
    have hmem : op k ∈ ((Ideal.span {op y} : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) := by
      rw [← h91 (Ideal.span {op y})]
      intro w hw
      have h1 : w.unop * y = 0 := by
        have := congrArg unop (hw (op y) (Ideal.subset_span rfl))
        simpa using this
      have h2 : w.unop * k = 0 := (hkm _).2 (hLm (Submodule.mem_sup_right (by simpa using h1)))
      rw [← op_unop w, ← op_mul, h2, op_zero]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hk' : k = y * c.unop := by
      have := congrArg unop hc
      simpa [smul_eq_mul] using this.symm
    have hjk : j * k = 0 :=
      (hkm j).2 (hLm (Submodule.mem_sup_left (Ideal.subset_span rfl)))
    rw [hk'] at hjk hk0
    exact hk0 (by_contra fun h => hcon _ h hjk)
  have h1 : (1 : R) ∈ L := hL ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  have hvy : v * y = 0 := by simpa using hv
  have hv' : v = 1 - c * j := by rw [← huv]; abel
  obtain ⟨w, hw⟩ := UtumiQF.isUnit_one_sub_mul (s := c) hj
  apply hy
  calc y = ↑w⁻¹ * (v * y) := by rw [hv', ← hw, ← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hvy, mul_zero]

/-- **Right dual ∧ left Kasch ⟹ `J l(J) = 0`.**  For `j ∈ J` the right annihilator `r(j)` is an
essential right ideal (`exists_mul_ne_zero_jacobson_mul`), so it contains the right socle, which
is `l(J)` because `R` is semilocal (`T_100168`). -/
theorem jacobson_mul_eq_zero (h91 : P_91.right R) (h81 : P_81.left R) (h24 : P_24 R)
    {b : R} (hb : ∀ j ∈ Ring.jacobson R, b * j = 0) {j : R} (hj : j ∈ Ring.jacobson R) :
    j * b = 0 := by
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    DartLean.isSemisimpleRing_quotient_jacobson_of_P_24 (R := Rᵐᵒᵖ) (P_24.symmetric h24)
  have hE : IsEssential (leftAnnihilator ({op j} : Set Rᵐᵒᵖ)) := by
    intro K hK
    obtain ⟨w, hwK, hw0⟩ := (Submodule.ne_bot_iff K).1 hK
    obtain ⟨s, hs0, hjs⟩ := exists_mul_ne_zero_jacobson_mul h91 h81 hj
      (y := w.unop) (by simpa using hw0)
    refine (Submodule.ne_bot_iff _).2 ⟨op s * w, ⟨?_, K.smul_mem (op s) hwK⟩, ?_⟩
    · refine fun x hx => ?_
      rw [Set.mem_singleton_iff.1 hx, ← op_unop w, ← op_mul, ← op_mul, hjs, op_zero]
    · rw [← op_unop w, ← op_mul]
      exact fun h => hs0 (op_injective (h.trans op_zero.symm))
  have hbS : op b ∈ Ring.socle Rᵐᵒᵖ := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson]
    refine mem_rightAnnihilatorIdeal.2 fun j' hj' => ?_
    rw [← op_unop j', ← op_mul, hb _ (TauCeti.Ring.mem_jacobson_mulOpposite_iff.1 hj'), op_zero]
  have := socle_le_of_isEssential hE hbS
  simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq] at this
  have := congrArg unop this
  simpa using this

/-- **Yousif–Zhou 2003, Cor. 11(2), essential-left-socle part**: a right dual, left Kasch ring
has essential left socle.  For `a ≠ 0` take `b = ra ≠ 0` with `bJ = 0`
(`exists_mul_ne_zero_mul_jacobson`); then `Jb = 0` (`jacobson_mul_eq_zero`), so
`b ∈ r(J) = Sl` (`R` is semilocal by `T_100168`). -/
theorem P_101_left_of_P_91_right_of_P_81_left (h91 : P_91.right R) (h81 : P_81.left R) :
    P_101.left R := by
  have h24 : P_24 R := (T_100168 ⟨h91, h81⟩).1.1
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := DartLean.isSemisimpleRing_quotient_jacobson_of_P_24 h24
  intro K hK
  obtain ⟨a, haK, ha0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨r, hr0, hrJ⟩ := exists_mul_ne_zero_mul_jacobson h91 ha0
  refine (Submodule.ne_bot_iff _).2 ⟨r * a, ⟨?_, K.smul_mem r haK⟩, hr0⟩
  change r * a ∈ Ring.socle R
  rw [socle_eq_rightAnnihilatorIdeal_jacobson]
  exact mem_rightAnnihilatorIdeal.2 fun j hj => jacobson_mul_eq_zero h91 h81 h24 hrJ hj

/-- The counting half of `MinInjKasch.P_81_left_of_P_25` (N-Y Theorem 3.12(1), mirrored): a
semilocal left mininjective ring in which every maximal right ideal is `r(k)` for a minimal left
ideal `Rk` is left Kasch.  (`P_81_left_of_P_25` gets `hex` from semiperfectness and essential
left socle; the counting itself only needs `P_24`.)  The proof is
`MinInjKasch.P_81_left_of_P_24_of_rightAnn`. -/
theorem P_81_left_of_P_24_of_rightAnn (h24 : P_24 R) (hmi : P_179.left R)
    (hex : ∀ T : Ideal Rᵐᵒᵖ, T.IsMaximal →
      ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ y : R, k * y = 0 ↔ op y ∈ T) :
    P_81.left R :=
  MinInjKasch.P_81_left_of_P_24_of_rightAnn h24 hmi hex

/-- **Right dual ∧ right mininjective: every maximal right ideal is `r(k)` with `Rk` minimal.**
Right duality gives `l(T) ≠ 0`; for `0 ≠ k ∈ l(T)`, `T ⊆ r(k) ≠ R`, so `r(k) = T` and `kR ≅ R ⧸ T`
is simple.  For `yk ≠ 0`, also `r(yk) = T`, so `(yk)R` is simple and right mininjectivity at
`(yk)R` (`r(yk) ⊆ r(k)`) gives `k ∈ R yk`: `Rk` is minimal (N-Y 1997, Thm 1.14). -/
theorem exists_isAtom_rightAnn_eq (h91 : P_91.right R) (hmi : P_179.right R)
    {T : Ideal Rᵐᵒᵖ} (hT : T.IsMaximal) :
    ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ y : R, k * y = 0 ↔ op y ∈ T := by
  -- `T` is the left annihilator (in `Rᵐᵒᵖ`) of any `op s` with `s ≠ 0` and `T ⊆ r(s)`
  have hmaxAnn : ∀ s : R, s ≠ 0 → T ≤ leftAnnihilator ({op s} : Set Rᵐᵒᵖ) →
      leftAnnihilator ({op s} : Set Rᵐᵒᵖ) = T := by
    intro s hs hle
    refine (hT.eq_of_le ?_ hle).symm
    intro htop
    have : (1 : Rᵐᵒᵖ) ∈ leftAnnihilator ({op s} : Set Rᵐᵒᵖ) := htop ▸ trivial
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, one_mul] at this
    exact hs (op_injective (this.trans op_zero.symm))
  -- a nonzero element of `l(T)`
  have hex : ∃ k : R, k ≠ 0 ∧ T ≤ leftAnnihilator ({op k} : Set Rᵐᵒᵖ) := by
    by_contra hcon
    push Not at hcon
    apply hT.ne_top
    rw [Ideal.eq_top_iff_one, ← SetLike.mem_coe, ← h91 T]
    intro y hy
    by_contra hy1
    rw [one_mul] at hy1
    apply hcon y.unop (fun h => hy1 (by rw [← op_unop y, h, op_zero]))
    intro z hz
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, op_unop]
    exact hy z hz
  obtain ⟨k, hk0, hkT⟩ := hex
  have hkeq := hmaxAnn k hk0 hkT
  have hiff : ∀ y : R, k * y = 0 ↔ op y ∈ T := fun y => by
    rw [← hkeq]
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h; rw [← op_mul, h, op_zero]
    · intro h; exact op_injective (by rw [op_mul, h, op_zero])
  refine ⟨k, isAtom_span_of_forall hk0 fun y hy => ?_, hiff⟩
  -- `r(yk) = T`, so `(yk)R` is a minimal right ideal
  have hyeq := hmaxAnn (y * k) hy (by
    intro z hz
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    have := (hiff z.unop).2 (by simpa using hz)
    rw [← op_unop z, ← op_mul, mul_assoc, this, mul_zero, op_zero])
  have hatom : IsAtom (Ideal.span ({op (y * k)} : Set Rᵐᵒᵖ)) := by
    have hm : (leftAnnihilator ({op (y * k)} : Set Rᵐᵒᵖ)).IsMaximal := hyeq ▸ hT
    refine isAtom_span_of_forall (fun h => hy (op_injective (h.trans op_zero.symm))) fun x hx => ?_
    have hxm : x ∉ leftAnnihilator ({op (y * k)} : Set Rᵐᵒᵖ) := by simpa using hx
    obtain ⟨c, i, hi, hci⟩ := hm.exists_inv hxm
    refine ⟨c, ?_⟩
    have hi' : i * op (y * k) = 0 := by simpa using hi
    calc c * (x * op (y * k)) = (c * x + i) * op (y * k) := by rw [add_mul, hi', add_zero, mul_assoc]
      _ = op (y * k) := by rw [hci, one_mul]
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (op (y * k)) (op k) hatom fun x hx => by
    have hxT : x ∈ T := by rw [← hyeq]; simpa using hx
    have := (hiff x.unop).2 (by simpa using hxT)
    rw [← op_unop x, ← op_mul, this, op_zero]
  refine ⟨c.unop, ?_⟩
  have := congrArg unop hc
  simp only [unop_op, unop_mul] at this
  exact this.symm

/-- **Yousif–Zhou 2003, Cor. 17(2), left Kasch part**: a semilocal, right dual, right P-injective
ring is left Kasch.  Right duality gives left P-injectivity (`T_475_mirror`), hence left
mininjectivity; right P-injectivity gives right mininjectivity; then
`exists_isAtom_rightAnn_eq` feeds the count `P_81_left_of_P_24_of_rightAnn`. -/
theorem P_81_left_of_P_24_of_P_91_right_of_P_95_right (h24 : P_24 R) (h91 : P_91.right R)
    (h95 : P_95.right R) : P_81.left R :=
  P_81_left_of_P_24_of_rightAnn h24 (P_179_left_of_P_95 (T_475_mirror h91))
    fun _ hT => exists_isAtom_rightAnn_eq h91 (P_179_left_of_P_95 (R := Rᵐᵒᵖ) h95) hT

end DualKaschSocle

end DartLean
