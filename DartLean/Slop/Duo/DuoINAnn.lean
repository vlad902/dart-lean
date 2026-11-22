module

public import DartLean.Slop.Duo.DuoINOre
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.RingProperties.P_106.Meta
public import DartLean.Slop.Duo.DuoINPerfect

@[expose] public section

/-! # ACC on right annihilators, left duo, right IN ⟹ left IN

* `DuoIN.orthogonallyFinite_of_P_89_right` — ACC on right annihilators forbids an infinite
  orthogonal family of nonzero idempotents (`r(1 - e₀ - ⋯ - eₙ₋₁)` strictly ascends).
* `DuoIN.inf_ne_bot_of_indecomposable` (Camillo–Nicholson–Yousif 2000, Cor. 4): an
  indecomposable left duo right IN ring is right uniform.
* `DuoIN.zd` — `N = Z(R_R) = {a | r(a) ≠ 0}`, a two-sided ideal in a right uniform ring;
  `DuoIN.zd_nil` — nilpotent under ACC on right annihilators (Mewborn–Winton on `Rᵐᵒᵖ`).
* `DuoIN.regR_of_dichotomy`: in a right uniform left duo ring where every element
  is left regular or has `a ^ m = 0`, every left regular element is right regular.
* `DuoIN.P_106_left_of_P_89_right` — the rule: decompose into indecomposable central corners,
  build a `DuoIN.QS` on each, and apply `DuoIN.QS.P_106_left`.
-/

universe u

namespace DartLean

namespace DuoIN

open MulOpposite

variable {R : Type u} [Ring R]

theorem op_mul_op_eq_zero_iff {a : Rᵐᵒᵖ} {y : R} : a * op y = 0 ↔ y * a.unop = 0 := by
  constructor
  · intro h
    simpa using congrArg unop h
  · intro h
    apply unop_injective
    simpa using h

/-! ### Step 0: finitely many orthogonal idempotents, corners -/

/-- **ACC on right annihilators ⟹ orthogonally finite.**  For orthogonal nonzero idempotents
`fᵢ` with partial sums `sₙ`, the right annihilators `r(1 - sₙ)` ascend strictly
(`fₙ ∈ r(1 - sₙ₊₁) ∖ r(1 - sₙ)`). -/
theorem orthogonallyFinite_of_P_89_right (h89 : P_89.right R) :
    ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
  rintro ⟨f, hf, hf0⟩
  let s : ℕ → R := fun n => ∑ i ∈ Finset.range n, f i
  have hsucc : ∀ n, s (n + 1) = s n + f n := fun n => Finset.sum_range_succ _ _
  have hfs : ∀ n, f n * s n = 0 := fun n => by
    simp only [s, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi =>
      hf.ortho (Nat.ne_of_gt (Finset.mem_range.mp hi))
  have hsf : ∀ n, s n * f n = 0 := fun n => by
    simp only [s, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i hi =>
      hf.ortho (Nat.ne_of_lt (Finset.mem_range.mp hi))
  have hss : ∀ n, s n * s n = s n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [hsucc, add_mul, mul_add, mul_add, ih, hsf, hfs, (hf.idem n).eq, add_zero, zero_add]
  have h1 : ∀ n, s (n + 1) * s n = s n := fun n => by rw [hsucc, add_mul, hss, hfs, add_zero]
  have h2 : ∀ n, s (n + 1) * f n = f n := fun n => by
    rw [hsucc, add_mul, hsf, (hf.idem n).eq, zero_add]
  let g : ℕ → Set Rᵐᵒᵖ := fun n => {a | ∀ x ∈ ({op (1 - s n)} : Set Rᵐᵒᵖ), a * x = 0}
  have hg : ∀ n a, a ∈ g n ↔ (1 - s n) * a.unop = 0 := fun n a => by
    simp only [g, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    exact op_mul_op_eq_zero_iff
  obtain ⟨n, hn⟩ := h89 g (fun n => ⟨_, rfl⟩) fun n a ha => by
    rw [hg] at ha ⊢
    have hb : a.unop = s n * a.unop := by
      rw [sub_mul, one_mul, sub_eq_zero] at ha
      exact ha
    rw [hb, ← mul_assoc, sub_mul, one_mul, h1, sub_self, zero_mul]
  have hmem : op (f n) ∈ g (n + 1) := by
    rw [hg, unop_op, sub_mul, one_mul, h2, sub_self]
  have := (hg n _).mp (hn hmem)
  rw [unop_op, sub_mul, one_mul, hsf, sub_zero] at this
  exact hf0 n this

/-- ACC on right annihilators passes to corners. -/
theorem P_89_right_corner {e : R} (he : IsIdempotentElem e) (h : P_89.right R) :
    P_89.right he.Corner := by
  have he' : IsIdempotentElem (op e) := by rw [IsIdempotentElem, ← op_mul, he.eq]
  exact P_89.well_defined (opCornerEquiv' he he').symm (MP_7_P_89 he' h)

/-- The corner of a primitive idempotent has only the idempotents `0` and `1`. -/
theorem corner_indecomposable {e : R} (hp : TauCeti.IsPrimitiveIdempotent e)
    (f : hp.isIdempotentElem.Corner) (hf : IsIdempotentElem f) : f = 0 ∨ f = 1 := by
  have hf' : IsIdempotentElem f.val := congrArg Subtype.val hf.eq
  rcases hp.eq_zero_or_eq hf' (Corner.mul_val hp.isIdempotentElem f)
      (Corner.val_mul hp.isIdempotentElem f) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-! ### Step 1: uniformity -/

/-- **Camillo–Nicholson–Yousif 2000, Cor. 4** (indecomposable form): a right IN ring whose only
idempotents are `0` and `1` is right uniform.  A pair of complements `C ⊇ T`, `D ⊇ T'` of right
ideals is `eR`, `(1 - e)R` (right IN ⟹ right quasi-continuous), and `e ∈ {0, 1}`. -/
theorem inf_ne_bot_of_indecomposable (h106 : P_106.right R)
    (hind : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {T T' : Ideal Rᵐᵒᵖ}
    (hT : T ≠ ⊥) (hT' : T' ≠ ⊥) : T ⊓ T' ≠ ⊥ := by
  intro hbot
  have hsplit : IsAnnSplitRing Rᵐᵒᵖ := IkedaNakayama.isAnnSplitRing_of_p106_left h106
  obtain ⟨C, hTC, hCmax⟩ := exists_maximal_disjoint_of_le (a := T) (b := T')
    (disjoint_iff.mpr (by rw [inf_comm]; exact hbot))
  obtain ⟨D, hT'D, hDmax⟩ := exists_maximal_disjoint_of_le (a := T') (b := C) hCmax.1.symm
  have hCmax' : Maximal (fun X : Ideal Rᵐᵒᵖ => Disjoint D X) C :=
    ⟨hDmax.1.symm, fun X hX hCX => hCmax.2 (hX.mono_left hT'D) hCX⟩
  obtain ⟨e, he, hCe, hDe⟩ := exists_isIdempotentElem_of_maximal_disjoint hsplit hDmax hCmax'
  have he' : IsIdempotentElem e.unop := by rw [IsIdempotentElem, ← unop_mul, he.eq]
  rcases hind _ he' with h | h
  · have h0 : e = 0 := unop_injective h
    apply hT
    rw [eq_bot_iff]
    refine hTC.trans ?_
    rw [hCe, h0, Ideal.span_singleton_eq_bot.mpr rfl]
  · have h1 : e = 1 := unop_injective h
    apply hT'
    rw [eq_bot_iff]
    refine hT'D.trans ?_
    rw [hDe, h1, sub_self, Ideal.span_singleton_eq_bot.mpr rfl]

/-- Right uniformity, elementwise: `yR ∩ wR ≠ 0` for `y, w ≠ 0`. -/
theorem exists_mul_eq_mul_of_uniform
    (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥) {y w : R} (hy : y ≠ 0)
    (hw : w ≠ 0) : ∃ r s : R, y * r = w * s ∧ y * r ≠ 0 := by
  have hne : ∀ v : R, v ≠ 0 → Ideal.span ({op v} : Set Rᵐᵒᵖ) ≠ ⊥ := fun v hv hc => by
    have : op v ∈ Ideal.span ({op v} : Set Rᵐᵒᵖ) := Ideal.mem_span_singleton_self _
    rw [hc, Submodule.mem_bot] at this
    exact hv (op_injective (by simpa using this))
  obtain ⟨z, ⟨hzy, hzw⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hU _ _ (hne y hy) (hne w hw))
  obtain ⟨r, hr⟩ := mem_span_op.mp hzy
  obtain ⟨s, hs⟩ := mem_span_op.mp hzw
  refine ⟨r, s, hr.symm.trans hs, ?_⟩
  rw [← hr]
  exact fun h => hz0 (unop_injective (by simpa using h))

/-! ### Step 2: the right singular ideal -/

section Zd

variable [Nontrivial R]

/-- `N = {a | ∃ y ≠ 0, a y = 0}` (`= Z(R_R)` in a right uniform ring), a left ideal. -/
def zd (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥) : Ideal R where
  carrier := {a | ∃ y : R, y ≠ 0 ∧ a * y = 0}
  zero_mem' := ⟨1, one_ne_zero, zero_mul 1⟩
  add_mem' := by
    rintro a b ⟨y, hy, hay⟩ ⟨w, hw, hbw⟩
    obtain ⟨r, s, hrs, hne⟩ := exists_mul_eq_mul_of_uniform hU hy hw
    refine ⟨y * r, hne, ?_⟩
    rw [add_mul, ← mul_assoc, hay, zero_mul, hrs, ← mul_assoc, hbw, zero_mul, add_zero]
  smul_mem' c a := by
    rintro ⟨y, hy, hay⟩
    exact ⟨y, hy, by rw [smul_eq_mul, mul_assoc, hay, mul_zero]⟩

variable {hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥}

theorem mem_zd {a : R} : a ∈ zd hU ↔ ∃ y : R, y ≠ 0 ∧ a * y = 0 := Iff.rfl

theorem zd_mul_mem_right {a : R} (ha : a ∈ zd hU) (c : R) : a * c ∈ zd hU := by
  obtain ⟨y, hy, hay⟩ := ha
  by_cases hc : c = 0
  · rw [hc, mul_zero]
    exact (zd hU).zero_mem
  obtain ⟨r, s, hrs, hne⟩ := exists_mul_eq_mul_of_uniform hU hc hy
  refine ⟨r, fun hr => hne (by rw [hr, mul_zero]), ?_⟩
  rw [mul_assoc, hrs, ← mul_assoc, hay, zero_mul]

/-- `N`, seen as a left ideal of `Rᵐᵒᵖ`. -/
def zdOp (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥) : Ideal Rᵐᵒᵖ where
  carrier := {z | z.unop ∈ zd hU}
  zero_mem' := (zd hU).zero_mem
  add_mem' ha hb := (zd hU).add_mem ha hb
  smul_mem' c z hz := by
    change z.unop * c.unop ∈ zd hU
    exact zd_mul_mem_right hz _

theorem op_list_prod_mem (l : List R) (hl : ∀ a ∈ l, a ∈ zd hU) :
    op l.prod ∈ zdOp hU ^ l.length := by
  induction l with
  | nil =>
    rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons x t ih =>
    rw [List.prod_cons, op_mul, List.length_cons, Submodule.pow_succ]
    exact Ideal.mul_mem_mul (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
      (hl x List.mem_cons_self)

instance zdOp_isTwoSided : (zdOp hU).IsTwoSided :=
  ⟨fun {z} r hz => by
    change r.unop * z.unop ∈ zd hU
    exact (zd hU).mul_mem_left _ hz⟩

/-- **`N` is nilpotent** under ACC on right annihilators (Mewborn–Winton, Lam 7.15, applied to
`Rᵐᵒᵖ`; right uniformity makes every nonzero right annihilator essential). -/
theorem zdOp_pow_eq_bot (h89 : P_89.right R) : ∃ m : ℕ, zdOp hU ^ m = ⊥ := by
  have hacc := wellFoundedGT_leftAnnihilatorPoset (R := Rᵐᵒᵖ) h89
  obtain ⟨m, hm⟩ := isNilpotent_of_wellFoundedGT_leftAnnihilator hacc (I := zdOp hU)
    (fun z hz r => by
      change r.unop * z.unop ∈ zd hU
      exact (zd hU).mul_mem_left _ hz)
    (fun z hz K hK => by
      refine hU _ _ ?_ hK
      obtain ⟨y, hy, hzy⟩ := hz
      intro hc
      have : op y ∈ leftAnnihilator ({z} : Set Rᵐᵒᵖ) := by
        rw [mem_leftAnnihilator]
        rintro x rfl
        exact op_mul_op_eq_zero_iff.mpr hzy
      rw [hc, Submodule.mem_bot] at this
      exact hy (op_injective (by simpa using this)))
  exact ⟨m, by rw [hm, Submodule.zero_eq_bot]⟩

theorem zd_nil_of_pow {m : ℕ} (hm : zdOp hU ^ m = ⊥) :
    ∀ l : List R, (∀ a ∈ l, a ∈ zd hU) → l.length = m → l.prod = 0 := by
  intro l hl hlen
  have := op_list_prod_mem l hl
  rw [hlen, hm, Submodule.mem_bot] at this
  exact op_injective (by simpa using this)

theorem zd_nil (h89 : P_89.right R) :
    ∃ m : ℕ, ∀ l : List R, (∀ a ∈ l, a ∈ zd hU) → l.length = m → l.prod = 0 :=
  let ⟨m, hm⟩ := zdOp_pow_eq_bot h89
  ⟨m, zd_nil_of_pow hm⟩

theorem zd_regL {x : R} (hx : x ∉ zd hU) (y : R) (hxy : x * y = 0) : y = 0 := by
  by_contra hy
  exact hx ⟨y, hy, hxy⟩

theorem zd_dichotomy {m : ℕ} (hm : ∀ l : List R, (∀ a ∈ l, a ∈ zd hU) → l.length = m → l.prod = 0)
    (a : R) : (∀ y, a * y = 0 → y = 0) ∨ a ^ m = 0 := by
  by_cases ha : a ∈ zd hU
  · right
    have := hm (List.replicate m a) (fun b hb => (List.eq_of_mem_replicate hb) ▸ ha) (by simp)
    simpa [List.prod_replicate] using this
  · exact Or.inl (zd_regL ha)

end Zd

/-! ### Step 3: left regular implies right regular -/

theorem pow_reg {x : R} (hx : ∀ y, x * y = 0 → y = 0) (k : ℕ) :
    ∀ y, x ^ k * y = 0 → y = 0 := by
  induction k with
  | zero => intro y h; simpa using h
  | succ k ih =>
    intro y h
    rw [pow_succ', mul_assoc] at h
    exact ih _ (hx _ h)

/-- `R` left duo and right uniform; every element is left regular or has
`a ^ m = 0`.  Then a left regular `x` is right regular: `w x^{m+1} = 0` gives `w x = a w` and
`w x^m = a^m w = 0`, so `l(x^{m+1}) = l(x^m)`, and `Rx^m ∩ l(x) = 0`. -/
theorem regR_of_dichotomy [Nontrivial R] (h84 : P_84.left R)
    (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥) {m : ℕ}
    (hdich : ∀ a : R, (∀ y, a * y = 0 → y = 0) ∨ a ^ m = 0) {x : R}
    (hx : ∀ y, x * y = 0 → y = 0) (y : R) (hyx : y * x = 0) : y = 0 := by
  have hB1 : ∀ w : R, w * x ^ (m + 1) = 0 → w * x ^ m = 0 := by
    intro w hw
    obtain ⟨a, ha⟩ := duoL h84 w x
    have hpow : ∀ k, w * x ^ k = a ^ k * w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ha, ← mul_assoc, ← pow_succ]
    rcases hdich a with hreg | hnil
    · rw [hpow] at hw
      rw [pow_reg hreg _ _ hw, zero_mul]
    · rw [hpow, hnil, zero_mul]
  by_contra hy
  have hxm : x ^ m ≠ 0 := fun h => one_ne_zero (pow_reg hx m 1 (by rw [h, zero_mul]))
  obtain ⟨r, s, hrs, hne⟩ := exists_mul_eq_mul_of_uniform hU hy hxm
  obtain ⟨c, hc⟩ := duoL h84 (x ^ m) s
  obtain ⟨r', hr'⟩ := duoL h84 y r
  have h1 : c * x ^ (m + 1) = 0 := by
    rw [pow_succ, ← mul_assoc, ← hc, ← hrs, hr', mul_assoc, hyx, mul_zero]
  exact hne (by rw [hrs, hc, hB1 c h1])

/-! ### The rule -/

/-- The indecomposable case: build a `DuoIN.QS` with `N = Z(R_R)`. -/
theorem P_106_left_of_indecomposable [Nontrivial R] (h84 : P_84.left R) (h106 : P_106.right R)
    (h89 : P_89.right R) (hind : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    P_106.left R := by
  have hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥ := fun T T' hT hT' =>
    inf_ne_bot_of_indecomposable h106 hind hT hT'
  obtain ⟨m, hm⟩ := zd_nil (hU := hU) h89
  have hregL : ∀ x ∉ zd hU, ∀ y : R, x * y = 0 → y = 0 := fun x hx => zd_regL hx
  have hdich := zd_dichotomy hm
  let σ : QS R :=
    { h84 := h84
      h106 := h106
      N := zd hU
      mul_mem_right := fun a ha r => zd_mul_mem_right ha r
      one_notMem := fun ⟨y, hy, h1⟩ => hy (by simpa using h1)
      m := m
      nil := hm
      regL := hregL
      regR := fun x hx y hyx => regR_of_dichotomy h84 hU hdich (hregL x hx) y hyx }
  exact σ.P_106_left

/-- A left duo, right IN ring with ACC on right annihilators is left IN. -/
theorem P_106_left_of_P_89_right (h84 : P_84.left R) (h106 : P_106.right R)
    (h89 : P_89.right R) : P_106.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro B C a
    exact ⟨fun _ => ⟨0, 0, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨n, ε, hco, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (orthogonallyFinite_of_P_89_right h89)
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (comm_of_duo h84 (hco.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hco.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_106 (fun i => (hco.idem i).Corner)
    (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
  have hp := hprim i
  have : Nontrivial (hco.idem i).Corner :=
    ⟨⟨0, 1, fun h => hp.ne_zero (congrArg Subtype.val h).symm⟩⟩
  exact P_106_left_of_indecomposable (MP_7_P_84 (hco.idem i) h84)
    (P_106_right_corner (hco.idem i) (comm_of_duo h84 (hco.idem i)) h106)
    (P_89_right_corner (hco.idem i) h89) (corner_indecomposable hp)

end DuoIN

end DartLean
