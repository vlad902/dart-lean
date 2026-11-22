module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.ChainConditions.CampsDicks
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Localization.OreCentralMultiple


@[expose] public section

universe u

namespace DartLean

/-! # Bezout ⟹ Ore criteria (T_100916, T_100917, T_100921)

* `exists_mul_eq_mul_ne_zero`: finite left uniform dimension makes `R y` essential whenever
  `l(y) = 0` (the left ideal `R y ≅ R` has full uniform dimension).
* `P_94_left_of_sb`: in a ring with stable range 1, finite left uniform dimension and
  left Bezout, the left Ore condition holds as soon as `y w = 0 ⟹ w = 0` whenever `d` and `y d` are
  regular.  For regular `s` and any `a`, write `R a + R s = R d`, `a = x d`, `s = y d`,
  `d = α a + β s`.  Then `r(d) = 0` and `l(y) = 0` (from `s`), `l(d) = 0` (`R y` is essential and
  meets `l(d)` trivially), so `α x + β y = 1`; stable range 1 gives a unit `u = x + t β y`, so
  `a = u d - t β s`, and `s' = y u⁻¹` (regular by the hypothesis) has
  `s' a = (1 - y u⁻¹ t β) s`.
* `H_of_P_85_right` (T_100916) and `H_of_P_94_right` (T_100917) supply the hypothesis of
  `P_94_left_of_sb`.
* Left chain rings (T_100921): `exists_common_ann`, `exists_ann_mul`, `exists_max`,
  `colInj_of_rowInj` (a square matrix killed by no nonzero row vector is killed by no nonzero
  column vector, given `l(a) = 0 ⟹ r(a) = 0` in the ring), and `rightReg_of_leftReg`
  (local left chain + weak right ACCP ⟹ `l(a) = 0 ⟹ r(a) = 0`).
-/

namespace BezoutOre

variable {R : Type u} [Ring R]

/-- **`R y` is essential** when `l(y) = 0` and `R` has finite left uniform dimension: every
nonzero `w` has a nonzero left multiple in `R y`. -/
theorem exists_mul_eq_mul_ne_zero (hdim : HasFiniteUniformDimension R R) {y : R}
    (hy : ∀ z : R, z * y = 0 → z = 0) {w : R} (hw : w ≠ 0) :
    ∃ p q : R, p * y = q * w ∧ p * y ≠ 0 := by
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R y with hf
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact hy z (by simpa [hf] using hz)
  set A : Submodule R R := (⊤ : Submodule R R).map f with hA
  set K : Submodule R R := Submodule.span R {w} with hK
  have hK0 : K ≠ ⊥ := by
    rw [hK, Ne, Submodule.span_singleton_eq_bot]; exact hw
  by_contra hcon
  push Not at hcon
  have hdis : Disjoint A K := by
    rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨p, -, rfl⟩ := Submodule.mem_map.mp hxA
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hxK
    have hpq : p * y = q * w := by simpa [hf] using hq.symm
    by_contra hne
    exact hne (by simpa [hf] using hcon p q hpq)
  obtain ⟨n, E, hn, hE, -⟩ := exists_isUniformSum_udim hdim
  have hchain : HasIndepChain n A := (hE.hasIndepChain.mono le_top).map hfinj
  have h1 : udim R R ≤ udimIn A := hn ▸ hasIndepChain_le_udimIn hchain
  have h2 := CampsDicks.udimIn_lt_udimIn_sup hdim hdis hK0
  exact (h1.trans_lt (h2.trans_le (udimIn_le_udim (A ⊔ K)))).false

/-- The opposite-ring form: if `r(d) = 0` and `R` has finite *right* uniform dimension, every
nonzero `w` has a nonzero right multiple in `d R`. -/
theorem exists_mul_eq_mul_ne_zero_right (hdim : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ) {d : R}
    (hd : ∀ z : R, d * z = 0 → z = 0) {w : R} (hw : w ≠ 0) :
    ∃ p q : R, d * p = w * q ∧ d * p ≠ 0 := by
  obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero hdim (y := MulOpposite.op d)
    (fun z hz => by
      have := hd z.unop (by simpa using congrArg MulOpposite.unop hz)
      simpa using congrArg MulOpposite.op this)
    (w := MulOpposite.op w) (by simpa using hw)
  refine ⟨p.unop, q.unop, by simpa using congrArg MulOpposite.unop hpq, fun h => hne ?_⟩
  simpa using congrArg MulOpposite.op h

/-- Stable range 1, finite left uniform dimension and left Bezout reduce the left
Ore condition to: `y w = 0 ⟹ w = 0` whenever `d` and `y d` are regular. -/
theorem P_94_left_of_sb (h27 : P_27 R) (hdim : HasFiniteUniformDimension R R) [IsBezout R]
    (H : ∀ d y : R, d ∈ nonZeroDivisors R → y * d ∈ nonZeroDivisors R →
      ∀ w : R, y * w = 0 → w = 0) : P_94.left R := by
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  obtain ⟨hsR, hsL⟩ := mem_nonZeroDivisors_iff.mp s.property
  -- `R a + R s = R d`
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {a} ⊔ Ideal.span {(s : R)})
    ((Submodule.fg_span_singleton a).sup (Submodule.fg_span_singleton _))).principal
  have hmem : ∀ z, z ∈ Ideal.span {a} ⊔ Ideal.span {(s : R)} ↔ ∃ c, c * d = z := fun z => by
    rw [hd]; exact Ideal.mem_span_singleton'
  obtain ⟨x, hx⟩ := (hmem a).mp (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
  obtain ⟨y, hy⟩ := (hmem s).mp (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨m₁, hm₁, m₂, hm₂, hαβ⟩ := Submodule.mem_sup.mp ((hmem d).mpr ⟨1, one_mul d⟩)
  obtain ⟨α, rfl⟩ := Ideal.mem_span_singleton'.mp hm₁
  obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.mp hm₂
  -- `r(d) = 0`, `l(y) = 0`
  have hdR : ∀ w, d * w = 0 → w = 0 := fun w hw =>
    hsR w (by rw [← hy, mul_assoc, hw, mul_zero])
  have hyL : ∀ z, z * y = 0 → z = 0 := fun z hz =>
    hsL z (by rw [← hy, ← mul_assoc, hz, zero_mul])
  -- `l(d) = 0`
  have hdL : ∀ w, w * d = 0 → w = 0 := by
    intro w hw
    by_contra hw0
    obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero hdim hyL hw0
    have : p = 0 := hsL p (by rw [← hy, ← mul_assoc, hpq, mul_assoc, hw, mul_zero])
    exact hne (by rw [this, zero_mul])
  have hdreg : d ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff.mpr ⟨hdR, hdL⟩
  have hyd : y * d ∈ nonZeroDivisors R := by rw [hy]; exact s.property
  have hyR : ∀ w, y * w = 0 → w = 0 := H d y hdreg hyd
  -- `α x + β y = 1`
  have h1 : α * x + β * y = 1 := by
    have : (α * x + β * y - 1) * d = 0 := by
      calc (α * x + β * y - 1) * d = α * (x * d) + β * (y * d) - d := by noncomm_ring
        _ = 0 := by rw [hx, hy, hαβ, sub_self]
    exact sub_eq_zero.mp (hdL _ this)
  obtain ⟨t, ⟨u, hu⟩⟩ := h27 x (β * y) α h1
  -- `a = u d - t β s`
  have hud : (u : R) * d = a + t * β * s := by
    rw [hu, add_mul, hx, ← hy]; noncomm_ring
  have hs'reg : y * ↑u⁻¹ ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff.mpr ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have := hyR _ (by rw [← mul_assoc]; exact hw)
      simpa using congrArg (fun z => (u : R) * z) this
    · have := hyL _ (by
        have := congrArg (fun z => z * (u : R)) hw
        simpa [mul_assoc] using this)
      exact this
  refine ⟨⟨_, hs'reg⟩, 1 - y * ↑u⁻¹ * (t * β), ?_⟩
  have ha : a = u * d - t * β * s := by rw [hud]; abel
  simp only
  rw [ha, mul_sub, ← mul_assoc, mul_assoc y, Units.inv_mul, mul_one, hy]
  noncomm_ring

/-- **T_100916 core**: with finite right uniform dimension, `d R` is essential for regular `d`, so
`y d` regular forces `r(y) = 0`. -/
theorem H_of_P_85_right (hdim : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ) (d y : R)
    (hd : d ∈ nonZeroDivisors R) (hyd : y * d ∈ nonZeroDivisors R) (w : R) (hw : y * w = 0) :
    w = 0 := by
  by_contra hw0
  obtain ⟨p, q, hpq, hne⟩ :=
    exists_mul_eq_mul_ne_zero_right hdim (mem_nonZeroDivisors_iff.mp hd).1 hw0
  have : p = 0 := (mem_nonZeroDivisors_iff.mp hyd).1 p (by
    rw [mul_assoc, hpq, ← mul_assoc, hw, zero_mul])
  exact hne (by rw [this, mul_zero])

/-- **T_100917 core**: the right Ore condition at `(d, w)` gives `w d' = d w'` with `d'` regular, so
`y d` regular forces `r(y) = 0`. -/
theorem H_of_P_94_right (hore : P_94.right R) (d y : R)
    (hd : d ∈ nonZeroDivisors R) (hyd : y * d ∈ nonZeroDivisors R) (w : R) (hw : y * w = 0) :
    w = 0 := by
  obtain ⟨inst⟩ := hore
  set D : nonZeroDivisors Rᵐᵒᵖ := ⟨MulOpposite.op d, DartLean.OreCentralMultiple.op_mem_nonZeroDivisors hd⟩
  have he := inst.ore_eq (MulOpposite.op w) D
  set D' := inst.oreDenom (MulOpposite.op w) D
  set N := inst.oreNum (MulOpposite.op w) D
  have he' : w * (D' : Rᵐᵒᵖ).unop = d * N.unop := by
    simpa [D] using congrArg MulOpposite.unop he
  have hN : N.unop = 0 := (mem_nonZeroDivisors_iff.mp hyd).1 _ (by
    rw [mul_assoc, ← he', ← mul_assoc, hw, zero_mul])
  rw [hN, mul_zero] at he'
  exact (mem_nonZeroDivisors_iff.mp (DartLean.OreCentralMultiple.unop_mem_nonZeroDivisors D'.property)).2 w he'

/-! ## Left chain rings: regularity of square matrices (T_100921)

`S` is a *left chain ring* in the elementwise sense `∀ x y, x ∈ S y ∨ y ∈ S x`.
-/

section Chain

variable {S : Type*} [Ring S]

/-- In a left chain ring, finitely many elements with nonzero left annihilators have a common
nonzero left annihilator. -/
theorem exists_common_ann (hch : ∀ x y : S, (∃ t, x = t * y) ∨ (∃ t, y = t * x))
    {β : Type*} (F : Finset β) (x : β → S) (h : ∀ l ∈ F, ∃ z ≠ 0, z * x l = 0) (h1 : (1 : S) ≠ 0) :
    ∃ z ≠ 0, ∀ l ∈ F, z * x l = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, h1, by simp⟩
  | insert l F hl ih =>
    obtain ⟨z₁, hz₁, hF⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨z₂, hz₂, hl'⟩ := h l (Finset.mem_insert_self l F)
    rcases hch z₁ z₂ with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨z₁, hz₁, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [ht, mul_assoc, hl', mul_zero]
      · exact hF k hk
    · refine ⟨z₂, hz₂, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hl'
      · rw [ht, mul_assoc, hF k hk, mul_zero]

/-- In a left chain ring, if `l(t) ≠ 0` then every `c t` has `l(c t) ≠ 0`. -/
theorem exists_ann_mul (hch : ∀ x y : S, (∃ t, x = t * y) ∨ (∃ t, y = t * x)) {u t : S}
    (hu : u ≠ 0) (hut : u * t = 0) (c : S) : ∃ z ≠ 0, z * (c * t) = 0 := by
  rcases hch u c with ⟨y, hy⟩ | ⟨z, hz⟩
  · refine ⟨y, fun h => hu (by rw [hy, h, zero_mul]), ?_⟩
    rw [← mul_assoc, ← hy, hut]
  · exact ⟨u, hu, by rw [hz, mul_assoc z u t, hut, mul_zero, mul_zero]⟩

/-- In a left chain ring a nonempty finite family has a largest member for `x ≼ y ⟺ x ∈ S y`. -/
theorem exists_max (hch : ∀ x y : S, (∃ t, x = t * y) ∨ (∃ t, y = t * x)) {γ : Type*}
    (F : Finset γ) (hF : F.Nonempty) (f : γ → S) : ∃ q ∈ F, ∀ p ∈ F, ∃ t, f p = t * f q := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun p hp => by
      rw [Finset.mem_singleton.mp hp]; exact ⟨1, (one_mul _).symm⟩⟩
  | cons a F ha hF ih =>
    obtain ⟨q, hq, hmax⟩ := ih
    rcases hch (f a) (f q) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨q, Finset.mem_cons_of_mem hq, fun p hp => ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hp
      · exact ⟨t, ht⟩
      · exact hmax p hp
    · refine ⟨a, Finset.mem_cons_self a F, fun p hp => ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hp
      · exact ⟨1, (one_mul _).symm⟩
      · obtain ⟨t', ht'⟩ := hmax p hp
        exact ⟨t' * t, by rw [ht', ht, mul_assoc]⟩

/-- **Square matrices over a left chain ring with `l(a) = 0 ⟹ r(a) = 0`.**  If no nonzero row
vector kills `X`, then no nonzero column vector does.  Induction on the size: a largest entry
`t = X i₀ j₀` (every entry is a left multiple of `t`) has `l(t) = 0` (`exists_ann_mul` and
`exists_common_ann` would otherwise give a nonzero `z` killing row `i₀`), hence `r(t) = 0`;
clearing column `j₀` by row operations leaves a smaller matrix with the same property. -/
theorem colInj_of_rowInj (hch : ∀ x y : S, (∃ t, x = t * y) ∨ (∃ t, y = t * x))
    (hP : ∀ a : S, (∀ z, z * a = 0 → z = 0) → ∀ b, a * b = 0 → b = 0) :
    ∀ (n : ℕ) (α β : Type*) [Fintype α] [Fintype β],
      Fintype.card α = n → Fintype.card β = n → ∀ X : α → β → S,
      (∀ z : α → S, (∀ j, ∑ i, z i * X i j = 0) → z = 0) →
      ∀ q : β → S, (∀ i, ∑ j, X i j * q j = 0) → q = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro α β _ _ _ hβ X _ q _
    funext j
    exact (Fintype.card_eq_zero_iff.mp hβ).elim j
  | succ n ih =>
    intro α β _ _ hα hβ X hrow q hcol
    by_cases h10 : (1 : S) = 0
    · funext j; exact (subsingleton_of_zero_eq_one h10.symm).elim _ _
    have hαne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hβne : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨⟨i₀, j₀⟩, -, hmax⟩ := exists_max hch (Finset.univ : Finset (α × β))
      Finset.univ_nonempty (fun p => X p.1 p.2)
    set t := X i₀ j₀ with ht
    choose c hc using fun i j => hmax (i, j) (Finset.mem_univ _)
    -- `l(t) = 0`
    have htL : ∀ u, u * t = 0 → u = 0 := by
      intro u hut
      by_contra hu
      obtain ⟨z, hz, hzrow⟩ := exists_common_ann hch Finset.univ (fun j => X i₀ j)
        (fun j _ => by rw [hc i₀ j]; exact exists_ann_mul hch hu hut _) h10
      have := congrFun (hrow (Pi.single i₀ z) fun j => by
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
          (by simp)]
        simpa using hzrow j (Finset.mem_univ j)) i₀
      exact hz (by simpa using this)
    have htR := hP t htL
    -- the smaller matrix
    let α' := {i // i ≠ i₀}
    let β' := {j // j ≠ j₀}
    have hα' : Fintype.card α' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    have hβ' : Fintype.card β' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    let X' : α' → β' → S := fun i j => X i.val j.val - c i.val j₀ * X i₀ j.val
    have hsplitα : ∀ g : α → S, ∑ i, g i = g i₀ + ∑ i : α', g i.val := fun g => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      exact (Finset.sum_subtype _ (fun i => by simp) g)
    have hsplitβ : ∀ g : β → S, ∑ j, g j = g j₀ + ∑ j : β', g j.val := fun g => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      exact (Finset.sum_subtype _ (fun j => by simp) g)
    have hrow' : ∀ z : α' → S, (∀ j, ∑ i, z i * X' i j = 0) → z = 0 := by
      intro z hz
      let Z : α → S := fun i => if h : i = i₀ then -∑ i' : α', z i' * c i'.val j₀ else z ⟨i, h⟩
      have hZ : ∀ j, ∑ i, Z i * X i j = ∑ i' : α', z i' * (X i'.val j - c i'.val j₀ * X i₀ j) := by
        intro j
        have hZi0 : Z i₀ = -∑ i' : α', z i' * c i'.val j₀ := by simp [Z]
        have hZi' : ∀ i' : α', Z i'.val = z i' := fun i' => by simp [Z, i'.property]
        rw [hsplitα, hZi0]
        simp only [hZi']
        rw [neg_mul, Finset.sum_mul]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
        abel
      have hZ0 := hrow Z fun j => by
        rw [hZ]
        by_cases hj : j = j₀
        · subst hj
          refine Finset.sum_eq_zero fun i' _ => ?_
          rw [hc i'.val j, ← ht, sub_self, mul_zero]
        · exact hz ⟨j, hj⟩
      funext i'
      have := congrFun hZ0 i'.val
      simpa [Z, i'.property] using this
    have hcol' : ∀ i : α', ∑ j : β', X' i j * q j.val = 0 := by
      intro i
      have h1 := hcol i.val
      have h2 := hcol i₀
      rw [hsplitβ] at h1 h2
      simp only [X', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have e1 : ∑ j : β', X i.val j.val * q j.val = -(X i.val j₀ * q j₀) := eq_neg_of_add_eq_zero_right h1
      have e2 : ∑ j : β', X i₀ j.val * q j.val = -(t * q j₀) := eq_neg_of_add_eq_zero_right h2
      rw [e1, e2, hc i.val j₀, mul_neg, mul_assoc, sub_neg_eq_add, neg_add_cancel]
    have hq' := ih α' β' hα' hβ' X' hrow' (fun j => q j.val) hcol'
    have hq'j : ∀ j : β', q j.val = 0 := fun j => congrFun hq' j
    have hqj₀ : q j₀ = 0 := by
      have h2 := hcol i₀
      rw [hsplitβ, Finset.sum_eq_zero fun j _ => by rw [hq'j j, mul_zero], add_zero] at h2
      exact htR _ h2
    funext j
    by_cases hj : j = j₀
    · rw [hj, hqj₀]; rfl
    · exact hq'j ⟨j, hj⟩

/-- A local left chain ring with ACC on principal right ideals (in the weak form
used here) satisfies `l(a) = 0 ⟹ r(a) = 0`.  If `a b = 0 ≠ b`, then `b ∈ S aᵏ` for every `k`
(`exists_ann_mul`), say `b = cₖ aᵏ`; then `cₖ = cₖ₊₁ a`, so `cₖ S` ascends, and `cₘ₊₁ = cₘ r` gives
`cₘ₊₁ (1 - a r) = 0` with `1 - a r` a unit. -/
theorem rightReg_of_leftReg [IsLocalRing S]
    (hch : ∀ x y : S, (∃ t, x = t * y) ∨ (∃ t, y = t * x))
    (hacc : ∀ c : ℕ → S, (∀ k, ∃ r, c k = c (k + 1) * r) → ∃ m r, c (m + 1) = c m * r) :
    ∀ a : S, (∀ z, z * a = 0 → z = 0) → ∀ b, a * b = 0 → b = 0 := by
  intro a ha b hab
  by_contra hb
  have hpow : ∀ k : ℕ, ∀ z : S, z * a ^ k = 0 → z = 0 := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih => intro z hz; exact ih z (ha _ (by rw [mul_assoc, ← pow_succ, hz]))
  have ha0 : a ≠ 0 := fun h => one_ne_zero (ha 1 (by rw [h, mul_zero]))
  have hb' : ∀ k : ℕ, ∃ c, b = c * a ^ k := by
    intro k
    rcases hch b (a ^ k) with h | ⟨t, ht⟩
    · exact h
    · exfalso
      obtain ⟨z, hz, hz'⟩ := exists_ann_mul hch ha0 hab t
      exact hz (hpow k z (by rw [ht]; exact hz'))
  choose c hc using hb'
  have hrel : ∀ k, c k = c (k + 1) * a := by
    intro k
    have : (c k - c (k + 1) * a) * a ^ k = 0 := by
      rw [sub_mul, ← hc, mul_assoc, ← pow_succ', ← hc, sub_self]
    exact sub_eq_zero.mp (hpow k _ this)
  obtain ⟨m, r, hm⟩ := hacc c fun k => ⟨a, hrel k⟩
  have hunit : IsUnit (1 - a * r) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a * r) with h | h
    · exfalso
      have hau := IsLocalRing.isUnit_left_of_isUnit_mul h
      obtain ⟨v, hv⟩ := hau
      exact hb (by rw [← one_mul b, ← v.inv_mul, hv, mul_assoc, hab, mul_zero])
    · exact h
  have h0 : c (m + 1) * (1 - a * r) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hrel, ← hm, sub_self]
  have hc0 : c (m + 1) = 0 := by
    obtain ⟨v, hv⟩ := hunit
    rw [← mul_one (c (m + 1)), ← v.mul_inv, ← mul_assoc, hv, h0, zero_mul]
  exact hb (by rw [hc (m + 1), hc0, zero_mul])

end Chain

end BezoutOre

end DartLean
