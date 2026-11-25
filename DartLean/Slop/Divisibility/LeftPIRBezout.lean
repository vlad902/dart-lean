module

public import DartLean.Slop.PIRPrimaryOre.Deep
public import DartLean.Slop.PIRPrimaryOre.Reduction
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.CSContinuous.GoldieCSSymmetry
public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.RingTheorems.T_100122
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF

@[expose] public section

/-! # Left principal ideal rings that are right Bezout

Engine of `T_101216` (a left PIR that is right Bezout is right CS).

* `P_85_right_of_isBezout_op` — **right Bezout ∧ finite left uniform dimension ⟹ finite right
  uniform dimension.**  If `x₀ R ⊕ ⋯ ⊕ x_{m-1} R = g R`, write `g = Σ xⱼ uⱼ` and `xᵢ = g pᵢ`;
  independence gives `xⱼ uⱼ pᵢ = δᵢⱼ xᵢ`, so the left ideals `R xⱼ uⱼ` are independent and nonzero.
* `isArtinianRing_of_sq_eq_bot` — **a primary left PIR `B` (nilpotent `W = B w`, `B ⧸ W` prime)
  with `W² = 0 ≠ W` that is right Bezout and has finite right uniform dimension is left Artinian.**
  - *Step A* (`exists_eq_mul_of_regular`): if `c̄` is regular in `B ⧸ W`, then `W = c W`.  Write
    `c R + p R = z R` (`p ∈ W`), `z = c u + p v`, `c = z s`, `p = z t`; then `ū s̄ = 1`, `t ∈ W`,
    and `p = c (u t)` since `p v t ∈ W² = 0`.
  - *Step B* (`not_regular_of_mul_eq_zero`): no `z` with `z w = 0` has `z̄` regular.  Otherwise
    `zⁿ pₙ = w` with `pₙ ∈ W` (Step A), and the right ideals `pₙ B` are independent (`w b = 0`
    forces `b ∈ W`, and `W² = 0`), against finite right uniform dimension.
  - *Step C*: the rank trick of `T_101137` (`PIRPrimaryOre.eq_bot_of_rankTrick`) applied to the image
    of `ℓ(w)` and the twist `w r = r' w` gives `ℓ(w) ⊆ W` (`mem_of_mul_eq_zero_of_bezout`).
  - *Step D*: for `c̄` regular, `w = c b w` (Step A), so `1 - c b ∈ W`: every regular element of
    `B ⧸ W` is a unit, `B ⧸ W` is semisimple (Goldie) and `B` is left Artinian.

This avoids a Morita / quotient-division-ring argument by using elementwise steps.
-/

universe u

namespace DartLean.LeftPIRBezout

open _root_.Ideal MulOpposite

/-! ### Right Bezout ∧ finite left uniform dimension ⟹ finite right uniform dimension -/

section Udim

variable {R : Type u} [Ring R]

/-- A "dual family" `cᵢ pⱼ = 0` (`i ≠ j`), `cᵢ pᵢ uᵢ = cᵢ ≠ 0` gives `m` independent left ideals
`R cᵢ`. -/
theorem hasIndepChain_of_dual {m : ℕ} (c p u : Fin m → R)
    (hcp : ∀ i j, i ≠ j → c i * p j = 0) (hcpu : ∀ i, c i * p i * u i = c i)
    (hc0 : ∀ i, c i ≠ 0) : HasIndepChain m (⊤ : Submodule R R) := by
  let Wk : ℕ → Ideal R := fun k =>
    { carrier := {y | ∀ i : Fin m, k ≤ i.val → y * p i = 0}
      add_mem' := fun ha hb i hi => by rw [add_mul, ha i hi, hb i hi, add_zero]
      zero_mem' := fun i _ => zero_mul _
      smul_mem' := fun r y hy i hi => by
        change r * y * p i = 0
        rw [mul_assoc, hy i hi, mul_zero] }
  have hmem : ∀ k y, y ∈ Wk k ↔ ∀ i : Fin m, k ≤ i.val → y * p i = 0 := fun _ _ => Iff.rfl
  have key : ∀ k, k ≤ m → HasIndepChain k (Wk k) := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ k ih =>
      intro hk
      have hk' : k < m := hk
      let i0 : Fin m := ⟨k, hk'⟩
      refine ⟨span {c i0}, Wk k, ?_, ?_, ?_, ?_, ih (Nat.le_of_succ_le hk)⟩
      · rw [Ne, span_singleton_eq_bot]
        exact hc0 i0
      · rw [span_singleton_le_iff_mem, hmem]
        intro i hi
        exact hcp i0 i fun h => by
          have : i0.val = i.val := congrArg Fin.val h
          simp [i0] at this
          omega
      · intro y hy
        rw [hmem] at hy ⊢
        exact fun i hi => hy i (by omega)
      · refine Submodule.disjoint_def.mpr fun y hy hyW => ?_
        obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hy
        have h0 : r * c i0 * p i0 = 0 := (hmem k _).mp hyW i0 le_rfl
        calc r * c i0 = r * (c i0 * p i0 * u i0) := by rw [hcpu]
          _ = r * c i0 * p i0 * u i0 := by simp only [mul_assoc]
          _ = 0 := by rw [h0, zero_mul]
  exact (key m le_rfl).mono le_top

/-- **Right Bezout ∧ finite left uniform dimension ⟹ finite right uniform dimension.** -/
theorem P_85_right_of_isBezout_op (hb : IsBezout Rᵐᵒᵖ) (h85 : P_85.left R) : P_85.right R := by
  classical
  rintro ⟨f, hf0, hind⟩
  choose y hyf hy0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hf0 n)
  have key : ∀ m, HasIndepChain m (⊤ : Submodule R R) := by
    intro m
    let Y : Fin m → Rᵐᵒᵖ := fun i => y i
    obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG (Submodule.span Rᵐᵒᵖ (Set.range Y))
      (Submodule.fg_span (Set.finite_range Y))).principal
    have hgmem : g ∈ Submodule.span Rᵐᵒᵖ (Set.range Y) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Rᵐᵒᵖ).mp hgmem
    have hYmem : ∀ i, ∃ b : Rᵐᵒᵖ, b • g = Y i := fun i => by
      have : Y i ∈ Submodule.span Rᵐᵒᵖ (Set.range Y) := Submodule.subset_span ⟨i, rfl⟩
      rw [hg] at this
      exact Submodule.mem_span_singleton.mp this
    choose b hb using hYmem
    -- in `R`: `xᵢ = Σⱼ xⱼ uⱼ pᵢ`
    let x : Fin m → R := fun i => (Y i).unop
    let u : Fin m → R := fun i => (a i).unop
    let p : Fin m → R := fun i => (b i).unop
    have hsum : ∀ i, ∑ j, x j * u j * p i = x i := by
      intro i
      have h1 : (b i * ∑ j, a j • Y j) = Y i := by rw [ha, ← smul_eq_mul, hb]
      have h2 := congrArg unop h1
      simp only [unop_mul, Finset.unop_sum, smul_eq_mul, Finset.sum_mul] at h2
      exact h2
    have hmemf : ∀ i j : Fin m, op (x j * u j * p i) ∈ f j := fun i j => by
      have : op (x j * u j * p i) = (b i * a j) • y j := by
        simp [x, u, p, Y, mul_assoc]
      rw [this]
      exact (f j).smul_mem _ (hyf j)
    -- the off-diagonal terms vanish
    have hoff : ∀ i j, j ≠ i → x j * u j * p i = 0 := by
      intro i j hji
      have hrest : op (x j * u j * p i) =
          op (x i) - ∑ k ∈ Finset.univ.erase j, op (x k * u k * p i) := by
        have := Finset.sum_erase_add Finset.univ (fun k => op (x k * u k * p i))
          (Finset.mem_univ j)
        rw [← Finset.op_sum Finset.univ (fun k => x k * u k * p i), hsum] at this
        rw [← this, add_sub_cancel_left]
      have hin : op (x j * u j * p i) ∈ ⨆ (k : ℕ) (_ : k ≠ (j : ℕ)), f k := by
        rw [hrest]
        refine sub_mem ?_ (Submodule.sum_mem _ fun k hk => ?_)
        · refine (le_iSup₂ (f := fun (k : ℕ) (_ : k ≠ (j : ℕ)) => f k) (i : ℕ) ?_) ?_
          · exact fun h => hji (Fin.ext h.symm)
          · exact hyf i
        · refine (le_iSup₂ (f := fun (k : ℕ) (_ : k ≠ (j : ℕ)) => f k) (k : ℕ) ?_) (hmemf i k)
          exact fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
      have := Submodule.disjoint_def.mp (hind (j : ℕ)) _ (hmemf i j) hin
      exact op_injective (by simpa using this)
    have hdiag : ∀ i, x i * u i * p i = x i := by
      intro i
      have := hsum i
      rwa [Finset.sum_eq_single i (fun j _ hji => hoff i j hji)
        (fun h => absurd (Finset.mem_univ i) h)] at this
    refine hasIndepChain_of_dual (fun i => x i * u i) p u (fun i j hij => hoff j i hij)
      (fun i => by rw [hdiag i]) (fun i h => hy0 i ?_)
    have := hdiag i
    rw [h, zero_mul] at this
    exact op_injective (by simpa [x, Y] using this.symm)
  exact udim_ne_top h85 (udim_eq_top_of_forall_hasIndepChain key)

end Udim

/-! ### The square-zero primary case -/

section SquareZero

open PIRPrimaryOre

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B] (W : Ideal B) [W.IsTwoSided]

omit [IsPrincipalIdealRing B] in
/-- Cancelling a factor whose residue is regular. -/
theorem mem_of_mul_mem {c : B} (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W)) {x : B}
    (hx : c * x ∈ W) : x ∈ W := by
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  rw [map_mul] at hx
  exact (mem_nonZeroDivisors_iff.mp hc).1 _ hx

variable (hW2 : W ^ 2 = ⊥) (hbez : IsBezout Bᵐᵒᵖ)
include hW2 hbez

/-- **Step A**: if `c̄` is regular in `B ⧸ W` (`W² = 0`, `B` right Bezout), then `W = c W`. -/
theorem exists_eq_mul_of_regular {c : B} (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W))
    {p : B} (hp : p ∈ W) : ∃ q ∈ W, p = c * q := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  obtain ⟨z', hz⟩ := (IsBezout.span_pair_isPrincipal (op c) (op p)).principal
  have hzmem : z' ∈ span ({op c, op p} : Set Bᵐᵒᵖ) := by
    rw [hz]; exact Submodule.mem_span_singleton_self z'
  obtain ⟨u', v', huv⟩ := mem_span_pair.mp hzmem
  have hcmem : op c ∈ span ({z'} : Set Bᵐᵒᵖ) := by
    rw [← Ideal.submodule_span_eq, ← hz]; exact subset_span (by simp)
  have hpmem : op p ∈ span ({z'} : Set Bᵐᵒᵖ) := by
    rw [← Ideal.submodule_span_eq, ← hz]; exact subset_span (by simp)
  obtain ⟨s', hs'⟩ := mem_span_singleton'.mp hcmem
  obtain ⟨t', ht'⟩ := mem_span_singleton'.mp hpmem
  set z := z'.unop
  set u := u'.unop
  set v := v'.unop
  set s := s'.unop
  set t := t'.unop
  have hz0 : z = c * u + p * v := by
    have := congrArg unop huv
    simp only [unop_add, unop_mul, unop_op] at this
    exact this.symm
  have hc0 : c = z * s := by simpa using (congrArg unop hs').symm
  have hp0 : p = z * t := by simpa using (congrArg unop ht').symm
  -- `ū s̄ = 1`
  have h1 : 1 - u * s ∈ W := by
    refine mem_of_mul_mem W hc ?_
    have e : c * (1 - u * s) - p * (v * s) = (c - z * s) + (z - (c * u + p * v)) * s := by
      noncomm_ring
    rw [← hc0, ← hz0, sub_self, sub_self, zero_mul, add_zero, sub_eq_zero] at e
    rw [e]
    exact W.mul_mem_right _ hp
  have h1' : 1 - s * u ∈ W := by
    have hus : Ideal.Quotient.mk W u * Ideal.Quotient.mk W s = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk W), ← map_sub, ← neg_sub,
        map_neg, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    have hsu := mul_eq_one_comm.mp hus
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk W), ← map_sub, ← neg_sub,
      map_neg, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at hsu
    exact hsu
  -- `u t ∈ W`, hence `t ∈ W`
  have h2 : u * t ∈ W := by
    refine mem_of_mul_mem W hc ?_
    have e : c * (u * t) - p * (1 - v * t) = (z * t - p) - (z - (c * u + p * v)) * t := by
      noncomm_ring
    rw [← hp0, ← hz0, sub_self, sub_self, zero_mul, sub_zero, sub_eq_zero] at e
    rw [e]
    exact W.mul_mem_right _ hp
  have ht : t ∈ W := by
    have e : t = (1 - s * u) * t + s * (u * t) := by noncomm_ring
    rw [e]
    exact W.add_mem (W.mul_mem_right _ h1') (W.mul_mem_left _ h2)
  have hpvt : p * (v * t) = 0 :=
    PIRPrimaryOre.mul_eq_zero_of_sq_eq_bot W hW2 hp (W.mul_mem_left _ ht)
  refine ⟨u * t, h2, ?_⟩
  have e : p - c * (u * t) = (p - z * t) + (z - (c * u + p * v)) * t + p * (v * t) := by
    noncomm_ring
  rw [← hp0, ← hz0, sub_self, sub_self, zero_mul, add_zero, zero_add, hpvt] at e
  exact sub_eq_zero.mp e

variable (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (hW0 : W ≠ ⊥)
  (h85 : P_85.right B)
include hprime hW0 h85

/-- **Step B**: with `W = B w`, no `z` with `z w = 0` has regular residue. -/
theorem not_regular_of_mul_eq_zero {w : B} (hw : W = span {w}) {z : B} (hz : z * w = 0)
    (hreg : Ideal.Quotient.mk W z ∈ nonZeroDivisors (B ⧸ W)) : False := by
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  have hw0 : w ≠ 0 := fun h => hW0 (by rw [hw, h, span_singleton_eq_bot])
  have hpre : ∀ n : ℕ, ∃ q ∈ W, z ^ n * q = w := by
    intro n
    induction n with
    | zero => exact ⟨w, hwW, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨q, hq, hqe⟩ := ih
      obtain ⟨q', hq', rfl⟩ := exists_eq_mul_of_regular W hW2 hbez hreg hq
      exact ⟨q', hq', by rw [pow_succ, mul_assoc, hqe]⟩
  choose q hqW hqe using hpre
  let A : ℕ → Submodule Bᵐᵒᵖ Bᵐᵒᵖ := fun n =>
    { carrier := {y | y.unop ∈ W ∧ z ^ n * y.unop = 0}
      add_mem' := fun {a b} ha hb => ⟨by simpa using W.add_mem ha.1 hb.1, by
        simp only [unop_add, mul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun r y hy => ⟨by
        change y.unop * r.unop ∈ W
        exact W.mul_mem_right _ hy.1, by
        change z ^ n * (y.unop * r.unop) = 0
        rw [← mul_assoc, hy.2, zero_mul]⟩ }
  have hA : ∀ n y, y ∈ A n ↔ y.unop ∈ W ∧ z ^ n * y.unop = 0 := fun _ _ => Iff.rfl
  let C : ℕ → Submodule Bᵐᵒᵖ Bᵐᵒᵖ := fun n => Submodule.span Bᵐᵒᵖ {op (q n)}
  have hmemC : ∀ n y, y ∈ C n → ∃ b : B, y.unop = q n * b := by
    intro n y hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨b.unop, by simp⟩
  have hCA : ∀ n, C n ≤ A (n + 1) := by
    intro n
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨hqW n, ?_⟩
    rw [unop_op, pow_succ', mul_assoc, hqe, hz]
  have hAmono : Monotone A := by
    refine monotone_nat_of_le_succ fun n y hy => ⟨hy.1, ?_⟩
    rw [pow_succ', mul_assoc, hy.2, mul_zero]
  have hdisj : ∀ n, Disjoint (A n) (C n) := by
    intro n
    refine Submodule.disjoint_def.mpr fun y hyA hyC => ?_
    obtain ⟨b, hb⟩ := hmemC n y hyC
    have h0 : w * b = 0 := by rw [← hqe n, mul_assoc, ← hb]; exact hyA.2
    have hbW : b ∈ W := PIRPrimaryOre.mem_of_mul_eq_zero W hprime hW2 hW0 hw h0
    have : y.unop = 0 := by
      rw [hb]; exact PIRPrimaryOre.mul_eq_zero_of_sq_eq_bot W hW2 (hqW n) hbW
    simpa using congrArg op this
  have hC0 : ∀ n, C n ≠ ⊥ := by
    intro n h
    have : op (q n) = 0 := by
      rw [← Submodule.mem_bot Bᵐᵒᵖ, ← h]; exact Submodule.mem_span_singleton_self _
    apply hw0
    rw [← hqe n, show q n = 0 by simpa using congrArg unop this, mul_zero]
  have hsup : ∀ n, (Finset.range n).sup C ≤ A n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert]
        exact sup_le (hCA n) (ih.trans (hAmono (Nat.le_succ n)))
  exact h85 ⟨C, hC0, iSupIndep_nat_of_disjoint_sup_range C fun n =>
    ((hdisj n).symm.mono_right (hsup n))⟩

/-- **Step C**: `ℓ(w) ⊆ W` — the rank trick of `T_101137`
(`PIRPrimaryOre.mem_of_mul_eq_zero_of_forall_notMem`), Step B ruling out regular elements in the
image of `ℓ(w)`. -/
theorem mem_of_mul_eq_zero_of_bezout {w : B} (hw : W = span {w}) {z : B} (hz : z * w = 0) :
    z ∈ W :=
  mem_of_mul_eq_zero_of_forall_notMem W hprime hw (k := 1) hW2
    (fun _ hz' hreg => not_regular_of_mul_eq_zero W hW2 hbez hprime hW0 h85 hw hz' hreg) hz

/-- **Square-zero case**: a primary left PIR `B` with `W² = 0 ≠ W`, right Bezout and of finite
right uniform dimension, is left Artinian. -/
theorem isArtinianRing_of_sq_eq_bot : IsArtinianRing B := by
  obtain ⟨w, hw⟩ : ∃ w, W = span {w} := (IsPrincipalIdealRing.principal W).principal
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  have hunit : ∀ c ∈ nonZeroDivisors (B ⧸ W), IsUnit c := by
    intro c hc
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨q, hq, hwq⟩ := exists_eq_mul_of_regular W hW2 hbez hc hwW
    obtain ⟨b, rfl⟩ := mem_span_singleton'.mp (hw ▸ hq)
    have h1 : (1 - c₀ * b) * w = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← hwq, sub_self]
    have h2 := mem_of_mul_eq_zero_of_bezout W hW2 hbez hprime hW0 h85 hw h1
    have hcb : Ideal.Quotient.mk W c₀ * Ideal.Quotient.mk W b = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk W), ← map_sub, ← neg_sub,
        map_neg, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact h2
    exact ⟨⟨_, _, hcb, mul_eq_one_comm.mp hcb⟩, rfl⟩
  have hss : IsSemisimpleRing (B ⧸ W) :=
    Goldie.isSemisimpleRing_of_forall_isUnit (Goldie.semiprime_of_prime hprimeA)
      (isLeftNonsingular_of_prime hprimeA) hasFiniteUniformDimension_of_isNoetherian hunit
  exact PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W hW2 hss

end SquareZero

/-! ### The prime case -/

section Goldie

open OreLocalization GoldieCS

variable {R : Type u} [Ring R]

/-- **Semiprime two-sided Goldie ∧ right Rickart ⟹ left CS.**  The argument of
`GoldieCS.P_110_left_of_goldie_of_cs` (`T_101166`), where right CS was used only to write the
right annihilator `{b | e b = 0}` (`e² = e` in the quotient ring `Q`) as `g R`: since
`e = s⁻¹ a`, this right ideal is `r(a)`, generated by an idempotent in a right Rickart ring. -/
theorem P_110_left_of_goldie_of_rightRickart (h11 : P_11 R) (h86 : P_86.left R)
    (h86r : P_86.right R) (hrick : IsRightRickartRing R) : P_110.left R := by
  obtain ⟨inst⟩ : P_94.left R := T_254 ⟨h86, h11⟩
  have := GoldieSemiprime.isSemisimpleRing_oreLocalization (R := R) h11 h86
  let ι := GoldieQuotient.ι (B := R)
  have hιinj : Function.Injective ι := GoldieQuotient.ι_injective
  have hunit : ∀ t ∈ nonZeroDivisors R, IsUnit (ι t) := fun t ht =>
    GoldieQuotient.isUnit_ι ⟨t, ht⟩
  have h11op : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P_11).mp h11
  obtain ⟨instop⟩ : P_94.left Rᵐᵒᵖ := T_254 ⟨h86r, h11op⟩
  have hfrac : ∀ q : OreLocalization (nonZeroDivisors R) R,
      ∃ t ∈ nonZeroDivisors R, ∃ b : R, q * ι t = ι b := by
    intro q
    obtain ⟨a, s, h⟩ := GoldieQuotient.exists_mul_eq q
    obtain ⟨s', hs', r', hore⟩ := OreGoldie.exists_ore (R := Rᵐᵒᵖ) (op a)
      ⟨op (s : R), DartLean.op_mem_nonZeroDivisors s.property⟩
    have hore' : a * s'.unop = (s : R) * r'.unop := by
      simpa using congrArg unop hore
    refine ⟨s'.unop, DartLean.unop_mem_nonZeroDivisors hs', r'.unop, ?_⟩
    apply (GoldieQuotient.isUnit_ι s).mul_right_injective
    change ι (s : R) * (q * ι s'.unop) = ι (s : R) * ι r'.unop
    rw [← mul_assoc, h, ← map_mul, hore', map_mul]
  intro I hI
  let J : Ideal (OreLocalization (nonZeroDivisors R) R) := GoldieQuotient.extend I
  obtain ⟨J', hJ⟩ := exists_isCompl J
  obtain ⟨e, heJ, hJe⟩ := exists_idem_of_isCompl hJ
  have he : e * e = e := (hJe e).mp heJ
  obtain ⟨g, hP, hgP⟩ : ∃ g : R, (∀ b : R, e * ι b = 0 → g * b = b) ∧ e * ι g = 0 := by
    obtain ⟨a, s, hs⟩ := GoldieQuotient.exists_mul_eq e
    obtain ⟨g, hg, hga⟩ := hrick a
    have key : ∀ b, e * ι b = 0 ↔ a * b = 0 := by
      intro b
      constructor
      · intro h
        apply hιinj
        rw [map_mul, ← hs, mul_assoc, h, mul_zero, map_zero]
      · intro h
        have : ι (s : R) * (e * ι b) = 0 := by
          rw [← mul_assoc, hs, ← map_mul, h, map_zero]
        exact (GoldieQuotient.isUnit_ι s).mul_right_eq_zero.mp this
    exact ⟨g, fun b hb => (hga b).mp ((key b).mp hb), (key g).mpr ((hga g).mpr hg.eq)⟩
  -- `Q e ∩ R = {x | x g = 0}`
  have hL : ∀ x : R, ι x ∈ J ↔ x * g = 0 := by
    intro x
    constructor
    · intro hx
      apply hιinj
      rw [map_mul, ← (hJe _).mp hx, mul_assoc, hgP, mul_zero, map_zero]
    · intro hx
      obtain ⟨t, ht, b, hb⟩ := hfrac (1 - e)
      have hbP : e * ι b = 0 := by
        rw [← hb, ← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
      have h1 : ι x * (1 - e) * ι t = 0 := by
        rw [mul_assoc, hb, ← map_mul, ← hP b hbP, ← mul_assoc, hx, zero_mul, map_zero]
      have h2 : ι x * (1 - e) = 0 := (hunit t ht).mul_left_eq_zero.mp h1
      rw [mul_sub, mul_one, sub_eq_zero] at h2
      exact (hJe _).mpr h2.symm
  refine ⟨Ideal.comap ι J, ⟨Ideal.span {g}, ?_⟩, ?_⟩
  · have hgg : g * g = g := hP g hgP
    refine ⟨Submodule.disjoint_def.mpr fun x hx hxg => ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hxg
      have := (hL _).mp hx
      rwa [mul_assoc, hgg] at this
    · refine eq_top_iff.mpr fun y _ => Submodule.mem_sup.mpr
        ⟨y * (1 - g), (hL _).mpr ?_, y * g, Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self g),
          by rw [mul_sub, mul_one, sub_add_cancel]⟩
      rw [mul_assoc, sub_mul, one_mul, hgg, sub_self, mul_zero]
  · refine ⟨fun x hx => GoldieQuotient.ι_mem_extend hx, fun K hK hK0 => ?_⟩
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨s, c, hc, hsx⟩ := GoldieQuotient.mem_extend.mp (hK hxK)
    rw [← map_mul] at hsx
    have hcx : (s : R) * x = c := hιinj hsx
    intro hbot
    have hmem : (s : R) * x ∈ I ⊓ K := ⟨hcx ▸ hc, K.smul_mem _ hxK⟩
    rw [hbot] at hmem
    exact hx0 ((Submonoid.mem_inf.mp s.property).1 x ((Submodule.mem_bot R).mp hmem))

theorem isRightRickartRing_op (h : IsLeftRickartRing R) : IsRightRickartRing Rᵐᵒᵖ := by
  intro a
  obtain ⟨e, he, hx⟩ := h a.unop
  refine ⟨op e, show op e * op e = op e by simpa using congrArg op he.eq, fun x => ?_⟩
  have := hx x.unop
  constructor
  · intro h0
    have h1 : x.unop * a.unop = 0 := by simpa using congrArg unop h0
    exact unop_injective (by simpa using this.mp h1)
  · intro h0
    have h1 : x.unop * e = x.unop := by simpa using congrArg unop h0
    exact unop_injective (by simpa using this.mpr h1)

end Goldie

section Assembly

open PIRPrimaryOre

variable {B : Type u} [Ring B]

/-- **A prime left PIR that is right Bezout is right CS.**  It is right Goldie (finite right
uniform dimension from right Bezout, ACC on right annihilators from left Noetherian + semiprime)
and left Rickart (semiprime left Bezout left Goldie ⟹ left semihereditary, `T_100122`). -/
theorem P_110_right_of_prime [IsPrincipalIdealRing B]
    (hprime : ∀ x y : B, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0) (hbez : IsBezout Bᵐᵒᵖ) :
    P_110.right B := by
  have h11 : P_11 B := fun a ha => (hprime a a ha).elim id id
  have h85 : P_85.left B := hasFiniteUniformDimension_of_isNoetherian
  have h85r : P_85.right B := P_85_right_of_isBezout_op hbez h85
  have hns : IsLeftNonsingular B := isLeftNonsingular_of_prime hprime
  have hwf : WellFoundedGT (Ideal B) := inferInstance
  have h86 : P_86.left B := ⟨h85, inferInstance⟩
  have h86r : P_86.right B := ⟨h85r, PIRFudOre.wellFoundedGT_rightAnnihilator h85 hns⟩
  have h71 : P_71.left B := T_100122_left ⟨h11, (inferInstance : IsBezout B), h86⟩
  have hrick : IsLeftRickartRing B := isLeftRickartRing_of_projective_span_singleton fun a =>
    h71 _ (Submodule.fg_span_singleton a)
  exact P_110_left_of_goldie_of_rightRickart (R := Bᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff B P_11).mp h11) h86r
    ((RingProperty.left_iff_right_op B).mp h86) (isRightRickartRing_op hrick)

/-- **A primary left PIR that is right Bezout is right CS.**  Prime: `P_110_right_of_prime`.
Otherwise `B` is left Artinian (`W² ≠ 0`: `T_101137`'s `isArtinianRing_of_sq_ne_bot`;
`W² = 0`: `isArtinianRing_of_sq_eq_bot`), hence quasi-Frobenius (`PIRPrimaryQF`), hence right
self-injective. -/
theorem P_110_right_of_primary [IsPrincipalIdealRing B] (W : Ideal B) [W.IsTwoSided] {t : ℕ}
    (ht : W ^ t = ⊥) (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    (hbez : IsBezout Bᵐᵒᵖ) : P_110.right B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · intro I hI
    exfalso
    have : Subsingleton Bᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact hI (Subsingleton.elim _ _)
  by_cases hW : W = ⊥
  · subst hW
    exact P_110_right_of_prime (fun x y h => by simpa using hprime x y (by simpa using h)) hbez
  have h85r : P_85.right B := P_85_right_of_isBezout_op hbez hasFiniteUniformDimension_of_isNoetherian
  have hart : IsArtinianRing B := by
    by_cases hW2 : W ^ 2 = ⊥
    · exact isArtinianRing_of_sq_eq_bot W hW2 hbez hprime hW h85r
    · exact isArtinianRing_of_sq_ne_bot W ht hprime h85r hW2
  have hqf : P_19 B := PIRPrimaryQF.P_19_of_isBezout_op (PIRPrimaryQF.setup_of_primary W ht hprime) hbez
  have hinj : P_80.right B := (T_78_mirror.mp hqf).2
  exact P_110_of_isCSRing (isCSRing_of_injective hinj)

/-- **A left PIR that is right Bezout is right CS** (`T_101216`). -/
theorem P_110_right_of_isBezout_op {R : Type u} [Ring R] [IsPrincipalIdealRing R]
    (hbez : IsBezout Rᵐᵒᵖ) : P_110.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro I hI
    exfalso
    have : Subsingleton Rᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact hI (Subsingleton.elim _ _)
  obtain ⟨ι, _, T, _, ⟨e⟩, hfac⟩ := PIRPrimaryOre.exists_ringEquiv_pi_primary (R := R)
  have hfac' : ∀ i, IsCSRing (R ⧸ T i)ᵐᵒᵖ := by
    intro i
    obtain ⟨W, _, t, ht, hprime⟩ := hfac i
    have : IsPrincipalIdealRing (R ⧸ T i) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
    have hbez' : IsBezout (R ⧸ T i)ᵐᵒᵖ :=
      IsBezout.of_surjective (RingHom.op (Ideal.Quotient.mk (T i))) fun y => by
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
        exact ⟨op x, by simp [hx]⟩
    exact DartLean.isCSRing_of_P_110 (P_110_right_of_primary W ht hprime hbez')
  exact P_110.well_defined ((RingEquiv.op e).trans (piMulOppositeRingEquiv _)).symm
    (P_110_of_isCSRing (PiCont.isCSRing_pi hfac'))

end Assembly

end DartLean.LeftPIRBezout
