module

public import DartLean.Slop.Divisibility.PIRJohnson
public import DartLean.Slop.ChainConditions.ReducedRankNilpotent
public import DartLean.Slop.RingTheorems.T_236
public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.Order.Irreducible

@[expose] public section

/-! # Left principal ideal rings that are right Noetherian are Ore rings (Goldie 1962)

A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962) 213–221, Theorem C
and its Corollary: a ring in which every right ideal is principal and which is left Noetherian is
a finite direct sum of prime rings and Artinian primary rings, and has a classical quotient ring.

Everything here is stated for the **opposite** ring `S = Rᵐᵒᵖ`, i.e. for a **left** principal
ideal ring `S` (`IsPrincipalIdealRing S`, matching `PIRJohnson.lean`) that is **right**
Noetherian (`IsNoetherianRing Sᵐᵒᵖ`).  Instead of Goldie's direct sum decomposition we prove the
statement needed for the Ore conditions: every element regular modulo the prime radical `N` is
regular (`C(N) ⊆ C(0)`), and then Small's theorem (via the reduced rank of
`ReducedRankNilpotent.lean`) gives the Ore conditions on both sides.

* `goldie31` — Goldie's Lemma 3.1 (mirrored): for every `a` there is `v` with
  `(⋂ₙ S aⁿ)(1 - a v) = 0`.
* `Irr`, `primary` — Goldie 3.4: an irreducible two-sided ideal is primary
  (`B A ≤ Q ⟹ B ≤ Q ∨ Aⁿ ≤ Q`); `radical_prime` — its radical
  (`PIRJohnson.exists_radical_rel`) is prime (Goldie 3.5).
* `isUnit_mod_of_regMod` — Goldie 3.5, second half: if the radical `W ⊋ Q`, every element
  regular modulo `W` is a unit modulo `Q`.
* `exists_mem_of_lt` — the corollary to Goldie 3.2: primes `P' ⊊ P` give `a ∈ P` with
  `P' ⊆ ⋂ₙ S aⁿ`; with an irredundant decomposition the radicals are pairwise incomparable.
* `mul_eq_zero_of_mul_mul_eq_zero`, `mem_of_mul_mul_mem_left/right` — in a semiprime left
  Noetherian ring, `I c x = 0` with `c` right cancellable forces `I x = 0` (`I c` is essential in
  `I`); this gives "regular modulo `N` ⟹ regular modulo each minimal prime".
* `exists_nilpotent_regMod_reg` — **`C(N) ⊆ C(0)`** for the largest nilpotent ideal `N`.
* `P_94_left_of_regMod` — Small's theorem (left half, reduced rank); `P_94_left_right_of_rightPIR`
  — **a right principal ideal ring that is left Noetherian is left and right Ore** (T_100377).
-/

namespace DartLean

universe u

namespace PIROre

open Ideal MulOpposite PIRJohnson

variable {S : Type u} [Ring S]

/-! ### Goldie's Lemma 3.1 -/

section Lemma31

variable [IsPrincipalIdealRing S] (hrn : IsNoetherianRing Sᵐᵒᵖ)
include hrn

/-- **Goldie, Lemma 3.1** (mirrored): in a left principal ideal ring that is right Noetherian,
for every `a` there is `v` with `x (1 - a v) = 0` for every `x ∈ ⋂ₙ S aⁿ`. -/
theorem goldie31 (a : S) : ∃ v : S, ∀ x, (∀ n, x ∈ span {a ^ n}) → x * (1 - a * v) = 0 := by
  classical
  set B : Ideal S := ⨅ n, span {a ^ n} with hB
  have hmemB : ∀ x, x ∈ B ↔ ∀ n, x ∈ span {a ^ n} := fun x => Submodule.mem_iInf _
  obtain ⟨b, hb⟩ : ∃ b, B = span {b} := (IsPrincipalIdealRing.principal B).principal
  have hbB : b ∈ B := hb ▸ mem_span_singleton_self b
  -- `B a ⊆ B`
  have hBa : ∀ x ∈ B, x * a ∈ B := fun x hx => (hmemB _).2 fun n => by
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp ((hmemB x).1 hx n)
    exact mem_span_singleton'.mpr ⟨r * a, by rw [mul_assoc, mul_assoc, ← pow_succ', pow_succ]⟩
  have hBpow : ∀ x ∈ B, ∀ k : ℕ, x * a ^ k ∈ B := fun x hx k => by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact hBa _ ih
  -- `b = r n * aⁿ`
  have hr : ∀ n, ∃ r, r * a ^ n = b := fun n => mem_span_singleton'.mp ((hmemB b).1 hbB n)
  choose r hr using hr
  -- the left ideals `S r₀ + ⋯ + S rₖ` stabilise
  let K : ℕ → Ideal S := fun k => Submodule.span S (r '' Set.Iic k)
  have hK : Monotone K := fun k k' hkk' =>
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hkk'))
  obtain ⟨k, hk⟩ := (monotone_stabilizes_iff_noetherian (R := S) (M := S)).mpr inferInstance ⟨K, hK⟩
  have hrk : r (k + 1) ∈ K k := by
    have e : K k = K (k + 1) := hk (k + 1) (by omega)
    rw [e]
    exact Submodule.subset_span ⟨k + 1, Set.mem_Iic.mpr le_rfl, rfl⟩
  -- `b ∈ B a`
  have hbBa : ∃ x ∈ B, b = x * a := by
    have key : ∀ y ∈ K k, ∃ x ∈ B, y * a ^ (k + 1) = x * a := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Set.mem_Iic.mp hj)
        refine ⟨b * a ^ d, hBpow b hbB d, ?_⟩
        rw [show k + 1 = j + d + 1 by omega, pow_succ, pow_add, ← mul_assoc, ← mul_assoc, hr]
      | zero => exact ⟨0, B.zero_mem, by simp⟩
      | add y y' _ _ ih ih' =>
        obtain ⟨x, hx, hxy⟩ := ih
        obtain ⟨x', hx', hxy'⟩ := ih'
        exact ⟨x + x', B.add_mem hx hx', by rw [add_mul, hxy, hxy', add_mul]⟩
      | smul s y _ ih =>
        obtain ⟨x, hx, hxy⟩ := ih
        exact ⟨s * x, B.smul_mem s hx, by rw [smul_eq_mul, mul_assoc, hxy, mul_assoc]⟩
    obtain ⟨x, hx, hxb⟩ := key _ hrk
    exact ⟨x, hx, by rw [← hxb, hr]⟩
  -- `B = B a`
  have hBeq : ∀ x ∈ B, ∃ y ∈ B, x = y * a := by
    intro x hx
    rw [hb] at hx
    obtain ⟨s, rfl⟩ := mem_span_singleton'.mp hx
    obtain ⟨y, hy, hby⟩ := hbBa
    exact ⟨s * y, B.smul_mem s hy, by rw [hby, mul_assoc]⟩
  -- right multiplication by `a` is injective on `B` (Fitting)
  obtain ⟨m, hm⟩ := fitting a
  have hinj : ∀ x ∈ B, x * a = 0 → x = 0 := by
    intro x hx hxa
    refine hm (m + 1) (by omega) x ((hmemB x).1 hx _) ?_
    rw [pow_succ', ← mul_assoc, hxa, zero_mul]
  have hinjpow : ∀ t : ℕ, ∀ x ∈ B, x * a ^ t = 0 → x = 0 := by
    intro t
    induction t with
    | zero => intro x _ h; simpa using h
    | succ t ih =>
      intro x hx h
      exact ih x hx (hinj _ (hBpow x hx t) (by rw [mul_assoc, ← pow_succ, h]))
  -- the sequence `bₜ = bₜ₊₁ a`
  choose f hfB hf using hBeq
  let bs : ℕ → {x : S // x ∈ B} := fun t =>
    Nat.rec ⟨b, hbB⟩ (fun _ x => ⟨f x.val x.property, hfB x.val x.property⟩) t
  have hbs : ∀ t, (bs t).val = (bs (t + 1)).val * a := fun t => hf (bs t).val (bs t).property
  have hbpow : ∀ t, b = (bs t).val * a ^ t := by
    intro t
    induction t with
    | zero => simp [bs]
    | succ t ih => rw [ih, hbs t, mul_assoc, ← pow_succ']
  -- the right ideals `bₜ S` stabilise
  let L : ℕ → Submodule Sᵐᵒᵖ Sᵐᵒᵖ := fun t => Submodule.span Sᵐᵒᵖ {op (bs t).val}
  have hL : Monotone L := monotone_nat_of_le_succ fun t => by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨op a, by rw [smul_eq_mul, ← op_mul, ← hbs t]⟩
  obtain ⟨k', hk'⟩ := (monotone_stabilizes_iff_noetherian (R := Sᵐᵒᵖ) (M := Sᵐᵒᵖ)).mpr hrn
    ⟨L, hL⟩
  have hmem : op (bs (k' + 1)).val ∈ L k' := by
    have e : L k' = L (k' + 1) := hk' (k' + 1) (by omega)
    rw [e]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp hmem
  have hw' : (bs (k' + 1)).val = (bs k').val * unop w := by
    have := congrArg unop hw
    rw [smul_eq_mul, unop_mul, unop_op, unop_op] at this
    exact this.symm
  refine ⟨unop w, fun x hx => ?_⟩
  have hkill : (bs (k' + 1)).val * (1 - a * unop w) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hbs k', ← hw', sub_self]
  -- `B ⊆ S bₖ'₊₁`
  have hbsub : ∃ y, b = y * (bs (k' + 1)).val := by
    have h1 : b * a ^ (k' + 1) ∈ B := hBpow b hbB _
    rw [hb] at h1
    obtain ⟨y, hy⟩ := mem_span_singleton'.mp h1
    refine ⟨y, sub_eq_zero.mp (hinjpow (k' + 1) _ (B.sub_mem hbB
      (B.smul_mem y (bs (k' + 1)).property)) ?_)⟩
    rw [sub_mul, mul_assoc, ← hbpow (k' + 1), hy, sub_self]
  obtain ⟨y, hy⟩ := hbsub
  have hxB : x ∈ B := (hmemB x).2 hx
  rw [hb] at hxB
  obtain ⟨s, rfl⟩ := mem_span_singleton'.mp hxB
  rw [hy, mul_assoc, mul_assoc, hkill, mul_zero, mul_zero]

end Lemma31

/-! ### Generalities modulo a two-sided ideal -/

section Mod

/-- Dedekind finiteness modulo a two-sided ideal of a left Noetherian ring. -/
theorem mul_sub_one_mem_comm [IsNoetherianRing S] (I : Ideal S) [I.IsTwoSided] {x y : S}
    (h : x * y - 1 ∈ I) : y * x - 1 ∈ I := by
  have := NilRank.isNoetherianRing_quotient' (N := I)
  have hDF := isDedekindFiniteMonoid_of_isNoetherianRing (R := S ⧸ I)
  have h1 : Ideal.Quotient.mk I x * Ideal.Quotient.mk I y = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]; exact h
  have h2 := hDF.mul_eq_one_symm h1
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at h2
  exact h2

/-- An element with a left inverse modulo `I` in a left Noetherian ring is a unit modulo `I`. -/
theorem exists_inv_of_mul_sub_one_mem [IsNoetherianRing S] (I : Ideal S) [I.IsTwoSided] {u c : S}
    (h : u * c - 1 ∈ I) : u * c - 1 ∈ I ∧ c * u - 1 ∈ I :=
  ⟨h, mul_sub_one_mem_comm I h⟩

/-- `(1 - z)` is invertible modulo `I` when `zⁿ ∈ I`. -/
theorem exists_mul_one_sub_mem {I : Ideal S} [I.IsTwoSided] {z : S} {n : ℕ} (hz : z ^ n ∈ I) :
    ∃ w, (1 - z) * w - 1 ∈ I ∧ w * (1 - z) - 1 ∈ I := by
  refine ⟨∑ i ∈ Finset.range n, z ^ i, ?_, ?_⟩
  · rw [mul_neg_geom_sum]; simpa using neg_mem hz
  · rw [geom_sum_mul_neg]; simpa using neg_mem hz

end Mod

/-! ### Irreducible two-sided ideals are primary (Goldie 3.4) -/

section Primary

/-- `Q` is meet-irreducible among the two-sided ideals containing it. -/
def Irr (Q : Ideal S) : Prop :=
  Q ≠ ⊤ ∧ ∀ A B : Ideal S, A.IsTwoSided → B.IsTwoSided → Q ≤ A → Q ≤ B → A ⊓ B = Q →
    A = Q ∨ B = Q

theorem mem_span_mul_top (x : S) : x ∈ (span {x} * ⊤ : Ideal S) := by
  simpa using mul_mem_mul (mem_span_singleton_self x) (Submodule.mem_top : (1 : S) ∈ ⊤)

/-- Elements of `span {x} * ⊤` are sums of `s x t`. -/
theorem mem_span_mul_top_induction {x : S} {C : S → Prop}
    (hadd : ∀ y z, C y → C z → C (y + z)) (hgen : ∀ s t, C (s * x * t)) {y : S}
    (hy : y ∈ (span {x} * ⊤ : Ideal S)) : C y := by
  refine Submodule.mul_induction_on hy (fun u hu t _ => ?_) hadd
  obtain ⟨s, rfl⟩ := mem_span_singleton'.mp hu
  exact hgen s t

variable [IsPrincipalIdealRing S]

/-- **Goldie, Lemma 3.4** (mirrored): an irreducible two-sided ideal `Q` of a left principal
ideal ring is primary: `B A ≤ Q` forces `B ≤ Q` or `Aⁿ ≤ Q`. -/
theorem primary {Q : Ideal S} [Q.IsTwoSided] (hQ : Irr Q) {A B : Ideal S} [A.IsTwoSided]
    [B.IsTwoSided] (hBA : B * A ≤ Q) : B ≤ Q ∨ ∃ n, A ^ n ≤ Q := by
  obtain ⟨a, rfl⟩ : ∃ a, A = span {a} := (IsPrincipalIdealRing.principal A).principal
  obtain ⟨m, hm⟩ := fitting_rel Q a
  set k := m + 1
  have : (span {a ^ k}).IsTwoSided := isTwoSided_span_singleton_pow a k
  have := Ideal.isTwoSided_sup (span {a ^ k}) Q
  let Y : Ideal S :=
    { carrier := {x | ∀ y ∈ span {a ^ k}, x * y ∈ Q}
      add_mem' := fun hx hy z hz => by rw [add_mul]; exact Q.add_mem (hx z hz) (hy z hz)
      zero_mem' := fun z _ => by rw [zero_mul]; exact Q.zero_mem
      smul_mem' := fun r x hx z hz => by
        rw [smul_eq_mul, mul_assoc]; exact Q.mul_mem_left r (hx z hz) }
  have hYts : Y.IsTwoSided := ⟨fun r hx z hz => by
    rw [mul_assoc]; exact hx _ (Ideal.mul_mem_left _ r hz)⟩
  have hQX : Q ≤ span {a ^ k} ⊔ Q := le_sup_right
  have hQY : Q ≤ Y := fun x hx z _ => Ideal.mul_mem_right z Q hx
  have hXY : (span {a ^ k} ⊔ Q) ⊓ Y = Q := by
    refine le_antisymm (fun z hz => hm k (by omega) z hz.1 (hz.2 _ (mem_span_singleton_self _)))
      (le_inf hQX hQY)
  rcases hQ.2 _ Y inferInstance hYts hQX hQY hXY with hX | hY
  · refine Or.inr ⟨k, ?_⟩
    rw [span_singleton_pow, ← hX]
    exact le_sup_left
  · refine Or.inl fun x hx => ?_
    rw [← hY]
    intro y hy
    have hya : y ∈ span {a} := by
      obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hy
      exact mem_span_singleton'.mpr ⟨r * a ^ m, by rw [mul_assoc, ← pow_succ]⟩
    exact hBA (mul_mem_mul hx hya)

/-- **Goldie, Lemma 3.5**: the radical of an irreducible two-sided ideal is prime. -/
theorem radical_prime {Q : Ideal S} [Q.IsTwoSided] (hQ : Irr Q) {W : Ideal S} [W.IsTwoSided]
    {k : ℕ} (hk : W ^ k ≤ Q)
    (hlarge : ∀ T : Ideal S, T.IsTwoSided → (∃ j, T ^ j ≤ Q) → T ≤ W) :
    ∀ x y : S, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W := by
  intro x y hxy
  set X : Ideal S := span {x} * ⊤
  set Y : Ideal S := span {y} * ⊤
  have hXY : X * Y ≤ W := by
    rw [mul_le]
    intro u hu v hv
    refine mem_span_mul_top_induction (C := fun u => u * v ∈ W)
      (fun u u' h h' => by simp only [add_mul]; exact W.add_mem h h') (fun s t => ?_) hu
    refine mem_span_mul_top_induction (C := fun v => s * x * t * v ∈ W)
      (fun v v' h h' => by simp only [mul_add]; exact W.add_mem h h') (fun s' t' => ?_) hv
    rw [show s * x * t * (s' * y * t') = s * (x * (t * s') * y) * t' by
      simp only [mul_assoc]]
    exact Ideal.mul_mem_right _ W (W.mul_mem_left _ (hxy _))
  have key : ∀ j, (X * Y) ^ j ≤ Q → X ≤ W ∨ Y ≤ W := by
    intro j
    induction j with
    | zero =>
      intro h
      rw [Submodule.pow_zero, Ideal.one_eq_top, top_le_iff] at h
      exact absurd h hQ.1
    | succ j ih =>
      intro h
      rw [Submodule.pow_succ, ← Ideal.mul_assoc] at h
      rcases primary hQ h with h1 | ⟨n, hn⟩
      · rcases primary hQ h1 with h2 | ⟨n, hn⟩
        · exact ih h2
        · exact Or.inl (hlarge X inferInstance ⟨n, hn⟩)
      · exact Or.inr (hlarge Y inferInstance ⟨n, hn⟩)
  rcases key k ((pow_right_mono hXY k).trans hk) with h | h
  · exact Or.inl (h (mem_span_mul_top x))
  · exact Or.inr (h (mem_span_mul_top y))

/-- If `S c + W = S a` with `c` regular modulo `W`, then `a` is right regular modulo `W` and
`W = W a ⊆ ⋂ₙ S aⁿ`. -/
theorem gen_of_regMod {W : Ideal S} [W.IsTwoSided] {c a : S} (hc : NilRank.IsRegMod W c)
    (ha : span {c} ⊔ W = span {a}) :
    (∀ x, x * a ∈ W → x ∈ W) ∧ ∀ w ∈ W, ∀ n, w ∈ span {a ^ n} := by
  obtain ⟨s, w₀, hw₀, hsa⟩ : ∃ s w₀, w₀ ∈ W ∧ a = s * c + w₀ := by
    have : a ∈ span {c} ⊔ W := ha ▸ mem_span_singleton_self a
    obtain ⟨y, hy, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨s, rfl⟩ := mem_span_singleton'.mp hy
    exact ⟨s, w₀, hw₀, rfl⟩
  obtain ⟨t, htc⟩ : ∃ t, t * a = c := by
    have : c ∈ span {a} := ha ▸ Submodule.mem_sup_left (mem_span_singleton_self c)
    exact mem_span_singleton'.mp this
  have hts : t * s - 1 ∈ W := by
    refine hc.2 _ ?_
    have : (t * s - 1) * c = -(t * w₀) := by
      calc (t * s - 1) * c = t * (s * c + w₀) - c - t * w₀ := by noncomm_ring
        _ = -(t * w₀) := by rw [← hsa, htc]; abel
    rw [this]; exact W.neg_mem (W.mul_mem_left t hw₀)
  have hst : s * t - 1 ∈ W := mul_sub_one_mem_comm W hts
  have hreg : ∀ x, x * a ∈ W → x ∈ W := by
    intro x hx
    have h1 : x * s ∈ W := by
      refine hc.2 _ ?_
      have : x * s * c = x * a - x * w₀ := by rw [hsa]; noncomm_ring
      rw [this]; exact W.sub_mem hx (W.mul_mem_left x hw₀)
    have : x = x * s * t - x * (s * t - 1) := by noncomm_ring
    rw [this]
    exact W.sub_mem (Ideal.mul_mem_right t W h1) (W.mul_mem_left x hst)
  refine ⟨hreg, fun w hw n => ?_⟩
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hwa : w ∈ span {a} := ha ▸ Submodule.mem_sup_right hw
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hwa
    obtain ⟨r', hr'⟩ := mem_span_singleton'.mp (ih r (hreg r hw))
    exact mem_span_singleton'.mpr ⟨r', by rw [pow_succ, ← mul_assoc, hr']⟩

variable (hrn : IsNoetherianRing Sᵐᵒᵖ)
include hrn

/-- **Goldie, Lemma 3.5 (second half)**: if the radical `W` of an irreducible `Q` is larger
than `Q`, every element regular modulo `W` is a unit modulo `Q`. -/
theorem isUnit_mod_of_regMod {Q : Ideal S} [Q.IsTwoSided] (hQ : Irr Q) {W : Ideal S}
    [W.IsTwoSided] (hQW : Q ≤ W) (hWQ : W ≠ Q) {k : ℕ} (hk : W ^ k ≤ Q) {c : S}
    (hc : NilRank.IsRegMod W c) : ∃ u, u * c - 1 ∈ Q ∧ c * u - 1 ∈ Q := by
  obtain ⟨a, ha⟩ : ∃ a, span {c} ⊔ W = span {a} :=
    (IsPrincipalIdealRing.principal (span {c} ⊔ W)).principal
  obtain ⟨-, hpow⟩ := gen_of_regMod hc ha
  obtain ⟨v, hv⟩ := goldie31 hrn a
  have hW0 : ∀ w ∈ W, w * (1 - a * v) = 0 := fun w hw => hv w (hpow w hw)
  have hWZ : W * (span {1 - a * v} * ⊤) ≤ Q := by
    rw [mul_le]
    intro w hw z hz
    refine mem_span_mul_top_induction (C := fun z => w * z ∈ Q)
      (fun y z h h' => by simp only [mul_add]; exact Q.add_mem h h') (fun s t => ?_) hz
    rw [← mul_assoc, ← mul_assoc, hW0 _ (Ideal.mul_mem_right s W hw), zero_mul]
    exact Q.zero_mem
  rcases primary hQ hWZ with hWle | ⟨n, hn⟩
  · exact absurd (le_antisymm hWle hQW) hWQ
  have hz : (1 - a * v) ^ n ∈ Q := hn (pow_mem_pow (mem_span_mul_top _) n)
  obtain ⟨w, hw1, -⟩ := exists_mul_one_sub_mem (z := 1 - a * v) hz
  rw [sub_sub_cancel, mul_assoc] at hw1
  have hu₀ : v * w * a - 1 ∈ Q := mul_sub_one_mem_comm Q hw1
  -- `1 ∈ S c + W`
  have h1 : (1 : S) ∈ span {c} ⊔ W := by
    rw [ha]
    have : (1 : S) = v * w * a - (v * w * a - 1) := by abel
    rw [this]
    refine Submodule.sub_mem _ (mem_span_singleton'.mpr ⟨v * w, rfl⟩) ?_
    have : v * w * a - 1 ∈ span {c} ⊔ W := Submodule.mem_sup_right (hQW hu₀)
    rwa [ha] at this
  obtain ⟨y, hy, w', hw', hyw⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s', rfl⟩ := mem_span_singleton'.mp hy
  obtain ⟨w'', -, hw''⟩ := exists_mul_one_sub_mem (z := w') (hk (pow_mem_pow hw' k))
  refine ⟨w'' * s', ?_, mul_sub_one_mem_comm Q ?_⟩
  · rw [mul_assoc, show s' * c = 1 - w' by rw [← hyw]; abel]; exact hw''
  · rw [mul_assoc, show s' * c = 1 - w' by rw [← hyw]; abel]; exact hw''

end Primary

/-! ### The corollary to Goldie's Lemma 3.2 -/

section Corollary

variable [IsPrincipalIdealRing S]

/-- **Goldie, Corollary to Lemma 3.2** (mirrored): if `P' ⊊ P` with `P'` prime, there is
`a ∈ P` with `P' ⊆ ⋂ₙ S aⁿ`. -/
theorem exists_mem_of_lt {P' P : Ideal S} [P'.IsTwoSided] [P.IsTwoSided]
    (hprime : ∀ x y : S, (∀ r, x * r * y ∈ P') → x ∈ P' ∨ y ∈ P') (hle : P' ≤ P)
    (hne : P' ≠ P) : ∃ a ∈ P, ∀ x ∈ P', ∀ n, x ∈ span {a ^ n} := by
  have hsemi : ∀ x : S, (∀ r, x * r * x ∈ P') → x ∈ P' := fun x hx =>
    (hprime x x hx).elim id id
  have hN := NilRank.hyp_of_semiprime hsemi
  obtain ⟨p, hpP, hpP'⟩ : ∃ p ∈ P, p ∉ P' := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hle h)
  obtain ⟨c, hcP, hc⟩ := hN.goldie P hle fun B hB hPB => fun b hb =>
    ((hprime p b fun r => hPB ⟨Ideal.mul_mem_right b P (Ideal.mul_mem_right r P hpP),
      B.mul_mem_left _ hb⟩).resolve_left hpP')
  obtain ⟨a, ha⟩ : ∃ a, span {c} ⊔ P' = span {a} :=
    (IsPrincipalIdealRing.principal (span {c} ⊔ P')).principal
  refine ⟨a, ?_, (gen_of_regMod hc ha).2⟩
  have : span {c} ⊔ P' ≤ P := sup_le ((span_singleton_le_iff_mem P).mpr hcP) hle
  exact this (ha ▸ mem_span_singleton_self a)

end Corollary

/-! ### Regularity modulo a minimal prime (Goldie theory of `S ⧸ N`) -/

section MinimalPrime

/-- In a semiprime left Noetherian ring, if `I c x = 0` for a two-sided ideal `I` and a right
cancellable `c`, then `I x = 0`: `I c ≅ I` is essential in `I`, so `I x` is singular. -/
theorem mul_eq_zero_of_mul_mul_eq_zero {A : Type*} [Ring A] [IsNoetherianRing A]
    (hsemi : ∀ a : A, (∀ r, a * r * a = 0) → a = 0) (I : Ideal A) [I.IsTwoSided] {c : A}
    (hc : ∀ x, x * c = 0 → x = 0) {x : A} (h : ∀ y ∈ I, y * c * x = 0) :
    ∀ y ∈ I, y * x = 0 := by
  have hdim : HasFiniteUniformDimension A A := hasFiniteUniformDimension_of_isNoetherian
  have hns : IsLeftNonsingular A := Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance
  set f := LinearMap.mulRight A c
  have hinj : Function.Injective f := Goldie.injective_mulRight hc
  have hIc : Submodule.map f I ≤ I := by
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_right c I hy
  -- `I c` is essential in `I`
  have hess : ∀ K : Ideal A, K ≤ I → K ⊓ Submodule.map f I = ⊥ → K = ⊥ := by
    intro K hKI hK
    by_contra hK0
    have key : ∀ n : ℕ, HasIndepChain n I := by
      intro n
      induction n with
      | zero => trivial
      | succ n ih =>
        exact ⟨K, Submodule.map f I, hK0, hKI, hIc, disjoint_iff.mpr hK, ih.map hinj⟩
    have hle := (hasIndepChain_le_udim ((key ((udim A A).toNat + 1)).mono le_top)).trans
      (udim_eq_toNat hdim).le
    norm_cast at hle
    omega
  intro y hy
  refine hns _ (IsEssential.mono (N := Submodule.comap (LinearMap.toSpanSingleton A A y) (Submodule.map f I))
    (fun r hr => ?_) fun K hK => ?_)
  · obtain ⟨y', hy', hy'r⟩ := hr
    rw [mem_leftAnnihilator_singleton, ← mul_assoc]
    change r • y * x = 0
    rw [← LinearMap.toSpanSingleton_apply, ← hy'r]
    exact h y' hy'
  · by_cases hKy : K.map (LinearMap.toSpanSingleton A A y) = ⊥
    · intro hbot
      apply hK
      rw [eq_bot_iff]
      intro k hk
      have hk' : k • y = 0 := by
        have := Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton A A y) hk
        rwa [hKy, Submodule.mem_bot] at this
      have h1 : k ∈ Submodule.comap (LinearMap.toSpanSingleton A A y) (Submodule.map f I) := by
        rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, hk']
        exact Submodule.zero_mem _
      have : k ∈ Submodule.comap (LinearMap.toSpanSingleton A A y) (Submodule.map f I) ⊓ K :=
        Submodule.mem_inf.mpr ⟨h1, hk⟩
      rwa [hbot] at this
    · have hle : K.map (LinearMap.toSpanSingleton A A y) ≤ I := by
        rintro _ ⟨k, -, rfl⟩
        simpa using I.mul_mem_left k hy
      have hne := mt (hess _ hle) hKy
      obtain ⟨z, ⟨⟨k, hkK, rfl⟩, hz⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp hne
      intro hbot
      have : k ∈ Submodule.comap (LinearMap.toSpanSingleton A A y) (Submodule.map f I) ⊓ K :=
        ⟨hz, hkK⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hz0 (by rw [this, map_zero])

/-- A two-sided ideal of `B`, as a (two-sided) left ideal of `Bᵐᵒᵖ`. -/
def opIdeal {B : Type*} [Ring B] (J : Ideal B) [J.IsTwoSided] : Ideal Bᵐᵒᵖ where
  carrier := {z | unop z ∈ J}
  add_mem' := fun hx hy => by simpa using J.add_mem hx hy
  zero_mem' := by simp
  smul_mem' := fun r z hz => by
    change unop (r * z) ∈ J
    rw [unop_mul]; exact Ideal.mul_mem_right _ J hz

instance {B : Type*} [Ring B] (J : Ideal B) [J.IsTwoSided] : (opIdeal J).IsTwoSided :=
  ⟨fun {z} r hz => by
    change unop (z * r) ∈ J
    rw [unop_mul]; exact J.mul_mem_left _ hz⟩

theorem mem_opIdeal {B : Type*} [Ring B] {J : Ideal B} [J.IsTwoSided] {z : Bᵐᵒᵖ} :
    z ∈ opIdeal J ↔ unop z ∈ J := Iff.rfl

variable {N : Ideal S} [N.IsTwoSided]

theorem semiprime_quotient (hsemi : ∀ x : S, (∀ r, x * r * x ∈ N) → x ∈ N) :
    ∀ a : S ⧸ N, (∀ r : S ⧸ N, a * r * a = 0) → a = 0 := by
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine Ideal.Quotient.eq_zero_iff_mem.mpr (hsemi x fun r ↦ ?_)
  have := ha (Ideal.Quotient.mk N r)
  rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this

/-- `mul_eq_zero_of_mul_mul_eq_zero` modulo `N`, left version. -/
theorem mem_of_mul_mul_mem_left [IsNoetherianRing S]
    (hsemi : ∀ x : S, (∀ r, x * r * x ∈ N) → x ∈ N) (I : Ideal S) [I.IsTwoSided] {c : S}
    (hc : NilRank.IsRegMod N c) {x : S} (h : ∀ y ∈ I, y * c * x ∈ N) :
    ∀ y ∈ I, y * x ∈ N := by
  have := NilRank.isNoetherianRing_quotient' (N := N)
  have hsurj := Ideal.Quotient.mk_surjective (I := N)
  set π := Ideal.Quotient.mk N
  have key := mul_eq_zero_of_mul_mul_eq_zero (semiprime_quotient hsemi) (I.map π)
    (c := π c) (x := π x) (fun z hz => by
      obtain ⟨z, rfl⟩ := hsurj z
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hc.2 z hz) (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hz
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact h y hy)
  intro y hy
  have := key (π y) (Ideal.mem_map_of_mem π hy)
  rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this

/-- `mul_eq_zero_of_mul_mul_eq_zero` modulo `N`, right version (needs right Noetherian). -/
theorem mem_of_mul_mul_mem_right (hrn : IsNoetherianRing Sᵐᵒᵖ)
    (hsemi : ∀ x : S, (∀ r, x * r * x ∈ N) → x ∈ N) (I : Ideal S) [I.IsTwoSided] {c : S}
    (hc : NilRank.IsRegMod N c) {x : S} (h : ∀ y ∈ I, x * c * y ∈ N) :
    ∀ y ∈ I, x * y ∈ N := by
  have hsurj := Ideal.Quotient.mk_surjective (I := N)
  set π := Ideal.Quotient.mk N
  have : IsNoetherianRing (S ⧸ N)ᵐᵒᵖ :=
    isNoetherianRing_of_surjective Sᵐᵒᵖ (S ⧸ N)ᵐᵒᵖ (RingHom.op π) fun z => by
      obtain ⟨y, hy⟩ := hsurj (unop z)
      exact ⟨op y, by simp [hy]⟩
  have hsemi' : ∀ a : (S ⧸ N)ᵐᵒᵖ, (∀ r, a * r * a = 0) → a = 0 := by
    intro a ha
    have := semiprime_quotient hsemi (unop a) fun r => by
      have := congrArg unop (ha (op r))
      simpa [mul_assoc] using this
    simpa using congrArg op this
  have key := mul_eq_zero_of_mul_mul_eq_zero hsemi' (opIdeal (I.map π))
    (c := op (π c)) (x := op (π x)) (fun z hz => by
      have hz' : π c * unop z = 0 := by simpa using congrArg unop hz
      obtain ⟨z', hz''⟩ := hsurj (unop z)
      rw [← hz'', ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz'
      have := hc.1 z' hz'
      apply unop_injective
      rw [← hz'', unop_zero, Ideal.Quotient.eq_zero_iff_mem]; exact this) (fun z hz => by
      obtain ⟨y, hy, hyz⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp (mem_opIdeal.mp hz)
      apply unop_injective
      simp only [unop_mul, unop_op, unop_zero, ← hyz, ← map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem, ← mul_assoc]
      exact h y hy)
  intro y hy
  have := key (op (π y)) (mem_opIdeal.mpr (by simpa using Ideal.mem_map_of_mem π hy))
  have := congrArg unop this
  simp only [unop_mul, unop_op, unop_zero, ← map_mul] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

end MinimalPrime

/-! ### `C(N) ⊆ C(0)` -/

section Regular

/-- A prime (elementwise) proper two-sided ideal containing a finite intersection of two-sided
ideals contains one of them. -/
theorem exists_le_of_iInf_le {ι : Type*} {P : Ideal S}
    (hP : ∀ x y : S, (∀ r, x * r * y ∈ P) → x ∈ P ∨ y ∈ P) (hPtop : P ≠ ⊤) (J : ι → Ideal S)
    [∀ i, (J i).IsTwoSided] (O : Finset ι) (h : ⨅ i ∈ O, J i ≤ P) : ∃ i ∈ O, J i ≤ P := by
  classical
  induction O using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top, top_le_iff] at h
    exact absurd h hPtop
  | insert a O _ ih =>
    rw [Finset.iInf_insert] at h
    by_cases ha : J a ≤ P
    · exact ⟨a, Finset.mem_insert_self a O, ha⟩
    obtain ⟨x, hxa, hxP⟩ := Set.not_subset.mp ha
    obtain ⟨i, hi, hiP⟩ := ih fun y hy => (hP x y fun r => h ⟨Ideal.mul_mem_right y _
      (Ideal.mul_mem_right r _ hxa), Ideal.mul_mem_left _ _ hy⟩).resolve_left hxP
    exact ⟨i, Finset.mem_insert_of_mem hi, hiP⟩

theorem isTwoSided_biInf {ι : Type*} (J : ι → Ideal S) [∀ i, (J i).IsTwoSided] (O : Set ι) :
    (⨅ i ∈ O, J i).IsTwoSided :=
  ⟨fun r hx => by
    simp only [Submodule.mem_iInf] at hx ⊢
    exact fun i hi => Ideal.mul_mem_right r _ (hx i hi)⟩

theorem mem_finset_inf {t : Finset (TwoSidedIdeal S)} {x : S} :
    x ∈ t.inf id ↔ ∀ q ∈ t, x ∈ q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.inf_insert, TwoSidedIdeal.mem_inf, ih]; simp

variable [IsPrincipalIdealRing S] (hrn : IsNoetherianRing Sᵐᵒᵖ)
include hrn

/-- **`C(N) ⊆ C(0)`** for a left principal ideal ring that is right Noetherian (the content of
Goldie's Theorem C used for the Ore conditions): the largest nilpotent ideal `N` is such that
every element regular modulo `N` is regular. -/
theorem exists_nilpotent_regMod_reg :
    ∃ N : Ideal S, N.IsTwoSided ∧ (∃ K, N ^ K = ⊥) ∧ (∀ x, (∀ r, x * r * x ∈ N) → x ∈ N) ∧
      ∀ c, NilRank.IsRegMod N c → c ∈ nonZeroDivisors S := by
  classical
  have hwfI : WellFoundedGT (Ideal S) := Goldie.wellFoundedGT_submodule_of_isNoetherianRing
    inferInstance
  have hinjAs : Function.Injective (TwoSidedIdeal.asIdeal (R := S)) := fun a b hab => by
    rw [← Ideal.toTwoSided_asIdeal a, ← Ideal.toTwoSided_asIdeal b]
    congr 1
  have hwf : WellFoundedGT (TwoSidedIdeal S) :=
    StrictMono.wellFoundedGT (f := TwoSidedIdeal.asIdeal) (TwoSidedIdeal.asIdeal.monotone.strictMono_of_injective hinjAs)
  have hasle : ∀ a b : TwoSidedIdeal S, a.asIdeal ≤ b.asIdeal → a ≤ b := fun a b h =>
    TwoSidedIdeal.le_iff.mpr h
  -- an irredundant decomposition of `0` into irreducible two-sided ideals
  obtain ⟨s₀, hs₀inf, hs₀irr⟩ := exists_infIrred_decomposition (⊥ : TwoSidedIdeal S)
  let Pn : ℕ → Prop := fun n => ∃ t : Finset (TwoSidedIdeal S), t.card = n ∧ t.inf id = ⊥ ∧
    ∀ q ∈ t, InfIrred q
  have hP : ∃ n, Pn n := ⟨_, s₀, rfl, hs₀inf, hs₀irr⟩
  obtain ⟨t, htcard, htinf, htirr⟩ := Nat.find_spec hP
  have hmin : ∀ q ∈ t, ¬ ((t.erase q).inf id ≤ q) := by
    intro q hq hle
    refine Nat.find_min hP (m := (t.erase q).card) ?_ ⟨t.erase q, rfl, ?_, fun q' hq' =>
      htirr q' (Finset.mem_of_mem_erase hq')⟩
    · rw [← htcard]; exact Finset.card_erase_lt_of_mem hq
    · rw [← htinf, ← Finset.insert_erase hq, Finset.inf_insert, Finset.insert_erase hq]
      exact (inf_eq_right.mpr hle).symm
  have hzero : ∀ x : S, (∀ q ∈ t, x ∈ q) → x = 0 := fun x hx => by
    have : x ∈ t.inf id := mem_finset_inf.mpr hx
    rwa [htinf, TwoSidedIdeal.mem_bot] at this
  -- each `q ∈ t` is irreducible as a two-sided `Ideal`
  have hIrr : ∀ q ∈ t, Irr q.asIdeal := by
    intro q hq
    refine ⟨fun h => (htirr q hq).1 ?_, fun A B hA hB hQA hQB hAB => ?_⟩
    · intro b _
      exact TwoSidedIdeal.le_iff.mpr fun x _ =>
        TwoSidedIdeal.mem_asIdeal.mp (show x ∈ q.asIdeal from h ▸ Submodule.mem_top)
    · have e : A.toTwoSided ⊓ B.toTwoSided = q := by
        ext x
        rw [TwoSidedIdeal.mem_inf, Ideal.mem_toTwoSided, Ideal.mem_toTwoSided,
          ← TwoSidedIdeal.mem_asIdeal, ← hAB, Submodule.mem_inf]
      rcases (htirr q hq).2 e with h | h
      · left; rw [← h, Ideal.asIdeal_toTwoSided]
      · right; rw [← h, Ideal.asIdeal_toTwoSided]
  -- radicals
  have hrad := fun q : TwoSidedIdeal S => exists_radical_rel q.asIdeal
  choose W hW2 hQW hWk hlarge hWsemi using hrad
  choose k hk using hWk
  have hWprime : ∀ q ∈ t, ∀ x y : S, (∀ r, x * r * y ∈ W q) → x ∈ W q ∨ y ∈ W q := by
    intro q hq
    have := hW2 q
    exact radical_prime (hIrr q hq) (hk q) (hlarge q)
  have hWtop : ∀ q ∈ t, W q ≠ ⊤ := by
    intro q hq h
    apply (hIrr q hq).1
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : S) ∈ W q ^ k q := by
      rw [show (1 : S) = 1 ^ k q by rw [one_pow]]
      exact pow_mem_pow (h ▸ Submodule.mem_top) _
    have := hk q h1
    simpa using Ideal.mul_mem_left _ x this
  -- the largest nilpotent ideal is the intersection of the radicals
  obtain ⟨N, hN2, ⟨K, hK⟩, hNlarge, hNsemi⟩ := exists_largest_nilpotent (R := S)
  have hWN : ∀ x, (∀ q ∈ t, x ∈ W q) → x ∈ N := by
    intro x hx
    set M : Ideal S := ⨅ q ∈ (t : Set (TwoSidedIdeal S)), W q
    have := isTwoSided_biInf W (t : Set (TwoSidedIdeal S))
    refine hNlarge M this ⟨∑ q ∈ t, k q, ?_⟩ (by simp only [M, Submodule.mem_iInf]; exact hx)
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    refine hzero z fun q hq => ?_
    have := hW2 q
    have hMq : M ≤ W q := iInf₂_le q hq
    have h1 := (pow_right_mono hMq _) hz
    have h2 := Ideal.pow_le_pow_right (I := W q) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      hq) h1
    exact TwoSidedIdeal.mem_asIdeal.mp (hk q h2)
  -- radicals are pairwise incomparable
  have hinc : ∀ q ∈ t, ∀ q' ∈ t, W q' ≤ W q → W q' = W q := by
    intro q hq q' hq' hle
    by_contra hne
    have := hW2 q
    have := hW2 q'
    obtain ⟨a, haW, ha⟩ := exists_mem_of_lt (hWprime q' hq') hle hne
    have hak : a ^ k q ∈ q.asIdeal := hk q (pow_mem_pow haW _)
    have hW'q : W q' ≤ q.asIdeal := fun x hx => by
      obtain ⟨r, rfl⟩ := mem_span_singleton'.mp (ha x hx (k q))
      exact Ideal.mul_mem_left _ r hak
    have hqq' : q' ≠ q := fun h => hne (h ▸ rfl)
    exact hmin q hq ((Finset.inf_le (Finset.mem_erase.mpr ⟨hqq', hq'⟩)).trans
      (hasle _ _ ((hQW q').trans hW'q)))
  -- regular modulo `N` ⟹ regular modulo every radical
  have hregW : ∀ c, NilRank.IsRegMod N c → ∀ q ∈ t, NilRank.IsRegMod (W q) c := by
    intro c hc q hq
    have := hW2 q
    set O := t.filter fun q' => W q' ≠ W q
    set I : Ideal S := ⨅ q' ∈ (O : Set (TwoSidedIdeal S)), W q'
    have hI2 := isTwoSided_biInf W (O : Set (TwoSidedIdeal S))
    have hIW : ¬ I ≤ W q := by
      intro hle
      have h1 : ⨅ q' ∈ O, W q' ≤ W q := by simpa [I] using hle
      obtain ⟨q', hq'O, hq'⟩ := exists_le_of_iInf_le (hWprime q hq) (hWtop q hq) W O h1
      obtain ⟨hq't, hne⟩ := Finset.mem_filter.mp hq'O
      exact hne (hinc q hq q' hq't hq')
    obtain ⟨y₀, hy₀I, hy₀W⟩ := Set.not_subset.mp hIW
    have hmemI : ∀ y ∈ I, ∀ q' ∈ t, W q' ≠ W q → y ∈ W q' := fun y hy q' hq' hne => by
      simp only [I, Submodule.mem_iInf] at hy
      exact hy q' (Finset.mem_filter.mpr ⟨hq', hne⟩)
    have hyw : ∀ y ∈ I, ∀ w ∈ W q, y * w ∈ N ∧ w * y ∈ N := fun y hy w hw =>
      ⟨hWN _ fun q' hq' => by
        have := hW2 q'
        by_cases he : W q' = W q
        · rw [he]; exact Ideal.mul_mem_left _ y hw
        · exact Ideal.mul_mem_right w _ (hmemI y hy q' hq' he),
      hWN _ fun q' hq' => by
        have := hW2 q'
        by_cases he : W q' = W q
        · rw [he]; exact Ideal.mul_mem_right y _ hw
        · exact Ideal.mul_mem_left _ w (hmemI y hy q' hq' he)⟩
    constructor
    · intro x hx
      have h1 := mem_of_mul_mul_mem_left hNsemi I hc fun y hy => by
        rw [mul_assoc]; exact (hyw y hy _ hx).1
      refine ((hWprime q hq) y₀ x fun r => ?_).resolve_left hy₀W
      have := h1 (y₀ * r) (Ideal.mul_mem_right r I hy₀I)
      exact (hlarge q N hN2 ⟨K, by rw [hK]; exact bot_le⟩) this
    · intro x hx
      have h1 := mem_of_mul_mul_mem_right hrn hNsemi I hc fun y hy => (hyw y hy _ hx).2
      refine ((hWprime q hq) x y₀ fun r => ?_).resolve_right hy₀W
      have := h1 (r * y₀) (I.mul_mem_left r hy₀I)
      rw [← mul_assoc] at this
      exact (hlarge q N hN2 ⟨K, by rw [hK]; exact bot_le⟩) this
  -- conclusion
  refine ⟨N, hN2, ⟨K, hK⟩, hNsemi, fun c hc => ?_⟩
  have hcomp : ∀ q ∈ t, (∀ x, c * x ∈ q.asIdeal → x ∈ q.asIdeal) ∧
      (∀ x, x * c ∈ q.asIdeal → x ∈ q.asIdeal) := by
    intro q hq
    have := hW2 q
    have hr := hregW c hc q hq
    by_cases he : W q = q.asIdeal
    · rw [← he]
      exact ⟨fun x hx => hr.1 x hx, fun x hx => hr.2 x hx⟩
    · obtain ⟨u, hu1, hu2⟩ := isUnit_mod_of_regMod hrn (hIrr q hq) (hQW q) he (hk q) hr
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have : x = u * (c * x) - (u * c - 1) * x := by noncomm_ring
        rw [this]
        exact Submodule.sub_mem _ (q.asIdeal.mul_mem_left u hx) (Ideal.mul_mem_right x _ hu1)
      · have : x = x * c * u - x * (c * u - 1) := by noncomm_ring
        rw [this]
        exact Submodule.sub_mem _ (Ideal.mul_mem_right u _ hx) (q.asIdeal.mul_mem_left x hu2)
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => hzero x fun q hq => TwoSidedIdeal.mem_asIdeal.mp
      ((hcomp q hq).1 x (by rw [hx]; exact Submodule.zero_mem _)),
    fun x hx => hzero x fun q hq => TwoSidedIdeal.mem_asIdeal.mp
      ((hcomp q hq).2 x (by rw [hx]; exact Submodule.zero_mem _))⟩

end Regular

/-! ### Small's theorem: the Ore conditions -/

section Small

/-- The left Ore condition for the regular elements gives `P_94.left`. -/
theorem P_94_left_of_forall_exists {A : Type u} [Ring A]
    (h : ∀ (r s : A), s ∈ nonZeroDivisors A → ∃ s' ∈ nonZeroDivisors A, ∃ r', s' * r = r' * s) :
    P_94.left A := by
  choose s' hs' r' hr' using h
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : A) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ r' r s s.property
    oreDenom := fun r s ↦ ⟨s' r s s.property, hs' r s s.property⟩
    ore_eq := fun r s ↦ hr' r s s.property }⟩

/-- **Small's theorem, left Ore half** (McConnell–Robson 4.1.3–4.1.4): if `A` is left Noetherian,
`N` is nilpotent with `A ⧸ N` semiprime, and every element regular modulo `N` is regular, then
`A` is left Ore.  For regular `s`, `A s ≅ A`, so `ρ(A ⧸ A s) = 0` and `A ⧸ A s` is
`C(N)`-torsion. -/
theorem P_94_left_of_regMod {A : Type u} [Ring A] [IsNoetherianRing A] (N : Ideal A)
    [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) (hsemi : ∀ x : A, (∀ r, x * r * x ∈ N) → x ∈ N)
    (hreg : ∀ c, NilRank.IsRegMod N c → c ∈ nonZeroDivisors A) : P_94.left A := by
  have hN := NilRank.hyp_of_semiprime hsemi
  refine P_94_left_of_forall_exists fun r s hs => ?_
  have hs' : ∀ x : A, x * s = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hs).2
  have h1 := NilRank.rho_add (X := A) hN hK (Ideal.span {s})
  have h2 : NilRank.rho N K (Ideal.span {s} : Submodule A A) = NilRank.rho N K A :=
    (NilRank.rho_congr (linearEquivSpanSingleton hs')).symm
  have h3 : NilRank.rk N K (Ideal.span {s}) ⊤ = 0 := by
    rw [NilRank.rk_top_eq_rho]; omega
  have h4 := (NilRank.rk_eq_zero_iff hN K (Ideal.span {s}) ⊤ le_top
    ((NilRank.npow_eq_bot hK ⊤).le.trans bot_le)).mp h3 r Submodule.mem_top
  obtain ⟨c, hc, hcr⟩ := h4
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hcr
  exact ⟨c, hreg c hc, r', by rw [hr', smul_eq_mul]⟩

end Small

/-! ### The main theorem -/

section Main

theorem unop_mem_nonZeroDivisors' {B : Type*} [Ring B] {x : Bᵐᵒᵖ}
    (hx : x ∈ nonZeroDivisors Bᵐᵒᵖ) : unop x ∈ nonZeroDivisors B := by
  rw [mem_nonZeroDivisors_iff] at hx ⊢
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · exact op_injective (hx.2 _ (unop_injective (by simpa using hy)))
  · exact op_injective (hx.1 _ (unop_injective (by simpa using hy)))

/-- **Goldie 1962, Theorem C + Corollary** (consequence for the Ore conditions): a ring in which
every right ideal is principal and which is left Noetherian is a left and right Ore ring. -/
theorem P_94_left_right_of_rightPIR {R : Type u} [Ring R] (h66 : IsPrincipalIdealRing Rᵐᵒᵖ)
    (h64 : IsNoetherianRing R) : P_94.left R ∧ P_94.right R := by
  have hrn : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  obtain ⟨N, hN2, ⟨K, hK⟩, hsemi, hreg⟩ := exists_nilpotent_regMod_reg (S := Rᵐᵒᵖ) hrn
  refine ⟨?_, P_94_left_of_regMod N hK hsemi hreg⟩
  -- transport `N` to `R`
  let NR : Ideal R :=
    { carrier := {x | op x ∈ N}
      add_mem' := fun hx hy => by simpa using N.add_mem hx hy
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        change op (r * x) ∈ N
        rw [op_mul]; exact Ideal.mul_mem_right _ N hx }
  have hNR2 : NR.IsTwoSided := ⟨fun {x} r hx => by
    change op (x * r) ∈ N
    rw [op_mul]; exact N.mul_mem_left _ hx⟩
  have hpow : ∀ k, ∀ x ∈ NR ^ k, op x ∈ N ^ k := by
    intro k
    induction k with
    | zero => intro x _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      intro x hx
      rw [Submodule.pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun y z hy hz => ?_)
      · rw [op_mul, IsTwoSided.pow_succ]
        exact mul_mem_mul hb (ih a ha)
      · rw [op_add]; exact Submodule.add_mem _ hy hz
  have hNRK : NR ^ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have := hpow K x hx
    rw [hK, Submodule.mem_bot] at this
    simpa using congrArg unop this
  refine P_94_left_of_regMod NR hNRK (fun x hx => ?_) (fun c hc => ?_)
  · refine hsemi (op x) fun r => ?_
    have := hx (unop r)
    change op (x * unop r * x) ∈ N at this
    simpa [mul_assoc] using this
  · have hc' : NilRank.IsRegMod N (op c) :=
      ⟨fun y hy => by
        have : unop y * c ∈ NR := by
          change op (unop y * c) ∈ N; simpa using hy
        exact hc.2 _ this,
      fun y hy => by
        have : c * unop y ∈ NR := by
          change op (c * unop y) ∈ N; simpa using hy
        exact hc.1 _ this⟩
    simpa using unop_mem_nonZeroDivisors' (hreg _ hc')

end Main

end PIROre

end DartLean
