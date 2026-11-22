module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Orzech
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

/-! # Left principal ideal rings with a completely prime nilpotent ideal (T_100733, T_100734)

Setting: `T` is a left principal ideal ring and `N` a two-sided ideal with `Nᵐ = 0` which is
*completely prime*: `a b ∈ N → a ∈ N ∨ b ∈ N` (so `T ⧸ N` is a domain).  The filtration
`T = N⁰ ⊇ N ⊇ N² ⊇ ⋯ ⊇ Nᵐ = 0` gives every `y ≠ 0` a *level* `k`: `y ∈ Nᵏ ∖ Nᵏ⁺¹`.

* `mem_of_mul_mem`: for `a ∉ N`, right multiplication by `a` is injective on
  `Nᵏ / Nᵏ⁺¹`.  Surjectivity at level `k` follows from injectivity at the lower levels (write
  `T a + Nᵏ = T z`); injectivity follows from surjectivity, since `Nᵏ / Nᵏ⁺¹` is a Noetherian left
  `T`-module (`IsNoetherian.injective_of_surjective_endomorphism`).
* `P_156_left` (**T_100733, local case**): such a `T` is left McCoy.  If `f g = 0` and `g ∉ N[x]`,
  compare the top coefficient of `f` outside `Nᵏ⁺¹` (`k` the level of `f`) with the top coefficient
  of `g` outside `N`: by S1 their product survives in `Nᵏ / Nᵏ⁺¹`, so the corresponding coefficient
  of `f g` is nonzero.  Hence `g ∈ N[x]`, and any `0 ≠ r ∈ Nᵐ⁻¹` kills `g`.
-/

universe u

namespace DartLean.PIRNilDomain

open Ideal Polynomial

variable {T : Type u} [Ring T] (N : Ideal T) [N.IsTwoSided]

theorem mul_mem_pow {i j : ℕ} {x y : T} (hx : x ∈ N ^ i) (hy : y ∈ N ^ j) :
    x * y ∈ N ^ (i + j) := by
  rw [IsTwoSided.pow_add]
  exact mul_mem_mul hx hy

omit [N.IsTwoSided] in
theorem mem_pow_zero (x : T) : x ∈ N ^ 0 := by
  rw [Submodule.pow_zero, one_eq_top]
  exact Submodule.mem_top

omit [N.IsTwoSided] in
/-- Every nonzero element has a level. -/
theorem exists_level {m : ℕ} (hm : N ^ m = ⊥) {x : T} (hx : x ≠ 0) :
    ∃ k, x ∈ N ^ k ∧ x ∉ N ^ (k + 1) := by
  classical
  have hP : ∃ j, x ∉ N ^ j := ⟨m, by rw [hm, Submodule.mem_bot]; exact hx⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hP
    rw [h0] at this
    exact this (mem_pow_zero N x)
  refine ⟨k, ?_, hk ▸ Nat.find_spec hP⟩
  have := Nat.find_min hP (show k < Nat.find hP by omega)
  simpa using this

/-- **The coefficient comparison.**  If all coefficients of `f` lie in `Nᵏ`, `p` is the top index
with `f p ∉ Nᵏ⁺¹`, `q` the top index with `g q ∉ N`, and `f p * g q ∉ Nᵏ⁺¹`, then the
`p + q` coefficient of `f g` is not in `Nᵏ⁺¹`. -/
theorem coeff_mul_notMem {k p q : ℕ} {f g : T[X]} (hf : ∀ i, f.coeff i ∈ N ^ k)
    (hp : ∀ i, p < i → f.coeff i ∈ N ^ (k + 1)) (hq : ∀ j, q < j → g.coeff j ∈ N)
    (hpq : f.coeff p * g.coeff q ∉ N ^ (k + 1)) : (f * g).coeff (p + q) ∉ N ^ (k + 1) := by
  classical
  rw [coeff_mul]
  have hmem : (p, q) ∈ Finset.antidiagonal (p + q) := Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem]
  intro h
  apply hpq
  have hrest : ∑ x ∈ (Finset.antidiagonal (p + q)).erase (p, q), f.coeff x.1 * g.coeff x.2 ∈
      N ^ (k + 1) := by
    refine Submodule.sum_mem _ fun x hx => ?_
    obtain ⟨hne, hx1⟩ := Finset.mem_erase.mp hx
    have hsum : x.1 + x.2 = p + q := Finset.mem_antidiagonal.mp hx1
    rcases lt_or_ge p x.1 with h1 | h1
    · exact (N ^ (k + 1)).mul_mem_right _ (hp _ h1)
    · have h1' : x.1 < p := lt_of_le_of_ne h1 fun h => hne (Prod.ext h (by omega))
      have := mul_mem_pow N (hf x.1) (j := 1) (y := g.coeff x.2) (by rw [Submodule.pow_one]; exact hq x.2 (by omega))
      exact this
  have := sub_mem h hrest
  rwa [add_sub_cancel_right] at this

variable [IsPrincipalIdealRing T]

/-- **Surjective half.**  If right multiplication by every `z ∉ N` is injective on the
levels below `k ≥ 1`, then for `a ∉ N` every `c ∈ Nᵏ` is `y a` modulo `Nᵏ⁺¹` with `y ∈ Nᵏ`. -/
theorem exists_sub_mul_mem {k : ℕ} (hk : 0 < k)
    (ih : ∀ j < k, ∀ a : T, a ∉ N → ∀ y ∈ N ^ j, y * a ∈ N ^ (j + 1) → y ∈ N ^ (j + 1))
    {a : T} (ha : a ∉ N) : ∀ c ∈ N ^ k, ∃ y ∈ N ^ k, c - y * a ∈ N ^ (k + 1) := by
  intro c hc
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal (span {a} ⊔ N ^ k)).principal
  replace hz : span {a} ⊔ N ^ k = span {z} := hz
  have ha' : a ∈ span {z} := hz ▸ mem_sup_left (mem_span_singleton_self a)
  obtain ⟨w, hw⟩ := mem_span_singleton'.mp ha'
  have hzN : z ∉ N := fun h => ha (hw ▸ N.mul_mem_left w h)
  have hz' : z ∈ span {a} ⊔ N ^ k := hz ▸ mem_span_singleton_self z
  obtain ⟨p, hp, n, hn, hpn⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨v, rfl⟩ := mem_span_singleton'.mp hp
  have hc' : c ∈ span {z} := hz ▸ mem_sup_right hc
  obtain ⟨t, rfl⟩ := mem_span_singleton'.mp hc'
  have ht : ∀ j, j ≤ k → t ∈ N ^ j := by
    intro j
    induction j with
    | zero => intro _; exact mem_pow_zero N t
    | succ j ihj =>
      intro hj
      exact ih j (by omega) z hzN t (ihj (by omega)) (pow_le_pow_right hj hc)
  refine ⟨t * v, (N ^ k).mul_mem_right v (ht k le_rfl), ?_⟩
  have : t * z - t * v * a = t * n := by rw [← hpn, mul_add, mul_assoc, add_sub_cancel_left]
  rw [this, add_comm k 1]
  exact mul_mem_pow N (by simpa using ht 1 hk) hn

/-- For `a ∉ N`, right multiplication by `a` is injective on `Nᵏ / Nᵏ⁺¹`. -/
theorem mem_of_mul_mem (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) (k : ℕ) :
    ∀ a : T, a ∉ N → ∀ y ∈ N ^ k, y * a ∈ N ^ (k + 1) → y ∈ N ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro a ha y _ hy
    rw [zero_add, Submodule.pow_one] at hy ⊢
    exact (hdom y a hy).resolve_right ha
  intro a ha
  have hsurj := exists_sub_mul_mem N hk ih ha
  -- Injectivity at level `k` from surjectivity (Noetherian modules are Hopfian).
  let P : Submodule T T := N ^ k
  let Q : Submodule T P := Submodule.comap P.subtype (N ^ (k + 1))
  let f : P →ₗ[T] P :=
    { toFun := fun y => ⟨(y : T) * a, (N ^ k).mul_mem_right a y.property⟩
      map_add' := fun y z => Subtype.ext (add_mul _ _ _)
      map_smul' := fun r y => Subtype.ext (mul_assoc r y.val a) }
  have hQ : ∀ x : P, x ∈ Q ↔ (x : T) ∈ N ^ (k + 1) := fun x => Submodule.mem_comap
  have hf : Q ≤ Q.comap f := fun y hy =>
    (hQ (f y)).mpr ((N ^ (k + 1)).mul_mem_right a ((hQ y).mp hy))
  let g := Q.mapQ Q f hf
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective Q c
    obtain ⟨y, hy, hcy⟩ := hsurj c c.property
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
    have : f ⟨y, hy⟩ - c = -⟨c - y * a, sub_mem c.property ((N ^ k).mul_mem_right a hy)⟩ :=
      Subtype.ext (by simp [f])
    rw [this]
    exact Q.neg_mem ((hQ _).mpr hcy)
  have hginj := IsNoetherian.injective_of_surjective_endomorphism g hg
  intro y hy hya
  have h0 : g (Submodule.Quotient.mk ⟨y, hy⟩) = g 0 := by
    rw [map_zero, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hQ _).mpr hya
  exact (hQ _).mp ((Submodule.Quotient.mk_eq_zero Q).mp (hginj h0))

/-- **T_100733, local case.**  A left principal ideal ring with a nilpotent completely prime ideal is
left McCoy. -/
theorem P_156_left (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {m : ℕ} (hm : N ^ m = ⊥) :
    P_156.left T := by
  classical
  intro f g hf hg hfg
  have hnt : Nontrivial T := by
    obtain ⟨j, hj⟩ : ∃ j, g.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (AddMonoidAlgebra.ext <| Finsupp.ext h)
    exact nontrivial_of_ne _ _ hj
  -- All coefficients of `g` lie in `N`.
  have hgN : ∀ j, g.coeff j ∈ N := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₀, hj₀⟩ := hcon
    have hj₀d : j₀ ≤ g.natDegree := by
      by_contra h
      exact hj₀ (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact N.zero_mem)
    set q := Nat.findGreatest (fun j => g.coeff j ∉ N) g.natDegree with hqdef
    have hq : g.coeff q ∉ N := Nat.findGreatest_spec (P := fun j => g.coeff j ∉ N) hj₀d hj₀
    have hqmax : ∀ j, q < j → g.coeff j ∈ N := by
      intro j hj
      by_cases hjd : j ≤ g.natDegree
      · by_contra h
        exact Nat.findGreatest_is_greatest hj hjd h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact N.zero_mem
    -- The level of `f`.
    have hP : ∃ K, ∃ i, f.coeff i ∉ N ^ K := by
      obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (AddMonoidAlgebra.ext <| Finsupp.ext h)
      exact ⟨m, i, by rw [hm, Submodule.mem_bot]; exact hi⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      obtain ⟨i, hi⟩ := Nat.find_spec hP
      rw [h0] at hi
      exact hi (mem_pow_zero N _)
    have hfk : ∀ i, f.coeff i ∈ N ^ k := by
      have := Nat.find_min hP (show k < Nat.find hP by omega)
      push Not at this
      exact this
    obtain ⟨i₀, hi₀⟩ : ∃ i, f.coeff i ∉ N ^ (k + 1) := hk ▸ Nat.find_spec hP
    have hi₀d : i₀ ≤ f.natDegree := by
      by_contra h
      exact hi₀ (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Submodule.zero_mem _)
    set p := Nat.findGreatest (fun i => f.coeff i ∉ N ^ (k + 1)) f.natDegree with hpdef
    have hp : f.coeff p ∉ N ^ (k + 1) :=
      Nat.findGreatest_spec (P := fun i => f.coeff i ∉ N ^ (k + 1)) hi₀d hi₀
    have hpmax : ∀ i, p < i → f.coeff i ∈ N ^ (k + 1) := by
      intro i hi
      by_cases hid : i ≤ f.natDegree
      · by_contra h
        exact Nat.findGreatest_is_greatest hi hid h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Submodule.zero_mem _
    have hpq : f.coeff p * g.coeff q ∉ N ^ (k + 1) := fun h =>
      hp (mem_of_mul_mem N hdom k _ hq _ (hfk p) h)
    apply coeff_mul_notMem N hfk hpmax hqmax hpq
    rw [hfg, coeff_zero]
    exact Submodule.zero_mem _
  -- So `N ≠ 0`; a nonzero element of the last nonzero power of `N` kills `g`.
  have hP : ∃ j, N ^ j = ⊥ := ⟨m, hm⟩
  have hNne : N ≠ ⊥ := by
    intro hN
    apply hg
    ext j
    have := hgN j
    rw [hN, Submodule.mem_bot] at this
    rw [this, coeff_zero]
  obtain ⟨m', hm'⟩ : ∃ m', Nat.find hP = m' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hP
    rw [h0, Submodule.pow_zero, one_eq_top] at this
    exact top_ne_bot this
  have hne : N ^ m' ≠ ⊥ := Nat.find_min hP (show m' < Nat.find hP by omega)
  have hbot : N ^ (m' + 1) = ⊥ := hm' ▸ Nat.find_spec hP
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨r, hr0, ?_⟩
  ext j
  rw [coeff_C_mul, coeff_zero]
  have := mul_mem_pow N hr (j := 1) (y := g.coeff j) (by rw [Submodule.pow_one]; exact hgN j)
  rwa [hbot, Submodule.mem_bot] at this

/-! ### The reversible case (T_100734)

Assume moreover `T` reversible (`a b = 0 → b a = 0`) and `N ^ (m + 1) = 0 ≠ N ^ m`, so the levels
are `0, …, m`.  Write `Nᵏ = T c`.  An element of level `k` is `t c` with `t ∉ N`
(`exists_eq_mul_gen`), and `Nʲ Nᵏ = T (c d)` (`pow_add_eq_span`).  Reversibility upgrades S1 to
left multiplication (`mul_notMem_left`), so levels add under products (`mul_notMem`) and the
right annihilator of an element of level `k` is `Nᵐ⁺¹⁻ᵏ` (`mem_pow_of_mul_eq_zero`).  A left
ideal of level `k` contains `Nᵏ⁺¹` (`pow_succ_le_span`, via `N = N a` for `a ∉ N`), and two left
ideals of the same level meet outside `Nᵏ⁺¹` (`exists_mem_inf`, via the left Ore condition modulo
`N`, `exists_ore`).  Comparing levels then gives the Ikeda–Nakayama condition (`P_106_left`). -/

omit [N.IsTwoSided] [IsPrincipalIdealRing T] in
theorem eq_bot_of_le {m j : ℕ} (htop : N ^ (m + 1) = ⊥) (hj : m + 1 ≤ j) : N ^ j = ⊥ :=
  le_bot_iff.mp (htop ▸ pow_le_pow_right hj)

omit [N.IsTwoSided] [IsPrincipalIdealRing T] in
theorem le_of_mem_notMem {m k : ℕ} (htop : N ^ (m + 1) = ⊥) {y : T} (hy : y ∈ N ^ k)
    (hy' : y ∉ N ^ (k + 1)) : k ≤ m := by
  by_contra h
  rw [eq_bot_of_le N htop (by omega : m + 1 ≤ k), Submodule.mem_bot] at hy
  exact hy' (hy ▸ Submodule.zero_mem _)

omit [N.IsTwoSided] [IsPrincipalIdealRing T] in
/-- A generator of `Nᵏ`, `k ≤ m`, has level `k`. -/
theorem gen_notMem {m k : ℕ} (htop : N ^ (m + 1) = ⊥) (hne : N ^ m ≠ ⊥) (hk : k ≤ m) {c : T}
    (hc : N ^ k = span {c}) : c ∉ N ^ (k + 1) := by
  intro h
  have hle : N ^ k ≤ N ^ (k + 1) := hc ▸ (span_singleton_le_iff_mem _).mpr h
  have hall : ∀ j, N ^ k ≤ N ^ (k + j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      calc N ^ k ≤ N ^ (k + 1) := hle
        _ = N ^ k * N := by rw [Submodule.pow_succ]
        _ ≤ N ^ (k + j) * N := mul_mono_left ih
        _ = N ^ (k + (j + 1)) := by rw [← add_assoc, Submodule.pow_succ]
  apply hne
  rw [eq_bot_iff]
  calc N ^ m ≤ N ^ k := pow_le_pow_right hk
    _ ≤ N ^ (k + (m + 1 - k)) := hall _
    _ = ⊥ := eq_bot_of_le N htop (by omega)

omit [IsPrincipalIdealRing T] in
/-- An element of level `k` is `t c` with `t ∉ N`, where `Nᵏ = T c`. -/
theorem exists_eq_mul_gen {k : ℕ} {c x : T} (hc : N ^ k = span {c}) (hx : x ∈ N ^ k)
    (hx' : x ∉ N ^ (k + 1)) : ∃ t, t ∉ N ∧ x = t * c := by
  have hcm : c ∈ N ^ k := by rw [hc]; exact mem_span_singleton_self c
  rw [hc] at hx
  obtain ⟨t, rfl⟩ := mem_span_singleton'.mp hx
  refine ⟨t, fun ht => hx' ?_, rfl⟩
  rw [add_comm]
  exact mul_mem_pow N (by rwa [Submodule.pow_one]) hcm

omit [IsPrincipalIdealRing T] in
/-- `Nʲ = T c` and `Nᵏ = T d` give `Nʲ⁺ᵏ = T (c d)`. -/
theorem pow_add_eq_span {j k : ℕ} {c d : T} (hc : N ^ j = span {c}) (hd : N ^ k = span {d}) :
    N ^ (j + k) = span {c * d} := by
  have hcm : c ∈ N ^ j := by rw [hc]; exact mem_span_singleton_self c
  have hdm : d ∈ N ^ k := by rw [hd]; exact mem_span_singleton_self d
  apply le_antisymm
  · rw [IsTwoSided.pow_add]
    intro x hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun x y hx hy => add_mem hx hy)
    rw [hc] at hu
    rw [hd] at hv
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hu
    obtain ⟨r', rfl⟩ := mem_span_singleton'.mp hv
    have : c * r' ∈ span {c} := hc ▸ (N ^ j).mul_mem_right r' hcm
    obtain ⟨r'', hr''⟩ := mem_span_singleton'.mp this
    have e : r * c * (r' * d) = r * r'' * (c * d) := by
      rw [mul_assoc r c, ← mul_assoc c r' d, ← hr'']
      simp only [mul_assoc]
    rw [e]
    exact mem_span_singleton'.mpr ⟨_, rfl⟩
  · rw [span_singleton_le_iff_mem]
    exact mul_mem_pow N hcm hdm

/-- `a ∉ N` is right regular. -/
theorem eq_zero_of_mul_eq_zero (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {m : ℕ}
    (htop : N ^ (m + 1) = ⊥) {a : T} (ha : a ∉ N) {x : T} (h : x * a = 0) : x = 0 := by
  by_contra hx
  obtain ⟨k, hk, hk'⟩ := exists_level N htop hx
  exact hk' (mem_of_mul_mem N hdom k a ha x hk (by rw [h]; exact Submodule.zero_mem _))

/-- In a reversible ring, `a ∉ N` is also left regular. -/
theorem eq_zero_of_mul_eq_zero' (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥) {a : T}
    (ha : a ∉ N) {x : T} (h : a * x = 0) : x = 0 :=
  eq_zero_of_mul_eq_zero N hdom htop ha (hrev a x h)

/-- **Left torsion-freeness.**  In the reversible case, left multiplication by `a ∉ N` preserves
levels. -/
theorem mul_notMem_left (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) {a : T} (ha : a ∉ N) {k : ℕ} {y : T} (hy : y ∈ N ^ k)
    (hy' : y ∉ N ^ (k + 1)) : a * y ∉ N ^ (k + 1) := by
  intro hay
  have hkm := le_of_mem_notMem N htop hy hy'
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal (N ^ (m - k))).principal
  replace hw : N ^ (m - k) = span {w} := hw
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (N ^ k)).principal
  replace hc : N ^ k = span {c} := hc
  have hwm : w ∈ N ^ (m - k) := by rw [hw]; exact mem_span_singleton_self w
  obtain ⟨t, ht, rfl⟩ := exists_eq_mul_gen N hc hy hy'
  have hw' : w ∉ N ^ (m - k + 1) := gen_notMem N htop hne (by omega) hw
  have hwt : w * t ∉ N ^ (m - k + 1) := fun h => hw' (mem_of_mul_mem N hdom _ t ht w hwm h)
  obtain ⟨t'', ht'', hwt'⟩ := exists_eq_mul_gen N hw ((N ^ (m - k)).mul_mem_right t hwm) hwt
  have hwc : N ^ m = span {w * c} := by
    have := pow_add_eq_span N hw hc
    rwa [Nat.sub_add_cancel hkm] at this
  have hwc0 : w * c ≠ 0 := by
    intro h0
    have := gen_notMem N htop hne le_rfl hwc
    rw [h0] at this
    exact this (Submodule.zero_mem _)
  have hwy : w * (t * c) ≠ 0 := by
    rw [← mul_assoc, hwt', mul_assoc]
    exact fun h0 => hwc0 (eq_zero_of_mul_eq_zero' N hdom hrev htop ht'' h0)
  have h0 : a * (t * c) * w = 0 := by
    have := mul_mem_pow N hay hwm
    rwa [show k + 1 + (m - k) = m + 1 by omega, htop, Submodule.mem_bot] at this
  rw [mul_assoc] at h0
  exact hwy (hrev _ _ (eq_zero_of_mul_eq_zero' N hdom hrev htop ha h0))

/-- **Levels add** under products, up to the top level. -/
theorem mul_notMem (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) {j k : ℕ} (hjk : j + k ≤ m) {u y : T} (hu : u ∈ N ^ j)
    (hu' : u ∉ N ^ (j + 1)) (hy : y ∈ N ^ k) (hy' : y ∉ N ^ (k + 1)) :
    u * y ∉ N ^ (j + k + 1) := by
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (N ^ j)).principal
  replace hc : N ^ j = span {c} := hc
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (N ^ k)).principal
  replace hd : N ^ k = span {d} := hd
  have hcm : c ∈ N ^ j := by rw [hc]; exact mem_span_singleton_self c
  obtain ⟨t, ht, rfl⟩ := exists_eq_mul_gen N hc hu hu'
  obtain ⟨t', ht', rfl⟩ := exists_eq_mul_gen N hd hy hy'
  have hc' : c ∉ N ^ (j + 1) := gen_notMem N htop hne (by omega) hc
  have hct : c * t' ∉ N ^ (j + 1) := fun h => hc' (mem_of_mul_mem N hdom j t' ht' c hcm h)
  obtain ⟨t'', ht'', hct'⟩ := exists_eq_mul_gen N hc ((N ^ j).mul_mem_right t' hcm) hct
  have hcd := pow_add_eq_span N hc hd
  have hcd' : c * d ∉ N ^ (j + k + 1) := gen_notMem N htop hne hjk hcd
  have htt : t * t'' ∉ N := fun h => (hdom t t'' h).elim ht ht''
  have := mul_notMem_left N hdom hrev htop hne htt
    (by rw [hcd]; exact mem_span_singleton_self _) hcd'
  have e : t * c * (t' * d) = t * t'' * (c * d) := by
    rw [mul_assoc t c, ← mul_assoc c t' d, hct']
    simp only [mul_assoc]
  rwa [e]

/-- **The right annihilator of an element of level `k` is `Nᵐ⁺¹⁻ᵏ`.** -/
theorem mem_pow_of_mul_eq_zero (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) {k : ℕ} {y : T} (hy : y ∈ N ^ k) (hy' : y ∉ N ^ (k + 1)) {u : T}
    (h : y * u = 0) : u ∈ N ^ (m + 1 - k) := by
  by_contra hu
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (Submodule.zero_mem _)
  obtain ⟨j, hj, hj'⟩ := exists_level N htop hu0
  have hkm := le_of_mem_notMem N htop hy hy'
  have hjk : k + j ≤ m := by
    by_contra hc
    exact hu (pow_le_pow_right (by omega) hj)
  exact mul_notMem N hdom hrev htop hne hjk hy hy' hj hj' (by rw [h]; exact Submodule.zero_mem _)

/-- `Nᵏ = Nᵏ a` for `k ≥ 1` and `a ∉ N`. -/
theorem exists_eq_mul_right (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {m : ℕ}
    (htop : N ^ (m + 1) = ⊥) {a : T} (ha : a ∉ N) {k : ℕ} (hk : 0 < k) {c : T}
    (hc : c ∈ N ^ k) : ∃ y ∈ N ^ k, c = y * a := by
  have hstep : ∀ d, ∃ y ∈ N ^ k, c - y * a ∈ N ^ (k + d) := by
    intro d
    induction d with
    | zero => exact ⟨0, Submodule.zero_mem _, by simpa using hc⟩
    | succ d ih =>
      obtain ⟨y, hy, he⟩ := ih
      obtain ⟨y', hy', he'⟩ := exists_sub_mul_mem N (by omega : 0 < k + d)
        (fun j _ => mem_of_mul_mem N hdom j) ha _ he
      refine ⟨y + y', add_mem hy (pow_le_pow_right (by omega) hy'), ?_⟩
      rw [add_mul, ← sub_sub]
      exact he'
  obtain ⟨y, hy, he⟩ := hstep (m + 1)
  rw [eq_bot_of_le N htop (by omega), Submodule.mem_bot, sub_eq_zero] at he
  exact ⟨y, hy, he⟩

/-- A left ideal `T y` with `y` of level `k` contains `Nᵏ⁺¹`. -/
theorem pow_succ_le_span (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {m : ℕ}
    (htop : N ^ (m + 1) = ⊥) {k : ℕ} {y : T} (hy : y ∈ N ^ k) (hy' : y ∉ N ^ (k + 1)) :
    N ^ (k + 1) ≤ span {y} := by
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (N ^ k)).principal
  replace hc : N ^ k = span {c} := hc
  obtain ⟨t, ht, rfl⟩ := exists_eq_mul_gen N hc hy hy'
  rw [IsTwoSided.pow_succ]
  intro x hx
  refine Submodule.mul_induction_on hx (fun n hn w hw => ?_) (fun x z hx hz => add_mem hx hz)
  rw [hc] at hw
  obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hw
  obtain ⟨n', -, hn'⟩ := exists_eq_mul_right N hdom htop ht one_pos (c := n * r)
    (by rw [Submodule.pow_one]; exact N.mul_mem_right r hn)
  rw [← mul_assoc, hn', mul_assoc]
  exact mem_span_singleton'.mpr ⟨n', rfl⟩

omit [N.IsTwoSided] in
/-- **The left Ore condition modulo `N`** (`T` left Noetherian, `t' ∉ N`):
`α t ≡ β t' (mod N)` with `α ∉ N`. -/
theorem exists_ore (t : T) {t' : T} (ht' : t' ∉ N) : ∃ α β : T, α ∉ N ∧ α * t - β * t' ∈ N := by
  by_contra hcon
  push Not at hcon
  let L : ℕ → Ideal T := fun n => Nat.rec (motive := fun _ => Ideal T) N
    (fun _ L => N ⊔ span {t'} ⊔ Submodule.map (LinearMap.toSpanSingleton T T t) L) n
  have hLs : ∀ n, L (n + 1) = N ⊔ span {t'} ⊔ Submodule.map (LinearMap.toSpanSingleton T T t)
      (L n) := fun n => rfl
  have hNL : ∀ n, N ≤ L n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hLs]; exact le_sup_left.trans le_sup_left
  have hmono : ∀ n, L n ≤ L (n + 1) := by
    intro n
    induction n with
    | zero => exact hNL 1
    | succ n ih => rw [hLs (n + 1), hLs n]; exact sup_le_sup_left (Submodule.map_mono ih) _
  have hmem : ∀ n, t' * t ^ n ∈ L (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, mul_one, hLs]
      exact mem_sup_left (mem_sup_right (mem_span_singleton_self t'))
    | succ n ih =>
      rw [hLs (n + 1), pow_succ, ← mul_assoc]
      exact mem_sup_right ⟨_, ih, rfl⟩
  have hnot : ∀ n, t' * t ^ n ∉ L n := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one]; exact ht'
    | succ n ih =>
      intro h
      rw [hLs] at h
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨β, rfl⟩ := mem_span_singleton'.mp hw
      obtain ⟨y, hy, rfl⟩ := hv
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at huv
      have hdiff : (t' * t ^ n - y) * t - β * t' ∈ N := by
        have : (t' * t ^ n - y) * t - β * t' = x := by
          rw [sub_mul, mul_assoc, ← pow_succ, ← huv]
          abel
        rw [this]
        exact hx
      by_contra hα
      exact hcon _ _ (fun h => ih (by
        have := add_mem (hNL n h) hy
        rwa [sub_add_cancel] at this)) hdiff
  let f : ℕ →o Ideal T := ⟨L, monotone_nat_of_le_succ hmono⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  have : L n = L (n + 1) := hn (n + 1) (Nat.le_succ n)
  exact hnot n (by rw [this]; exact hmem n)

/-- **Uniformity.**  Two left ideals of level `k` meet outside `Nᵏ⁺¹`. -/
theorem exists_mem_inf (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) {k : ℕ} {y z : T} (hy : y ∈ N ^ k) (hy' : y ∉ N ^ (k + 1))
    (hz : z ∈ N ^ k) (hz' : z ∉ N ^ (k + 1)) :
    ∃ x ∈ span {y} ⊓ span {z}, x ∉ N ^ (k + 1) := by
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (N ^ k)).principal
  replace hc : N ^ k = span {c} := hc
  have hcm : c ∈ N ^ k := by rw [hc]; exact mem_span_singleton_self c
  obtain ⟨t, ht, rfl⟩ := exists_eq_mul_gen N hc hy hy'
  obtain ⟨t', ht', rfl⟩ := exists_eq_mul_gen N hc hz hz'
  obtain ⟨α, β, hα, hαβ⟩ := exists_ore N t ht'
  refine ⟨α * (t * c), Submodule.mem_inf.mpr ⟨Ideal.mul_mem_left _ _ (mem_span_singleton_self _),
    ?_⟩, mul_notMem_left N hdom hrev htop hne hα hy hy'⟩
  have hdiff : α * (t * c) - β * (t' * c) ∈ N ^ (k + 1) := by
    have e : α * (t * c) - β * (t' * c) = (α * t - β * t') * c := by
      rw [sub_mul, mul_assoc, mul_assoc]
    rw [e, add_comm]
    exact mul_mem_pow N (by rwa [Submodule.pow_one]) hcm
  have := add_mem (pow_succ_le_span N hdom htop hz hz' hdiff)
    (Ideal.mul_mem_left _ β (mem_span_singleton_self (t' * c)))
  rwa [sub_add_cancel] at this

/-- **T_100734, local case.**  A reversible left principal ideal ring with a nilpotent completely prime
ideal is left Ikeda–Nakayama. -/
theorem P_106_left (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hrev : ∀ a b : T, a * b = 0 → b * a = 0) {m : ℕ} (htop : N ^ (m + 1) = ⊥)
    (hne : N ^ m ≠ ⊥) : P_106.left T := by
  intro B C a
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]
  by_cases hB : B = ⊥
  · refine ⟨a, 0, fun x hx => ?_, fun x _ => mul_zero x, (add_zero a).symm⟩
    rw [hB, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
  by_cases hC : C = ⊥
  · refine ⟨0, a, fun x _ => mul_zero x, fun x hx => ?_, (zero_add a).symm⟩
    rw [hC, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
  obtain ⟨y, hyB⟩ := (IsPrincipalIdealRing.principal B).principal
  replace hyB : B = span {y} := hyB
  obtain ⟨z, hzC⟩ := (IsPrincipalIdealRing.principal C).principal
  replace hzC : C = span {z} := hzC
  have hy0 : y ≠ 0 := fun h => hB (by rw [hyB, h, span_singleton_eq_bot.mpr rfl])
  have hz0 : z ≠ 0 := fun h => hC (by rw [hzC, h, span_singleton_eq_bot.mpr rfl])
  obtain ⟨k, hk, hk'⟩ := exists_level N htop hy0
  obtain ⟨l, hl, hl'⟩ := exists_level N htop hz0
  have hBk : ∀ x ∈ B, x ∈ N ^ k := fun x hx => by
    rw [hyB] at hx
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hx
    exact (N ^ k).mul_mem_left r hk
  have hCl : ∀ x ∈ C, x ∈ N ^ l := fun x hx => by
    rw [hzC] at hx
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hx
    exact (N ^ l).mul_mem_left r hl
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hCB : C ≤ B := fun x hx => by
      rw [hyB]
      exact pow_succ_le_span N hdom htop hk hk' (pow_le_pow_right hkl (hCl x hx))
    exact ⟨0, a, fun x _ => mul_zero x, fun x hx => h x (Submodule.mem_inf.mpr ⟨hCB hx, hx⟩),
      (zero_add a).symm⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mem_inf N hdom hrev htop hne hk hk' hl hl'
    have hxB : x ∈ B := by rw [hyB]; exact (Submodule.mem_inf.mp hx).1
    have ha := mem_pow_of_mul_eq_zero N hdom hrev htop hne (hBk x hxB) hx'
      (h x (by rwa [hyB, hzC]))
    have hkm := le_of_mem_notMem N htop hk hk'
    refine ⟨a, 0, fun w hw => ?_, fun x _ => mul_zero x, (add_zero a).symm⟩
    have := mul_mem_pow N (hBk w hw) ha
    rwa [show k + (m + 1 - k) = m + 1 by omega, htop, Submodule.mem_bot] at this
  · have hBC : B ≤ C := fun x hx => by
      rw [hzC]
      exact pow_succ_le_span N hdom htop hl hl' (pow_le_pow_right hlk (hBk x hx))
    exact ⟨a, 0, fun x hx => h x (Submodule.mem_inf.mpr ⟨hx, hBC hx⟩), fun x _ => mul_zero x,
      (add_zero a).symm⟩

end DartLean.PIRNilDomain
