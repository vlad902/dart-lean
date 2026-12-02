module

public import DartLean.Slop.PI.PIMatrixRegev
public import DartLean.Slop.PI.PISemiprimeNil
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Socle.MarkovMaxPICoreRing

/-! # The nil radical of a Rickart PI ring is nilpotent

A finite set of elements of a nil ideal lies in the prime radical by the nil-ideal theorem
for semiprime PI rings (McConnell–Robson, *Noncommutative Noetherian Rings*, 13.2.6(i)).
Levitzki's local nilpotence theorem bounds the lengths of its nonzero words.
In a Rickart ring the annihilators of its finite sets of words give a split filtration.
The orthogonal projections of this filtration put the generators in strictly triangular
form. A multilinear PI with coefficient one on the ordered word forbids an orthogonal
path of its degree and therefore bounds the nilpotence exponent uniformly.
-/

@[expose] public section

namespace DartLean
namespace RickartPINil

open scoped Pointwise

variable {R : Type*} [Ring R]

private theorem principal_ann (hr : P_72.left R) (a : R) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x : R, x * a = 0 ↔ x * e = x := by
  obtain ⟨e, he, h⟩ := P_72_left_iff_exists_isIdempotentElem.mp hr a
  refine ⟨e, he, fun x => ?_⟩
  rw [← mem_leftAnnihilator_singleton, h, Ideal.mem_span_singleton']
  exact ⟨by rintro ⟨y, rfl⟩; rw [mul_assoc, he.eq], fun hx => ⟨x, hx⟩⟩

private theorem finite_ann (hr : P_72.left R) {s : Set R} (hs : s.Finite) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x : R, (∀ a ∈ s, x * a = 0) ↔ x * e = x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, IsIdempotentElem.one, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨e, he, heS⟩ := ih
    obtain ⟨g, hg, hgA⟩ := principal_ann hr (e * a)
    have hge : (1 - e) * g = 1 - e := (hgA _).mp (by
      rw [← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul])
    have hgeg : g * e * g = g * e := by
      have h := congrArg (g * ·) hge
      rw [← mul_assoc] at h
      rw [mul_sub, mul_one, sub_mul, hg.eq] at h
      exact (sub_right_inj.mp h)
    refine ⟨g * e, by rw [IsIdempotentElem, ← mul_assoc, hgeg, mul_assoc, he.eq], fun x => ?_⟩
    simp only [Set.forall_mem_insert]
    constructor
    · rintro ⟨ha, hx⟩
      have hxe := (heS x).mp hx
      have hxg := (hgA x).mp (by rwa [← mul_assoc, hxe])
      rw [← mul_assoc, hxg, hxe]
    · intro hx
      have hxe : x * e = x := by
        calc x * e = (x * (g * e)) * e := by rw [hx]
          _ = x := by rw [mul_assoc x, mul_assoc g, he.eq, hx]
      have hxg : x * g = x := by
        calc x * g = (x * (g * e)) * g := by rw [hx]
          _ = x := by rw [mul_assoc x, hgeg, hx]
      exact ⟨by simpa only [← mul_assoc, hxe] using (hgA x).mpr hxg, (heS x).mpr hxe⟩

private theorem exists_flag (hr : P_72.left R) {s : Set R} (hs : s.Finite) :
    ∃ e : ℕ → R, e 0 = 0 ∧ (∀ k, IsIdempotentElem (e k)) ∧
      (∀ k x, (∀ a ∈ s ^ k, x * a = 0) ↔ x * e k = x) ∧
      (∀ k, e k * e (k + 1) = e k ∧ e (k + 1) * e k = e k) := by
  classical
  choose g hg hgS using fun k => finite_ann hr (MarkovMaxPICore.finite_pow hs k)
  have extend (k : ℕ) (f : R) (hf : IsIdempotentElem f)
      (hfS : ∀ x, (∀ a ∈ s ^ k, x * a = 0) ↔ x * f = x) :
      let p := f + g (k + 1) * (1 - f)
      IsIdempotentElem p ∧ (∀ x, (∀ a ∈ s ^ (k + 1), x * a = 0) ↔ x * p = x) ∧
        f * p = f ∧ p * f = f := by
    dsimp only
    set t := g (k + 1)
    have hft : f * t = f := (hgS (k + 1) f).mp (by
      intro a ha
      rw [pow_succ] at ha
      obtain ⟨b, hb, c, _, rfl⟩ := Set.mem_mul.mp ha
      rw [← mul_assoc, (hfS f).mpr hf.eq _ hb, zero_mul])
    have ht : t * t = t := (hg (k + 1)).eq
    have hpt : (f + t * (1 - f)) * t = f + t * (1 - f) := by
      rw [add_mul, hft, mul_assoc, sub_mul, one_mul, hft, mul_sub, ht, mul_sub, mul_one]
    have hfix (x : R) : x * (f + t * (1 - f)) = x ↔ x * t = x := by
      constructor
      · intro hx
        have h := congrArg (· * t) hx
        calc x * t = (x * (f + t * (1 - f))) * t := h.symm
          _ = x * (f + t * (1 - f)) := by rw [mul_assoc, hpt]
          _ = x := hx
      · intro hx
        rw [mul_add, ← mul_assoc, hx, mul_sub, mul_one, add_sub_cancel]
    refine ⟨(hfix _).mpr ?_, fun x => (hgS (k + 1) x).trans (hfix x).symm, ?_, ?_⟩
    · exact hpt
    · rw [mul_add, hf.eq, ← mul_assoc, hft, mul_sub, mul_one, hf.eq, sub_self, add_zero]
    · rw [add_mul, hf.eq, mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero, add_zero]
  let e : ℕ → R := Nat.rec 0 fun k f => f + g (k + 1) * (1 - f)
  have hbase : ∀ k, IsIdempotentElem (e k) ∧
      (∀ x, (∀ a ∈ s ^ k, x * a = 0) ↔ x * e k = x) := by
    intro k
    induction k with
    | zero => exact ⟨IsIdempotentElem.zero, fun x => by
        change (∀ a ∈ s ^ 0, x * a = 0) ↔ x * 0 = x
        simp [Set.mem_one, eq_comm]⟩
    | succ k ih =>
      have h := extend k (e k) ih.1 ih.2
      exact ⟨h.1, h.2.1⟩
  exact ⟨e, rfl, fun k => (hbase k).1, fun k => (hbase k).2,
    fun k => (extend k (e k) (hbase k).1 (hbase k).2).2.2⟩

private theorem flag_mul {e : ℕ → R} (he : ∀ k, IsIdempotentElem (e k))
    (hnext : ∀ k, e k * e (k + 1) = e k ∧ e (k + 1) * e k = e k) {i j : ℕ}
    (hij : i ≤ j) : e i * e j = e i ∧ e j * e i = e i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨(he i).eq, (he i).eq⟩
  | succ j _ ih =>
    refine ⟨?_, ?_⟩
    · calc e i * e (j + 1) = (e i * e j) * e (j + 1) := by rw [ih.1]
        _ = e i := by rw [mul_assoc, (hnext j).1, ih.1]
    · calc e (j + 1) * e i = e (j + 1) * (e j * e i) := by rw [ih.2]
        _ = e i := by rw [← mul_assoc, (hnext j).2, ih.2]

private theorem exists_partition (hr : P_72.left R) {s : Set R} (hs : s.Finite)
    {q : ℕ} (hq : ∀ a ∈ s ^ q, a = 0) :
    ∃ p : Fin q → R, (∑ i, p i) = 1 ∧
      (∀ i, IsIdempotentElem (p i)) ∧ (∀ i j, i ≠ j → p i * p j = 0) ∧
      ∀ a ∈ s, ∀ i j, i ≤ j → p i * a * p j = 0 := by
  obtain ⟨e, he0, he, heS, heNext⟩ := exists_flag hr hs
  have heq : e q = 1 := by
    simpa using (heS q 1).mp (fun a ha => by rw [hq a ha, one_mul])
  let p : Fin q → R := fun i => e (i.val + 1) - e i.val
  have hsum : ∑ i, p i = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => e (n + 1) - e n)]
    rw [Finset.sum_range_sub, heq, he0, sub_zero]
  have hmul {i j : ℕ} (h : i ≤ j) := flag_mul he heNext h
  have hI (i : Fin q) : IsIdempotentElem (p i) := by
    change p i * p i = p i
    dsimp [p]
    rw [sub_mul, mul_sub, mul_sub, (he _).eq, (he _).eq, (heNext i).1, (heNext i).2,
      sub_self, sub_zero]
  have hOrtho (i j : Fin q) (hij : i ≠ j) : p i * p j = 0 := by
    have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hij (Fin.ext h))
    dsimp [p]
    rw [sub_mul, mul_sub, mul_sub]
    rcases hlt with h | h
    · rw [(hmul (by omega : i.val + 1 ≤ j.val + 1)).1,
        (hmul (by omega : i.val + 1 ≤ j.val)).1,
        (hmul (by omega : i.val ≤ j.val + 1)).1,
        (hmul (by omega : i.val ≤ j.val)).1, sub_self, sub_self, sub_self]
    · rw [(hmul (by omega : j.val + 1 ≤ i.val + 1)).2,
        (hmul (by omega : j.val ≤ i.val + 1)).2,
        (hmul (by omega : j.val + 1 ≤ i.val)).2,
        (hmul (by omega : j.val ≤ i.val)).2, sub_self]
  refine ⟨p, hsum, hI, hOrtho, fun a ha i j hij => ?_⟩
  have hf : p i * e (i.val + 1) = p i := by
    dsimp [p]
    rw [sub_mul, (he _).eq, (heNext i).1]
  have haFix : (p i * a) * e i.val = p i * a := (heS i.val _).mp fun b hb => by
    have hab : a * b ∈ s ^ (i.val + 1) := by
      rw [pow_succ']
      exact Set.mul_mem_mul ha hb
    rw [mul_assoc, (heS (i.val + 1) (p i)).mpr hf _ hab]
  have hval : i.val ≤ j.val := hij
  have hz : e i.val * p j = 0 := by
    dsimp [p]
    rw [mul_sub, (hmul (by omega : i.val ≤ j.val + 1)).1, (hmul hval).1, sub_self]
  calc p i * a * p j = (p i * a * e i.val) * p j := by rw [haFix]
    _ = 0 := by rw [mul_assoc _ (e i.val), hz, mul_zero]

section Paths

variable {q : ℕ} {p : Fin q → R}

private def edges {n : ℕ} (v : Fin (n + 1) → Fin q) (a : Fin n → R) (i : Fin n) : R :=
  p (v i.castSucc) * a i * p (v i.succ)

private theorem extract_path (hsum : ∑ i, p i = 1) (hi : ∀ i, IsIdempotentElem (p i))
    {n : ℕ} (a : Fin n → R) (i : Fin q) (z : R) (hz : z * p i = z)
    (hne : z * (List.ofFn a).prod ≠ 0) :
    ∃ v : Fin (n + 1) → Fin q, v 0 = i ∧ z * (List.ofFn (edges (p := p) v a)).prod ≠ 0 := by
  induction n generalizing i z with
  | zero => exact ⟨fun _ => i, rfl, hne⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc] at hne
    have hsum' : (∑ j, (z * a 0 * p j) * (List.ofFn fun k => a k.succ).prod) ≠ 0 := by
      rwa [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum'
    obtain ⟨v, hv, hgood⟩ := ih (fun k => a k.succ) j (z * a 0 * p j)
      (by rw [mul_assoc, (hi j).eq]) hj
    refine ⟨Fin.cons i v, rfl, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have hfirst : z * edges (p := p) (Fin.cons i v) a 0 = z * a 0 * p j := by
      change z * (p i * a 0 * p (v 0)) = z * a 0 * p j
      rw [← mul_assoc, ← mul_assoc, hz, hv]
    have hrest (k : Fin n) : edges (p := p) (Fin.cons i v) a k.succ =
        edges (p := p) v (fun k => a k.succ) k := by
      simp only [edges, ← Fin.succ_castSucc, Fin.cons_succ]
    rw [hfirst, show (fun k => edges (p := p) (Fin.cons i v) a k.succ) =
      edges (p := p) v (fun k => a k.succ) from funext hrest]
    exact hgood

private theorem adjacent_ne_zero {d : ℕ} {x : Fin (d + 1) → R}
    (hx : (List.ofFn x).prod ≠ 0) (i : Fin d) : x i.castSucc * x i.succ ≠ 0 := by
  let l := List.ofFn x
  have h₁ : i.val < l.length := by simp [l]
  have h₂ : i.val + 1 < l.length := by simp [l]
  intro h
  have htake : (l.take (i.val + 2)).prod = 0 := by
    rw [List.prod_take_succ l (i.val + 1) h₂, List.prod_take_succ l i.val h₁, mul_assoc]
    simp only [l, List.getElem_ofFn]
    change _ * (x i.castSucc * x i.succ) = 0
    rw [h, mul_zero]
  apply hx
  rw [← List.prod_take_mul_prod_drop l (i.val + 2), htake, zero_mul]

private theorem permuted_path_eq_zero {d : ℕ} (ho : ∀ i j, i ≠ j → p i * p j = 0)
    {v : Fin (d + 1) → Fin q} (hv : Function.Injective v) (a : Fin d → R)
    {σ : Equiv.Perm (Fin d)} (hσ : σ ≠ 1) :
    (List.ofFn fun i => edges (p := p) v a (σ i)).prod = 0 := by
  classical
  by_contra hn
  apply hσ
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
    have hmono : StrictMono σ := Fin.strictMono_iff_lt_succ.mpr fun i => by
      have h := adjacent_ne_zero hn i
      have hvEq : v (σ i.castSucc).succ = v (σ i.succ).castSucc := by
        by_contra hdiff
        apply h
        simp only [edges]
        rw [show (p (v (σ i.castSucc).castSucc) * a (σ i.castSucc) * p (v (σ i.castSucc).succ)) *
          (p (v (σ i.succ).castSucc) * a (σ i.succ) * p (v (σ i.succ).succ)) =
          (p (v (σ i.castSucc).castSucc) * a (σ i.castSucc)) *
          (p (v (σ i.castSucc).succ) * p (v (σ i.succ).castSucc)) *
          a (σ i.succ) * p (v (σ i.succ).succ) by noncomm_ring,
          ho _ _ hdiff, mul_zero, zero_mul, zero_mul]
      have hval := congrArg Fin.val (hv hvEq)
      change (σ i.castSucc).val + 1 = (σ i.succ).val at hval
      change (σ i.castSucc).val < (σ i.succ).val
      omega
    apply Equiv.ext
    exact congrFun hmono.eq_id

end Paths

private theorem zero_of_word {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    (hc : c 1 = 1)
    (hid : ∀ a : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => a (σ i)).prod = 0)
    (hr : P_72.left R) (a : Fin d → R)
    (ha : ∀ i, a i ∈ primeRadical R) :
    (List.ofFn a).prod = 0 := by
  classical
  by_contra hn
  obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical
    (Set.finite_range a) (by rintro x ⟨i, rfl⟩; exact ha i)
  obtain ⟨p, hp, hi, ho, hz⟩ := exists_partition hr (Set.finite_range a) hq
  have hsum : (∑ i, p i * (List.ofFn a).prod) ≠ 0 := by
    rwa [← Finset.sum_mul, hp, one_mul]
  obtain ⟨i, _, hni⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨v, _, hprod⟩ := extract_path hp hi a i (p i) (hi i).eq hni
  let x := edges (p := p) v a
  have hprod' : (List.ofFn x).prod ≠ 0 := fun h => hprod (by rw [h, mul_zero])
  have hv : Function.Injective v := by
    have hanti : StrictAnti v := (Fin.strictMono_iff_lt_succ (α := (Fin q)ᵒᵈ)).mpr fun j => by
      change v j.succ < v j.castSucc
      by_contra hj
      have hzero : x j = 0 := hz (a j) (Set.mem_range_self j) _ _ (le_of_not_gt hj)
      exact hprod' (List.prod_eq_zero (List.mem_ofFn.mpr ⟨j, hzero⟩))
    exact hanti.injective
  have h := hid x
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))] at h
  · exact hprod' (by simpa only [hc, Equiv.Perm.coe_one, id_eq, one_zsmul] using h)
  · intro σ _ hσ
    rw [show (List.ofFn fun i => x (σ i)).prod = 0 from permuted_path_eq_zero ho hv a hσ,
      smul_zero]
  · simp

private theorem span_pow (J : Ideal R) [J.IsTwoSided] (n : ℕ) :
    Ideal.span ((J : Set R) ^ n) = J ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    rw [pow_succ]
    have : (Ideal.span ((J : Set R) ^ n)).IsTwoSided := ih.symm ▸ inferInstanceAs (J ^ n).IsTwoSided
    rw [← Ideal.span_mul_span, ih, Ideal.span_eq, Submodule.pow_succ]

/-- Every nil two-sided ideal in a left Rickart PI ring is nilpotent. -/
theorem ideal_nilpotent (hr : P_72.left R) (hpi : P_51 R) (J : Ideal R) [J.IsTwoSided]
    (hJ : ∀ x ∈ J, IsNilpotent x) : IsNilpotent J := by
  obtain ⟨d, c, hc, hid⟩ := P51.Regev.exists_perm_identity hpi
  refine ⟨d, ?_⟩
  rw [← span_pow J d, Submodule.zero_eq_bot, ← le_bot_iff, Ideal.span_le]
  intro x hx
  obtain ⟨a, rfl⟩ := Set.mem_pow.mp hx
  apply Ideal.mem_bot.mpr
  refine zero_of_word hc hid hr (fun i => (a i : R)) fun i => ?_
  exact PISemiprimeNil.mem_primeRadical_of_mul_left_closed hpi
    (fun _ ha r => J.mul_mem_left r ha) hJ (a i) (a i).property

end RickartPINil

variable {R : Type*} [Ring R]

/-- A left Rickart PI ring with nil Jacobson radical has nilpotent Jacobson radical. -/
theorem T_101718_mirror : P_72.left R ∧ P_51 R ∧ P_22 R → P_21 R :=
  fun ⟨hr, hpi, hnil⟩ => RickartPINil.ideal_nilpotent hr hpi (Ring.jacobson R) hnil

/-- A right Rickart PI ring with nil Jacobson radical has nilpotent Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101718 : P_72.right R ∧ P_51 R ∧ P_22 R → P_21 R :=
  fun ⟨hr, hpi, hnil⟩ => (P_21.symmetric_iff R).mpr
    (T_101718_mirror (R := Rᵐᵒᵖ) ⟨hr, P_51.symmetric hpi, P_22.symmetric hnil⟩)

end DartLean
