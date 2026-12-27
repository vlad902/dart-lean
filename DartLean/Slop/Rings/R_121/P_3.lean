module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.Rings.R_121.Def

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

universe u

namespace R_121

/-! # `RING_000121` is simple

Goodearl (*Simple Noetherian rings — the Zalesskii–Neroslavskii examples*, LNM 734, p. 124):
*`S` is simple (Proposition 1) … use Proposition 1 to see that `R` is simple*, where Proposition 1
(Handelman–Lawrence–Schelter) says a skew group ring `S ∗ G` over a simple ring is simple when no
nonidentity element of `G` acts by an inner automorphism.  We prove both steps directly.

**`S` is simple** (`isSimpleRing_S`).  Let `I ≠ 0`.  Take `f ∈ I \ 0` with the fewest nonzero
`x`-coefficients and a `j₀` in its support.  With `a = y`, `x^j a = λ^j a x^j`, so
`λ^{j₀} y f − f y` has `x^j`-coefficient `(λ^{j₀} − λ^j) y f_j`: it kills `j₀` and nothing else,
so by minimality it is `0`, and (`λ` not a root of unity, `T` a domain) `f = t x^{j₀}`; then
`t = f x^{-j₀} ∈ I ∩ T`.  The same argument inside `T = k[y^{±1}]`, now with `x t x⁻¹ = σ(t)`,
`σ(y^i) = λ^i y^i`, shows `I ∩ T` contains a monomial `c y^i`, a unit.

**`R = S ∗ {1, h}` is simple** (`isSimpleRing_R`).  Let `I ≠ 0` and suppose `I ∩ S = 0`.  The
`h`-coefficients of elements of `I` form a nonzero two-sided ideal of `S`, hence contain `1`:
`u + h ∈ I` for some `u ∈ S`.  Then `(u + h)a − a^h(u + h) = ua − a^h u ∈ I ∩ S = 0` and
`u(u + h) − (u + h)h = u² − 1 ∈ I ∩ S = 0`, so `u ≠ 0` and `u y = y⁻¹ u` — impossible, comparing
`x`-coefficients in the domain `T`: `(λ^j y − y⁻¹) u_j = 0`.
-/

variable (prm : R_121.Param.{u})

/-- `λ^n` as an element of `k`. -/
noncomputable abbrev Lam (n : ℤ) : prm.k := ((R_121.lamUnit prm ^ n : prm.kˣ) : prm.k)

lemma lam_zpow_inj {i j : ℤ} (h : Lam prm i = Lam prm j) : i = j := by
  by_contra hne
  have h' : R_121.lamUnit prm ^ i = R_121.lamUnit prm ^ j := Units.val_injective h
  have h1 : R_121.lamUnit prm ^ (i - j) = 1 := by rw [zpow_sub, h', mul_inv_cancel]
  have hfin : IsOfFinOrder (R_121.lamUnit prm) :=
    isOfFinOrder_iff_zpow_eq_one.mpr ⟨i - j, sub_ne_zero.mpr hne, h1⟩
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact prm.lam_not_root_of_unity n hn (by
    have := congrArg Units.val hpow
    simpa using this)

lemma lam_ne_zero (n : ℤ) : Lam prm n ≠ 0 := Units.ne_zero _

/-- Coefficients of `y ↦ c y`. -/
lemma autHom_one_coeff (c : prm.kˣ) (t : R_121.T prm) (i : ℤ) :
    (QuantumTorus.autHom 1 c t).coeff (ofAdd i) =
      t.coeff (ofAdd i) * ((c ^ i : prm.kˣ) : prm.k) := by
  classical
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, MonoidAlgebra.coeff_add, add_apply, ha, hb, MonoidAlgebra.coeff_add,
      add_apply, add_mul]
  | single m r =>
    rw [QuantumTorus.autHom_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hm : m = ofAdd i
    · have hm' : ofAdd (1 * toAdd m) = ofAdd i := by rw [one_mul, ofAdd_toAdd]; exact hm
      rw [ite_eq_left hm'.symm, ite_eq_left hm.symm, hm, toAdd_ofAdd]
    · have hm' : ¬ ofAdd (1 * toAdd m) = ofAdd i := by
        rw [one_mul, ofAdd_toAdd]; exact hm
      rw [ite_eq_right (Ne.symm hm'), ite_eq_right (Ne.symm hm), zero_mul]

/-- Coefficients of the `ℤ`-action on `T`: `(x^j t x^{-j})_i = λ^{ij} t_i`. -/
lemma smul_coeff (j i : ℤ) (t : R_121.T prm) :
    ((ofAdd j) • t).coeff (ofAdd i) = t.coeff (ofAdd i) * Lam prm (j * i) := by
  rw [R_121.smul_eq, autHom_one_coeff, toAdd_ofAdd, ← zpow_mul]

/-- `b j = λ^j y`. -/
noncomputable abbrev bY (j : ℤ) : R_121.T prm := MonoidAlgebra.single (ofAdd (1 : ℤ)) (Lam prm j)

lemma smul_Y (j : ℤ) : (ofAdd j : Multiplicative ℤ) • (QuantumTorus.Y 1 : R_121.T prm) =
    bY prm j := by
  rw [R_121.smul_eq, QuantumTorus.Y, QuantumTorus.autHom_single]
  simp [bY, Lam]

lemma sk_single_sub {A G : Type*} [Ring A] [Monoid G] [MulSemiringAction G A] (g : G) (a b : A) :
    (single g (a - b) : SkewMonoidAlgebra A G) = single g a - single g b := by
  rw [sub_eq_add_neg, single_add, single_neg, ← sub_eq_add_neg]

lemma T_ne_zero_iff (t : R_121.T prm) : t ≠ 0 ↔ t.coeff ≠ 0 := by
  rw [ne_eq, ne_eq, MonoidAlgebra.coeff_eq_zero]

/-- **`T`-level**: a two-sided ideal of `S` containing a nonzero constant `t ∈ T` is everything. -/
theorem eq_top_of_const (I : TwoSidedIdeal (R_121.S prm)) (t₀ : R_121.T prm) (ht₀ : t₀ ≠ 0)
    (hI : (single 1 t₀ : R_121.S prm) ∈ I) : I = ⊤ := by
  classical
  have hex : ∃ n : ℕ, ∃ t : R_121.T prm, t ≠ 0 ∧ (single 1 t : R_121.S prm) ∈ I ∧
      t.coeff.support.card = n := ⟨_, t₀, ht₀, hI, rfl⟩
  obtain ⟨t, ht0, htI, htn⟩ := Nat.find_spec hex
  obtain ⟨m₀, hm₀⟩ : t.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((T_ne_zero_iff prm t).mp ht0)
  set i₀ : ℤ := toAdd m₀ with hi₀
  set t' : R_121.T prm :=
    (ofAdd (1 : ℤ)) • t - MonoidAlgebra.single 1 (Lam prm i₀) * t with ht'
  have ht'I : (single 1 t' : R_121.S prm) ∈ I := by
    have h1 : (single 1 ((ofAdd (1 : ℤ)) • t) : R_121.S prm) ∈ I := by
      have : (single 1 ((ofAdd (1 : ℤ)) • t) : R_121.S prm) =
          single (ofAdd (1 : ℤ)) 1 * single 1 t * single (ofAdd (-1 : ℤ)) 1 := by
        rw [single_mul_single, single_mul_single, smul_one, mul_one, one_mul, mul_one,
          ← ofAdd_add, add_neg_cancel, ofAdd_zero]
      rw [this]; exact I.mul_mem_right _ _ (I.mul_mem_left _ _ htI)
    have h2 : (single 1 (MonoidAlgebra.single 1 (Lam prm i₀) * t) : R_121.S prm) ∈ I := by
      have : (single 1 (MonoidAlgebra.single 1 (Lam prm i₀) * t) : R_121.S prm) =
          single 1 (MonoidAlgebra.single 1 (Lam prm i₀)) * single 1 t := by
        rw [single_mul_single, one_mul, one_smul]
      rw [this]; exact I.mul_mem_left _ _ htI
    rw [ht', sk_single_sub]
    exact I.sub_mem h1 h2
  have hcoeff : ∀ i : ℤ, t'.coeff (ofAdd i) = t.coeff (ofAdd i) * (Lam prm i - Lam prm i₀) := by
    intro i
    rw [ht', MonoidAlgebra.coeff_sub, sub_apply, smul_coeff,
      MonoidAlgebra.coeff_single_mul_apply]
    simp only [inv_one, one_mul]
    ring
  have hm₀' : m₀ = ofAdd i₀ := rfl
  have ht'0 : t' = 0 := by
    by_contra hne
    have hsub : t'.coeff.support ⊆ t.coeff.support.erase m₀ := by
      intro m hm
      rw [Finsupp.mem_support_iff] at hm
      have hm' : m = ofAdd (toAdd m) := rfl
      rw [hm', hcoeff] at hm
      rw [Finset.mem_erase, Finsupp.mem_support_iff]
      refine ⟨fun h => ?_, fun h => hm (by rw [← hm', h, zero_mul])⟩
      apply hm
      rw [← hm', h]
      simp [hi₀]
    have hlt : t'.coeff.support.card < Nat.find hex := by
      rw [← htn]
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hm₀)
    exact Nat.find_min hex hlt ⟨t', hne, ht'I, rfl⟩
  have hmono : ∀ m : Multiplicative ℤ, m ≠ m₀ → t.coeff m = 0 := by
    intro m hm
    have h := hcoeff (toAdd m)
    rw [ht'0, MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at h
    have hne : Lam prm (toAdd m) - Lam prm i₀ ≠ 0 := by
      refine sub_ne_zero.mpr fun h' => hm ?_
      have := lam_zpow_inj prm h'
      exact Multiplicative.toAdd.injective this
    exact (mul_eq_zero.mp h.symm).resolve_right hne
  set c := t.coeff m₀ with hc
  have hc0 : c ≠ 0 := Finsupp.mem_support_iff.mp hm₀
  have ht_eq : t = MonoidAlgebra.single m₀ c := by
    apply MonoidAlgebra.coeff_injective
    ext m
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m₀ = m
    · rw [ite_eq_left hm.symm, ← hm]
    · rw [ite_eq_right (Ne.symm hm), hmono m (Ne.symm hm)]
  have hunit : MonoidAlgebra.single m₀⁻¹ c⁻¹ * t = 1 := by
    rw [ht_eq, MonoidAlgebra.single_mul_single, inv_mul_cancel, inv_mul_cancel₀ hc0,
      MonoidAlgebra.one_def]
  have hmem : (single 1 (MonoidAlgebra.single m₀⁻¹ c⁻¹) : R_121.S prm) * single 1 t ∈ I :=
    I.mul_mem_left _ _ htI
  rw [single_mul_single, one_mul, one_smul, hunit, single_one_one] at hmem
  exact (TwoSidedIdeal.one_mem_iff I).mp hmem

/-- **`S`-level**: a nonzero two-sided ideal of `S` contains a nonzero constant `t ∈ T`. -/
theorem exists_const (I : TwoSidedIdeal (R_121.S prm)) (hI : I ≠ ⊥) :
    ∃ t : R_121.T prm, t ≠ 0 ∧ (single 1 t : R_121.S prm) ∈ I := by
  classical
  obtain ⟨x, hxI, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n : ℕ, ∃ f : R_121.S prm, f ≠ 0 ∧ f ∈ I ∧ f.support.card = n :=
    ⟨_, x, hx0', hxI, rfl⟩
  obtain ⟨f, hf0, hfI, hfn⟩ := Nat.find_spec hex
  obtain ⟨g₀, hg₀⟩ : f.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, support_eq_empty]; exact hf0
  set j₀ : ℤ := toAdd g₀ with hj₀
  set f' : R_121.S prm := single 1 (bY prm j₀) * f - f * single 1 (QuantumTorus.Y 1) with hf'
  have hf'I : f' ∈ I := I.sub_mem (I.mul_mem_left _ _ hfI) (I.mul_mem_right _ _ hfI)
  have hcoeff : ∀ j : ℤ, f'.coeff (ofAdd j) =
      MonoidAlgebra.single (ofAdd (1 : ℤ)) (Lam prm j₀ - Lam prm j) * f.coeff (ofAdd j) := by
    intro j
    rw [hf', coeff_sub, sub_apply, coeff_single_mul, coeff_mul_single, inv_one,
      one_mul, mul_one, one_smul, smul_Y, MonoidAlgebra.single_sub, sub_mul, mul_comm (f.coeff _)]
  have hf'0 : f' = 0 := by
    by_contra hne
    have hsub : f'.support ⊆ f.support.erase g₀ := by
      intro m hm
      rw [mem_support_iff] at hm
      have hm' : m = ofAdd (toAdd m) := rfl
      rw [hm', hcoeff] at hm
      rw [Finset.mem_erase, mem_support_iff]
      refine ⟨fun h => ?_, fun h => hm (by rw [← hm', h, mul_zero])⟩
      apply hm
      rw [← hm', h, ← hj₀, sub_self, MonoidAlgebra.single_zero, zero_mul]
    have hlt : f'.support.card < Nat.find hex := by
      rw [← hfn]
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hg₀)
    exact Nat.find_min hex hlt ⟨f', hne, hf'I, rfl⟩
  have hmono : ∀ g : Multiplicative ℤ, g ≠ g₀ → f.coeff g = 0 := by
    intro g hg
    have h := hcoeff (toAdd g)
    rw [hf'0, coeff_zero, FunLike.coe_zero, Pi.zero_apply] at h
    have hne : MonoidAlgebra.single (ofAdd (1 : ℤ)) (Lam prm j₀ - Lam prm (toAdd g)) ≠
        (0 : R_121.T prm) := by
      rw [ne_eq, MonoidAlgebra.single_eq_zero, sub_eq_zero]
      intro h'
      exact hg (Multiplicative.toAdd.injective (lam_zpow_inj prm h').symm)
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  set t := f.coeff g₀ with ht
  have ht0 : t ≠ 0 := mem_support_iff.mp hg₀
  have hf_eq : f = single g₀ t := by
    apply SkewMonoidAlgebra.ext
    intro g
    rw [coeff_single_apply]
    by_cases hg : g₀ = g
    · rw [ite_eq_left hg.symm, ← hg]
    · rw [ite_eq_right (Ne.symm hg), hmono g (Ne.symm hg)]
  refine ⟨t, ht0, ?_⟩
  have hmem : f * single g₀⁻¹ 1 ∈ I := I.mul_mem_right _ _ hfI
  rw [hf_eq, single_mul_single, mul_inv_cancel, smul_one, mul_one] at hmem
  exact hmem

/-- **The quantum torus `S` is simple.** -/
theorem isSimpleRing_S : IsSimpleRing (R_121.S prm) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left]
  intro hI
  obtain ⟨t, ht0, htI⟩ := exists_const prm I hI
  exact eq_top_of_const prm I t ht0 htI

/-- `h` acts on `S` as Goodearl's `h`. -/
lemma smul_h (s : R_121.S prm) :
    (ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) • s = R_121.hInv prm s := by
  rw [R_121.smulTwo_def, toAdd_ofAdd, ite_eq_right (by decide)]
  rfl

/-- `u y = y⁻¹ u` forces `u = 0` in `S`. -/
lemma eq_zero_of_mul_y (u : R_121.S prm)
    (h : u * single 1 (QuantumTorus.Y 1) = single 1 (QuantumTorus.Y (-1)) * u) : u = 0 := by
  classical
  apply SkewMonoidAlgebra.ext
  intro g
  have hg : g = ofAdd (toAdd g) := rfl
  have hc := congrArg (fun r : R_121.S prm => r.coeff g) h
  simp only [coeff_mul_single, coeff_single_mul, inv_one, mul_one, one_mul, one_smul] at hc
  have hc' : u.coeff g * bY prm (toAdd g) = QuantumTorus.Y (-1) * u.coeff g := by
    rw [← smul_Y, ← hg]; exact hc
  rw [coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  have hne : (bY prm (toAdd g) - QuantumTorus.Y (-1) : R_121.T prm) ≠ 0 := by
    intro h0
    have := congrArg (fun t : R_121.T prm => t.coeff (ofAdd (1 : ℤ))) h0
    have hne1 : (ofAdd (-1 : ℤ) : Multiplicative ℤ) ≠ ofAdd 1 := by decide
    simp only [bY, QuantumTorus.Y] at this
    rw [MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply, ite_eq_left rfl,
      ite_eq_right (Ne.symm hne1), MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
      sub_zero] at this
    exact lam_ne_zero prm _ this
  have h2 : (bY prm (toAdd g) - QuantumTorus.Y (-1)) * u.coeff g = 0 := by
    rw [sub_mul, mul_comm, hc', sub_self]
  exact (mul_eq_zero.mp h2).resolve_left hne

/-- Goodearl's `h ∈ {1, h}`. -/
abbrev hTwo : Multiplicative (ZMod 2) := ofAdd 1

lemma hTwo_mul_hTwo : hTwo * hTwo = 1 := by decide

lemma one_ne_hTwo : (1 : Multiplicative (ZMod 2)) ≠ hTwo := by decide

lemma cases_hTwo (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = hTwo := by revert x; decide

/-- Every element of `S ∗ {1, h}` is `r₁ + r_h h`. -/
lemma decompTwo {S : Type*} [Ring S] [MulSemiringAction (Multiplicative (ZMod 2)) S]
    (r : SkewMonoidAlgebra S (Multiplicative (ZMod 2))) :
    r = single 1 (r.coeff 1) + single hTwo (r.coeff hTwo) := by
  classical
  apply SkewMonoidAlgebra.ext
  intro g
  rw [coeff_add, add_apply]
  rcases cases_hTwo g with rfl | rfl
  · rw [coeff_single_apply, coeff_single_apply, ite_eq_left rfl,
      ite_eq_right one_ne_hTwo, add_zero]
  · rw [coeff_single_apply, coeff_single_apply, ite_eq_right one_ne_hTwo.symm, ite_eq_left rfl,
      zero_add]

end R_121

open R_121 in
/-- **`R_121 = S ∗ {1, h}` is simple.** -/
theorem R_121.isSimpleRing_R (prm : R_121.Param.{u}) : IsSimpleRing (R_121 prm) := by
  classical
  have hS := isSimpleRing_S prm
  change IsSimpleRing (SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2)))
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left]
  intro hI
  -- `I ∩ S`
  let I₀ : TwoSidedIdeal (R_121.S prm) := TwoSidedIdeal.mk'
    {s | (single 1 s : SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I}
    (by simp)
    (fun {a b} ha hb => by simpa [single_add] using I.add_mem ha hb)
    (fun {a} ha => by simpa [single_neg] using I.neg_mem ha)
    (fun {a b} hb => by
      have := I.mul_mem_left (single 1 a) _ hb
      simp only [single_mul_single, one_mul, one_smul] at this
      exact this)
    (fun {a b} ha => by
      have := I.mul_mem_right _ (single 1 b) ha
      simp only [single_mul_single, one_mul, one_smul] at this
      exact this)
  have memI₀ : ∀ s, s ∈ I₀ ↔
      (single 1 s : SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I :=
    fun s => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ s
  rcases hS.simple.eq_bot_or_eq_top I₀ with h₀ | h₀
  swap
  · have h1 : (1 : R_121.S prm) ∈ I₀ := h₀ ▸ trivial
    have hmem := (memI₀ 1).mp h1
    refine eq_top_iff.mpr fun x _ => ?_
    have := I.mul_mem_left x _ hmem
    rwa [single_one_one, mul_one] at this
  exfalso
  have hI₀ : ∀ s, (single 1 s : SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I →
      s = 0 := by
    intro s hs
    have : s ∈ I₀ := (memI₀ s).mpr hs
    rw [h₀] at this
    exact this
  -- the `h`-coefficients
  let J : TwoSidedIdeal (R_121.S prm) := TwoSidedIdeal.mk'
    {t | ∃ s : R_121.S prm, (single 1 s + single hTwo t :
      SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I}
    ⟨0, by simp⟩
    (fun {a b} ⟨s, hs⟩ ⟨s', hs'⟩ => ⟨s + s', by
      have := I.add_mem hs hs'
      rw [single_add, single_add]
      convert this using 1; abel⟩)
    (fun {a} ⟨s, hs⟩ => ⟨-1 * s, by
      have := I.mul_mem_left (single 1 (-1)) _ hs
      simp only [mul_add, single_mul_single, one_mul, one_smul] at this
      convert this using 3
      exact (neg_one_mul a).symm⟩)
    (fun {a b} ⟨s, hs⟩ => ⟨a * s, by
      have := I.mul_mem_left (single 1 a) _ hs
      simp only [mul_add, single_mul_single, one_mul, one_smul] at this
      exact this⟩)
    (fun {a b} ⟨s, hs⟩ => ⟨s * (hTwo⁻¹ • b), by
      have := I.mul_mem_right _ (single 1 (hTwo⁻¹ • b)) hs
      simp only [add_mul, single_mul_single, mul_one, one_smul, smul_inv_smul] at this
      exact this⟩)
  have memJ : ∀ t, t ∈ J ↔ ∃ s : R_121.S prm, (single 1 s + single hTwo t :
      SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I :=
    fun t => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ t
  -- `J ≠ ⊥`
  obtain ⟨r, hrI, hr0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hr0' : r ≠ 0 := fun hc => hr0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hdecomp := decompTwo r
  have hJ : J ≠ ⊥ := by
    intro hJ
    have hrh : r.coeff hTwo ∈ J := (memJ _).mpr ⟨r.coeff 1, hdecomp ▸ hrI⟩
    rw [hJ] at hrh
    have hrh' : r.coeff hTwo = 0 := hrh
    rw [hrh', single_zero, add_zero] at hdecomp
    have := hI₀ _ (hdecomp ▸ hrI)
    rw [this, single_zero] at hdecomp
    exact hr0' hdecomp
  have hJtop : J = ⊤ := (hS.simple.eq_bot_or_eq_top J).resolve_left hJ
  have h1J : (1 : R_121.S prm) ∈ J := hJtop ▸ trivial
  obtain ⟨uu, hv⟩ := (memJ 1).mp h1J
  -- `u a = a^h u`
  have hcomm : ∀ a : R_121.S prm, uu * a = (hTwo • a) * uu := by
    intro a
    have h' := I.sub_mem (I.mul_mem_right _ (single 1 a) hv)
      (I.mul_mem_left (single 1 (hTwo • a)) _ hv)
    have hmem : (single 1 (uu * a - (hTwo • a) * uu) :
        SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I := by
      convert h' using 1
      simp only [add_mul, mul_add, single_mul_single, one_mul, mul_one, one_smul, smul_one,
        sk_single_sub]
      abel
    exact sub_eq_zero.mp (hI₀ _ hmem)
  -- `u² = 1`
  have hsq : uu * uu = 1 := by
    have h' := I.sub_mem (I.mul_mem_left (single 1 uu) _ hv)
      (I.mul_mem_right _ (single hTwo 1) hv)
    have hmem : (single 1 (uu * uu - 1) :
        SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ∈ I := by
      convert h' using 1
      simp only [add_mul, mul_add, single_mul_single, one_mul, mul_one, one_smul, smul_one,
        hTwo_mul_hTwo, sk_single_sub]
      abel
    exact sub_eq_zero.mp (hI₀ _ hmem)
  have hu0 : uu ≠ 0 := by
    intro h; rw [h, zero_mul] at hsq; exact zero_ne_one hsq
  apply hu0
  apply eq_zero_of_mul_y prm
  have := hcomm (single 1 (QuantumTorus.Y 1))
  rw [hTwo, smul_h, show (single 1 (QuantumTorus.Y 1) : R_121.S prm) = R_121.Sy prm from rfl,
    R_121.hInv_Sy] at this
  exact this

/-- **`PROP_000003` (simple) for `RING_000121`**: Goodearl, LNM 734, p. 124, via Proposition 1
(no nonidentity element of `{1, h}` is inner). -/
@[dart_ring_property]
theorem P_3_R_121 (prm : R_121.Param.{u}) : P_3 (R_121 prm) := by
  change IsSimpleRing (R_121 prm)
  exact R_121.isSimpleRing_R prm

end DartLean
