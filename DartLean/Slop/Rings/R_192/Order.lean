module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraHomog
public import DartLean.Slop.FreeAlgebra.InverseWeakAlgorithm
public import DartLean.Slop.Rings.R_192.Def

@[expose] public section

/-!
# The order function of the Magnus algebra, and its inverse weak algorithm

`RING_000192` is the `(X, Y)`-adic completion `ℚ⟪X, Y⟫` of `ℚ⟨X, Y⟩`
(`DartLean/Slop/Rings/R_192/Def.lean`).  This file equips it with Cohn's *inverse filtration*
and verifies the two hypotheses of `DartLean.InvFiltration.free_of_fg`:

* `R_192.invFiltration` — the order function `ord f = ` the least `m` with a nonzero degree-`m`
  homogeneous component, an `InvFiltration R_192` (Cohn `I.1`–`I.3`);
* `R_192.isComplete_invFiltration` — the completion is complete (a Cauchy sequence is read off
  level by level);
* `R_192.hasIWA` — **the inverse weak algorithm**, transferred from the *ordinary* weak algorithm
  of the associated graded ring.  The associated graded ring is `ℚ⟨X, Y⟩` itself
  (`FA.strictPow_augIdeal`, `FA.lowDeg_iff_mem_augIdeal_pow`), and that ring satisfies the weak
  algorithm by `FA.hasWeakAlgorithm_filtration`; a left `v`-dependence in `ℚ⟪X, Y⟫` produces a
  homogeneous left dependence between the leading forms, and Cohn's weak algorithm trivializes
  it, which lifts back to a dependence on predecessors in `ℚ⟪X, Y⟫`.

The technical device is `R_192.H f m`, the degree-`m` homogeneous component of a power series,
obtained as `FA.hpart m` of any representative of the level-`(m + 1)` truncation.
-/

namespace DartLean

namespace R_192

open FA

/-! ### Representatives and homogeneous components -/

/-- A chosen representative in `ℚ⟨X, Y⟩` of the level-`n` truncation of a power series. -/
noncomputable def ordRep (f : R_192) (n : ℕ) : R_192Free :=
  (Ideal.Quotient.mk_surjective (I := R_192I ^ n) (coeff f n)).choose

theorem mk_ordRep (f : R_192) (n : ℕ) :
    Ideal.Quotient.mk (R_192I ^ n) (ordRep f n) = coeff f n :=
  (Ideal.Quotient.mk_surjective (I := R_192I ^ n) (coeff f n)).choose_spec

/-- A representative at level `n` is a representative at every lower level. -/
theorem mk_ordRep_le (f : R_192) {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.mk (R_192I ^ m) (ordRep f n) = coeff f m := by
  have h : R_192.evalHom n f = Ideal.Quotient.mk (R_192I ^ n) (ordRep f n) := (mk_ordRep f n).symm
  exact (AdicTower.compat_le R_192I R_192.evalHom_compat hmn f (ordRep f n) h).symm

/-- `FA.hpart m` only depends on the class modulo `(X, Y)^(m+1)`. -/
theorem hpart_congr {m : ℕ} {x y : R_192Free}
    (h : Ideal.Quotient.mk (R_192I ^ (m + 1)) x = Ideal.Quotient.mk (R_192I ^ (m + 1)) y) :
    FA.hpart m x = FA.hpart m y := by
  have hmem : x - y ∈ R_192I ^ (m + 1) := by
    rwa [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have h0 : FA.hpart m (x - y) = 0 := by
    refine FA.hpart_eq_zero_of_lowDeg (n := m + 1) ?_ (by omega)
    exact FA.lowDeg_of_mem_augIdeal_pow (by rwa [← R_192I])
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- The degree-`m` homogeneous component of a power series. -/
noncomputable def H (f : R_192) (m : ℕ) : R_192Free := FA.hpart m (ordRep f (m + 1))

theorem H_eq (f : R_192) {m n : ℕ} (h : m + 1 ≤ n) : H f m = FA.hpart m (ordRep f n) := by
  refine hpart_congr ?_
  rw [mk_ordRep_le f h, mk_ordRep f (m + 1)]

theorem isHomog_H (f : R_192) (m : ℕ) : FA.IsHomog (H f m) m := FA.isHomog_hpart _ _

@[simp] theorem H_zero (m : ℕ) : H (0 : R_192) m = 0 := by
  rw [H, show FA.hpart m (ordRep (0 : R_192) (m + 1)) = FA.hpart m 0 from
    hpart_congr (by rw [mk_ordRep, coeff_zero, map_zero]), map_zero]

theorem H_add (f g : R_192) (m : ℕ) : H (f + g) m = H f m + H g m := by
  rw [H, show FA.hpart m (ordRep (f + g) (m + 1))
      = FA.hpart m (ordRep f (m + 1) + ordRep g (m + 1)) from
    hpart_congr (by rw [mk_ordRep, map_add, mk_ordRep, mk_ordRep, coeff_add]), map_add, H, H]

theorem H_neg (f : R_192) (m : ℕ) : H (-f) m = - H f m := by
  have h : H (-f) m + H f m = 0 := by rw [← H_add, neg_add_cancel, H_zero]
  rw [← zero_sub (H f m), ← h]
  abel

theorem H_sub (f g : R_192) (m : ℕ) : H (f - g) m = H f m - H g m := by
  rw [sub_eq_add_neg, H_add, H_neg, sub_eq_add_neg]

/-- The truncation at level `n` vanishes exactly when all homogeneous components below `n` do. -/
theorem coeff_eq_zero_iff (f : R_192) (n : ℕ) : coeff f n = 0 ↔ ∀ m < n, H f m = 0 := by
  constructor
  · intro hf m hm
    have hmem : ordRep f n ∈ R_192I ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, mk_ordRep, hf]
    rw [H_eq f (show m + 1 ≤ n by omega)]
    exact FA.hpart_eq_zero_of_lowDeg (FA.lowDeg_of_mem_augIdeal_pow (by rwa [← R_192I])) hm
  · intro hf
    rw [← mk_ordRep f n, Ideal.Quotient.eq_zero_iff_mem, R_192I]
    refine FA.mem_augIdeal_pow_of_lowDeg fun w hw => ?_
    by_contra hcon
    have hlt : w.toList.length < n := by omega
    have h0 : FA.hpart (w.toList.length) (ordRep f n) = 0 := by
      rw [← H_eq f (show w.toList.length + 1 ≤ n by omega)]
      exact hf _ hlt
    have := congrArg (fun z : R_192Free => z.coeff w) h0
    simp only [FA.coeff_hpart, ite_true] at this
    exact (Finsupp.mem_support_iff.mp hw) (by simpa using this)

theorem eq_zero_iff (f : R_192) : f = 0 ↔ ∀ m, H f m = 0 := by
  constructor
  · rintro rfl m; exact H_zero m
  · intro hf
    refine ext_coeff fun n => ?_
    rw [coeff_zero]
    exact (coeff_eq_zero_iff f n).2 fun m _ => hf m

/-- **The graded multiplication.**  The leading forms multiply: if `f` is divisible by
`(X, Y)^a` and `g` by `(X, Y)^b`, the degree-`(a + b)` component of `f g` is the product of the
degree-`a` component of `f` and the degree-`b` component of `g`. -/
theorem H_mul {f g : R_192} {a b : ℕ} (hf : coeff f a = 0) (hg : coeff g b = 0) :
    H (f * g) (a + b) = H f a * H g b := by
  set u := ordRep f (a + b + 1) with hu
  set w := ordRep g (a + b + 1) with hw
  have hmkfg : Ideal.Quotient.mk (R_192I ^ (a + b + 1)) (u * w) = coeff (f * g) (a + b + 1) := by
    rw [map_mul, mk_ordRep, mk_ordRep, coeff_mul]
  have hua : u ∈ R_192I ^ a := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hu, mk_ordRep_le f (by omega), hf]
  have hwb : w ∈ R_192I ^ b := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hw, mk_ordRep_le g (by omega), hg]
  have hlu : FA.LowDeg u a := FA.lowDeg_of_mem_augIdeal_pow (by rwa [← R_192I])
  have hlw : FA.LowDeg w b := FA.lowDeg_of_mem_augIdeal_pow (by rwa [← R_192I])
  rw [H, show FA.hpart (a + b) (ordRep (f * g) (a + b + 1)) = FA.hpart (a + b) (u * w) from
    hpart_congr (by rw [mk_ordRep, hmkfg]), FA.hpart_mul hlu hlw,
    H_eq f (show a + 1 ≤ a + b + 1 by omega), H_eq g (show b + 1 ≤ a + b + 1 by omega)]

theorem H_ofFree (x : R_192Free) (m : ℕ) : H (ofFree x) m = FA.hpart m x := by
  refine hpart_congr ?_
  rw [mk_ordRep, coeff_ofFree, mkQuot_apply]


@[simp] theorem coeff_sub (f g : R_192) (n : ℕ) : coeff (f - g) n = coeff f n - coeff g n := rfl

/-- The tower is strictly multiplicative: if `f` dies at level `a` and `g` at level `b`, then
`f g` dies at level `a + b`. -/
theorem coeff_mul_eq_zero {x y : R_192} {a b : ℕ} (hx : coeff x a = 0) (hy : coeff y b = 0) :
    coeff (x * y) (a + b) = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.zero_add, coeff_mul, hy, mul_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.add_zero, coeff_mul, hx, zero_mul]
  have hua : ordRep x (a + b) ∈ R_192I ^ a := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_ordRep_le x (by omega), hx]
  have hwb : ordRep y (a + b) ∈ R_192I ^ b := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_ordRep_le y (by omega), hy]
  have hmul : ordRep x (a + b) * ordRep y (a + b) ∈ R_192I ^ (a + b) := by
    rw [Submodule.pow_add R_192I (by omega)]
    exact Submodule.mul_mem_mul hua hwb
  rw [coeff_mul, ← mk_ordRep x (a + b), ← mk_ordRep y (a + b), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hmul

/-! ### The order function -/

theorem enat_le_of_forall_nat_le {a b : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ a → (n : ℕ∞) ≤ b) :
    a ≤ b := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hb : b = ⊤ := by
      by_contra hb
      lift b to ℕ using hb with k
      have h2 := h (k + 1) le_top
      rw [Nat.cast_le] at h2
      omega
    simp [hb]
  · lift a to ℕ using ha with k
    exact h k le_rfl

open Classical in
/-- Cohn's order function on `ℚ⟪X, Y⟫`: the least degree carrying a nonzero homogeneous
component (`⊤` for the zero series). -/
noncomputable def ordFn (f : R_192) : ℕ∞ :=
  if h : ∃ m : ℕ, H f m ≠ 0 then (Nat.find h : ℕ∞) else ⊤

/-- The order of `f` is at least `n` exactly when `f` dies at level `n` of the tower. -/
theorem nat_le_ordFn_iff {f : R_192} {n : ℕ} : (n : ℕ∞) ≤ ordFn f ↔ coeff f n = 0 := by
  classical
  rw [coeff_eq_zero_iff]
  rw [ordFn]
  by_cases h : ∃ m : ℕ, H f m ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true h), Nat.cast_le, Nat.le_find_iff]
    exact ⟨fun hh m hm => not_not.1 (hh m hm), fun hh m hm => not_not.2 (hh m hm)⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    push Not at h
    exact ⟨fun _ m _ => h m, fun _ => le_top⟩

theorem ordFn_eq_top_iff (f : R_192) : ordFn f = ⊤ ↔ f = 0 := by
  constructor
  · intro hf
    refine ext_coeff fun n => ?_
    rw [coeff_zero, ← nat_le_ordFn_iff, hf]
    exact le_top
  · rintro rfl
    refine eq_top_iff.2 (enat_le_of_forall_nat_le fun n _ => ?_)
    exact nat_le_ordFn_iff.2 (coeff_zero n)

/-- `RING_000192` as a **complete inversely filtered ring** (Cohn `I.1`–`I.3`). -/
noncomputable def invFiltration : InvFiltration R_192 where
  ord := ordFn
  ord_eq_top := ordFn_eq_top_iff
  ord_one := by
    refine le_antisymm ?_ zero_le
    have h1 : ¬ ((1 : ℕ) : ℕ∞) ≤ ordFn (1 : R_192) := by
      rw [nat_le_ordFn_iff]
      rw [coeff_one]
      exact one_ne_zero
    have h2 : ordFn (1 : R_192) < ((1 : ℕ) : ℕ∞) := not_le.1 h1
    rw [show (((1 : ℕ)) : ℕ∞) = 0 + 1 by simp] at h2
    exact (ENat.lt_add_one_iff (by simp)).1 h2
  le_ord_sub x y := by
    refine enat_le_of_forall_nat_le fun n hn => ?_
    rw [nat_le_ordFn_iff]
    have hx : coeff x n = 0 := nat_le_ordFn_iff.1 (le_trans hn (min_le_left _ _))
    have hy : coeff y n = 0 := nat_le_ordFn_iff.1 (le_trans hn (min_le_right _ _))
    rw [coeff_sub, hx, hy, sub_zero]
  le_ord_mul x y := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [(ordFn_eq_top_iff 0).2 rfl]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [(ordFn_eq_top_iff 0).2 rfl]
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℕ∞) = ordFn x := by
      have := (ordFn_eq_top_iff x).not.2 hx
      lift ordFn x to ℕ using this with a
      exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℕ∞) = ordFn y := by
      have := (ordFn_eq_top_iff y).not.2 hy
      lift ordFn y to ℕ using this with b
      exact ⟨b, rfl⟩
    rw [← ha, ← hb, show (a : ℕ∞) + (b : ℕ∞) = ((a + b : ℕ) : ℕ∞) by push_cast; ring,
      nat_le_ordFn_iff]
    exact coeff_mul_eq_zero (nat_le_ordFn_iff.1 (le_of_eq ha))
      (nat_le_ordFn_iff.1 (le_of_eq hb))

@[simp] theorem invFiltration_ord (f : R_192) : invFiltration.ord f = ordFn f := rfl


/-! ### Leading forms -/

theorem H_eq_zero_of_lt {f : R_192} {m : ℕ} (h : (m : ℕ∞) < ordFn f) : H f m = 0 := by
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ ordFn f := by
    rw [show ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 by push_cast; ring]
    exact (ENat.add_one_le_iff (by simp)).2 h
  exact (coeff_eq_zero_iff f (m + 1)).1 (nat_le_ordFn_iff.1 h1) m (by omega)

/-- The order is pinned down by its defining property. -/
theorem ordFn_eq_of {f : R_192} {p : ℕ} (h1 : ∀ m < p, H f m = 0) (h2 : H f p ≠ 0) :
    ordFn f = (p : ℕ∞) := by
  refine le_antisymm ?_ (nat_le_ordFn_iff.2 ((coeff_eq_zero_iff f p).2 h1))
  have h3 : ¬ (((p + 1 : ℕ)) : ℕ∞) ≤ ordFn f := by
    rw [nat_le_ordFn_iff, coeff_eq_zero_iff]
    intro hcon
    exact h2 (hcon p (by omega))
  have h4 : ordFn f < ((p + 1 : ℕ) : ℕ∞) := not_le.1 h3
  rw [show ((p + 1 : ℕ) : ℕ∞) = (p : ℕ∞) + 1 by push_cast; ring] at h4
  exact (ENat.lt_add_one_iff (by simp)).1 h4

/-- The **leading form** of a nonzero power series is nonzero. -/
theorem H_ne_zero_of_ordFn_eq {f : R_192} {p : ℕ} (h : ordFn f = (p : ℕ∞)) : H f p ≠ 0 := by
  intro hcon
  have h1 : ∀ m < p + 1, H f m = 0 := by
    intro m hm
    rcases Nat.lt_or_ge m p with hmp | hmp
    · exact H_eq_zero_of_lt (by rw [h]; exact_mod_cast hmp)
    · have : m = p := by omega
      rw [this]; exact hcon
  have h2 : ((p + 1 : ℕ) : ℕ∞) ≤ ordFn f := nat_le_ordFn_iff.2 ((coeff_eq_zero_iff f (p + 1)).2 h1)
  rw [h] at h2
  have : p + 1 ≤ p := by exact_mod_cast h2
  omega

theorem H_sum {ι : Type*} (s : Finset ι) (f : ι → R_192) (m : ℕ) :
    H (∑ i ∈ s, f i) m = ∑ i ∈ s, H (f i) m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, H_add, ih, Finset.sum_insert ha]

/-- The order of a nonzero homogeneous polynomial, viewed in the completion, is its degree. -/
theorem ordFn_ofFree_isHomog {x : R_192Free} {p : ℕ} (hx : FA.IsHomog x p) (hx0 : x ≠ 0) :
    ordFn (ofFree x) = (p : ℕ∞) := by
  refine ordFn_eq_of (fun m hm => ?_) ?_
  · rw [H_ofFree]
    exact FA.hpart_eq_zero_of_noDeg fun w hw hlen => by
      have := hx w hw; omega
  · rw [H_ofFree, FA.hpart_eq_self hx]
    exact hx0

/-! ### Completeness -/

/-- **`ℚ⟪X, Y⟫` is complete**: a sequence whose increments die at deeper and deeper levels of
the tower has a limit, read off level by level. -/
theorem isComplete_invFiltration : invFiltration.IsComplete := by
  intro b hb
  have hstep : ∀ k : ℕ, coeff (b (k + 1)) k = coeff (b k) k := by
    intro k
    have h1 : coeff (b (k + 1) - b k) k = 0 := nat_le_ordFn_iff.1 (by simpa using hb k)
    rw [coeff_sub, sub_eq_zero] at h1
    exact h1
  have hmem : (fun n => coeff (b n) n) ∈ R_192Sub := by
    intro n
    change proj n (coeff (b (n + 1)) (n + 1)) = coeff (b n) n
    rw [coeff_proj, hstep n]
  refine ⟨(⟨fun n => coeff (b n) n, hmem⟩ : R_192Sub), fun k => ?_⟩
  rw [invFiltration_ord, nat_le_ordFn_iff, coeff_sub, sub_eq_zero]
  rfl


/-! ### The inverse weak algorithm -/

/-- **`ℚ⟪X, Y⟫` satisfies the inverse weak algorithm** (P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, New Mathematical Monographs 3 (2006) Proposition 2.9.9:
`gr(k⟪X⟫) = k⟨X⟩` has the ordinary weak algorithm, hence `k⟪X⟫` has the inverse one).

The proof turns a left `v`-dependence of `u₁, …, uₙ` in the completion into a *homogeneous* left
dependence between the leading forms `V i = H (u i) (ord (u i))` in `ℚ⟨X, Y⟩` — the coefficients
being the leading forms of the coefficients, at the degree where the inf of
`ord cᵢ + ord uᵢ` is attained — applies Cohn's weak algorithm
(`FA.hasWeakAlgorithm_filtration`) to trivialize it, takes the top homogeneous component of the
resulting relation, and lifts that back to the completion along `R_192.ofFree`. -/
theorem hasIWA : invFiltration.HasIWA := by
  classical
  intro ι _ u hdep w hwinj hwmono
  by_cases hz : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hz
    exact ⟨i, Or.inl hi⟩
  push Not at hz
  simp only [invFiltration_ord] at hwmono
  choose N hN using fun i =>
    InvFiltration.exists_nat_eq_of_ne_top ((ordFn_eq_top_iff (u i)).not.2 (hz i))
  set V : ι → R_192Free := fun i => H (u i) (N i) with hVdef
  have hVhom : ∀ i, FA.IsHomog (V i) (N i) := fun i => isHomog_H _ _
  have hV0 : ∀ i, V i ≠ 0 := fun i => H_ne_zero_of_ordFn_eq (hN i).symm
  have hVdeg : ∀ i, FA.degFn (V i) = ((N i : ℕ) : WithBot ℕ) :=
    fun i => FA.degFn_of_isHomog (hVhom i) (hV0 i)
  have hcoeffu : ∀ i, coeff (u i) (N i) = 0 := fun i => nat_le_ordFn_iff.1 (le_of_eq (hN i))
  have hNmono : ∀ i j, N i < N j → w i < w j := fun i j hij =>
    hwmono i j (by rw [← hN i, ← hN j]; exact_mod_cast hij)
  have hNmono' : ∀ i j, w j < w i → N j ≤ N i := by
    intro i j hji
    by_contra hcon
    exact absurd (hNmono i j (by omega)) (by omega)
  -- Step 1: the leading forms are left `v`-dependent in the free algebra
  obtain ⟨c, hc⟩ : ∃ c : ι → R_192,
      (Finset.univ.inf fun i => ordFn (c i) + ordFn (u i)) < ordFn (∑ i, c i * u i) := by
    rcases hdep with hzz | ⟨c, hc⟩
    · obtain ⟨i, hi⟩ := hzz
      exact absurd hi (hz i)
    · exact ⟨c, by simpa using hc⟩
  have hMne : (Finset.univ.inf fun i => ordFn (c i) + ordFn (u i)) ≠ ⊤ := by
    intro h
    rw [h] at hc
    simp at hc
  obtain ⟨m, hm⟩ := InvFiltration.exists_nat_eq_of_ne_top hMne
  have hnei : (Finset.univ : Finset ι).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset ι) with he | h
    · rw [he, Finset.inf_empty] at hMne
      exact absurd rfl hMne
    · exact h
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset ι) hnei
    (fun i => ordFn (c i) + ordFn (u i))
  set C : ι → R_192Free := fun i => if N i ≤ m then H (c i) (m - N i) else 0 with hCdef
  -- the order of `c i` when the inf is attained at `i`
  have hattain : ∀ i, ordFn (c i) + ordFn (u i) = (m : ℕ∞) →
      N i ≤ m ∧ ordFn (c i) = ((m - N i : ℕ) : ℕ∞) := by
    intro i hi
    have hNi : N i ≤ m := by
      have h1 : (N i : ℕ∞) ≤ (m : ℕ∞) := by rw [← hi, hN i]; exact le_add_self
      exact_mod_cast h1
    refine ⟨hNi, InvFiltration.eq_of_add_nat_eq (n := N i) ?_⟩
    rw [show ordFn (c i) + (N i : ℕ∞) = (m : ℕ∞) by rw [hN i]; exact hi,
      show ((m - N i : ℕ) : ℕ∞) + (N i : ℕ∞) = ((m - N i + N i : ℕ) : ℕ∞) by push_cast; ring,
      Nat.sub_add_cancel hNi]
  have hkey : ∀ i, C i * V i = H (c i * u i) m := by
    intro i
    by_cases hi : ordFn (c i) + ordFn (u i) = (m : ℕ∞)
    · obtain ⟨hNi, hci⟩ := hattain i hi
      have hcz : coeff (c i) (m - N i) = 0 := nat_le_ordFn_iff.1 (le_of_eq hci.symm)
      have hmul := H_mul hcz (hcoeffu i)
      rw [Nat.sub_add_cancel hNi] at hmul
      rw [hCdef]
      simp only [hNi, ite_true]
      rw [hmul]
    · -- the inf is not attained at `i`, so `C i = 0` and the degree-`m` part vanishes
      have hgt : (m : ℕ∞) < ordFn (c i) + ordFn (u i) := by
        refine lt_of_le_of_ne ?_ (Ne.symm hi)
        rw [hm]
        exact Finset.inf_le (Finset.mem_univ i)
      have hCi : C i = 0 := by
        rw [hCdef]
        by_cases hNi : N i ≤ m
        · simp only [hNi, ite_true]
          refine H_eq_zero_of_lt ?_
          by_contra hcon
          rw [not_lt] at hcon
          have h1 : ordFn (c i) + (N i : ℕ∞) ≤ ((m - N i : ℕ) : ℕ∞) + (N i : ℕ∞) :=
            add_le_add hcon (le_refl _)
          rw [show ((m - N i : ℕ) : ℕ∞) + (N i : ℕ∞) = ((m - N i + N i : ℕ) : ℕ∞) by
              push_cast; ring, Nat.sub_add_cancel hNi, hN i] at h1
          exact absurd hgt (not_lt.2 h1)
        · simp [hNi]
      rw [hCi, zero_mul]
      refine (H_eq_zero_of_lt ?_).symm
      exact lt_of_lt_of_le hgt (invFiltration.le_ord_mul (c i) (u i))
  have hsum0 : ∑ i, C i * V i = 0 := by
    rw [show (∑ i, C i * V i) = ∑ i, H (c i * u i) m from Finset.sum_congr rfl fun i _ => hkey i,
      ← H_sum]
    refine H_eq_zero_of_lt ?_
    rw [hm]
    exact hc
  have hC0 : C i₀ ≠ 0 := by
    have hi : ordFn (c i₀) + ordFn (u i₀) = (m : ℕ∞) := by rw [← hi₀, ← hm]
    obtain ⟨hNi, hci⟩ := hattain i₀ hi
    rw [hCdef]
    simp only [hNi, ite_true]
    exact H_ne_zero_of_ordFn_eq hci
  have hVLeftDep : (FA.filtration ℚ (Fin 2)).LeftDep V := by
    refine Or.inr ⟨C, ?_⟩
    rw [hsum0]
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun i => (FA.filtration ℚ (Fin 2)).deg (C i) +
      (FA.filtration ℚ (Fin 2)).deg (V i)) (Finset.mem_univ i₀))
    simp only [FA.filtration_deg, FA.degFn_zero]
    refine bot_lt_iff_ne_bot.2 fun hbot => ?_
    rcases WithBot.add_eq_bot.1 hbot with h | h
    · exact hC0 (FA.degFn_eq_bot_iff.1 h)
    · exact hV0 i₀ (FA.degFn_eq_bot_iff.1 h)
  -- Step 2: trivialize it with Cohn's weak algorithm
  obtain ⟨i, hi⟩ := FA.hasWeakAlgorithm_filtration ι V hVLeftDep w hwinj (fun p q hpq => by
    refine hNmono p q ?_
    simp only [FA.filtration_deg, hVdeg] at hpq
    exact_mod_cast hpq)
  rcases hi with hzero | ⟨d, hdlt, -⟩
  · exact absurd hzero (hV0 i)
  set D : ι → R_192Free := fun j => if w j < w i then FA.hpart (N i - N j) (d j) else 0 with hDdef
  have hDhom : ∀ j, FA.IsHomog (D j) (N i - N j) := by
    intro j
    rw [hDdef]
    by_cases hj : w j < w i
    · simp only [hj, ite_true]
      exact FA.isHomog_hpart _ _
    · simp only [hj, ite_false]
      exact FA.isHomog_zero _
  -- the top homogeneous component of the trivialized relation
  have hrel : V i = ∑ j, D j * V j := by
    have h0 : FA.hpart (N i) (V i - ∑ j, d j * (if w j < w i then V j else 0)) = 0 := by
      refine FA.hpart_eq_zero_of_degFn_lt ?_
      simpa only [FA.filtration_deg, hVdeg] using hdlt
    rw [map_sub, sub_eq_zero, FA.hpart_eq_self (hVhom i)] at h0
    rw [h0, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : w j < w i
    · simp only [hj, ite_true, hDdef]
      exact FA.hpart_mul_isHomog (hNmono' i j hj) (hVhom j)
    · simp only [hj, ite_false, mul_zero, map_zero, hDdef, zero_mul]
  -- Step 3: lift the relation back to the completion
  set e : ι → R_192 := fun j => ofFree (D j) with hedef
  have hordE : ∀ j, w j < w i → (N i : ℕ∞) ≤ ordFn (e j) + ordFn (u j) := by
    intro j hj
    by_cases hDj : D j = 0
    · have : e j = 0 := by rw [hedef]; simp [hDj]
      rw [this, ordFn_eq_top_iff 0 |>.2 rfl, top_add]
      exact le_top
    · rw [hedef]
      simp only
      rw [ordFn_ofFree_isHomog (hDhom j) hDj, ← hN j,
        show (((N i - N j : ℕ)) : ℕ∞) + ((N j : ℕ) : ℕ∞) = ((N i - N j + N j : ℕ) : ℕ∞) by
          push_cast; ring,
        Nat.sub_add_cancel (hNmono' i j hj)]
  have hordEP : ∀ j, (N i : ℕ∞) ≤ ordFn (e j * (if w j < w i then u j else 0)) := by
    intro j
    by_cases hj : w j < w i
    · simp only [hj, ite_true]
      exact le_trans (hordE j hj) (invFiltration.le_ord_mul (e j) (u j))
    · simp only [hj, ite_false, mul_zero]
      rw [ordFn_eq_top_iff 0 |>.2 rfl]
      exact le_top
  have hHEP : ∀ j, H (e j * (if w j < w i then u j else 0)) (N i) = D j * V j := by
    intro j
    by_cases hj : w j < w i
    · simp only [hj, ite_true]
      by_cases hDj : D j = 0
      · have he0 : e j = 0 := by rw [hedef]; simp [hDj]
        rw [he0, zero_mul, H_zero, hDj, zero_mul]
      · have hoe : ordFn (e j) = ((N i - N j : ℕ) : ℕ∞) := by
          rw [hedef]; exact ordFn_ofFree_isHomog (hDhom j) hDj
        have hce : coeff (e j) (N i - N j) = 0 := nat_le_ordFn_iff.1 (le_of_eq hoe.symm)
        have hmul := H_mul hce (hcoeffu j)
        rw [Nat.sub_add_cancel (hNmono' i j hj)] at hmul
        rw [hmul, hedef]
        simp only
        rw [H_ofFree, FA.hpart_eq_self (hDhom j)]
    · simp only [hj, ite_false, mul_zero, H_zero, hDdef]
      simp
  refine ⟨i, Or.inr ⟨e, ?_, ?_⟩⟩
  · have hXz : coeff (u i - ∑ j, e j * (if w j < w i then u j else 0)) (N i + 1) = 0 := by
      refine (coeff_eq_zero_iff _ _).2 fun p hp => ?_
      rw [H_sub, H_sum]
      rcases Nat.lt_or_ge p (N i) with hlt | hge
      · have h1 : H (u i) p = 0 := H_eq_zero_of_lt (by rw [← hN i]; exact_mod_cast hlt)
        have h2 : ∀ j ∈ (Finset.univ : Finset ι),
            H (e j * (if w j < w i then u j else 0)) p = 0 := fun j _ =>
          H_eq_zero_of_lt (lt_of_lt_of_le (by exact_mod_cast hlt) (hordEP j))
        rw [h1, Finset.sum_congr rfl h2]
        simp
      · have hpe : p = N i := by omega
        subst hpe
        rw [Finset.sum_congr rfl fun j _ => hHEP j]
        rw [show H (u i) (N i) = V i from rfl, hrel]
        abel
    have h1 : (((N i + 1 : ℕ)) : ℕ∞)
        ≤ ordFn (u i - ∑ j, e j * (if w j < w i then u j else 0)) := nat_le_ordFn_iff.2 hXz
    simp only [invFiltration_ord]
    refine lt_of_lt_of_le ?_ h1
    rw [← hN i]
    exact_mod_cast Nat.lt_succ_self (N i)
  · intro j
    simp only [invFiltration_ord]
    by_cases hj : w j < w i
    · simp only [hj, ite_true]
      rw [← hN i]
      exact hordE j hj
    · simp only [hj, ite_false]
      rw [ordFn_eq_top_iff 0 |>.2 rfl, add_top]
      exact le_top

/-- **Every finitely generated left ideal of the Magnus algebra is free.**  This is Cohn's
Theorem 2.9.5 (`DartLean.InvFiltration.free_of_fg`) applied to the inverse filtration of
`ℚ⟪X, Y⟫`, which is complete (`R_192.isComplete_invFiltration`) and satisfies the inverse weak
algorithm (`R_192.hasIWA`). -/
theorem free_of_fg_ideal (I : Ideal R_192) (hI : I.FG) : Module.Free R_192 I :=
  invFiltration.free_of_fg isComplete_invFiltration hasIWA I hI

end R_192

end DartLean
