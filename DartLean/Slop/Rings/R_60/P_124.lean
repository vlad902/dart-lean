module

public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.Slop.Rings.R_60.P_88
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Submonoid.Finsupp

@[expose] public section

namespace DartLean

/-! # `RING_000060` (Grams' ring) is an atomic domain (`PROP_000124`)

DaRT records `has_on_left = true` citing Anne Grams, *Atomic rings and the ascending chain
condition for principal ideals*, Math. Proc. Cambridge Philos. Soc. **75** (1974), 321–329,
Theorem 1.3.  The proof here follows Grams' argument, reorganised slightly:

* **Monoid layer.**  Write `ev c = ∑ cᵢ/(2ⁱpᵢ)` for `c : ℕ →₀ ℕ`.  Clearing denominators and
  reducing mod `pᵢ` shows equal evaluations have `cᵢ ≡ c'ᵢ (mod pᵢ)` (`ev_eq_imp_modEq`), so a
  *reduced* vector (`nᵢ < pᵢ`) is the unique vector with its value (`eq_of_ev_eq_red`, Grams'
  Lemma 1.1), and `ev n` is a sum of at most `∑ nᵢ` nonzero elements of `M` (`bdd_ev_red`).  Every
  element of `M` is `m/2ᴷ + ev n` with `n` reduced (`exists_dyadic_red`); subtracting the least
  dyadic part `d` over the support of `s ∈ S` gives `s = Xᵈ·h` with some exponent of `h` of bounded
  length (`exists_split`).
* **Length bound.**  If `α₀` is the least exponent of `h` of length `≤ N`, then in any
  `h·G = h₁⋯h_m` (`G` of nonzero constant term, `hᵢ` of zero constant term) the coefficient of
  `X^{α₀}` on the left is `h_{α₀}·G₀ ≠ 0`, so `α₀` is a sum of `m` nonzero elements of `M` and
  `m ≤ N` (`length_le_of_mul_eq`).  Hence every factorization of `h` into nonunits of `A` has
  length `≤ N` (`bdd_algebraMap`), and `h` is a product of atoms (`atoms_of_bdd`).
* `X^{1/(2ⁱpᵢ)}` is an atom (Grams' Lemma 1.2, `gen_irreducible`, the case `N = 1`), and `Xᵈ`
  for `d ∈ M` is a product of them (`mono_atoms`).

No hypothesis on the parameter is needed. -/

namespace R_60

open R_60

variable (prm : Param)

/-- The odd prime `pᵢ`. -/
abbrev pr (i : ℕ) : ℕ := (prm.p i : ℕ)

theorem pr_prime (i : ℕ) : (pr prm i).Prime := (prm.p i).property.1

theorem pr_pos (i : ℕ) : 0 < pr prm i := (pr_prime prm i).pos

/-- Evaluation of a coefficient vector: `c ↦ ∑ cᵢ · 1/(2ⁱpᵢ)`. -/
noncomputable def ev : (ℕ →₀ ℕ) →+ ℚ≥0 where
  toFun c := c.sum fun i n => n • gen prm i
  map_zero' := by simp
  map_add' c c' := Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_nsmul _ _ _)

theorem ev_apply (c : ℕ →₀ ℕ) : ev prm c = c.sum fun i n => n • gen prm i := rfl

theorem ev_mem_M (c : ℕ →₀ ℕ) : ev prm c ∈ M prm :=
  AddSubmonoid.mem_closure_range_iff.mpr ⟨c, rfl⟩

theorem exists_ev_of_mem_M {α : ℚ≥0} (hα : α ∈ M prm) : ∃ c, α = ev prm c :=
  AddSubmonoid.mem_closure_range_iff.mp hα

theorem ev_eq_sum_range {c : ℕ →₀ ℕ} {K : ℕ} (hK : c.support ⊆ Finset.range K) :
    ev prm c = ∑ i ∈ Finset.range K, c i • gen prm i :=
  Finsupp.sum_of_support_subset c hK (fun i n => n • gen prm i) (fun _ _ => zero_nsmul _)

/-- `2ᴷ ∏_{j<K} pⱼ`. -/
def Q (K : ℕ) : ℕ := 2 ^ K * ∏ j ∈ Finset.range K, pr prm j

/-- `Q K · 1/(2ʲpⱼ)`, an integer. -/
def e (K j : ℕ) : ℕ := 2 ^ (K - j) * ∏ l ∈ (Finset.range K).erase j, pr prm l

theorem e_mul {K j : ℕ} (hj : j < K) : e prm K j * (2 ^ j * pr prm j) = Q prm K := by
  unfold e Q
  have h1 : 2 ^ (K - j) * 2 ^ j = 2 ^ K := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hj), ← h1]
  ring

theorem e_cast {K j : ℕ} (hj : j < K) : (e prm K j : ℚ≥0) = (Q prm K : ℚ≥0) * gen prm j := by
  have hne : ((2 : ℚ≥0) ^ j * (pr prm j : ℚ≥0)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast (pr_pos prm j).ne')
  rw [gen, eq_mul_inv_iff_mul_eq₀ hne, ← e_mul prm hj]
  push_cast
  ring

theorem pr_dvd_e {K i j : ℕ} (hi : i < K) (hij : i ≠ j) : pr prm i ∣ e prm K j :=
  Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hi⟩)) _

theorem pr_not_dvd_e {K i : ℕ} : ¬ pr prm i ∣ e prm K i := by
  have hp := pr_prime prm i
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    have hodd : Odd (pr prm i) := (prm.p i).property.2
    rw [this] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  · obtain ⟨l, hl, hdl⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h2
    have hil := (Nat.prime_dvd_prime_iff_eq hp (pr_prime prm l)).mp hdl
    exact (Finset.mem_erase.mp hl).1 (prm.p.injective (Subtype.ext hil)).symm

theorem Q_mul_ev {c : ℕ →₀ ℕ} {K : ℕ} (hK : c.support ⊆ Finset.range K) :
    (Q prm K : ℚ≥0) * ev prm c = ((∑ j ∈ Finset.range K, c j * e prm K j : ℕ) : ℚ≥0) := by
  rw [ev_eq_sum_range prm hK, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [e_cast prm (Finset.mem_range.mp hj), nsmul_eq_mul]
  ring

/-- **Grams, Lemma 1.1 (residues).**  Equal evaluations have congruent `i`-th coefficients
modulo `pᵢ`. -/
theorem ev_eq_imp_modEq {c c' : ℕ →₀ ℕ} (h : ev prm c = ev prm c') (i : ℕ) :
    c i % pr prm i = c' i % pr prm i := by
  obtain ⟨K, hK⟩ := Finset.exists_nat_subset_range (c.support ∪ c'.support ∪ {i})
  have hKc : c.support ⊆ Finset.range K := fun x hx => hK (by simp [hx])
  have hKc' : c'.support ⊆ Finset.range K := fun x hx => hK (by simp [hx])
  have hi : i < K := Finset.mem_range.mp (hK (by simp))
  have hN : ∑ j ∈ Finset.range K, c j * e prm K j = ∑ j ∈ Finset.range K, c' j * e prm K j := by
    exact_mod_cast (Q_mul_ev prm hKc).symm.trans ((congrArg _ h).trans (Q_mul_ev prm hKc'))
  have := Fact.mk (pr_prime prm i)
  have hZ := congrArg (fun n : ℕ => (n : ZMod (pr prm i))) hN
  simp only [Nat.cast_sum, Nat.cast_mul] at hZ
  have hzero : ∀ d : ℕ →₀ ℕ, ∀ j ∈ Finset.range K, j ≠ i →
      (d j : ZMod (pr prm i)) * (e prm K j : ZMod (pr prm i)) = 0 := fun d j hj hji => by
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (pr_dvd_e prm hi (Ne.symm hji)), mul_zero]
  rw [Finset.sum_eq_single i (hzero c) (fun h => absurd (Finset.mem_range.mpr hi) h),
    Finset.sum_eq_single i (hzero c') (fun h => absurd (Finset.mem_range.mpr hi) h)] at hZ
  have hne : (e prm K i : ZMod (pr prm i)) ≠ 0 := fun h0 =>
    pr_not_dvd_e prm ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (mul_right_cancel₀ hne hZ)

/-- A coefficient vector is *reduced* when `nᵢ < pᵢ` for every `i`. -/
def Red (n : ℕ →₀ ℕ) : Prop := ∀ i, n i < pr prm i

/-- **Grams, Lemma 1.1 (uniqueness).**  A reduced vector is the only vector with its
evaluation. -/
theorem eq_of_ev_eq_red {n C : ℕ →₀ ℕ} (hn : Red prm n) (h : ev prm n = ev prm C) : C = n := by
  have hle : n ≤ C := fun i => by
    have := ev_eq_imp_modEq prm h i
    rw [Nat.mod_eq_of_lt (hn i)] at this
    exact this ▸ Nat.mod_le _ _
  have hD : ev prm (C - n) = 0 := by
    have h2 : ev prm C = ev prm n + ev prm (C - n) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    rw [h2] at h
    exact (left_eq_add.mp h)
  have hD0 : C - n = 0 := by
    rw [ev_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hD
    ext i
    by_contra hi
    have := hD i (Finsupp.mem_support_iff.mpr hi)
    rcases smul_eq_zero.mp this with h0 | h0
    · exact hi h0
    · exact gen_ne_zero prm i h0
  exact le_antisymm (tsub_eq_zero_iff_le.mp hD0) hle

/-- `β ∈ M` has **bounded length**: it is not a sum of arbitrarily many nonzero elements of `M`. -/
def Bdd (β : ℚ≥0) (N : ℕ) : Prop :=
  ∀ L : List ℚ≥0, (∀ x ∈ L, x ∈ M prm ∧ x ≠ 0) → L.sum = β → L.length ≤ N

/-- A reduced evaluation `∑ nᵢ/(2ⁱpᵢ)` is a sum of at most `∑ nᵢ` nonzero elements of `M`. -/
theorem bdd_ev_red : ∀ (L : List ℚ≥0) (n : ℕ →₀ ℕ), Red prm n →
    (∀ x ∈ L, x ∈ M prm ∧ x ≠ 0) → L.sum = ev prm n → L.length ≤ n.degree
  | [], _, _, _, _ => Nat.zero_le _
  | γ :: L, n, hn, hL, hsum => by
    obtain ⟨hγM, hγ0⟩ := hL γ (by simp)
    obtain ⟨c, rfl⟩ := exists_ev_of_mem_M prm hγM
    have hLM : L.sum ∈ M prm := AddSubmonoid.list_sum_mem _ (fun x hx => (hL x (by simp [hx])).1)
    obtain ⟨c', hc'⟩ := exists_ev_of_mem_M prm hLM
    rw [List.sum_cons, hc', ← map_add] at hsum
    have hcn : c + c' = n := eq_of_ev_eq_red prm hn hsum.symm
    have hred : Red prm c' := fun i => lt_of_le_of_lt
      (by rw [← hcn]; exact le_add_self) (hn i)
    have ih := bdd_ev_red L c' hred (fun x hx => hL x (by simp [hx])) hc'
    have hc0 : c ≠ 0 := by rintro rfl; exact hγ0 (map_zero _)
    have hdeg : 1 ≤ c.degree := by
      rw [Nat.one_le_iff_ne_zero]; exact fun h => hc0 ((Finsupp.degree_eq_zero_iff c).mp h)
    rw [← hcn, map_add, List.length_cons]
    omega

theorem bdd_mono {β : ℚ≥0} {N N' : ℕ} (h : Bdd prm β N) (hN : N ≤ N') : Bdd prm β N' :=
  fun L hL hs => (h L hL hs).trans hN

/-- Divisor-closure of bounded length: if `a + b` has bounded length and `b ∈ M` then so has `a`. -/
theorem bdd_of_add {a b : ℚ≥0} {N : ℕ} (hb : b ∈ M prm) (hb0 : b ≠ 0) (h : Bdd prm (a + b) N) :
    Bdd prm a N := fun L hL hs =>
  Nat.le_of_succ_le (by
    simpa using h (b :: L) (by simpa [hb, hb0] using hL) (by rw [List.sum_cons, hs, add_comm]))

/-- Every element of `M` is `m/2ᴷ + (reduced evaluation)`, for any `K` beyond its support. -/
theorem exists_dyadic_red {c : ℕ →₀ ℕ} {K : ℕ} (hK : c.support ⊆ Finset.range K) :
    ∃ m : ℕ, ∃ n : ℕ →₀ ℕ, Red prm n ∧ ev prm c = m • dy K + ev prm n := by
  classical
  let n : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range K) (fun i => c i % pr prm i) (fun i hi => by
    by_contra h
    exact hi (by rw [Finsupp.notMem_support_iff.mp (fun h' => h (hK h'))]; simp))
  have hnK : n.support ⊆ Finset.range K := Finsupp.support_onFinset_subset
  refine ⟨∑ i ∈ Finset.range K, (c i / pr prm i) * 2 ^ (K - i), n,
    fun i => Nat.mod_lt _ (pr_pos prm i), ?_⟩
  rw [ev_eq_sum_range prm hK, ev_eq_sum_range prm hnK, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hiK : i < K := Finset.mem_range.mp hi
  simp only [n, Finsupp.onFinset_apply, nsmul_eq_mul, gen, dy]
  have hp : (pr prm i : ℚ≥0) ≠ 0 := by exact_mod_cast (pr_pos prm i).ne'
  have h2 : (2 : ℚ≥0) ^ K = 2 ^ (K - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hiK.le]
  conv_lhs => rw [← Nat.mod_add_div (c i) (pr prm i)]
  rw [h2]
  push_cast
  field_simp
  ring

/-- **Grams, proof of Theorem 1.3 (the monoid part).**  For a nonempty finite `E ⊆ M` there is a
common `M`-divisor `d` of all of `E` such that some `α ∈ E` has `α - d` of bounded length.  (`d` is
the least "dyadic part" occurring in `E`.) -/
theorem exists_split (E : Finset ℚ≥0) (hE : ∀ α ∈ E, α ∈ M prm) (hne : E.Nonempty) :
    ∃ d ∈ M prm, (∀ α ∈ E, ∃ e ∈ M prm, α = d + e) ∧
      ∃ α ∈ E, ∃ e : ℚ≥0, ∃ N : ℕ, Bdd prm e N ∧ α = d + e := by
  classical
  choose c hc using fun α (hα : α ∈ E) => exists_ev_of_mem_M prm (hE α hα)
  obtain ⟨K, hK⟩ := Finset.exists_nat_subset_range (E.attach.biUnion fun a => (c a.val a.property).support)
  have hKα : ∀ α (hα : α ∈ E), (c α hα).support ⊆ Finset.range K := fun α hα x hx =>
    hK (Finset.mem_biUnion.mpr ⟨⟨α, hα⟩, Finset.mem_attach _ _, hx⟩)
  choose m n hred hev using fun α (hα : α ∈ E) => exists_dyadic_red prm (hKα α hα)
  obtain ⟨⟨α0, h0⟩, -, hmin⟩ := E.attach.exists_min_image (fun a => m a.val a.property)
    (Finset.attach_nonempty_iff.mpr hne)
  refine ⟨m α0 h0 • dy K, AddSubmonoid.nsmul_mem _ (dy_mem_M prm K) _, fun α hα =>
    ⟨(m α hα - m α0 h0) • dy K + ev prm (n α hα),
      add_mem (AddSubmonoid.nsmul_mem _ (dy_mem_M prm K) _) (ev_mem_M _ _), ?_⟩,
    α0, h0, ev prm (n α0 h0), (n α0 h0).degree,
    fun L hL hs => bdd_ev_red prm L _ (hred α0 h0) hL hs, (hc α0 h0).trans (hev α0 h0)⟩
  have hle : m α0 h0 ≤ m α hα := hmin ⟨α, hα⟩ (Finset.mem_attach _ _)
  refine (hc α hα).trans ((hev α hα).trans ?_)
  rw [← add_assoc, ← add_nsmul, Nat.add_sub_cancel' hle]

section Ring

open AddMonoidAlgebra

theorem mem_support_list_prod : ∀ (L : List (Amb prm)),
    (∀ y ∈ L, (∀ x ∈ y.coeff.support, x ∈ M prm) ∧ y.coeff 0 = 0) →
    ∀ x ∈ L.prod.coeff.support, ∃ l : List ℚ≥0, l.length = L.length ∧
      (∀ z ∈ l, z ∈ M prm ∧ z ≠ 0) ∧ l.sum = x
  | [], _, x, hx => by
    have hx0 : x = 0 := by
      by_contra h0
      apply Finsupp.mem_support_iff.mp hx
      simp [AddMonoidAlgebra.one_def, h0]
    exact ⟨[], rfl, by simp, by simp [hx0]⟩
  | y :: L, hL, x, hx => by
    classical
    rw [List.prod_cons] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset y L.prod hx)
    obtain ⟨l, hl1, hl2, hl3⟩ :=
      mem_support_list_prod L (fun z hz => hL z (List.mem_cons_of_mem _ hz)) b hb
    obtain ⟨hyM, hy0⟩ := hL y (by simp)
    refine ⟨a :: l, by simp [hl1], ?_, by simp [hl3]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hyM z ha, by rintro rfl; exact Finsupp.mem_support_iff.mp ha hy0⟩
    · exact hl2 z hz

/-- **Grams, Theorem 1.3 (the length bound).**  If `h · G = h₁ ⋯ h_m` in `k[M]` with `G` of
nonzero constant term and every `hᵢ` of zero constant term, then `m ≤ N`, where `α₀` is the least
exponent of `h` of length `≤ N`. -/
theorem length_le_of_mul_eq (h G : Amb prm) (hG0 : G.coeff 0 ≠ 0)
    (hGM : ∀ x ∈ G.coeff.support, x ∈ M prm) (α0 : ℚ≥0) (N : ℕ)
    (hα0 : α0 ∈ h.coeff.support) (hB : Bdd prm α0 N)
    (hmin : ∀ a ∈ h.coeff.support, Bdd prm a N → α0 ≤ a) (L : List (Amb prm))
    (hL : ∀ y ∈ L, (∀ x ∈ y.coeff.support, x ∈ M prm) ∧ y.coeff 0 = 0)
    (heq : h * G = L.prod) : L.length ≤ N := by
  have huniq : UniqueAdd h.coeff.support G.coeff.support α0 0 := by
    intro a b ha hb hab
    rw [add_zero] at hab
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨by simpa using hab, rfl⟩
    · exfalso
      have hBa : Bdd prm a N := bdd_of_add prm (hGM b hb) hb0 (hab ▸ hB)
      have hle := hmin a ha hBa
      have hlt : a < a + b := lt_add_of_pos_right a (pos_iff_ne_zero.mpr hb0)
      rw [hab] at hlt
      exact absurd hle (not_le.mpr hlt)
  have hc := coeff_mul_add_of_uniqueAdd huniq
  rw [add_zero, heq] at hc
  have hmem : α0 ∈ L.prod.coeff.support := by
    rw [Finsupp.mem_support_iff, hc]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hα0) hG0
  obtain ⟨l, hl1, hl2, hl3⟩ := mem_support_list_prod prm L hL α0 hmem
  exact hl1 ▸ hB l hl2 hl3

theorem isUnit_algebraMap_iff (s : S prm) :
    IsUnit (algebraMap (S prm) (R_60 prm) s) ↔ constTerm prm s ≠ 0 := by
  refine ⟨fun hu => ?_, fun hs => IsLocalization.map_units (R_60 prm) (⟨s, hs⟩ : T prm)⟩
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨⟨s', t'⟩, hst⟩ := IsLocalization.mk'_surjective (T prm) y
  simp only at hst
  subst hst
  have h1 : algebraMap (S prm) (R_60 prm) (s * s') = algebraMap (S prm) (R_60 prm) (t' : S prm) := by
    rw [map_mul, ← IsLocalization.mk'_spec (R_60 prm) s' t', ← mul_assoc, hy, one_mul]
  have h2 := congrArg (constTerm prm) (R_60.algebraMap_injective prm h1)
  rw [map_mul] at h2
  have ht : constTerm prm (t' : S prm) ≠ 0 := t'.property
  rw [← h2] at ht
  exact left_ne_zero_of_mul ht

theorem lift_list : ∀ (L : List (R_60 prm)), (∀ y ∈ L, ¬IsUnit y) →
    ∃ Ls : List (S prm), Ls.length = L.length ∧ (∀ s ∈ Ls, constTerm prm s = 0) ∧
      ∃ G : S prm, constTerm prm G ≠ 0 ∧
        L.prod * algebraMap (S prm) (R_60 prm) G = algebraMap (S prm) (R_60 prm) Ls.prod
  | [], _ => ⟨[], rfl, by simp, 1, by simp, by simp⟩
  | y :: L, hL => by
    obtain ⟨Ls, h1, h2, G, hG, hGe⟩ := lift_list L (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective (T prm) y
    simp only at hst
    subst hst
    have hs : constTerm prm s = 0 := by
      by_contra hs
      refine hL _ List.mem_cons_self (isUnit_of_mul_isUnit_left
        (y := algebraMap (S prm) (R_60 prm) (t : S prm)) ?_)
      rw [IsLocalization.mk'_spec]
      exact (isUnit_algebraMap_iff prm s).mpr hs
    refine ⟨s :: Ls, by simp [h1], ?_, (t : S prm) * G, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hs
      · exact h2 z hz
    · rw [map_mul]; exact mul_ne_zero t.property hG
    · rw [List.prod_cons, List.prod_cons, map_mul, map_mul, ← hGe,
        ← IsLocalization.mk'_spec (R_60 prm) s t]
      ring

/-- Any factorization of `h ∈ S` into nonunits of `A = R_60` has length at most `N`. -/
theorem bdd_algebraMap (h : S prm) (α0 : ℚ≥0) (N : ℕ)
    (hα0 : α0 ∈ (h : Amb prm).coeff.support) (hB : Bdd prm α0 N)
    (hmin : ∀ a ∈ (h : Amb prm).coeff.support, Bdd prm a N → α0 ≤ a) :
    ∀ L : List (R_60 prm), (∀ y ∈ L, ¬IsUnit y) →
      L.prod = algebraMap (S prm) (R_60 prm) h → L.length ≤ N := by
  intro L hL hprod
  obtain ⟨Ls, h1, h2, G, hG, hGe⟩ := lift_list prm L hL
  rw [hprod, ← map_mul] at hGe
  have hS := R_60.algebraMap_injective prm hGe
  have hAmb : (h : Amb prm) * (G : Amb prm) = (Ls.map (S prm).val).prod := by
    rw [← map_list_prod, ← hS]; rfl
  have := length_le_of_mul_eq prm h G (by rwa [← constTerm_apply]) (fun x hx => mem_S_iff.mp G.property hx)
    α0 N hα0 hB hmin _ ?_ hAmb
  · simpa [h1] using this
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    exact ⟨fun x hx => mem_S_iff.mp s.property hx, by rw [← h2 s hs, constTerm_apply]; rfl⟩

end Ring

/-- In a commutative monoid with zero, a nonzero nonunit all of whose factorizations into
nonunits have length `≤ N` is a product of atoms. -/
theorem atoms_of_bdd {R : Type*} [CommMonoidWithZero R] : ∀ (N : ℕ) (x : R), x ≠ 0 → ¬IsUnit x →
    (∀ L : List R, (∀ y ∈ L, ¬IsUnit y) → L.prod = x → L.length ≤ N) →
    ∃ f : List R, (∀ b ∈ f, Irreducible b) ∧ f.prod = x
  | 0, x, _, hu, hB => absurd (hB [x] (by simpa using hu) (by simp)) (by simp)
  | N + 1, x, h0, hu, hB => by
    by_cases hirr : Irreducible x
    · exact ⟨[x], by simpa using hirr, by simp⟩
    · have : ∃ a b, x = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
        by_contra hc
        push Not at hc
        exact hirr (irreducible_iff.mpr ⟨hu, fun a b hab => by
          by_contra h'
          push Not at h'
          exact h'.2 (hc a b hab h'.1)⟩)
      obtain ⟨a, b, rfl, ha, hb⟩ := this
      have ha0 : a ≠ 0 := by rintro rfl; simp at h0
      have hb0 : b ≠ 0 := by rintro rfl; simp at h0
      have hBa : ∀ L : List R, (∀ y ∈ L, ¬IsUnit y) → L.prod = a → L.length ≤ N := by
        intro L hL hp
        have := hB (L ++ [b]) (by
          intro y hy
          rcases List.mem_append.mp hy with h | h
          · exact hL y h
          · rw [List.mem_singleton.mp h]; exact hb) (by simp [hp])
        simp at this
        omega
      have hBb : ∀ L : List R, (∀ y ∈ L, ¬IsUnit y) → L.prod = b → L.length ≤ N := by
        intro L hL hp
        have := hB (a :: L) (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | h
          · exact ha
          · exact hL y h) (by simp [hp])
        simp at this
        omega
      obtain ⟨fa, hfa, hfap⟩ := atoms_of_bdd N a ha0 ha hBa
      obtain ⟨fb, hfb, hfbp⟩ := atoms_of_bdd N b hb0 hb hBb
      refine ⟨fa ++ fb, fun z hz => ?_, by simp [hfap, hfbp]⟩
      rcases List.mem_append.mp hz with h | h
      · exact hfa z h
      · exact hfb z h

theorem absorb_unit {R : Type*} [CommMonoid R] (F : List R) (hF : ∀ b ∈ F, Irreducible b)
    {u : R} (hu : IsUnit u) (hx : ¬IsUnit (F.prod * u)) :
    ∃ f : List R, (∀ b ∈ f, Irreducible b) ∧ f.prod = F.prod * u := by
  cases F with
  | nil => exact absurd (by simpa using hu) hx
  | cons b F =>
    refine ⟨(b * u) :: F, fun z hz => ?_, by simp only [List.prod_cons]; exact mul_right_comm b u F.prod⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (irreducible_mul_isUnit hu).mpr (hF b (by simp))
    · exact hF z (List.mem_cons_of_mem _ hz)

theorem red_single (i : ℕ) : Red prm (Finsupp.single i 1) := fun j => by
  by_cases h : i = j
  · subst h; simpa using (pr_prime prm i).one_lt
  · rw [Finsupp.single_apply]; simp only [Ne.symm h, ↓reduceIte]; exact pr_pos prm j

theorem ev_single (i : ℕ) : ev prm (Finsupp.single i 1) = gen prm i := by
  simp [ev_apply, Finsupp.sum_single_index]

/-- The generator `1/(2ⁱpᵢ)` has length `1`. -/
theorem bdd_gen (i : ℕ) : Bdd prm (gen prm i) 1 := fun L hL hs => by
  have := bdd_ev_red prm L _ (red_single prm i) hL (hs.trans (ev_single prm i).symm)
  simpa [Finsupp.degree_single] using this

theorem mono_coeff_support (m : ℚ≥0) : (mono prm m).coeff.support = {m} := by
  simp [mono, AddMonoidAlgebra.of']

/-- **Grams, Lemma 1.2.**  `X^{1/(2ⁱpᵢ)}` is an atom of `A`. -/
theorem gen_irreducible (i : ℕ) (s : S prm) (hs : (s : Amb prm) = mono prm (gen prm i)) :
    Irreducible (algebraMap (S prm) (R_60 prm) s) := by
  have hsupp : (s : Amb prm).coeff.support = {gen prm i} := by rw [hs, mono_coeff_support]
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (isUnit_algebraMap_iff prm s).mp hu
    rw [constTerm_apply] at h1
    have h0 : (0 : ℚ≥0) ∈ (s : Amb prm).coeff.support := Finsupp.mem_support_iff.mpr h1
    rw [hsupp, Finset.mem_singleton] at h0
    exact gen_ne_zero prm i h0.symm
  · by_contra hc
    push Not at hc
    have := bdd_algebraMap prm s (gen prm i) 1 (by simp [hsupp]) (bdd_gen prm i)
      (fun a ha _ => by rw [hsupp, Finset.mem_singleton] at ha; exact ha.ge) [a, b]
      (by simpa using hc) (by simp [hab])
    simp at this

/-- `X^d`, `d ∈ M`, is a product of atoms of `A` (a product of generator monomials). -/
theorem mono_atoms {d : ℚ≥0} (hd : d ∈ M prm) : ∀ s : S prm, (s : Amb prm) = mono prm d →
    ∃ f : List (R_60 prm), (∀ b ∈ f, Irreducible b) ∧
      f.prod = algebraMap (S prm) (R_60 prm) s := by
  induction hd using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro s hs
    exact ⟨[algebraMap (S prm) (R_60 prm) s], by simpa using gen_irreducible prm i s hs, by simp⟩
  | zero =>
    intro s hs
    have : s = 1 := Subtype.ext (by rw [hs, mono_zero]; rfl)
    subst this
    exact ⟨[], by simp, by simp⟩
  | add x y hx hy ihx ihy =>
    intro s hs
    obtain ⟨fx, hfx, hfxp⟩ := ihx ⟨mono prm x, mono_mem_S hx⟩ rfl
    obtain ⟨fy, hfy, hfyp⟩ := ihy ⟨mono prm y, mono_mem_S hy⟩ rfl
    have hsxy : s = ⟨mono prm x, mono_mem_S hx⟩ * ⟨mono prm y, mono_mem_S hy⟩ :=
      Subtype.ext (by rw [hs, mono_add]; rfl)
    refine ⟨fx ++ fy, fun z hz => ?_, by rw [List.prod_append, hfxp, hfyp, hsxy, map_mul]⟩
    rcases List.mem_append.mp hz with h | h
    · exact hfx z h
    · exact hfy z h

end R_60

open R_60 R_60 AddMonoidAlgebra in
/-- **`PROP_000124` ("atomic domain") holds for `RING_000060`** — Grams, *Atomic rings and the
ascending chain condition for principal ideals*, Math. Proc. Cambridge Philos. Soc. **75** (1974),
321–329, Theorem 1.3. -/
@[dart_ring_property]
theorem P_124_R_60 (prm : R_60.Param) : P_124 (R_60 prm) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro a ha0 hau
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective (T prm) a
  simp only at hst
  subst hst
  have hs0 : (s : Amb prm) ≠ 0 := fun h =>
    ha0 (by rw [show s = 0 from Subtype.ext h, IsLocalization.mk'_zero])
  have hEM : ∀ α ∈ (s : Amb prm).coeff.support, α ∈ M prm := fun α hα => mem_S_iff.mp s.property hα
  have hEne : (s : Amb prm).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hs0 (AddMonoidAlgebra.coeff_injective (by rw [h]; rfl))
  obtain ⟨d, hdM, hall, α1, hα1, e1, N, hB1, hα1e⟩ := exists_split prm _ hEM hEne
  have hmod : modOf (s : Amb prm) d = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    by_cases hx : ∃ e, x = d + e
    · rw [coeff_modOf_of_exists_add _ _ _ hx]; rfl
    · rw [coeff_modOf_of_not_exists_add _ _ _ hx]
      by_contra hne
      obtain ⟨e, _, he⟩ := hall x (Finsupp.mem_support_iff.mpr hne)
      exact hx ⟨e, he⟩
  have hdecomp : (s : Amb prm) = mono prm d * (divOf (s : Amb prm) d) := by
    have := divOf_add_modOf (s : Amb prm) d
    rw [hmod, add_zero] at this
    exact this.symm
  have h'M : ∀ x ∈ (divOf (s : Amb prm) d).coeff.support, x ∈ M prm := by
    intro x hx
    rw [Finsupp.mem_support_iff, coeff_divOf] at hx
    obtain ⟨e, he, hde⟩ := hall _ (Finsupp.mem_support_iff.mpr hx)
    rwa [add_left_cancel hde]
  let hS : S prm := ⟨divOf (s : Amb prm) d, mem_S_iff.mpr fun x hx => h'M x hx⟩
  let dS : S prm := ⟨mono prm d, mono_mem_S hdM⟩
  have hsplit : s = dS * hS := Subtype.ext hdecomp
  have he1 : e1 ∈ (hS : Amb prm).coeff.support := by
    change e1 ∈ (divOf (s : Amb prm) d).coeff.support
    rw [Finsupp.mem_support_iff, coeff_divOf, ← hα1e]
    exact Finsupp.mem_support_iff.mp hα1
  obtain ⟨fd, hfd, hfdp⟩ := mono_atoms prm hdM dS rfl
  have key : IsLocalization.mk' (R_60 prm) s t
      = fd.prod * algebraMap (S prm) (R_60 prm) hS * IsLocalization.mk' (R_60 prm) (1 : S prm) t := by
    rw [IsLocalization.mk'_eq_mul_mk'_one, hsplit, map_mul, hfdp]
  rw [key] at hau ⊢
  have hu_t : IsUnit (IsLocalization.mk' (R_60 prm) (1 : S prm) t) :=
    IsUnit.of_mul_eq_one _ (by rw [IsLocalization.mk'_spec, map_one])
  by_cases hct : constTerm prm hS ≠ 0
  · have hu := (isUnit_algebraMap_iff prm hS).mpr hct
    rw [mul_assoc] at hau ⊢
    exact absorb_unit fd hfd (hu.mul hu_t) hau
  · push Not at hct
    classical
    let F := (hS : Amb prm).coeff.support.filter (fun x => Bdd prm x N)
    have hFne : F.Nonempty := ⟨e1, Finset.mem_filter.mpr ⟨he1, hB1⟩⟩
    have hα0 := Finset.mem_filter.mp (F.min'_mem hFne)
    have hmin : ∀ a ∈ (hS : Amb prm).coeff.support, Bdd prm a N → F.min' hFne ≤ a :=
      fun a ha hBa => F.min'_le a (Finset.mem_filter.mpr ⟨ha, hBa⟩)
    have hnu : ¬IsUnit (algebraMap (S prm) (R_60 prm) hS) := fun hu =>
      (isUnit_algebraMap_iff prm hS).mp hu hct
    have hne : algebraMap (S prm) (R_60 prm) hS ≠ 0 := by
      intro h0
      have h1 : hS = 0 := R_60.algebraMap_injective prm (h0.trans (map_zero _).symm)
      have := Finsupp.mem_support_iff.mp he1
      rw [h1] at this
      exact this rfl
    obtain ⟨fh, hfh, hfhp⟩ := atoms_of_bdd N _ hne hnu
      (bdd_algebraMap prm hS _ N hα0.1 hα0.2 hmin)
    rw [← hfhp, ← List.prod_append] at hau ⊢
    exact absorb_unit (fd ++ fh) (fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact hfd z h
      · exact hfh z h) hu_t hau

end DartLean
