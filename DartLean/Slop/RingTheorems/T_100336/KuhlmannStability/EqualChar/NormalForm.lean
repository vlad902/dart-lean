module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Representatives
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.ArtinSchreier

@[expose] public section

/-!
# Normal forms (Kuhlmann 2010, Lemma 4.8, Proposition 4.12)

With lifted residue field data `ReprData K O k L` and a Frobenius-closed `k`-basis `B` of `L`
(`exists_frobeniusClosed_basis'`), elements of `N` are written as `evB B d = Σ d_b · b`
(`d : B →₀ K`):

* `le_valuation_evB` — `B` is a valuation basis over `K`: `v (d_b) ≤ v (evB B d)`.
* `sum_ne_pow_sub_self` — Kuhlmann 2010 Lemma 4.8(c): a combination of non-`p`-th-power basis
  elements with a nonzero coefficient is not in `℘(L)`.
* `not_lt_one_pow_sub`, `not_lt_one_pow_sub_self` — the residue of a normalized `evB B d`
  (supported on non-`p`-th powers, coefficients of value `≤ 1`, one of value `1`) is not a `p`-th
  power, resp. not in `℘`, in the residue field (residue-free form).
* `exists_evB_sub_mem` — normal form modulo an additive subgroup `G` (`℘(N)` or `N^p`): every
  element of `N` is congruent to some `evB B d` supported on non-`p`-th powers.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section FrobeniusBasis

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- **Kuhlmann 2010, Lemma 4.8(c).**  For a Frobenius-closed basis `B`, a combination of
basis elements that are not `p`-th powers, with a nonzero coefficient, is not of the form
`y ^ p - y`. -/
theorem sum_ne_pow_sub_self (B : Set F) (hB : ∀ b ∈ B, b ^ p ∈ B)
    (hli : LinearIndependent k (Subtype.val : B → F)) (hspan : Submodule.span k B = ⊤)
    (s : Finset B) (c : B → k) (hs : ∀ b ∈ s, ∀ y : F, y ^ p ≠ (b : F))
    (hc : ∃ b ∈ s, c b ≠ 0) (y : F) : ∑ b ∈ s, c b • (b : F) ≠ y ^ p - y := by
  classical
  intro H
  let bs : Module.Basis B k F := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  have hbs : ∀ i, bs i = (i : F) := fun i ↦ Module.Basis.mk_apply _ _ _
  let φ : B → B := fun i ↦ ⟨(i : F) ^ p, hB i i.property⟩
  have hφinj : Function.Injective φ := fun i j h =>
    Subtype.ext ((frobenius_inj F p) (congrArg Subtype.val h))
  set e := bs.repr y with he
  have hy' : y ^ p = ∑ i ∈ e.support, (e i) ^ p • bs (φ i) := by
    conv_lhs => rw [← bs.linearCombination_repr y, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_pow, hbs, hbs]
  have hpow : ∀ b : B, bs.repr (y ^ p) b = ∑ i ∈ e.support, (e i) ^ p * if φ i = b then 1 else 0 := by
    intro b
    rw [hy']
    simp_rw [map_sum, map_smul, Module.Basis.repr_self, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, Finsupp.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_congr eq_comm rfl rfl]
  have hF1 : ∀ b : B, (∀ z : F, z ^ p ≠ (b : F)) → bs.repr (y ^ p) b = 0 := by
    intro b hb
    rw [hpow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right, mul_zero]
    intro h
    exact hb i (congrArg Subtype.val h)
  have hF2 : ∀ i : B, bs.repr (y ^ p) (φ i) = (e i) ^ p := by
    intro i
    rw [hpow]
    by_cases hi : i ∈ e.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [ite_eq_right (fun h => hji (hφinj h)), mul_zero]
      · intro h; exact absurd hi h
    · rw [Finsupp.notMem_support_iff.1 hi, zero_pow hp.out.ne_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (fun h => hi (by rw [← hφinj h]; exact hj)), mul_zero]
  have hL : ∀ b : B, bs.repr (∑ b ∈ s, c b • (b : F)) b = if b ∈ s then c b else 0 := by
    intro b
    simp_rw [← hbs, map_sum, map_smul, Module.Basis.repr_self, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
  have hRHS : ∀ b : B, bs.repr (y ^ p - y) b = bs.repr (y ^ p) b - e b := by
    intro b; rw [map_sub, sub_apply]
  obtain ⟨j, hj, hcj⟩ := hc
  -- the coefficient of `y` at `j` is nonzero
  have hej : e j ≠ 0 := by
    have := congrArg (fun z => bs.repr z j) H
    simp only [hL, ite_eq_left hj, hRHS, hF1 j (hs j hj), zero_sub] at this
    intro h0; rw [h0, neg_zero] at this; exact hcj this
  -- propagate along the Frobenius orbit of `j`
  have horbit : ∀ n : ℕ, e (φ^[n] j) ≠ 0 := by
    intro n
    induction n with
    | zero => exact hej
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := congrArg (fun z => bs.repr z (φ (φ^[n] j))) H
      have hnot : φ (φ^[n] j) ∉ s := fun hmem => hs _ hmem (φ^[n] j : F) rfl
      simp only [hL, ite_eq_right hnot, hRHS, hF2] at this
      intro h0
      rw [h0, sub_zero] at this
      exact ih (pow_eq_zero_iff hp.out.ne_zero |>.1 this.symm)
  have hinj : Function.Injective fun n : ℕ => φ^[n] j := by
    intro n m hnm
    by_contra hne
    wlog hlt : n < m generalizing n m
    · exact this hnm.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have h1 : φ^[n] j = φ^[n] (φ^[m - n] j) := by
      simp only at hnm
      rw [hnm, ← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    have h2 := (hφinj.iterate n) h1
    obtain ⟨q, hq⟩ : ∃ q, m - n = q + 1 := ⟨m - n - 1, by omega⟩
    rw [hq, Function.iterate_succ_apply'] at h2
    exact hs j hj (φ^[q] j : F) (congrArg Subtype.val h2).symm
  have hfin : (Set.range fun n : ℕ => φ^[n] j).Finite :=
    (e.support.finite_toSet).subset fun b ⟨n, hn⟩ => by
      rw [← hn, Finset.mem_coe, Finsupp.mem_support_iff]; exact horbit n
  exact Set.infinite_range_of_injective hinj hfin

end FrobeniusBasis

section Repr

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}
  {k : Subfield N} {L : IntermediateField k N}

/-- The element `Σ d_b · b` of `N` (`d : B →₀ K`, `B ⊆ L`). -/
noncomputable def evB (B : Set L) (d : B →₀ K) : N :=
  d.sum fun b c => algebraMap K N c * ((b : L) : N)

theorem evB_add (B : Set L) (d₁ d₂ : B →₀ K) : evB B (d₁ + d₂) = evB B d₁ + evB B d₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

theorem evB_single (B : Set L) (b : B) (c : K) :
    evB B (Finsupp.single b c) = algebraMap K N c * ((b : L) : N) :=
  Finsupp.sum_single_index (by simp)

theorem evB_zero (B : Set L) : evB B (0 : B →₀ K) = 0 := Finsupp.sum_zero_index

theorem evB_smul (B : Set L) (e : K) (d : B →₀ K) :
    evB B (e • d) = algebraMap K N e * evB B d := by
  unfold evB
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul, mul_assoc]

theorem evB_eq_sum (B : Set L) (d : B →₀ K) :
    evB B d = ∑ b ∈ d.support, algebraMap K N (d b) * ((b : L) : N) := rfl

theorem coe_sum_smul (B : Set L) (s : Finset B) (c : B → k) :
    ((∑ b ∈ s, c b • (b : L) : L) : N) = ∑ b ∈ s, (c b : N) * ((b : L) : N) := by
  change L.val _ = _
  rw [map_sum]
  rfl

variable (hR : ReprData K O k L) {B : Set L}
include hR

/-- **`B` is a valuation basis over `K`** (Kuhlmann 2010, (LFC2)). -/
theorem le_valuation_evB (hli : LinearIndependent k (Subtype.val : B → L)) (d : B →₀ K) :
    ∀ b ∈ d.support, O.valuation (algebraMap K N (d b)) ≤ O.valuation (evB B d) := by
  classical
  intro b0 hb0
  refine valuation_le_valuation_sum O (algebraMap K N).fieldRange d.support
    (fun b : B => ((b : L) : N)) ?_ (fun b => algebraMap K N (d b)) (fun b _ => ⟨d b, rfl⟩) b0 hb0
  intro a ha hlt
  have hrep : ∀ b : B, ∃ d' : N, d' ∈ k ∧ (b ∈ d.support → O.valuation (a b - d') < 1) := by
    intro b
    by_cases hb : b ∈ d.support
    · obtain ⟨c, hc⟩ := (ha b hb).1
      obtain ⟨d', hd'k, hd'⟩ := hR.liftK c (by rw [hc]; exact (ha b hb).2)
      exact ⟨d', hd'k, fun _ => by rw [← hc]; exact hd'⟩
    · exact ⟨0, k.zero_mem, fun h => absurd h hb⟩
  choose d' hd'k hd' using hrep
  have hbO : ∀ b : B, O.valuation ((b : L) : N) ≤ 1 := fun b =>
    (O.valuation_le_one_iff _).2 (hR.mem _ (b : L).property)
  set m := ∑ b ∈ d.support, d' b * ((b : L) : N) with hm
  have hmL : m ∈ L := L.sum_mem fun b _ =>
    L.mul_mem (L.algebraMap_mem (⟨d' b, hd'k b⟩ : k)) (b : L).property
  have hmv : O.valuation m < 1 := by
    have : m = ∑ b ∈ d.support, a b * ((b : L) : N) -
        ∑ b ∈ d.support, (a b - d' b) * ((b : L) : N) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt ?_)
    refine Valuation.map_sum_lt _ one_ne_zero fun b hb => ?_
    rw [map_mul]
    calc _ ≤ O.valuation (a b - d' b) * 1 := mul_le_mul_right (hbO b) _
      _ < 1 := by rw [mul_one]; exact hd' b hb
  have hm0 : m = 0 := hR.eq_zero m hmL hmv
  have hsum0 : ∑ b ∈ d.support, (⟨d' b, hd'k b⟩ : k) • (b : L) = 0 := by
    apply Subtype.ext
    rw [coe_sum_smul]
    exact hm0
  intro b hb
  have hz := linearIndependent_iff'.1 hli d.support _ hsum0 b hb
  have : d' b = 0 := congrArg Subtype.val hz
  have := hd' b hb
  rwa [‹d' b = 0›, sub_zero] at this

/-- `v (evB B d) = maxᵦ v (d_b)` (the upper bound). -/
theorem valuation_evB_le (d : B →₀ K) {γ : O.ValueGroup}
    (h : ∀ b ∈ d.support, O.valuation (algebraMap K N (d b)) ≤ γ) :
    O.valuation (evB B d) ≤ γ := by
  rw [evB_eq_sum]
  refine Valuation.map_sum_le _ fun b hb => ?_
  rw [map_mul]
  calc _ ≤ O.valuation (algebraMap K N (d b)) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (hR.mem _ (b : L).property)) _
    _ ≤ γ := by rw [mul_one]; exact h b hb

variable (p : ℕ) [hp : Fact p.Prime] [CharP N p]

/-- Lifting coefficients of a normalized `evB` to `k`. -/
theorem exists_coeff_lift (d : B →₀ K) (hle : ∀ b, O.valuation (algebraMap K N (d b)) ≤ 1) :
    ∃ d' : B → N, (∀ b, d' b ∈ k) ∧ (∀ b, O.valuation (algebraMap K N (d b) - d' b) < 1) ∧
      O.valuation (evB B d - ∑ b ∈ d.support, d' b * ((b : L) : N)) < 1 := by
  choose d' hd'k hd' using fun b => hR.liftK (d b) (hle b)
  refine ⟨d', hd'k, hd', ?_⟩
  rw [evB_eq_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun b _ => ?_
  rw [← sub_mul, map_mul]
  calc _ ≤ O.valuation (algebraMap K N (d b) - d' b) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (hR.mem _ (b : L).property)) _
    _ < 1 := by rw [mul_one]; exact hd' b

/-- **Residue of a normalized `evB` is not a `p`-th power** (Kuhlmann 2010, Lemma 4.8(b),
residue-free form). -/
theorem not_lt_one_pow_sub (hB : ∀ b ∈ B, b ^ p ∈ B)
    (hli : LinearIndependent k (Subtype.val : B → L)) (hspan : Submodule.span k B = ⊤)
    (d : B →₀ K) (hsupp : ∀ b ∈ d.support, ∀ y : L, y ^ p ≠ (b : L))
    (hle : ∀ b, O.valuation (algebraMap K N (d b)) ≤ 1)
    (hj : ∃ j ∈ d.support, O.valuation (algebraMap K N (d j)) = 1) :
    ∀ z ∈ O, ¬ O.valuation (z ^ p - evB B d) < 1 := by
  classical
  have : IsAlgClosed k := hR.isAlgClosed
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).2
    ((algebraMap L N).injective (by simp))
  intro z hz hlt
  obtain ⟨ℓ, hℓL, hℓ⟩ := hR.lift z hz
  obtain ⟨d', hd'k, hd', hev⟩ := exists_coeff_lift hR d hle
  set m := ∑ b ∈ d.support, d' b * ((b : L) : N) with hm
  have hmL : m ∈ L := L.sum_mem fun b _ =>
    L.mul_mem (L.algebraMap_mem (⟨d' b, hd'k b⟩ : k)) (b : L).property
  have hval : O.valuation (ℓ ^ p - m) < 1 := by
    have : ℓ ^ p - m = (ℓ - z) ^ p + (z ^ p - evB B d) + (evB B d - m) := by
      rw [sub_pow_char]; ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt
      (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hlt)) hev)
    rw [map_pow, ← Valuation.map_neg, neg_sub]
    exact pow_lt_one₀ zero_le hℓ hp.out.ne_zero
  have heq : ℓ ^ p - m = 0 := hR.eq_zero _ (L.sub_mem (pow_mem hℓL p) hmL) hval
  obtain ⟨j, hj, hj1⟩ := hj
  have hd'j : d' j ≠ 0 := by
    intro h0
    have := hd' j
    rw [h0, sub_zero, hj1] at this
    exact lt_irrefl _ this
  set s' := d.support.filter fun b => d' b ≠ 0
  have hsum : ∑ b ∈ s', (⟨d' b, hd'k b⟩ : k) • (b : L) = (⟨ℓ, hℓL⟩ : L) ^ p := by
    apply Subtype.ext
    rw [coe_sum_smul, SubmonoidClass.coe_pow]
    change ∑ b ∈ s', d' b * ((b : L) : N) = ℓ ^ p
    have hfil : ∑ b ∈ s', d' b * ((b : L) : N) = ∑ b ∈ d.support, d' b * ((b : L) : N) :=
      Finset.sum_filter_of_ne fun b _ h => fun h0 => h (by rw [h0, zero_mul])
    rw [hfil, ← hm]
    exact (sub_eq_zero.1 heq).symm
  have hjs' : j ∈ s' := Finset.mem_filter.2 ⟨hj, hd'j⟩
  obtain ⟨b', -, hb'⟩ := mem_pow_of_sum_eq_pow k L p B hB hli hspan s' _
    (fun b hb => fun h => (Finset.mem_filter.1 hb).2 (congrArg Subtype.val h)) _ hsum j hjs'
  exact hsupp j hj b' hb'.symm

/-- **Residue of a normalized `evB` is not in `℘`** (Kuhlmann 2010, Lemma 4.8(c),
residue-free form). -/
theorem not_lt_one_pow_sub_self (hB : ∀ b ∈ B, b ^ p ∈ B)
    (hli : LinearIndependent k (Subtype.val : B → L)) (hspan : Submodule.span k B = ⊤)
    (d : B →₀ K) (hsupp : ∀ b ∈ d.support, ∀ y : L, y ^ p ≠ (b : L))
    (hle : ∀ b, O.valuation (algebraMap K N (d b)) ≤ 1)
    (hj : ∃ j ∈ d.support, O.valuation (algebraMap K N (d j)) = 1) :
    ∀ z ∈ O, ¬ O.valuation (z ^ p - z - evB B d) < 1 := by
  classical
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).2
    ((algebraMap L N).injective (by simp))
  intro z hz hlt
  obtain ⟨ℓ, hℓL, hℓ⟩ := hR.lift z hz
  obtain ⟨d', hd'k, hd', hev⟩ := exists_coeff_lift hR d hle
  set m := ∑ b ∈ d.support, d' b * ((b : L) : N) with hm
  have hmL : m ∈ L := L.sum_mem fun b _ =>
    L.mul_mem (L.algebraMap_mem (⟨d' b, hd'k b⟩ : k)) (b : L).property
  have hval : O.valuation (ℓ ^ p - ℓ - m) < 1 := by
    have : ℓ ^ p - ℓ - m =
        ((ℓ - z) ^ p - (ℓ - z)) + (z ^ p - z - evB B d) + (evB B d - m) := by
      rw [sub_pow_char]; ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt
      (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hlt)) hev)
    have h1 : O.valuation (ℓ - z) < 1 := by rw [← Valuation.map_neg, neg_sub]; exact hℓ
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ h1)
    rw [map_pow]
    exact pow_lt_one₀ zero_le h1 hp.out.ne_zero
  have heq : ℓ ^ p - ℓ - m = 0 :=
    hR.eq_zero _ (L.sub_mem (L.sub_mem (pow_mem hℓL p) hℓL) hmL) hval
  obtain ⟨j, hj, hj1⟩ := hj
  have hd'j : d' j ≠ 0 := by
    intro h0
    have := hd' j
    rw [h0, sub_zero, hj1] at this
    exact lt_irrefl _ this
  refine sum_ne_pow_sub_self p B hB hli hspan d.support (fun b => ⟨d' b, hd'k b⟩) hsupp
    ⟨j, hj, fun h => hd'j (congrArg Subtype.val h)⟩ ⟨ℓ, hℓL⟩ ?_
  apply Subtype.ext
  rw [coe_sum_smul]
  change m = ℓ ^ p - ℓ
  linear_combination -heq

omit [CharP N p] in
/-- `K[L]` is contained in the `K`-span of `B`. -/
theorem adjoin_le_span (hspan : Submodule.span k B = ⊤) :
    ∀ r ∈ Algebra.adjoin K (L : Set N),
      r ∈ Submodule.span K (Set.range fun b : B => ((b : L) : N)) := by
  set M := Submodule.span K (Set.range fun b : B => ((b : L) : N)) with hM
  have hLM : ∀ z ∈ L, z ∈ M := by
    intro z hz
    have hmem : (⟨z, hz⟩ : L) ∈ Submodule.span k B := by rw [hspan]; trivial
    suffices H : ((⟨z, hz⟩ : L) : N) ∈ M from H
    refine Submodule.span_induction (p := fun (w : L) _ => (w : N) ∈ M) ?_ ?_ ?_ ?_ hmem
    · intro w hw; exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    · exact M.zero_mem
    · intro w₁ w₂ _ _ h₁ h₂; exact M.add_mem h₁ h₂
    · intro c w _ h
      obtain ⟨c₀, hc₀⟩ := hR.le_range c.property
      have : ((c • w : L) : N) = c₀ • (w : N) := by
        rw [Algebra.smul_def c₀, hc₀]; rfl
      rw [this]
      exact M.smul_mem c₀ h
  have hMM : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine (Submodule.span_le.2 ?_) this
    rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨b', rfl⟩, rfl⟩
    exact hLM _ (L.mul_mem (b : L).property (b' : L).property)
  intro r hr
  have hle : Algebra.adjoin K (L : Set N) ≤ M.toSubalgebra (hLM 1 L.one_mem) hMM :=
    Algebra.adjoin_le fun z hz => hLM z hz
  exact hle hr

omit hp [CharP N p] in
/-- **Normal form modulo an additive subgroup** `G`: if every `c · b` (`c ∈ K`, `b ∈ B`) is
congruent modulo `G` to an `evB` supported on non-`p`-th powers, so is every element of `K[L]`. -/
theorem exists_evB_sub_mem (hspan : Submodule.span k B = ⊤) (G : AddSubgroup N)
    (hG : ∀ b : B, ∀ c : K, ∃ d : B →₀ K, (∀ b' ∈ d.support, ∀ y : L, y ^ p ≠ (b' : L)) ∧
      algebraMap K N c * ((b : L) : N) - evB B d ∈ G) :
    ∀ r ∈ Algebra.adjoin K (L : Set N), ∃ d : B →₀ K,
      (∀ b' ∈ d.support, ∀ y : L, y ^ p ≠ (b' : L)) ∧ r - evB B d ∈ G := by
  classical
  have key : ∀ c : B →₀ K, ∃ d : B →₀ K,
      (∀ b' ∈ d.support, ∀ y : L, y ^ p ≠ (b' : L)) ∧ evB B c - evB B d ∈ G := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp [evB_zero]⟩
    | add c₁ c₂ h₁ h₂ =>
      obtain ⟨d₁, hd₁, hm₁⟩ := h₁
      obtain ⟨d₂, hd₂, hm₂⟩ := h₂
      refine ⟨d₁ + d₂, fun b hb => ?_, ?_⟩
      · rcases Finset.mem_union.1 (Finsupp.support_add hb) with h | h
        · exact hd₁ b h
        · exact hd₂ b h
      · rw [evB_add, evB_add]
        have : evB B c₁ + evB B c₂ - (evB B d₁ + evB B d₂) =
            (evB B c₁ - evB B d₁) + (evB B c₂ - evB B d₂) := by ring
        rw [this]
        exact G.add_mem hm₁ hm₂
    | single b a =>
      obtain ⟨d, hd, hm⟩ := hG b a
      exact ⟨d, hd, by rw [evB_single]; exact hm⟩
  intro r hr
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (adjoin_le_span hR hspan r hr)
  have hc : (c.sum fun b a => a • ((b : L) : N)) = evB B c := by
    unfold evB
    exact Finsupp.sum_congr fun b _ => Algebra.smul_def _ _
  rw [hc]
  exact key c

end Repr

section Subgroups

variable (N : Type*) [Field N] (p : ℕ) [hp : Fact p.Prime] [CharP N p]

/-- The Artin–Schreier map `y ↦ y ^ p - y` as an additive homomorphism; its range is `℘(N)`. -/
def artinSchreierHom : N →+ N where
  toFun y := y ^ p - y
  map_zero' := by simp [zero_pow hp.out.ne_zero]
  map_add' x y := by simp only [add_pow_char]; ring

variable {N}

theorem pow_pow_sub_mem_range (w : N) (n : ℕ) :
    w ^ p ^ n - w ∈ (artinSchreierHom N p).range := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : w ^ p ^ (n + 1) - w = (artinSchreierHom N p (w ^ p ^ n)) + (w ^ p ^ n - w) := by
      simp only [artinSchreierHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [pow_succ, pow_mul]; ring
    rw [this]
    exact AddSubgroup.add_mem _ ⟨_, rfl⟩ ih

end Subgroups

section Generators

variable {K N : Type u} [Field K] [IsAlgClosed K] [Field N] [Algebra K N]
  {k : Subfield N} {L : IntermediateField k N} {B : Set L}
  (p : ℕ) [hp : Fact p.Prime] [CharP N p]
  (hroot : ∀ b ∈ B, b ≠ 1 → ∃ c ∈ B, (∀ y : L, y ^ p ≠ c) ∧ ∃ n : ℕ, b = c ^ p ^ n)
include hroot

/-- Generators `c · b` are congruent modulo `℘(N)` to normalized `evB`s (Kuhlmann 2010, proof
of Proposition 4.12: `c u^{pⁿ} ≡ c^{1/pⁿ} u`, constants lie in `℘(K)`). -/
theorem exists_evB_artinSchreier (b : B) (c : K) :
    ∃ d : B →₀ K, (∀ b' ∈ d.support, ∀ y : L, y ^ p ≠ (b' : L)) ∧
      algebraMap K N c * ((b : L) : N) - evB B d ∈ (artinSchreierHom N p).range := by
  classical
  by_cases hb1 : (b : L) = 1
  · have hdeg : (X ^ p - X - C c : K[X]).degree ≠ 0 := by
      have h1 : (X ^ p - X : K[X]).natDegree = p :=
        Polynomial.natDegree_X_pow_sub_X hp.out.one_lt
      rw [degree_eq_natDegree, natDegree_sub_C, h1]
      · exact_mod_cast hp.out.ne_zero
      · intro h0
        have := congrArg natDegree h0
        rw [natDegree_sub_C, h1, natDegree_zero] at this
        exact hp.out.ne_zero this
    obtain ⟨e, he⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨0, by simp, ⟨algebraMap K N e, ?_⟩⟩
    have he' : e ^ p - e = c := by
      have := he.eq_zero
      simp only [eval_sub, eval_pow, eval_X, eval_C] at this
      exact sub_eq_zero.1 this
    simp only [artinSchreierHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evB_zero, sub_zero, hb1,
      IntermediateField.coe_one, mul_one]
    rw [← map_pow, ← map_sub, he']
  obtain ⟨u, hu, hunp, n, hn⟩ := hroot b b.property hb1
  obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.out.pos n)
  refine ⟨Finsupp.single ⟨u, hu⟩ c₁, fun b' hb' => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb')]
    exact hunp
  · rw [evB_single]
    have : algebraMap K N c * ((b : L) : N) =
        (algebraMap K N c₁ * ((u : L) : N)) ^ p ^ n := by
      rw [mul_pow, ← map_pow, hc₁, hn, SubmonoidClass.coe_pow]
    rw [this]
    exact pow_pow_sub_mem_range p _ n

/-- Generators `c · b` are congruent modulo `N^p` to normalized `evB`s. -/
theorem exists_evB_frobenius (b : B) (c : K) :
    ∃ d : B →₀ K, (∀ b' ∈ d.support, ∀ y : L, y ^ p ≠ (b' : L)) ∧
      algebraMap K N c * ((b : L) : N) - evB B d ∈ (frobenius N p).range.toAddSubgroup := by
  classical
  obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  by_cases hb1 : (b : L) = 1
  · refine ⟨0, by simp, ⟨algebraMap K N c₁, ?_⟩⟩
    rw [frobenius_def, evB_zero, sub_zero, hb1, IntermediateField.coe_one, mul_one, ← map_pow,
      hc₁]
  obtain ⟨u, hu, hunp, n, hn⟩ := hroot b b.property hb1
  rcases n with _ | m
  · refine ⟨Finsupp.single b c, fun b' hb' => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb'), hn, pow_zero, pow_one]
      exact hunp
    · rw [evB_single, sub_self]; exact AddSubgroup.zero_mem _
  · refine ⟨0, by simp, ⟨algebraMap K N c₁ * ((u : L) : N) ^ p ^ m, ?_⟩⟩
    rw [frobenius_def, evB_zero, sub_zero, mul_pow, ← map_pow, hc₁, ← pow_mul, ← pow_succ, hn,
      SubmonoidClass.coe_pow]

end Generators

section Residue

variable {N E : Type u} [Field N] [Field E] [Algebra N E] {O : ValuationSubring N}
  {W : ValuationSubring E} (hW : W.comap (algebraMap N E) = O) [Algebra O W]
  (hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r) [IsLocalHom (algebraMap O W)]
  (p : ℕ) [hp : Fact p.Prime]
include hOW

/-- If `θ ^ p ≡ A` and `A` is residually not a `p`-th power, the residue of `θ` has degree `p`. -/
theorem natDegree_minpoly_residue_of_pow {θ : E} (hθ : θ ∈ W) {A : N} (hA : A ∈ O)
    (hres : W.valuation (θ ^ p - algebraMap N E A) < 1)
    (hnot : ∀ z ∈ O, ¬ O.valuation (z ^ p - A) < 1) :
    (minpoly (ResidueField O) (residue W ⟨θ, hθ⟩)).natDegree = p := by
  set Ab := residue O ⟨A, hA⟩
  have hroot : (residue W ⟨θ, hθ⟩) ^ p = algebraMap (ResidueField O) (ResidueField W) Ab := by
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, W.valuation_lt_one_iff]
    push_cast
    rw [hOW]
    exact hres
  have hnp : ∀ b : ResidueField O, b ^ p ≠ Ab := by
    intro b hb
    obtain ⟨z, rfl⟩ := residue_surjective b
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, O.valuation_lt_one_iff] at hb
    exact hnot z z.property hb
  have hirr := irreducible_X_pow_sub_C_of_prime hp.out hnp
  have hmon : (X ^ p - C Ab).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have heq := minpoly.eq_of_irreducible_of_monic (x := residue W ⟨θ, hθ⟩) hirr
    (by rw [map_sub, aeval_X_pow, aeval_C, hroot, sub_self]) hmon
  rw [← heq, natDegree_X_pow_sub_C]

/-- If `θ ^ p - θ ≡ A` and `A` is residually not in `℘`, the residue of `θ` has degree `p`. -/
theorem natDegree_minpoly_residue_of_artinSchreier [CharP N p] {θ : E} (hθ : θ ∈ W) {A : N}
    (hA : A ∈ O) (hres : W.valuation (θ ^ p - θ - algebraMap N E A) < 1)
    (hnot : ∀ z ∈ O, ¬ O.valuation (z ^ p - z - A) < 1) :
    (minpoly (ResidueField O) (residue W ⟨θ, hθ⟩)).natDegree = p := by
  have : CharP (ResidueField O) p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
    rw [← map_natCast (residue O)]
    have : (p : O) = 0 := Subtype.ext (by push_cast; exact CharP.cast_eq_zero N p)
    rw [this, map_zero]
  set Ab := residue O ⟨A, hA⟩
  refine natDegree_minpoly_of_artinSchreier p (a := Ab) ?_ ?_
  · rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow, ← sub_eq_zero, ← map_sub,
      ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff]
    push_cast
    rw [hOW]
    exact hres
  · intro b hb
    obtain ⟨z, rfl⟩ := residue_surjective b
    rw [← map_pow, ← map_sub, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      O.valuation_lt_one_iff] at hb
    exact hnot z z.property hb

end Residue

section Closed

variable {N : Type*} [Field N] {O : ValuationSubring N}

/-- A root of `X^p - c X - A` with `c, A` integral is integral (valuation form). -/
theorem mem_of_pow_sub_mul_eq (p : ℕ) (hp : 1 < p) {θ c A : N} (hc : O.valuation c ≤ 1)
    (hA : A ∈ O) (h : θ ^ p - c * θ = A) : θ ∈ O := by
  by_contra hθ
  rw [← O.valuation_le_one_iff, not_le] at hθ
  have hθ0 : 0 < O.valuation θ := lt_trans zero_lt_one hθ
  have hlt : O.valuation (c * θ) < O.valuation (θ ^ p) := by
    rw [map_mul, map_pow]
    calc O.valuation c * O.valuation θ ≤ 1 * O.valuation θ := mul_le_mul_left hc _
      _ = O.valuation θ ^ 1 := by rw [one_mul, pow_one]
      _ < O.valuation θ ^ p := pow_lt_pow_right₀ hθ hp
  have hAv : O.valuation A = O.valuation (θ ^ p) := by
    rw [← h, Valuation.map_sub_eq_of_lt_left _ hlt]
  have : 1 < O.valuation A := by
    rw [hAv, map_pow]; exact one_lt_pow₀ hθ (by omega)
  exact absurd ((O.valuation_le_one_iff A).2 hA) (not_le.2 this)

/-- **`N^p` is closed** in a complete rank-one `N` of characteristic `p`: an element which is
not a `p`-th power has positive distance from `N^p`. -/
theorem exists_lt_valuation_sub_pow (hO : IsRankOneComplete O) (p : ℕ) [hp : Fact p.Prime]
    [CharP N p] {a : N} (ha : ∀ n : N, n ^ p ≠ a) :
    ∃ ε : N, ε ≠ 0 ∧ ∀ n : N, O.valuation ε < O.valuation (a - n ^ p) := by
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  by_contra hcon
  push Not at hcon
  -- rescale `a` into `O`
  obtain ⟨g, hg0, hga⟩ : ∃ g : N, g ≠ 0 ∧ g ^ p * a ∈ O := by
    by_cases haO : a ∈ O
    · exact ⟨1, one_ne_zero, by simpa using haO⟩
    · have ha0 : a ≠ 0 := fun h => haO (h ▸ O.zero_mem)
      refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
      have hinv : a⁻¹ ∈ O := by
        have := (O.inv_mem_nonunits_iff).2 (Or.inr haO)
        exact (O.valuation_le_one_iff _).1 (le_of_lt this)
      have : a⁻¹ ^ p * a = a⁻¹ ^ (p - 1) := by
        rw [← Nat.sub_add_cancel hp.out.one_lt.le, pow_succ]
        field_simp
        simp
      rw [this]; exact O.pow_mem hinv _
  set a₁ := g ^ p * a with ha₁
  have hvg : O.valuation g ≠ 0 := (_root_.map_ne_zero _).2 hg0
  have happrox : ∀ ε : N, ε ≠ 0 → ∃ n : N, O.valuation (a₁ - n ^ p) ≤ O.valuation ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := hcon (ε / g ^ p) (div_ne_zero hε (pow_ne_zero _ hg0))
    refine ⟨g * n, ?_⟩
    have : a₁ - (g * n) ^ p = g ^ p * (a - n ^ p) := by rw [ha₁, mul_pow]; ring
    rw [this, map_mul]
    calc O.valuation (g ^ p) * O.valuation (a - n ^ p) ≤
          O.valuation (g ^ p) * O.valuation (ε / g ^ p) := mul_le_mul_right hn _
      _ = O.valuation ε := by
          rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero _ hg0)]
  have hϖ0 := D.ne_zero
  have hϖv : O.valuation ϖ ≤ 1 := (O.valuation_le_one_iff _).2 D.mem
  choose n hn using fun i : ℕ => happrox (ϖ ^ (p * i)) (pow_ne_zero _ hϖ0)
  have hvle : ∀ i j : ℕ, i ≤ j → O.valuation (ϖ ^ j) ≤ O.valuation (ϖ ^ i) := by
    intro i j hij
    rw [map_pow, map_pow]
    exact pow_le_pow_right_of_le_one hϖv hij
  have hnO : ∀ i, n i ∈ O := by
    intro i
    have h1 : (n i) ^ p ∈ O := by
      have : (n i) ^ p = a₁ - (a₁ - (n i) ^ p) := by ring
      rw [this]
      refine O.sub_mem hga ((O.valuation_le_one_iff _).1 ((hn i).trans ?_))
      rw [map_pow]; exact pow_le_one₀ zero_le hϖv
    rw [← O.valuation_le_one_iff, map_pow] at h1
    rw [← O.valuation_le_one_iff]
    exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 h1
  have hpowle : ∀ {x y : N}, O.valuation x ^ p ≤ O.valuation y ^ p →
      O.valuation x ≤ O.valuation y := fun h =>
    (pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 h
  obtain ⟨l, hlO, hl⟩ := D.precomplete n hnO (by
    intro i j hij
    refine ⟨(n j - n i) / ϖ ^ i, ?_, by field_simp⟩
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.2
      ((_root_.map_ne_zero _).2 (pow_ne_zero _ hϖ0)))]
    refine hpowle ?_
    rw [← map_pow, ← map_pow, sub_pow_char, ← pow_mul, mul_comm i p]
    have : n j ^ p - n i ^ p = (a₁ - n i ^ p) - (a₁ - n j ^ p) := by ring
    rw [this]
    exact Valuation.map_sub_le _ (hn i) ((hn j).trans (hvle _ _ (Nat.mul_le_mul_left p hij))))
  have hzero : a₁ - l ^ p = 0 := by
    refine D.hausdorff _ (O.sub_mem hga (O.pow_mem hlO p)) fun i => ?_
    refine ⟨(a₁ - l ^ p) / ϖ ^ i, ?_, by field_simp⟩
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.2
      ((_root_.map_ne_zero _).2 (pow_ne_zero _ hϖ0)))]
    obtain ⟨s, hs, hls⟩ := hl i
    have : a₁ - l ^ p = (a₁ - n i ^ p) - (l - n i) ^ p := by rw [sub_pow_char]; ring
    rw [this]
    refine Valuation.map_sub_le _ ((hn i).trans (hvle _ _ (Nat.le_mul_of_pos_left i
      hp.out.pos))) ?_
    rw [hls, mul_pow, ← pow_mul, map_mul]
    calc O.valuation (ϖ ^ (i * p)) * O.valuation (s ^ p) ≤ O.valuation (ϖ ^ (i * p)) * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 (O.pow_mem hs p)) _
      _ ≤ O.valuation (ϖ ^ i) := by
          rw [mul_one]; exact hvle _ _ (Nat.le_mul_of_pos_right i hp.out.pos)
  apply ha (l / g)
  rw [div_pow, ← sub_eq_zero.1 hzero, ha₁]
  field_simp

end Closed

end DartLean
