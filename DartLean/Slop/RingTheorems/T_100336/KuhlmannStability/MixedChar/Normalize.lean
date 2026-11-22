module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.Basic
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Basic

@[expose] public section

/-!
# The normal form of a `1`-unit modulo `p`-th powers

Kuhlmann 2010, proof of Proposition 4.13 (with Corollary 2.11), made terminating.  Given a
**lifted Frobenius-closed basis** `B ⊆ N` over `K` (`MixedData`, constructed in
`KuhlmannStability/MixedChar/Basis.lean` from Lemma 4.11), every `1`-unit `u` is, modulo `p`-th
powers,
equal to `1 + b` where `b` is *good* (`IsGoodM`):

* either `v b ≤ v(C) ^ p` (level `≥ p/(p-1) · v(p)`: the residually Artin–Schreier case), or
* `v b > v(C) ^ p` and a normalization `e ^ p b` (`e ∈ K`) is integral and residually not a
  `p`-th power (the residually purely inseparable case).

Here `C ^ (p - 1) = -p`.  The procedure (`exists_good`): write `u - 1 ≈ Σ c_b b` (density); while
the leading terms are all `p`-th powers `c_b b = (e_b w_b) ^ p`, divide by `(1 + Σ e_b w_b) ^ p`
(`valuation_step_le`).  *Stage 1* (levels `≤ ρ/2`): the error lies a fixed amount `δ` above the
current level, so the number of terms below a threshold drops (`phase1`).  *Stage 2* (levels
`> ρ/2`): the step is exactly `c w ^ p ↦ -p c^{1/p} w`, and a height function on `B` decreases
(`phase2`).  Constants are removed at once since `K` is algebraically closed
(`exists_constFree`).
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section EvM

variable {K N : Type*} [Field K] [Field N] [Algebra K N]

/-- The element `Σ d_b · b` of `N` (`d : B →₀ K`, `B ⊆ N`). -/
noncomputable def evM (B : Set N) (d : B →₀ K) : N :=
  d.sum fun b c => algebraMap K N c * (b : N)

theorem evM_add (B : Set N) (d₁ d₂ : B →₀ K) : evM B (d₁ + d₂) = evM B d₁ + evM B d₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

theorem evM_zero (B : Set N) : evM B (0 : B →₀ K) = 0 := Finsupp.sum_zero_index

theorem evM_single (B : Set N) (b : B) (c : K) :
    evM B (Finsupp.single b c) = algebraMap K N c * (b : N) :=
  Finsupp.sum_single_index (by simp)

theorem evM_neg (B : Set N) (d : B →₀ K) : evM B (-d) = -evM B d := by
  have h := evM_add B d (-d)
  rw [add_neg_cancel, evM_zero] at h
  linear_combination -h

theorem evM_sub (B : Set N) (d₁ d₂ : B →₀ K) : evM B (d₁ - d₂) = evM B d₁ - evM B d₂ := by
  rw [sub_eq_add_neg, evM_add, evM_neg, sub_eq_add_neg]

theorem evM_smul (B : Set N) (e : K) (d : B →₀ K) :
    evM B (e • d) = algebraMap K N e * evM B d := by
  unfold evM
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul, mul_assoc]

theorem evM_sum (B : Set N) {ι : Type*} (s : Finset ι) (d : ι → B →₀ K) :
    evM B (∑ i ∈ s, d i) = ∑ i ∈ s, evM B (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evM_add, ih]

theorem evM_eq_sum (B : Set N) (d : B →₀ K) :
    evM B d = ∑ b ∈ d.support, algebraMap K N (d b) * (b : N) := rfl

theorem evM_eq_sum_of_subset (B : Set N) (d : B →₀ K) {s : Finset B} (h : d.support ⊆ s) :
    evM B d = ∑ b ∈ s, algebraMap K N (d b) * (b : N) :=
  Finsupp.sum_of_support_subset d h _ (fun _ _ => by simp)

end EvM

/-- **Lifted Frobenius-closed basis** (Kuhlmann 2010, Lemma 4.11, residue-free): `B ⊆ O`
contains `1`, is closed under `p`-th powers, is residually independent over `K`, satisfies the
residue form of Lemma 4.8 b) (a normalized combination with a unit coefficient at a
non-`p`-th power is residually not a `p`-th power), its `K`-span is dense, and `p`-th roots in `B`
decrease a height. -/
structure MixedData (K : Type*) {N : Type*} [Field K] [Field N] [Algebra K N]
    (O : ValuationSubring N) (p : ℕ) (B : Set N) : Prop where
  mem : ∀ b ∈ B, b ∈ O
  one_mem : (1 : N) ∈ B
  pow_mem : ∀ b ∈ B, b ^ p ∈ B
  indep : ∀ (s : Finset B) (a : B → N),
    (∀ i ∈ s, a i ∈ (algebraMap K N).fieldRange ∧ O.valuation (a i) ≤ 1) →
      O.valuation (∑ i ∈ s, a i * (i : N)) < 1 → ∀ i ∈ s, O.valuation (a i) < 1
  notPow : ∀ d : B →₀ K, (∀ b, O.valuation (algebraMap K N (d b)) ≤ 1) →
    (∃ j ∈ d.support, O.valuation (algebraMap K N (d j)) = 1 ∧ ∀ c ∈ B, c ^ p ≠ (j : N)) →
      ∀ z ∈ O, ¬ O.valuation (z ^ p - evM B d) < 1
  dense : ∀ z ε : N, ε ≠ 0 → ∃ d : B →₀ K, O.valuation (z - evM B d) ≤ O.valuation ε
  height : ∃ h : N → ℕ, ∀ w ∈ B, w ≠ 1 → h w < h (w ^ p)

/-- The good forms of `b` in `1 + b` (`C ^ (p - 1) = -p`), see the module docstring. -/
def IsGoodM (K : Type*) {N : Type*} [Field K] [Field N] [Algebra K N] (O : ValuationSubring N)
    (p : ℕ) (C b : N) : Prop :=
  O.valuation b ≤ O.valuation C ^ p ∨ (O.valuation C ^ p < O.valuation b ∧
    ∃ e : K, algebraMap K N e ^ p * b ∈ O ∧
      ∀ z ∈ O, ¬ O.valuation (z ^ p - algebraMap K N e ^ p * b) < 1)

section Data

variable {K N : Type*} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N} {p : ℕ}
  {B : Set N} (hD : MixedData K O p B)
include hD

/-- `B` is a valuation basis over `K`: `v (d_b) ≤ v (Σ d_b b)`. -/
theorem MixedData.le_valuation_evM (d : B →₀ K) :
    ∀ b ∈ d.support, O.valuation (algebraMap K N (d b)) ≤ O.valuation (evM B d) :=
  valuation_le_valuation_sum O (algebraMap K N).fieldRange d.support (fun b : B => (b : N))
    (fun a ha hlt => hD.indep d.support a ha hlt) (fun b => algebraMap K N (d b))
    (fun b _ => ⟨d b, rfl⟩)

theorem MixedData.valuation_evM_le (d : B →₀ K) {γ : O.ValueGroup}
    (h : ∀ b ∈ d.support, O.valuation (algebraMap K N (d b)) ≤ γ) :
    O.valuation (evM B d) ≤ γ := by
  rw [evM_eq_sum]
  refine Valuation.map_sum_le _ fun b hb => ?_
  rw [map_mul]
  calc _ ≤ O.valuation (algebraMap K N (d b)) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (hD.mem _ b.property)) _
    _ ≤ γ := by rw [mul_one]; exact h b hb

theorem MixedData.valuation_evM_lt (d : B →₀ K) {γ : O.ValueGroup} (hγ : γ ≠ 0)
    (h : ∀ b ∈ d.support, O.valuation (algebraMap K N (d b)) < γ) :
    O.valuation (evM B d) < γ := by
  rw [evM_eq_sum]
  refine Valuation.map_sum_lt _ hγ fun b hb => ?_
  rw [map_mul]
  calc _ ≤ O.valuation (algebraMap K N (d b)) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (hD.mem _ b.property)) _
    _ < γ := by rw [mul_one]; exact h b hb

theorem MixedData.lv_le (d : B →₀ K) (b : B) :
    O.valuation (algebraMap K N (d b)) ≤ O.valuation (evM B d) := by
  by_cases hb : b ∈ d.support
  · exact hD.le_valuation_evM d b hb
  · rw [Finsupp.notMem_support_iff.1 hb, map_zero, map_zero]; exact zero_le

/-- The maximum of the coefficient values is attained. -/
theorem MixedData.exists_lv_eq (d : B →₀ K) (hd : O.valuation (evM B d) ≠ 0) :
    ∃ b ∈ d.support, O.valuation (algebraMap K N (d b)) = O.valuation (evM B d) := by
  by_contra hcon
  push Not at hcon
  exact absurd (hD.valuation_evM_lt d hd fun b hb =>
    lt_of_le_of_ne (hD.le_valuation_evM d b hb) (hcon b hb)) (lt_irrefl _)

end Data

section Loop

variable {K N : Type u} [Field K] [IsAlgClosed K] [Field N] [CharZero N] [Algebra K N]
  {O : ValuationSubring N} {p : ℕ} [hp : Fact p.Prime] [CharP (ResidueField O) p]
  {B : Set N} (hD : MixedData K O p B) (hO : IsRankOneComplete O) {C : N}
  (hC : C ^ (p - 1) = -(p : N))

omit [CharZero N] [CharP (ResidueField O) p] in
include hD in
/-- **Removing the constant term** (`1 + c` is a `p`-th power, `K` being algebraically
closed). -/
theorem exists_constFree {u w : N} {d : B →₀ K} (hw : w ≠ 0) (heq : u * w ^ p = 1 + evM B d)
    (hd : O.valuation (evM B d) < 1) :
    ∃ (w' : N) (d' : B →₀ K), w' ≠ 0 ∧ u * w' ^ p = 1 + evM B d' ∧ d' ⟨1, hD.one_mem⟩ = 0 ∧
      ∀ b, b ≠ ⟨1, hD.one_mem⟩ →
        O.valuation (algebraMap K N (d' b)) = O.valuation (algebraMap K N (d b)) := by
  classical
  set one : B := ⟨1, hD.one_mem⟩
  set c := d one
  have hcv : O.valuation (algebraMap K N c) < 1 := lt_of_le_of_lt (hD.lv_le d one) hd
  have h1c : O.valuation (1 + algebraMap K N c) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hcv), map_one]
  have h1c0 : (1 : K) + c ≠ 0 := by
    intro h
    rw [← map_one (algebraMap K N), ← map_add, h, map_zero, map_zero] at h1c
    exact zero_ne_one h1c
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (1 + c) hp.out.pos
  have he0 : e ≠ 0 := by rintro rfl; rw [zero_pow hp.out.ne_zero] at he; exact h1c0 he.symm
  set d' : B →₀ K := (1 + c)⁻¹ • d.erase one
  have hsplit : evM B d = evM B (d.erase one) + algebraMap K N c := by
    conv_lhs => rw [← Finsupp.erase_add_single one d]
    rw [evM_add, evM_single]
    simp [one, c]
  have hd' : evM B d' = (1 + algebraMap K N c)⁻¹ * (evM B d - algebraMap K N c) := by
    rw [evM_smul, hsplit, map_inv₀, map_add, map_one]; ring
  refine ⟨w / algebraMap K N e, d', div_ne_zero hw ((_root_.map_ne_zero _).2 he0), ?_, ?_, ?_⟩
  · have h1c0' : 1 + algebraMap K N c ≠ 0 := by
      intro h; rw [h, map_zero] at h1c; exact zero_ne_one h1c
    rw [div_pow, ← map_pow, he, map_add, map_one, hd', mul_div_assoc', heq]
    field_simp
    ring
  · simp [d']
  · intro b hb
    simp only [d', Finsupp.smul_apply, smul_eq_mul, Finsupp.erase_ne hb, map_mul, map_inv₀,
      map_add, map_one]
    rw [h1c, inv_one, one_mul]

omit [CharZero N] [CharP (ResidueField O) p] in
include hD in
/-- Either `evM B d` is good, or all its leading terms are `p`-th powers in `B`. -/
theorem good_or_bad (d : B →₀ K) (hgC : O.valuation C ^ p < O.valuation (evM B d)) :
    IsGoodM K O p C (evM B d) ∨ ∀ b ∈ d.support,
      O.valuation (algebraMap K N (d b)) = O.valuation (evM B d) → ∃ w ∈ B, w ^ p = (b : N) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hng, j, hj, hjv, hjw⟩ := hcon
  apply hng
  right
  refine ⟨hgC, ?_⟩
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.1 hj
  have hvj : O.valuation (algebraMap K N (d j)) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hdj)
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (d j)⁻¹ hp.out.pos
  have he0 : e ≠ 0 := by
    rintro rfl; rw [zero_pow hp.out.ne_zero, eq_comm, inv_eq_zero] at he; exact hdj he
  refine ⟨e, ?_, ?_⟩
  · rw [← O.valuation_le_one_iff, map_mul, ← map_pow, he, map_inv₀, map_inv₀, ← hjv,
      inv_mul_cancel₀ hvj]
  · have hA : algebraMap K N e ^ p * evM B d = evM B (e ^ p • d) := by
      rw [evM_smul, map_pow]
    rw [hA]
    refine hD.notPow _ (fun b => ?_) ⟨j, ?_, ?_, hjw⟩
    · rw [Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, he, map_inv₀, map_inv₀, hjv,
        inv_mul_le_one₀ (pos_iff_ne_zero.2 (hjv ▸ hvj))]
      exact hD.lv_le d b
    · rw [Finsupp.support_smul_eq (pow_ne_zero _ he0)]; exact hj
    · rw [Finsupp.smul_apply, smul_eq_mul, he, inv_mul_cancel₀ hdj, map_one, map_one]

omit [CharZero N] [CharP (ResidueField O) p] in
include hD in
/-- **The replacement step** (leading terms all `p`-th powers `d_b b = (e_b w_b) ^ p`). -/
theorem exists_step (d : B →₀ K) (hg0 : O.valuation (evM B d) ≠ 0)
    (hg1 : O.valuation (evM B d) < 1)
    (hbad : ∀ b ∈ d.support,
      O.valuation (algebraMap K N (d b)) = O.valuation (evM B d) → ∃ w ∈ B, w ^ p = (b : N)) :
    ∃ (e : B → K) (wb : B → B) (m : O.ValueGroup),
      m ^ p = O.valuation (evM B d) ∧ m < 1 ∧
      (∀ b ∈ d.support, O.valuation (algebraMap K N (d b)) = O.valuation (evM B d) →
        e b ^ p = d b ∧ (wb b : N) ^ p = b ∧ O.valuation (algebraMap K N (e b)) = m) ∧
      let J := d.support.filter fun b => O.valuation (algebraMap K N (d b)) = O.valuation (evM B d)
      let σ := ∑ b ∈ J, algebraMap K N (e b) * (wb b : N)
      let R := evM B (d.filter fun b => ¬ O.valuation (algebraMap K N (d b)) = O.valuation (evM B d))
      (1 + σ) ^ p ≠ 0 ∧ O.valuation σ ≤ m ∧
        O.valuation ((1 + evM B d) / (1 + σ) ^ p - 1 - R + p * σ) ≤
          max (O.valuation (p : N) * m ^ 2) (O.valuation (evM B d) * O.valuation (evM B d)) := by
  classical
  set g := O.valuation (evM B d) with hgdef
  set P : B → Prop := fun b => O.valuation (algebraMap K N (d b)) = g
  -- choices of `p`-th roots
  have hroot : ∀ b : B, ∃ e : K, e ^ p = d b := fun b =>
    IsAlgClosed.exists_pow_nat_eq (d b) hp.out.pos
  choose e he using hroot
  have hw : ∀ b : B, ∃ w : B, b ∈ d.support → P b → (w : N) ^ p = b := by
    intro b
    by_cases h : b ∈ d.support ∧ P b
    · obtain ⟨w, hwB, hw⟩ := hbad b h.1 h.2
      exact ⟨⟨w, hwB⟩, fun _ _ => hw⟩
    · exact ⟨b, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose wb hwb using hw
  obtain ⟨j, hj, hjv⟩ := hD.exists_lv_eq d hg0
  set m := O.valuation (algebraMap K N (e j)) with hm
  have hmp : m ^ p = g := by rw [hm, ← map_pow, ← map_pow, he, hjv]
  have hm1 : m < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := p) h
    rw [hmp] at this
    exact absurd this (not_le.2 hg1)
  have hev : ∀ b, P b → O.valuation (algebraMap K N (e b)) = m := by
    intro b hb
    have h1 : O.valuation (algebraMap K N (e b)) ^ p = m ^ p := by
      rw [← map_pow, ← map_pow, he, hb, hmp]
    exact le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 h1.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 h1.ge)
  refine ⟨e, wb, m, hmp, hm1, fun b hb hPb => ⟨he b, hwb b hb hPb, hev b hPb⟩, ?_⟩
  intro J σ R
  have hσ : O.valuation σ ≤ m := by
    refine Valuation.map_sum_le _ fun b hb => ?_
    obtain ⟨-, hPb⟩ := Finset.mem_filter.1 hb
    rw [map_mul, hev b hPb]
    calc m * O.valuation (wb b : N) ≤ m * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 (hD.mem _ (wb b).property)) _
      _ = m := mul_one m
  set L := evM B (d.filter P) with hL
  have hLR : evM B d = L + R := by
    rw [hL, ← evM_add, Finsupp.filter_add_filter_not]
  have hLsum : L = ∑ b ∈ J, (algebraMap K N (e b) * (wb b : N)) ^ p := by
    rw [hL, evM_eq_sum_of_subset B _ (s := J) (by rw [Finsupp.support_filter])]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbs, hPb⟩ := Finset.mem_filter.1 hb
    rw [Finsupp.filter_apply_pos P d hPb, mul_pow, ← map_pow, he, hwb b hbs hPb]
  have hL' : O.valuation (σ ^ p - L) ≤ O.valuation (p : N) * m ^ p := by
    rw [hLsum]
    refine valuation_sum_pow_sub_le p J _ fun b hb => ?_
    obtain ⟨-, hPb⟩ := Finset.mem_filter.1 hb
    rw [map_mul, hev b hPb]
    calc m * O.valuation (wb b : N) ≤ m * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 (hD.mem _ (wb b).property)) _
      _ = m := mul_one m
  have hR : O.valuation R ≤ m ^ p := by
    rw [hmp]
    refine hD.valuation_evM_le _ fun b hb => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hb
    rw [Finsupp.filter_apply_pos (fun b => ¬ P b) d hb.2]
    exact hD.lv_le d b
  obtain ⟨hS0, hbound⟩ := valuation_step_le p hm1 hσ hL' hR
  refine ⟨hS0, hσ, ?_⟩
  rw [hLR, ← add_assoc]
  rw [hmp] at hbound
  exact hbound

include hD hO hC

/-- **Stage 2** (all levels above `ρ/2`): the exact replacement `c w ^ p ↦ -p c^{1/p} w`
terminates since the height of the basis elements drops. -/
theorem phase2 {u : N} (h : N → ℕ) (hh : ∀ w ∈ B, w ≠ 1 → h w < h (w ^ p)) :
    ∀ (n : ℕ) (w : N) (d : B →₀ K), ∑ b ∈ d.support, h b = n → w ≠ 0 →
      u * w ^ p = 1 + evM B d → d ⟨1, hD.one_mem⟩ = 0 →
      O.valuation (evM B d) * O.valuation (evM B d) < O.valuation C ^ p →
      ∃ w b : N, w ≠ 0 ∧ u * w ^ p = 1 + b ∧ IsGoodM K O p C b := by
  classical
  have hp1 := hp.out.one_lt
  have hCv := valuation_C_lt_one (O := O) hC
  set ρ := O.valuation C ^ p
  have hρ1 : ρ < 1 := pow_lt_one₀ zero_le hCv hp.out.ne_zero
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w d hn hw heq hd1 hsq
  set g := O.valuation (evM B d) with hg
  by_cases hgρ : g ≤ ρ
  · exact ⟨w, evM B d, hw, heq, Or.inl hgρ⟩
  push Not at hgρ
  have hg0 : g ≠ 0 := (lt_of_le_of_lt zero_le hgρ).ne'
  have hg1 : g < 1 := by
    by_contra hcon; push Not at hcon
    exact absurd (lt_of_le_of_lt (one_le_mul hcon hcon) hsq) (not_lt.2 hρ1.le)
  rcases good_or_bad hD d hgρ with hgood | hbad
  · exact ⟨w, evM B d, hw, heq, hgood⟩
  obtain ⟨e, wb, m, hmp, hm1, hJ, hS0, hσm, hbound⟩ := exists_step hD d hg0 hg1 hbad
  rw [← hg] at hmp hJ hbound
  set P : B → Prop := fun b => O.valuation (algebraMap K N (d b)) = g
  set J := d.support.filter P with hJdef
  set σ := ∑ b ∈ J, algebraMap K N (e b) * (wb b : N) with hσdef
  set R := evM B (d.filter fun b => ¬ P b) with hRdef
  set vp := O.valuation (p : N)
  -- `v(C) < m`, hence `v(p) m < g`
  have hCm : O.valuation C < m := by
    by_contra hcon; push Not at hcon
    have := pow_le_pow_left₀ zero_le hcon p
    rw [hmp] at this
    exact absurd this (not_le.2 hgρ)
  have hvpC : vp = O.valuation C ^ (p - 1) := by rw [← map_pow, hC, Valuation.map_neg]
  have hpm : vp * m < g := by
    rw [hvpC, ← hmp]
    calc O.valuation C ^ (p - 1) * m < m ^ (p - 1) * m :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hCm zero_le (by omega))
            (lt_of_le_of_lt zero_le hCm)
      _ = m ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp1.le]
  -- the error is `< ρ`
  have hm2 : m ^ 2 < O.valuation C := by
    by_contra hcon; push Not at hcon
    have : O.valuation C ^ p ≤ (m ^ 2) ^ p := pow_le_pow_left₀ zero_le hcon p
    rw [← pow_mul, mul_comm, pow_mul, hmp, sq] at this
    exact absurd hsq (not_lt.2 this)
  have herr : max (vp * m ^ 2) (g * g) < ρ := by
    refine max_lt ?_ hsq
    have hvp0 : vp ≠ 0 := (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
    calc vp * m ^ 2 < vp * O.valuation C := mul_lt_mul_of_pos_left hm2 (pos_iff_ne_zero.2 hvp0)
      _ = ρ := by rw [hvpC, ← pow_succ, Nat.sub_add_cancel hp1.le]
  -- the new coefficients
  set d' : B →₀ K := d.filter (fun b => ¬ P b) -
    ∑ b ∈ J, Finsupp.single (wb b) ((p : K) * e b) with hd'
  have hevd' : evM B d' = R - p * σ := by
    rw [hd', evM_sub, evM_sum, hσdef, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evM_single, map_mul, map_natCast]; ring
  set Y := (1 + evM B d) / (1 + σ) ^ p - 1 - R + p * σ with hY
  have hYv : O.valuation Y < ρ := lt_of_le_of_lt hbound herr
  -- values of `d'`
  have hRv : O.valuation R < g := by
    refine hD.valuation_evM_lt _ hg0 fun b hb => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hb
    rw [Finsupp.filter_apply_pos (fun b => ¬ P b) d hb.2]
    exact lt_of_le_of_ne (hD.le_valuation_evM d b hb.1) hb.2
  have hpσ : O.valuation (p * σ) < g := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right hσm _) hpm
  have hd'v : O.valuation (evM B d') < g := by
    rw [hevd']; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hRv hpσ)
  -- the new equation
  have hu₂ : O.valuation (1 + evM B d' + Y) = 1 := by
    rw [add_assoc, Valuation.map_add_eq_of_lt_left _ ?_, map_one]
    rw [map_one]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_trans hd'v hg1)
      (lt_trans hYv hρ1))
  obtain ⟨t, ht⟩ := exists_eq_mul_pow hO hC hu₂
    (by rw [show 1 + evM B d' - (1 + evM B d' + Y) = -Y by ring, Valuation.map_neg]; exact hYv)
  have hu₁ : 1 + evM B d' ≠ 0 := by
    intro h0
    have : O.valuation (1 + evM B d') = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact lt_trans hd'v hg1), map_one]
    rw [h0, map_zero] at this; exact zero_ne_one this
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hp.out.ne_zero, mul_zero] at ht; exact hu₁ ht
  have heq' : u * (w * t / (1 + σ)) ^ p = 1 + evM B d' := by
    have h2 : 1 + evM B d' + Y = (1 + evM B d) / (1 + σ) ^ p := by
      rw [hY, hevd']; ring
    rw [ht, h2, ← heq, div_pow, mul_pow]
    field_simp
  -- the measure drops
  have hone : ∀ b ∈ J, wb b ≠ ⟨1, hD.one_mem⟩ := by
    intro b hb hb1
    obtain ⟨hbs, hPb⟩ := Finset.mem_filter.1 hb
    have h1 := (hJ b hbs hPb).2.1
    rw [hb1] at h1
    simp only [one_pow] at h1
    have : b = ⟨1, hD.one_mem⟩ := Subtype.ext h1.symm
    rw [this] at hbs
    exact Finsupp.mem_support_iff.1 hbs hd1
  have hsupp : d'.support ⊆ d.support.filter (fun b => ¬ P b) ∪ J.image wb := by
    intro b hb
    rw [Finset.mem_union]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply Finsupp.mem_support_iff.1 hb
    rw [hd', Finsupp.sub_apply, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_zero fun c hc => Finsupp.single_eq_of_ne (fun h => h2 (by
      rw [Finset.mem_image]; exact ⟨c, hc, h.symm⟩))]
    rw [sub_zero]
    by_contra h3
    exact h1 (by rw [← Finsupp.support_filter]; exact Finsupp.mem_support_iff.2 h3)
  have hlt : ∑ b ∈ d'.support, h b < n := by
    rw [← hn]
    calc ∑ b ∈ d'.support, h b ≤ ∑ b ∈ d.support.filter (fun b => ¬ P b) ∪ J.image wb, h b :=
          Finset.sum_le_sum_of_subset hsupp
      _ ≤ ∑ b ∈ d.support.filter (fun b => ¬ P b), h b + ∑ b ∈ J.image wb, h b :=
          by rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
      _ ≤ ∑ b ∈ d.support.filter (fun b => ¬ P b), h b + ∑ b ∈ J, h (wb b) :=
          Nat.add_le_add_left (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) _
      _ < ∑ b ∈ d.support.filter (fun b => ¬ P b), h b + ∑ b ∈ J, h b := by
          obtain ⟨j, hj, hjv⟩ := hD.exists_lv_eq d hg0
          refine Nat.add_lt_add_left (Finset.sum_lt_sum_of_nonempty
            ⟨j, Finset.mem_filter.2 ⟨hj, hjv⟩⟩ fun b hb => ?_) _
          · obtain ⟨hbs, hPb⟩ := Finset.mem_filter.1 hb
            have hb1 : (wb b : N) ≠ 1 := fun h1 => hone b hb (Subtype.ext h1)
            have := hh (wb b) (wb b).property hb1
            rwa [(hJ b hbs hPb).2.1] at this
      _ = ∑ b ∈ d.support, h b := by
          rw [add_comm, hJdef]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  refine ih _ hlt _ d' rfl (div_ne_zero (mul_ne_zero hw ht0) (by
    intro h0; rw [h0, zero_pow hp.out.ne_zero] at hS0; exact hS0 rfl)) heq' ?_ ?_
  · rw [hd', Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun c hc => Finsupp.single_eq_of_ne (hone c hc).symm]
    by_cases h1 : P ⟨1, hD.one_mem⟩
    · rw [Finsupp.filter_apply_neg (fun b => ¬ P b) d (not_not.2 h1)]; simp
    · rw [Finsupp.filter_apply_pos (fun b => ¬ P b) d h1, hd1]; simp
  · exact lt_of_le_of_lt (mul_le_mul' hd'v.le hd'v.le) hsq

/-- **Stage 1** (levels `≤ ρ/2`): with `δ` controlling the error, the number of coefficients of
value `> μ δ` drops at each step, until the value is `≤ μ δ`, in the phase-2 region, or good. -/
theorem phase1 {u : N} {g₀ δ μ : O.ValueGroup} (hδ1 : δ < 1) (hδp : O.valuation (p : N) ≤ δ * δ)
    (hg₀δ : g₀ ≤ δ) :
    ∀ (n : ℕ) (w : N) (d : B →₀ K),
      (d.support.filter fun b => μ * δ < O.valuation (algebraMap K N (d b))).card = n →
      w ≠ 0 → u * w ^ p = 1 + evM B d → d ⟨1, hD.one_mem⟩ = 0 →
      O.valuation (evM B d) ≤ μ → O.valuation (evM B d) ≤ g₀ →
      ∃ (w' : N) (d' : B →₀ K), w' ≠ 0 ∧ u * w' ^ p = 1 + evM B d' ∧ d' ⟨1, hD.one_mem⟩ = 0 ∧
        O.valuation (evM B d') ≤ g₀ ∧ (IsGoodM K O p C (evM B d') ∨
          O.valuation (evM B d') * O.valuation (evM B d') < O.valuation C ^ p ∨
          O.valuation (evM B d') ≤ μ * δ) := by
  classical
  have hp1 := hp.out.one_lt
  have hCv := valuation_C_lt_one (O := O) hC
  set ρ := O.valuation C ^ p
  have hρ1 : ρ < 1 := pow_lt_one₀ zero_le hCv hp.out.ne_zero
  set vp := O.valuation (p : N)
  have hvp0 : vp ≠ 0 := (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hvpC : vp = O.valuation C ^ (p - 1) := by rw [← map_pow, hC, Valuation.map_neg]
  have hC0 : C ≠ 0 := by
    rintro rfl; rw [map_zero, zero_pow (by omega)] at hvpC; exact hvp0 hvpC
  have hvpδ : vp ≤ δ := hδp.trans (by simpa using mul_le_mul_right hδ1.le δ)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w d hn hw heq hd1 hgμ hgg₀
  set g := O.valuation (evM B d) with hg
  -- the exits
  by_cases hgρ : g ≤ ρ
  · exact ⟨w, d, hw, heq, hd1, hgg₀, Or.inl (Or.inl hgρ)⟩
  push Not at hgρ
  by_cases hsq : g * g < ρ
  · exact ⟨w, d, hw, heq, hd1, hgg₀, Or.inr (Or.inl hsq)⟩
  push Not at hsq
  by_cases hgμδ : g ≤ μ * δ
  · exact ⟨w, d, hw, heq, hd1, hgg₀, Or.inr (Or.inr hgμδ)⟩
  push Not at hgμδ
  have hg0 : g ≠ 0 := (lt_of_le_of_lt zero_le hgρ).ne'
  have hg1 : g < 1 := lt_of_le_of_lt hgg₀ (lt_of_le_of_lt hg₀δ hδ1)
  rcases good_or_bad hD d hgρ with hgood | hbad
  · exact ⟨w, d, hw, heq, hd1, hgg₀, Or.inl hgood⟩
  obtain ⟨e, wb, m, hmp, hm1, hJ, hS0, hσm, hbound⟩ := exists_step hD d hg0 hg1 hbad
  rw [← hg] at hmp hJ hbound
  set P : B → Prop := fun b => O.valuation (algebraMap K N (d b)) = g
  set J := d.support.filter P with hJdef
  set σ := ∑ b ∈ J, algebraMap K N (e b) * (wb b : N) with hσdef
  set R := evM B (d.filter fun b => ¬ P b) with hRdef
  -- the error term `X` lies `δ` above `g`
  set X := (1 + evM B d) / (1 + σ) ^ p - 1 - R with hXdef
  have hpm : vp * m ≤ g * δ := by
    -- from `g * g ≥ ρ`: `(m ^ (p-1)) ^ 2 ≥ v(p)`
    have hm2 : O.valuation C ≤ m ^ 2 := by
      by_contra hcon; push Not at hcon
      have : (m ^ 2) ^ p < O.valuation C ^ p := pow_lt_pow_left₀ hcon zero_le hp.out.ne_zero
      rw [← pow_mul, mul_comm, pow_mul, hmp, sq] at this
      exact absurd hsq (not_le.2 this)
    have hmp1 : vp ≤ m ^ (p - 1) * m ^ (p - 1) := by
      rw [hvpC, ← mul_pow, ← sq]
      exact pow_le_pow_left₀ zero_le hm2 _
    have : vp ≤ δ * m ^ (p - 1) := by
      rcases le_total δ (m ^ (p - 1)) with h | h
      · exact hδp.trans (mul_le_mul_right h δ)
      · exact hmp1.trans (mul_le_mul_left h _)
    calc vp * m ≤ δ * m ^ (p - 1) * m := mul_le_mul_left this m
      _ = g * δ := by rw [← hmp, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp1.le, mul_comm]
  have hXv : O.valuation X ≤ g * δ := by
    have hX : X = ((1 + evM B d) / (1 + σ) ^ p - 1 - R + p * σ) - p * σ := by ring
    rw [hX]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (hbound.trans (max_le ?_ ?_)) ?_)
    · refine le_trans (mul_le_mul_right ?_ vp) hpm
      simpa [sq] using mul_le_mul_left hm1.le m
    · exact mul_le_mul_right (hgg₀.trans hg₀δ) g
    · rw [map_mul]; exact le_trans (mul_le_mul_right hσm _) hpm
  -- approximate `X` to precision `< ρ`
  have hε0 : C ^ p * (p : N) ≠ 0 := mul_ne_zero (pow_ne_zero _ hC0) (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hεv : O.valuation (C ^ p * (p : N)) < ρ := by
    rw [map_mul, map_pow]
    calc ρ * vp < ρ * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt hvpδ hδ1) (pos_iff_ne_zero.2 (pow_ne_zero _ ((_root_.map_ne_zero _).2 hC0)))
      _ = ρ := mul_one ρ
  have hεg : O.valuation (C ^ p * (p : N)) ≤ g * δ := by
    rw [map_mul, map_pow]
    exact mul_le_mul' hgρ.le hvpδ
  obtain ⟨dX, hdX⟩ := hD.dense X _ hε0
  have hdXv : O.valuation (evM B dX) ≤ g * δ := by
    have : evM B dX = X - (X - evM B dX) := by ring
    rw [this]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hXv (hdX.trans hεg))
  set d₁ : B →₀ K := d.filter (fun b => ¬ P b) + dX with hd₁
  have hevd₁ : evM B d₁ = R + evM B dX := by rw [hd₁, evM_add]
  -- values of `d₁`
  have hlv₁ : ∀ b, O.valuation (algebraMap K N (d₁ b)) ≤ g := by
    intro b
    rw [hd₁, Finsupp.add_apply, map_add]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · by_cases hb : P b
      · rw [Finsupp.filter_apply_neg (fun b => ¬ P b) d (not_not.2 hb), map_zero, map_zero]
        exact zero_le
      · rw [Finsupp.filter_apply_pos (fun b => ¬ P b) d hb]; exact hD.lv_le d b
    · exact (hD.lv_le dX b).trans (hdXv.trans (by simpa using mul_le_mul_right hδ1.le g))
  have hevd₁v : O.valuation (evM B d₁) ≤ g := hD.valuation_evM_le _ fun b _ => hlv₁ b
  -- the new equation
  have hu₂ : O.valuation (1 + R + X) = 1 := by
    have : 1 + R + X = (1 + evM B d) / (1 + σ) ^ p := by rw [hXdef]; ring
    rw [this, map_div₀]
    have h1 : O.valuation (1 + evM B d) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hg1), map_one]
    have h2 : O.valuation ((1 + σ) ^ p) = 1 := by
      rw [map_pow, Valuation.map_add_eq_of_lt_left _ (by
        rw [map_one]; exact lt_of_le_of_lt hσm hm1), map_one, one_pow]
    rw [h1, h2, div_one]
  obtain ⟨t, ht⟩ := exists_eq_mul_pow hO hC hu₂ (u₁ := 1 + evM B d₁) (by
    rw [hevd₁, show 1 + (R + evM B dX) - (1 + R + X) = -(X - evM B dX) by ring,
      Valuation.map_neg]
    exact lt_of_le_of_lt hdX hεv)
  have hu₁ : 1 + evM B d₁ ≠ 0 := by
    intro h0
    have : O.valuation (1 + evM B d₁) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact lt_of_le_of_lt hevd₁v hg1),
        map_one]
    rw [h0, map_zero] at this; exact zero_ne_one this
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hp.out.ne_zero, mul_zero] at ht; exact hu₁ ht
  have hσ0 : 1 + σ ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.out.ne_zero] at hS0; exact hS0 rfl
  have heq₁ : u * (w * t / (1 + σ)) ^ p = 1 + evM B d₁ := by
    have h2 : 1 + R + X = (1 + evM B d) / (1 + σ) ^ p := by rw [hXdef]; ring
    rw [ht, h2, ← heq, div_pow, mul_pow]
    field_simp
  obtain ⟨w', d', hw', heq', hd'1, hd'v⟩ := exists_constFree hD
    (div_ne_zero (mul_ne_zero hw ht0) hσ0) heq₁ (lt_of_le_of_lt hevd₁v hg1)
  have hlv' : ∀ b, O.valuation (algebraMap K N (d' b)) ≤ g := by
    intro b
    by_cases hb : b = ⟨1, hD.one_mem⟩
    · rw [hb, hd'1, map_zero, map_zero]; exact zero_le
    · rw [hd'v b hb]; exact hlv₁ b
  have hevd'v : O.valuation (evM B d') ≤ g := hD.valuation_evM_le _ fun b _ => hlv' b
  -- the count drops
  have hsub : d'.support.filter (fun b => μ * δ < O.valuation (algebraMap K N (d' b))) ⊆
      (d.support.filter fun b => μ * δ < O.valuation (algebraMap K N (d b))).filter
        (fun b => ¬ P b) := by
    intro b hb
    obtain ⟨-, hbv⟩ := Finset.mem_filter.1 hb
    have hb1 : b ≠ ⟨1, hD.one_mem⟩ := by
      rintro rfl; rw [hd'1, map_zero, map_zero] at hbv; exact absurd hbv (not_lt.2 zero_le)
    rw [hd'v b hb1] at hbv
    have hXb : O.valuation (algebraMap K N (dX b)) ≤ μ * δ :=
      (hD.lv_le dX b).trans (hdXv.trans (mul_le_mul_left hgμ δ))
    have hPb : ¬ P b := by
      intro hPb
      rw [hd₁, Finsupp.add_apply, Finsupp.filter_apply_neg (fun b => ¬ P b) d (not_not.2 hPb),
        zero_add] at hbv
      exact absurd hXb (not_le.2 hbv)
    rw [hd₁, Finsupp.add_apply, Finsupp.filter_apply_pos (fun b => ¬ P b) d hPb, map_add] at hbv
    have hdb : μ * δ < O.valuation (algebraMap K N (d b)) := by
      by_contra hcon; push Not at hcon
      exact absurd (le_trans (Valuation.map_add _ _ _) (max_le hcon hXb)) (not_le.2 hbv)
    have hbs : b ∈ d.support := by
      rw [Finsupp.mem_support_iff]; intro h0
      rw [h0, map_zero, map_zero] at hdb; exact absurd hdb (not_lt.2 zero_le)
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hbs, hdb⟩, hPb⟩
  have hcard : (d'.support.filter fun b => μ * δ < O.valuation (algebraMap K N (d' b))).card < n := by
    rw [← hn]
    refine lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_lt_card ?_)
    obtain ⟨j, hj, hjv⟩ := hD.exists_lv_eq d hg0
    exact Finset.filter_ssubset.2 ⟨j, Finset.mem_filter.2 ⟨hj, by rw [hjv]; exact hgμδ⟩,
      not_not.2 hjv⟩
  exact ih _ hcard w' d' rfl hw' heq' hd'1 (hevd'v.trans hgμ) (hevd'v.trans hgg₀)

/-- **Normal form of a `1`-unit modulo `p`-th powers** (Kuhlmann 2010, Proposition 4.13; with
`K` algebraically closed the constants are `p`-th powers and the defect branch disappears). -/
theorem exists_good {u : N} (hu : O.valuation (u - 1) < 1) :
    ∃ w b : N, w ≠ 0 ∧ u * w ^ p = 1 + b ∧ IsGoodM K O p C b := by
  classical
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  have hp1 := hp.out.one_lt
  have hCv := valuation_C_lt_one (O := O) hC
  set ρ := O.valuation C ^ p with hρ
  have hρ1 : ρ < 1 := pow_lt_one₀ zero_le hCv hp.out.ne_zero
  have hp0 : (p : N) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  set vp := O.valuation (p : N)
  have hvp0 : vp ≠ 0 := (_root_.map_ne_zero _).2 hp0
  have hvpC : vp = O.valuation C ^ (p - 1) := by rw [← map_pow, hC, Valuation.map_neg]
  have hC0 : C ≠ 0 := by
    rintro rfl; rw [map_zero, zero_pow (by omega)] at hvpC; exact hvp0 hvpC
  have hvp1 : vp < 1 := by rw [hvpC]; exact pow_lt_one₀ zero_le hCv (by omega)
  have hε0 : C ^ p * (p : N) ≠ 0 := mul_ne_zero (pow_ne_zero _ hC0) hp0
  have hεv : O.valuation (C ^ p * (p : N)) < ρ := by
    rw [map_mul, map_pow]
    calc ρ * vp < ρ * 1 := mul_lt_mul_of_pos_left hvp1
          (pos_iff_ne_zero.2 (pow_ne_zero _ ((_root_.map_ne_zero _).2 hC0)))
      _ = ρ := mul_one ρ
  -- the first approximation
  have hu1 : O.valuation u = 1 := by
    have : u = 1 + (u - 1) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hu), map_one]
  obtain ⟨d₀, hd₀⟩ := hD.dense (u - 1) _ hε0
  obtain ⟨t, ht⟩ := exists_eq_mul_pow hO hC hu1 (u₁ := 1 + evM B d₀) (by
    rw [show 1 + evM B d₀ - u = -(u - 1 - evM B d₀) by ring, Valuation.map_neg]
    exact lt_of_le_of_lt hd₀ hεv)
  have hd₀v : O.valuation (evM B d₀) < 1 := by
    have : evM B d₀ = (u - 1) - (u - 1 - evM B d₀) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt hu (lt_of_le_of_lt hd₀ (lt_trans hεv hρ1)))
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero, mul_zero] at ht
    have : O.valuation (1 + evM B d₀) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hd₀v), map_one]
    rw [ht, map_zero] at this; exact zero_ne_one this
  obtain ⟨w₀, d₁, hw₀, heq₀, hd₁1, hd₁v⟩ := exists_constFree hD ht0 ht.symm hd₀v
  set g₀ := O.valuation (evM B d₁) with hg₀def
  have hg₀ : g₀ < 1 := by
    refine lt_of_le_of_lt (hD.valuation_evM_le _ (γ := O.valuation (evM B d₀)) fun b _ => ?_) hd₀v
    by_cases hb : b = ⟨1, hD.one_mem⟩
    · rw [hb, hd₁1, map_zero, map_zero]; exact zero_le
    · rw [hd₁v b hb]; exact hD.lv_le d₀ b
  -- the constant `δ`
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : K) two_pos
  set s' := algebraMap K N s
  have hs' : O.valuation s' * O.valuation s' = vp := by
    rw [← map_mul, ← sq, ← map_pow, hs, map_natCast]
  have hs'1 : O.valuation s' < 1 := by
    by_contra hcon; push Not at hcon
    exact absurd (hs' ▸ one_le_mul hcon hcon) (not_le.2 hvp1)
  set δ := max (O.valuation s') g₀ with hδ
  have hδ1 : δ < 1 := max_lt hs'1 hg₀
  have hδp : vp ≤ δ * δ := hs' ▸ mul_le_mul' (le_max_left _ _) (le_max_left _ _)
  have hg₀δ : g₀ ≤ δ := le_max_right _ _
  -- iterate stage 1
  have hiter : ∀ k : ℕ, ∃ (w : N) (d : B →₀ K), w ≠ 0 ∧ u * w ^ p = 1 + evM B d ∧
      d ⟨1, hD.one_mem⟩ = 0 ∧ O.valuation (evM B d) ≤ g₀ ∧ (IsGoodM K O p C (evM B d) ∨
        O.valuation (evM B d) * O.valuation (evM B d) < ρ ∨ O.valuation (evM B d) ≤ g₀ * δ ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨w₀, d₁, hw₀, heq₀, hd₁1, le_rfl, Or.inr (Or.inr (by simp [g₀]))⟩
    | succ k ih =>
      obtain ⟨w, d, hw, heq, hd1, hdg₀, hcase⟩ := ih
      rcases hcase with hgood | hsq | hle
      · exact ⟨w, d, hw, heq, hd1, hdg₀, Or.inl hgood⟩
      · exact ⟨w, d, hw, heq, hd1, hdg₀, Or.inr (Or.inl hsq)⟩
      · obtain ⟨w', d', hw', heq', hd'1, hd'g₀, hcase'⟩ :=
          phase1 hD hO hC (μ := g₀ * δ ^ k) hδ1 hδp hg₀δ _ w d rfl hw heq hd1 hle hdg₀
        refine ⟨w', d', hw', heq', hd'1, hd'g₀, ?_⟩
        rwa [pow_succ, ← mul_assoc]
  -- choose `k` with `(g₀ δ ^ k) ^ 2 < ρ`
  obtain ⟨tδ, htδ⟩ : ∃ tδ : N, O.valuation tδ = δ := by
    rcases le_total (O.valuation s') g₀ with h | h
    · exact ⟨evM B d₁, by rw [hδ, max_eq_right h]⟩
    · exact ⟨s', by rw [hδ, max_eq_left h]⟩
  obtain ⟨M, hM⟩ := D.exists_pow_le (htδ ▸ hδ1) hε0
  rw [htδ] at hM
  obtain ⟨h, hh⟩ := hD.height
  obtain ⟨w, d, hw, heq, hd1, hdg₀, hcase⟩ := hiter M
  rcases hcase with hgood | hsq | hle
  · exact ⟨w, _, hw, heq, hgood⟩
  · exact phase2 hD hO hC h hh _ w d rfl hw heq hd1 hsq
  · refine phase2 hD hO hC h hh _ w d rfl hw heq hd1 ?_
    have h1 : O.valuation (evM B d) ≤ δ ^ M :=
      hle.trans (by simpa using mul_le_mul_left (hg₀.le) (δ ^ M))
    have h2 : O.valuation (evM B d) ≤ 1 := hdg₀.trans hg₀.le
    calc O.valuation (evM B d) * O.valuation (evM B d) ≤ O.valuation (evM B d) * 1 :=
          mul_le_mul_right h2 _
      _ = O.valuation (evM B d) := mul_one _
      _ < ρ := lt_of_le_of_lt (h1.trans hM) hεv

end Loop

end DartLean
