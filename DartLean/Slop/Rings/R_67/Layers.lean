module

public import DartLean.Slop.Rings.R_67.Def
public import DartLean.Slop.Rings.R_67.BergmanRankOne

@[expose] public section

namespace DartLean

/-! # The Loewy layers `0 < M_fin(I_B) < T < R` of `RING_000067`

`R = κ(F) + T ⊆ M_ω(B)`, `B = R_70F = S(F, F)`, `T` the matrices with finitely many nonzero
entries.  With `I_B = ker (ψ : B ↠ F((X)))` (finitely many nonzero rows):

* layer `1`: `S₀ = M_fin(I_B)` is spanned (as a left and as a right ideal) by the single-entry
  matrices `ρ E_{ij}` with `ρ` a rank-one generator of `B` (`R_67.IsGen`), and each generates a
  minimal left and a minimal right ideal of `R`;
* layer `2`: `T` is spanned by the diagonal units `E_{ii}`, and modulo `S₀` each `R E_{ii}`,
  `E_{ii} R` is minimal (its corner is `B / I_B = F((X))`, a field);
* layer `3`: `R / T = F`, a field.

These are the hypotheses of `SocleDiv.p148_left_of_layers` / `p177_left_of_layers`, on both sides
(the right side is the same data read in `R_67ᵐᵒᵖ`). -/

universe u

namespace R_67.L

open SterS R_67

variable {prm : R_67.Param.{u}}

/-! ### Single-entry matrices -/

theorem entry_muAt_mul (c : R_70F prm) (p k : ℕ) (X : E (R_70F prm)) (a b : ℕ) :
    entry (muAt c p k * X) a b = if a = p then c * entry X k b else 0 := by
  rw [entry_def, mul_apply_eq_comp, muAt_apply, Finsupp.single_apply, ← entry_def]
  by_cases h : p = a
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem entry_mul_muAt (X : E (R_70F prm)) (d : R_70F prm) (q j : ℕ) (a b : ℕ) :
    entry (X * muAt d q j) a b = if b = j then entry X a q * d else 0 := by
  rw [entry_def, mul_apply_eq_comp, muAt_apply, e, Finsupp.single_apply]
  by_cases h : b = j
  · subst h
    simp only [ite_true, mul_one]
    exact apply_single X q d a
  · simp only [h, ite_false, mul_zero, Finsupp.single_zero, map_zero]
    rfl

theorem muAt_mul_mul_muAt (c d : R_70F prm) (p k q j : ℕ) (X : E (R_70F prm)) :
    muAt c p k * X * muAt d q j = muAt (c * entry X k q * d) p j := by
  refine ext_entry fun a b => ?_
  rw [entry_mul_muAt, entry_muAt_mul, entry_muAt]
  by_cases ha : a = p <;> by_cases hb : b = j <;> simp [ha, hb, mul_assoc]

theorem muAt_sub (a b : R_70F prm) (i j : ℕ) : muAt (a - b) i j = muAt a i j - muAt b i j := by
  refine ext_entry fun p q => ?_
  rw [entry_sub, entry_muAt, entry_muAt, entry_muAt]
  by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq]

/-- `b E_{ij}`, as an element of `R_67`. -/
noncomputable def mk (b : R_70F prm) (i j : ℕ) : R_67 prm :=
  ⟨muAt b i j, ⟨0, muAt b i j, finEntries_muAt b i j, by rw [map_zero, zero_add]⟩⟩

@[simp] theorem val_mk (b : R_70F prm) (i j : ℕ) : (mk b i j).val = muAt b i j := rfl

theorem mk_mul_mul_mk (c d : R_70F prm) (p k q j : ℕ) (x : R_67 prm) :
    mk c p k * x * mk d q j = mk (c * entry x.val k q * d) p j :=
  Subtype.ext (muAt_mul_mul_muAt c d p k q j x.val)

theorem mk_sub (a b : R_70F prm) (i j : ℕ) : mk (a - b) i j = mk a i j - mk b i j :=
  Subtype.ext (muAt_sub a b i j)

theorem mk_sum (s : Finset ℕ) (a : ℕ → R_70F prm) (i j : ℕ) :
    mk (∑ k ∈ s, a k) i j = ∑ k ∈ s, mk (a k) i j := by
  refine Subtype.ext ?_
  rw [val_mk, muAt_sum]
  exact (AddSubmonoidClass.coe_finsetSum (S := R_67.sub prm) (fun k => mk (a k) i j) s).symm

theorem mk_zero (i j : ℕ) : mk (0 : R_70F prm) i j = 0 := Subtype.ext (muAt_zero i j)

/-- `x · (d E_{qj}) = 0` once column `q` of `x` is killed by `d`. -/
theorem mul_mk_eq_zero {x : R_67 prm} {d : R_70F prm} {q j : ℕ}
    (h : ∀ k, entry x.val k q * d = 0) : x * mk d q j = 0 :=
  Subtype.ext (ext_entry fun a b => by
    change entry (x.val * muAt d q j) a b = entry 0 a b
    rw [entry_mul_muAt, entry_zero]
    split_ifs <;> simp [h])

theorem mk_mul_eq_zero {x : R_67 prm} {d : R_70F prm} {i q : ℕ}
    (h : ∀ k, d * entry x.val q k = 0) : mk d i q * x = 0 :=
  Subtype.ext (ext_entry fun a b => by
    change entry (muAt d i q * x.val) a b = entry 0 a b
    rw [entry_muAt_mul, entry_zero]
    split_ifs <;> simp [h])

/-! ### Finite matrices -/

theorem FinEntries.entry_eq_zero {X : E (R_70F prm)} {S : Finset ℕ}
    (h1 : ∀ j, j ∉ S → X (e j) = 0) (h2 : ∀ (j i : ℕ), i ∉ S → X (e j) i = 0) {a b : ℕ}
    (hab : ¬ (a ∈ S ∧ b ∈ S)) : entry X a b = 0 := by
  rw [entry_def]
  by_cases hb : b ∈ S
  · exact h2 b a (fun ha => hab ⟨ha, hb⟩)
  · rw [h1 b hb]; rfl

theorem eq_sum_muAt {X : E (R_70F prm)} {S : Finset ℕ}
    (h1 : ∀ j, j ∉ S → X (e j) = 0) (h2 : ∀ (j i : ℕ), i ∉ S → X (e j) i = 0) :
    X = ∑ i ∈ S, ∑ j ∈ S, muAt (entry X i j) i j := by
  classical
  refine ext_entry fun a b => ?_
  rw [entry_sum]
  simp_rw [entry_sum, entry_muAt]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ha, hb]
  · simp [hb, FinEntries.entry_eq_zero h1 h2 (a := a) (b := b) (by tauto)]
  · simp [ha, FinEntries.entry_eq_zero h1 h2 (a := a) (b := b) (by tauto)]
  · simp [ha, FinEntries.entry_eq_zero h1 h2 (a := a) (b := b) (by tauto)]

theorem eq_sum_mul_muAt_one {X : E (R_70F prm)} {S : Finset ℕ}
    (h1 : ∀ j, j ∉ S → X (e j) = 0) (h2 : ∀ (j i : ℕ), i ∉ S → X (e j) i = 0) :
    X = ∑ j ∈ S, X * muAt 1 j j := by
  classical
  refine ext_entry fun a b => ?_
  rw [entry_sum]
  simp_rw [entry_mul_muAt, mul_one]
  by_cases hb : b ∈ S
  · simp [hb]
  · simp [hb, FinEntries.entry_eq_zero h1 h2 (a := a) (b := b) (by tauto)]

theorem eq_sum_muAt_one_mul {X : E (R_70F prm)} {S : Finset ℕ}
    (h1 : ∀ j, j ∉ S → X (e j) = 0) (h2 : ∀ (j i : ℕ), i ∉ S → X (e j) i = 0) :
    X = ∑ i ∈ S, muAt 1 i i * X := by
  classical
  refine ext_entry fun a b => ?_
  rw [entry_sum]
  simp_rw [entry_muAt_mul, one_mul]
  by_cases ha : a ∈ S
  · simp [ha]
  · simp [ha, FinEntries.entry_eq_zero h1 h2 (a := a) (b := b) (by tauto)]

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → R_67 prm) :
    ((∑ i ∈ s, f i : R_67 prm)).val = ∑ i ∈ s, (f i).val :=
  map_sum (R_67.sub prm).subtype f s

theorem finEntries_mul_left (x : R_67 prm) {N : E (R_70F prm)} (hN : FinEntries N) :
    FinEntries (x.val * N) := by
  obtain ⟨lam, M, hM, hx⟩ := x.property
  rw [hx, add_mul, R_67.kappa_eq]
  exact (hN.diag_mul _).add (hM.mul hN)

theorem finEntries_mul_right (x : R_67 prm) {N : E (R_70F prm)} (hN : FinEntries N) :
    FinEntries (N * x.val) := by
  obtain ⟨lam, M, hM, hx⟩ := x.property
  rw [hx, mul_add, R_67.kappa_eq]
  exact (hN.mul_diag _).add (hN.mul hM)

/-! ### The layers -/

/-- The predicates `0 ⊆ S₀ ⊆ T ⊆ R`. -/
def Lay (prm : R_67.Param.{u}) : ℕ → R_67 prm → Prop
  | 0 => fun x => x = 0
  | 1 => fun x => FinEntries x.val ∧ ∀ i j, symbol (F_67 prm) (F_67 prm) (entry x.val i j) = 0
  | 2 => fun x => FinEntries x.val
  | _ => fun _ => True

/-- Generators of the layers, for left ideals. -/
noncomputable def Gen (prm : R_67.Param.{u}) : ℕ → Set (R_67 prm)
  | 0 => {g | ∃ ρ i j, IsGen ρ ∧ ρ ≠ 0 ∧ g = mk ρ i j}
  | 1 => {g | ∃ i, g = mk 1 i i}
  | _ => {1}

theorem lay1_mk {c : R_70F prm} (hc : symbol (F_67 prm) (F_67 prm) c = 0) (i j : ℕ) :
    Lay prm 1 (mk c i j) := by
  refine ⟨finEntries_muAt c i j, fun p q => ?_⟩
  rw [val_mk, entry_muAt]
  split_ifs <;> simp [hc]

/-- `κ(λ)`, as an element of `R_67`. -/
noncomputable def kap (lam : F_67 prm) : R_67 prm :=
  ⟨R_67.kappa prm lam, ⟨lam, 0, finEntries_zero, (add_zero _).symm⟩⟩

theorem exists_lam_of_not_fin {a : R_67 prm} (ha : ¬ FinEntries a.val) :
    ∃ lam : F_67 prm, lam ≠ 0 ∧ ∃ N, FinEntries N ∧ a.val = R_67.kappa prm lam + N := by
  obtain ⟨lam, N, hN, hx⟩ := a.property
  refine ⟨lam, fun h => ha ?_, N, hN, hx⟩
  rw [hx, h, map_zero, zero_add]
  exact hN

/-- Layer 1 elements are sums of generators. -/
theorem lay1_eq_sum {x : R_67 prm} (hx : Lay prm 1 x) :
    ∃ (s : Finset (ℕ × ℕ × ℕ)) (ρ : ℕ × ℕ × ℕ → R_70F prm), (∀ t, IsGen (ρ t)) ∧
      x = ∑ t ∈ s, mk (ρ t) t.2.1 t.2.2 := by
  classical
  obtain ⟨⟨S, h1, h2⟩, hI⟩ := hx
  choose s ρ hρ hsum using fun i j => exists_sum_isGen (entry x.val i j) (hI i j)
  refine ⟨S.biUnion fun i => S.biUnion fun j => (s i j).image fun k => (k, i, j),
    fun t => ρ t.2.1 t.2.2 t.1, fun t => hρ _ _ _, ?_⟩
  refine Subtype.ext ?_
  rw [eq_sum_muAt h1 h2, val_sum]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      rw [hsum i j, muAt_sum]
      rfl
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_image] at ht ht'
      obtain ⟨_, _, rfl⟩ := ht
      obtain ⟨_, _, h⟩ := ht'
      exact hjj' (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2.symm
  · intro i _ i' _ hii'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_biUnion, Finset.mem_image] at ht ht'
    obtain ⟨_, _, _, _, rfl⟩ := ht
    obtain ⟨_, _, _, _, h⟩ := ht'
    exact hii' (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1.symm

/-! ### Left side -/

theorem hspan_left : ∀ k < 3, ∀ x, Lay prm (k + 1) x → x ∈ Ideal.span (Gen prm k) := by
  intro k hk x hx
  match k, hk with
  | 0, _ =>
    obtain ⟨s, ρ, hρ, rfl⟩ := lay1_eq_sum hx
    refine sum_mem fun t _ => ?_
    by_cases h0 : ρ t = 0
    · rw [h0, mk_zero]; exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨ρ t, t.2.1, t.2.2, hρ t, h0, rfl⟩
  | 1, _ =>
    obtain ⟨S, h1, h2⟩ := (hx : FinEntries x.val)
    have : x = ∑ j ∈ S, x * mk 1 j j := by
      refine Subtype.ext ?_
      rw [val_sum]
      exact eq_sum_mul_muAt_one h1 h2
    rw [this]
    exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  | 2, _ =>
    rw [show x = x * 1 by rw [mul_one]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem hmin_left : ∀ k < 3, ∀ g ∈ Gen prm k, ∀ a, ¬ Lay prm k (a * g) →
    ∃ b, Lay prm k (b * a * g - g) := by
  intro k hk g hg a ha
  match k, hk with
  | 0, _ =>
    obtain ⟨ρ, i, j, hρ, -, rfl⟩ := hg
    obtain ⟨k, hk⟩ : ∃ k, entry a.val k i * ρ ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (mul_mk_eq_zero h)
    obtain ⟨d, hd⟩ := hρ.1 _ hk
    refine ⟨mk d i k, ?_⟩
    change mk d i k * a * mk ρ i j - mk ρ i j = 0
    rw [mk_mul_mul_mk, mul_assoc, hd, sub_self]
  | 1, _ =>
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨k, hk⟩ : ∃ k, symbol (F_67 prm) (F_67 prm) (entry a.val k i) ≠ 0 := by
      by_contra h
      push Not at h
      refine ha ⟨finEntries_mul_left a (finEntries_muAt 1 i i), fun p q => ?_⟩
      change symbol _ _ (entry (a.val * muAt 1 i i) p q) = 0
      rw [entry_mul_muAt]
      split_ifs
      · rw [mul_one]; exact h p
      · exact map_zero _
    obtain ⟨c, hc⟩ := exists_left_inv _ hk
    refine ⟨mk c i k, ?_⟩
    rw [mk_mul_mul_mk, mul_one, ← mk_sub]
    exact lay1_mk hc i i
  | 2, _ =>
    obtain rfl : g = 1 := hg
    rw [mul_one] at ha
    obtain ⟨lam, hlam, N, hN, hx⟩ := exists_lam_of_not_fin ha
    refine ⟨kap lam⁻¹, ?_⟩
    change FinEntries ((R_67.kappa prm lam⁻¹) * a.val * 1 - 1)
    rw [hx, mul_one, mul_add, ← map_mul, inv_mul_cancel₀ hlam, map_one,
      show (1 : E (R_70F prm)) + R_67.kappa prm lam⁻¹ * N - 1 = R_67.kappa prm lam⁻¹ * N by abel,
      R_67.kappa_eq]
    exact hN.diag_mul _

/-! ### Right side -/

theorem op_sum' {ι : Type*} (s : Finset ι) (f : ι → R_67 prm) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum (MulOpposite.opAddEquiv : R_67 prm ≃+ (R_67 prm)ᵐᵒᵖ) f s

/-- The layers read in `R_67ᵐᵒᵖ`. -/
def LayOp (prm : R_67.Param.{u}) (k : ℕ) (x : (R_67 prm)ᵐᵒᵖ) : Prop := Lay prm k x.unop

/-- Generators for right ideals. -/
noncomputable def GenOp (prm : R_67.Param.{u}) : ℕ → Set (R_67 prm)ᵐᵒᵖ
  | 0 => {g | ∃ ρ i j, IsGen ρ ∧ ρ ≠ 0 ∧ g = MulOpposite.op (mk ρ i j)}
  | 1 => {g | ∃ i, g = MulOpposite.op (mk 1 i i)}
  | _ => {1}

theorem hspan_right : ∀ k < 3, ∀ x, LayOp prm (k + 1) x → x ∈ Ideal.span (GenOp prm k) := by
  intro k hk x hx
  match k, hk with
  | 0, _ =>
    obtain ⟨s, ρ, hρ, hs⟩ := lay1_eq_sum (hx : Lay prm 1 x.unop)
    rw [← MulOpposite.op_unop x, hs, op_sum']
    refine sum_mem fun t _ => ?_
    by_cases h0 : ρ t = 0
    · rw [h0, mk_zero, MulOpposite.op_zero]; exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨ρ t, t.2.1, t.2.2, hρ t, h0, rfl⟩
  | 1, _ =>
    obtain ⟨S, h1, h2⟩ := (hx : FinEntries x.unop.val)
    have : x.unop = ∑ i ∈ S, mk 1 i i * x.unop := by
      refine Subtype.ext ?_
      rw [val_sum]
      exact eq_sum_muAt_one_mul h1 h2
    rw [← MulOpposite.op_unop x, this, op_sum']
    refine sum_mem fun i _ => ?_
    rw [MulOpposite.op_mul, MulOpposite.op_unop]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  | 2, _ =>
    rw [show x = x * 1 by rw [mul_one]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

theorem hmin_right : ∀ k < 3, ∀ g ∈ GenOp prm k, ∀ a, ¬ LayOp prm k (a * g) →
    ∃ b, LayOp prm k (b * a * g - g) := by
  intro k hk g hg a ha
  match k, hk with
  | 0, _ =>
    obtain ⟨ρ, i, j, hρ, -, rfl⟩ := hg
    obtain ⟨k, hk⟩ : ∃ k, ρ * entry a.unop.val j k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (by
        change (MulOpposite.op (mk ρ i j)).unop * a.unop = 0
        exact mk_mul_eq_zero h)
    obtain ⟨d, hd⟩ := hρ.2 _ hk
    refine ⟨MulOpposite.op (mk d k j), ?_⟩
    change (MulOpposite.op (mk ρ i j)).unop * a.unop * (MulOpposite.op (mk d k j)).unop -
      (MulOpposite.op (mk ρ i j)).unop = 0
    rw [MulOpposite.unop_op, MulOpposite.unop_op, mk_mul_mul_mk, hd, sub_self]
  | 1, _ =>
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨k, hk⟩ : ∃ k, symbol (F_67 prm) (F_67 prm) (entry a.unop.val i k) ≠ 0 := by
      by_contra h
      push Not at h
      refine ha ⟨finEntries_mul_right a.unop (finEntries_muAt 1 i i), fun p q => ?_⟩
      change symbol _ _ (entry (muAt 1 i i * a.unop.val) p q) = 0
      rw [entry_muAt_mul]
      split_ifs
      · rw [one_mul]; exact h q
      · exact map_zero _
    obtain ⟨c, hc⟩ := exists_right_inv _ hk
    refine ⟨MulOpposite.op (mk c k i), ?_⟩
    change Lay prm 1 ((MulOpposite.op (mk 1 i i)).unop * a.unop * (MulOpposite.op (mk c k i)).unop -
      (MulOpposite.op (mk 1 i i)).unop)
    rw [MulOpposite.unop_op, MulOpposite.unop_op, mk_mul_mul_mk, one_mul, ← mk_sub]
    exact lay1_mk hc i i
  | 2, _ =>
    obtain rfl : g = 1 := hg
    rw [mul_one] at ha
    obtain ⟨lam, hlam, N, hN, hx⟩ := exists_lam_of_not_fin (a := a.unop) ha
    refine ⟨MulOpposite.op (kap lam⁻¹), ?_⟩
    change FinEntries (a.unop.val * R_67.kappa prm lam⁻¹ - 1)
    rw [hx, add_mul, ← map_mul, mul_inv_cancel₀ hlam, map_one,
      show (1 : E (R_70F prm)) + N * R_67.kappa prm lam⁻¹ - 1 = N * R_67.kappa prm lam⁻¹ by abel,
      R_67.kappa_eq]
    exact hN.mul_diag _

end R_67.L

end DartLean
