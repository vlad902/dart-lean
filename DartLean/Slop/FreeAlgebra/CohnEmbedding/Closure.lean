module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.Complete
public import Mathlib.Algebra.Field.Subfield.Defs

@[expose] public noncomputable section

/-! # Cohn's embedding theorem, part 7: the closure of the left fractions

**Textbook gap.** Cohn, *Skew Fields* Th. 2.6.5 asserts that `R(R^×)⁻¹` is dense in the field `D`
produced by the `t`-trick. That is false in general: for `R = k[x]` with the `x`-adic valuation,
`C = k[s, t]` (`s = x t⁻¹`), `D = k(s)((t))`, and `s` has distance `1` from every `x`-fraction
(whose residues lie in `k`). Density holds for the *closure* `K̄` of the fractions in `D`, which is
what we build here (left-handed: fractions `s⁻¹ r`, `IsLF`).

`closureField v : Subfield D` is the set of `d` approximable to any precision by left fractions
`(ι s)⁻¹ ι r`. The one non-formal input is `rf_mem_clSet` (right fractions `ι a (ι b)⁻¹` are limits of
left fractions), proved by iterating `LeadingLeftOre`. `K̄` is then closed under `+`, `×`, `⁻¹`,
contains `R`, is complete (`isCompleteVal_closure`) and the left fractions are dense in it by
definition.
-/

namespace DartLean.CohnEmbedding

universe u

variable {R : Type u} [Ring R] (v : AddValuation R (WithTop ℤ))
variable [hsepF : Fact (Separated v)] [hOreF : Fact (LeadingLeftOre v)]

theorem wt_add_le {a b : WithTop ℤ} {p q : ℤ} (ha : (p : WithTop ℤ) ≤ a)
    (hb : (q : WithTop ℤ) ≤ b) : ((p + q : ℤ) : WithTop ℤ) ≤ a + b := by
  rw [WithTop.coe_add]; exact add_le_add ha hb

theorem wt_le_of_int {M p : ℤ} {a : WithTop ℤ} (h : (p : WithTop ℤ) ≤ a) (hp : M ≤ p) :
    (M : WithTop ℤ) ≤ a :=
  le_trans (by exact_mod_cast hp) h

theorem one_ne_zero_of_val (w : AddValuation R (WithTop ℤ)) : (1 : R) ≠ 0 := fun h => by
  have := w.map_one
  rw [h, AddValuation.map_zero] at this
  exact WithTop.top_ne_zero this

theorem embedL_ne_zero {x : R} (hx : x ≠ 0) : embedL v x ≠ 0 := fun h =>
  hx (embedL_injective v (h.trans (RingHom.map_zero _).symm))

omit hOreF in
theorem val_finite {x : R} (hx : x ≠ 0) : ∃ z : ℤ, v x = z :=
  WithTop.ne_top_iff_exists.mp (val_ne_top hsepF.out hx) |>.imp fun _ h => h.symm

theorem valD_finite {d : CohnFieldL v} (hd : d ≠ 0) : ∃ z : ℤ, valD v d = z := by
  have : valD v d ≠ ⊤ := fun h => hd ((wD_eq_top_iff v).mp h)
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp this
  exact ⟨z, hz.symm⟩

/-! ### Left fractions -/

/-- `d = (ι s)⁻¹ ι r` for some `r, s ∈ R`, `s ≠ 0`. -/
def IsLF (d : CohnFieldL v) : Prop :=
  ∃ r s : R, s ≠ 0 ∧ d = (embedL v s)⁻¹ * embedL v r

theorem isLF_emb (a : R) : IsLF v (embedL v a) :=
  ⟨a, 1, one_ne_zero_of_val v, by rw [RingHom.map_one, inv_one, one_mul]⟩

theorem isLF_zero : IsLF v 0 := by simpa using isLF_emb v 0

theorem isLF_neg {f : CohnFieldL v} (hf : IsLF v f) : IsLF v (-f) := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  exact ⟨-r, s, hs, by rw [RingHom.map_neg, mul_neg]⟩

theorem isLF_add_emb (a : R) {f : CohnFieldL v} (hf : IsLF v f) : IsLF v (embedL v a + f) := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  refine ⟨s * a + r, s, hs, ?_⟩
  rw [RingHom.map_add, RingHom.map_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (embedL_ne_zero v hs), one_mul]

theorem isLF_mul_emb (a : R) {f : CohnFieldL v} (hf : IsLF v f) : IsLF v (f * embedL v a) := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  exact ⟨r * a, s, hs, by rw [RingHom.map_mul, mul_assoc]⟩

theorem isLF_emb_inv_mul {a : R} (ha : a ≠ 0) {f : CohnFieldL v} (hf : IsLF v f) :
    IsLF v ((embedL v a)⁻¹ * f) := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  have hsa : s * a ≠ 0 := fun h => by
    have := congrArg (embedL v) h
    rw [RingHom.map_mul, RingHom.map_zero] at this
    exact mul_ne_zero (embedL_ne_zero v hs) (embedL_ne_zero v ha) this
  exact ⟨r, s * a, hsa, by rw [RingHom.map_mul, mul_inv_rev, mul_assoc]⟩

theorem isLF_inv {f : CohnFieldL v} (hf : IsLF v f) : IsLF v f⁻¹ := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  by_cases hr : r = 0
  · rw [hr, RingHom.map_zero, mul_zero, inv_zero]; exact isLF_zero v
  exact ⟨s, r, hr, by rw [mul_inv_rev, inv_inv]⟩

/-! ### The closure -/

/-- Elements approximable by left fractions to any precision. -/
def clSet : Set (CohnFieldL v) :=
  {d | ∀ M : ℤ, ∃ f, IsLF v f ∧ (M : WithTop ℤ) ≤ valD v (d - f)}

theorem mem_clSet_of_isLF {f : CohnFieldL v} (hf : IsLF v f) : f ∈ clSet v :=
  fun _ => ⟨f, hf, by rw [sub_self, AddValuation.map_zero]; exact le_top⟩

theorem mem_clSet_of_approx {d : CohnFieldL v}
    (h : ∀ M : ℤ, ∃ d' ∈ clSet v, (M : WithTop ℤ) ≤ valD v (d - d')) : d ∈ clSet v := by
  intro M
  obtain ⟨d', hd', h1⟩ := h M
  obtain ⟨f, hf, h2⟩ := hd' M
  refine ⟨f, hf, ?_⟩
  have := (valD v).map_add (d - d') (d' - f)
  rw [sub_add_sub_cancel] at this
  exact le_trans (le_min h1 h2) this

theorem zero_mem_clSet : (0 : CohnFieldL v) ∈ clSet v := mem_clSet_of_isLF v (isLF_zero v)

theorem neg_mem_clSet {d : CohnFieldL v} (hd : d ∈ clSet v) : -d ∈ clSet v := by
  intro M
  obtain ⟨f, hf, h⟩ := hd M
  exact ⟨-f, isLF_neg v hf, by rwa [neg_sub_neg, AddValuation.map_sub_swap]⟩

theorem emb_add_mem_clSet (a : R) {d : CohnFieldL v} (hd : d ∈ clSet v) :
    embedL v a + d ∈ clSet v := by
  intro M
  obtain ⟨f, hf, h⟩ := hd M
  exact ⟨embedL v a + f, isLF_add_emb v a hf, by rwa [add_sub_add_left_eq_sub]⟩

theorem mul_emb_mem_clSet (a : R) {d : CohnFieldL v} (hd : d ∈ clSet v) :
    d * embedL v a ∈ clSet v := by
  by_cases ha : a = 0
  · rw [ha, RingHom.map_zero, mul_zero]; exact zero_mem_clSet v
  obtain ⟨A, hA⟩ := val_finite v ha
  intro M
  obtain ⟨f, hf, h⟩ := hd (M - A)
  refine ⟨f * embedL v a, isLF_mul_emb v a hf, ?_⟩
  rw [← sub_mul, AddValuation.map_mul, DartLean.CohnEmbedding.valD_embedL, hA]
  exact wt_le_of_int (wt_add_le h le_rfl) (by omega)

theorem emb_inv_mul_mem_clSet {a : R} (ha : a ≠ 0) {d : CohnFieldL v} (hd : d ∈ clSet v) :
    (embedL v a)⁻¹ * d ∈ clSet v := by
  obtain ⟨A, hA⟩ := val_finite v ha
  intro M
  obtain ⟨f, hf, h⟩ := hd (M + A)
  refine ⟨(embedL v a)⁻¹ * f, isLF_emb_inv_mul v ha hf, ?_⟩
  rw [← mul_sub, AddValuation.map_mul, AddValuation.map_inv, DartLean.CohnEmbedding.valD_embedL, hA]
  have h2 : (((-A : ℤ)) : WithTop ℤ) ≤ -(A : WithTop ℤ) :=
    le_of_eq (WithTop.LinearOrderedAddCommGroup.coe_neg _)
  exact wt_le_of_int (wt_add_le h2 h) (by omega)

/-- **Right fractions are limits of left fractions.** -/
theorem rf_approx {b : R} (hb : b ≠ 0) : ∀ k : ℕ, ∀ a : R, ∃ f, IsLF v f ∧
    valD v (embedL v a * (embedL v b)⁻¹) + ((k : ℤ) : WithTop ℤ) ≤
      valD v (embedL v a * (embedL v b)⁻¹ - f) := by
  obtain ⟨B, hB⟩ := val_finite v hb
  have hEb := embedL_ne_zero v hb
  intro k
  induction k with
  | zero => exact fun a => ⟨0, isLF_zero v, by simp⟩
  | succ k ih =>
    intro a
    by_cases ha : a = 0
    · exact ⟨0, isLF_zero v, by simp [ha]⟩
    obtain ⟨x, y, hx, hy, hlt⟩ := hOreF.out a b ha hb
    set e := x * a - y * b with he
    obtain ⟨f', hf', hk⟩ := ih e
    have hEx := embedL_ne_zero v hx
    refine ⟨(embedL v x)⁻¹ * (embedL v y + f'), isLF_emb_inv_mul v hx (isLF_add_emb v y hf'), ?_⟩
    have hid : embedL v a * (embedL v b)⁻¹ - (embedL v x)⁻¹ * (embedL v y + f') =
        (embedL v x)⁻¹ * (embedL v e * (embedL v b)⁻¹ - f') := by
      have hEe : embedL v e = embedL v x * embedL v a - embedL v y * embedL v b := by
        rw [he, RingHom.map_sub, RingHom.map_mul, RingHom.map_mul]
      have h1 : (embedL v x)⁻¹ * embedL v x = 1 := inv_mul_cancel₀ hEx
      have h2 : embedL v b * (embedL v b)⁻¹ = 1 := mul_inv_cancel₀ hEb
      rw [hEe, show (embedL v x)⁻¹ * ((embedL v x * embedL v a - embedL v y * embedL v b) *
          (embedL v b)⁻¹ - f') = (embedL v x)⁻¹ * embedL v x * embedL v a * (embedL v b)⁻¹ -
          (embedL v x)⁻¹ * embedL v y * (embedL v b * (embedL v b)⁻¹) - (embedL v x)⁻¹ * f' by
          noncomm_ring, h1, h2]
      noncomm_ring
    obtain ⟨X, hX⟩ := val_finite v hx
    obtain ⟨A, hA⟩ := val_finite v ha
    have hlhs : valD v (embedL v a * (embedL v b)⁻¹) = ((A - B : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_mul, AddValuation.map_inv, DartLean.CohnEmbedding.valD_embedL, DartLean.CohnEmbedding.valD_embedL, hA, hB, sub_eq_add_neg,
        WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
    rw [hlhs, hid, AddValuation.map_mul, AddValuation.map_inv, DartLean.CohnEmbedding.valD_embedL, hX]
    -- `v e ≥ v x + v a + 1`
    have hve : ((X + A + 1 : ℤ) : WithTop ℤ) ≤ v e := by
      have := wt_add_one_le_of_lt (hlt.trans_le le_rfl)
      rw [v.map_mul, hX, hA] at this
      exact_mod_cast this
    have hvEeb : ((X + A + 1 - B : ℤ) : WithTop ℤ) ≤ valD v (embedL v e * (embedL v b)⁻¹) := by
      rw [AddValuation.map_mul, AddValuation.map_inv, DartLean.CohnEmbedding.valD_embedL, DartLean.CohnEmbedding.valD_embedL, hB,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact le_of_eq_of_le (by rw [sub_eq_add_neg]) (wt_add_le hve le_rfl)
    have h2 : ((X + A + 1 - B + k : ℤ) : WithTop ℤ) ≤ valD v (embedL v e * (embedL v b)⁻¹ - f') :=
      calc ((X + A + 1 - B + k : ℤ) : WithTop ℤ)
          = ((X + A + 1 - B : ℤ) : WithTop ℤ) + ((k : ℤ) : WithTop ℤ) := WithTop.coe_add _ _
        _ ≤ valD v (embedL v e * (embedL v b)⁻¹) + ((k : ℤ) : WithTop ℤ) := add_le_add hvEeb le_rfl
        _ ≤ _ := hk
    have h3 : (((-X : ℤ)) : WithTop ℤ) ≤ -(X : WithTop ℤ) :=
    le_of_eq (WithTop.LinearOrderedAddCommGroup.coe_neg _)
    refine le_trans ?_ (wt_add_le h3 h2)
    rw [← WithTop.coe_add]
    exact_mod_cast (show A - B + ((k + 1 : ℕ) : ℤ) ≤ -X + (X + A + 1 - B + k) by push_cast; omega)

theorem rf_mem_clSet (a : R) {b : R} (hb : b ≠ 0) :
    embedL v a * (embedL v b)⁻¹ ∈ clSet v := by
  by_cases ha : a = 0
  · rw [ha, RingHom.map_zero, zero_mul]; exact zero_mem_clSet v
  obtain ⟨A, hA⟩ := val_finite v ha
  obtain ⟨B, hB⟩ := val_finite v hb
  have hlhs : valD v (embedL v a * (embedL v b)⁻¹) = ((A - B : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_inv, DartLean.CohnEmbedding.valD_embedL, DartLean.CohnEmbedding.valD_embedL, hA, hB, sub_eq_add_neg,
      WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  intro M
  obtain ⟨f, hf, h⟩ := rf_approx v hb (M - (A - B)).toNat a
  refine ⟨f, hf, le_trans ?_ h⟩
  rw [hlhs, ← WithTop.coe_add]
  exact_mod_cast (show M ≤ A - B + ((M - (A - B)).toNat : ℤ) by omega)

theorem isLF_add_mem_clSet {f g : CohnFieldL v} (hf : IsLF v f) (hg : IsLF v g) :
    f + g ∈ clSet v := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  obtain ⟨r', s', hs', rfl⟩ := hg
  have e : (embedL v s)⁻¹ * embedL v r + (embedL v s')⁻¹ * embedL v r' =
      (embedL v s)⁻¹ * (embedL v r + embedL v s * (embedL v s')⁻¹ * embedL v r') := by
    rw [mul_add]
    congr 1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (embedL_ne_zero v hs), one_mul]
  rw [e]
  exact emb_inv_mul_mem_clSet v hs (emb_add_mem_clSet v r
    (mul_emb_mem_clSet v r' (rf_mem_clSet v s hs')))

theorem isLF_mul_mem_clSet {f g : CohnFieldL v} (hf : IsLF v f) (hg : IsLF v g) :
    f * g ∈ clSet v := by
  obtain ⟨r, s, hs, rfl⟩ := hf
  obtain ⟨r', s', hs', rfl⟩ := hg
  have e : (embedL v s)⁻¹ * embedL v r * ((embedL v s')⁻¹ * embedL v r') =
      (embedL v s)⁻¹ * (embedL v r * (embedL v s')⁻¹ * embedL v r') := by
    simp only [mul_assoc]
  rw [e]
  exact emb_inv_mul_mem_clSet v hs (mul_emb_mem_clSet v r' (rf_mem_clSet v r hs'))

theorem add_mem_clSet {d e : CohnFieldL v} (hd : d ∈ clSet v) (he : e ∈ clSet v) :
    d + e ∈ clSet v := by
  refine mem_clSet_of_approx v fun M => ?_
  obtain ⟨f, hf, h1⟩ := hd M
  obtain ⟨g, hg, h2⟩ := he M
  refine ⟨f + g, isLF_add_mem_clSet v hf hg, ?_⟩
  have := (valD v).map_add (d - f) (e - g)
  rw [show d - f + (e - g) = d + e - (f + g) by abel] at this
  exact le_trans (le_min h1 h2) this

theorem valD_eq_of_close {d f : CohnFieldL v} {δ : ℤ} (hδ : valD v d = δ)
    (h : ((δ + 1 : ℤ) : WithTop ℤ) ≤ valD v (d - f)) : valD v f = δ := by
  rw [← hδ]
  refine (valD v).map_eq_of_lt_sub ?_
  rw [AddValuation.map_sub_swap, hδ]
  exact lt_of_lt_of_le (by exact_mod_cast (show δ < δ + 1 by omega)) h

theorem mul_mem_clSet {d e : CohnFieldL v} (hd : d ∈ clSet v) (he : e ∈ clSet v) :
    d * e ∈ clSet v := by
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul]; exact zero_mem_clSet v
  by_cases he0 : e = 0
  · rw [he0, mul_zero]; exact zero_mem_clSet v
  obtain ⟨δ, hδ⟩ := valD_finite v hd0
  obtain ⟨η, hη⟩ := valD_finite v he0
  refine mem_clSet_of_approx v fun M => ?_
  obtain ⟨f, hf, h1⟩ := hd (max (M - η) (δ + 1))
  obtain ⟨g, hg, h2⟩ := he (M - δ)
  have hfv : valD v f = δ :=
    valD_eq_of_close v hδ (le_trans (by exact_mod_cast le_max_right _ _) h1)
  refine ⟨f * g, isLF_mul_mem_clSet v hf hg, ?_⟩
  have := (valD v).map_add ((d - f) * e) (f * (e - g))
  rw [show (d - f) * e + f * (e - g) = d * e - f * g by noncomm_ring] at this
  refine le_trans (le_min ?_ ?_) this
  · rw [AddValuation.map_mul, hη]
    exact wt_le_of_int (wt_add_le (le_trans (show ((M - η : ℤ) : WithTop ℤ) ≤
      ((max (M - η) (δ + 1) : ℤ) : WithTop ℤ) by exact_mod_cast le_max_left _ _) h1) le_rfl)
      (by omega)
  · rw [AddValuation.map_mul, hfv]
    exact wt_le_of_int (wt_add_le le_rfl h2) (by omega)

theorem inv_mem_clSet {d : CohnFieldL v} (hd : d ∈ clSet v) : d⁻¹ ∈ clSet v := by
  by_cases hd0 : d = 0
  · rw [hd0, inv_zero]; exact zero_mem_clSet v
  obtain ⟨δ, hδ⟩ := valD_finite v hd0
  intro M
  obtain ⟨f, hf, h1⟩ := hd (max (M + 2 * δ) (δ + 1))
  have hfv : valD v f = δ :=
    valD_eq_of_close v hδ (le_trans (by exact_mod_cast le_max_right _ _) h1)
  have hf0 : f ≠ 0 := fun h => by rw [h, AddValuation.map_zero] at hfv; exact WithTop.top_ne_coe hfv
  refine ⟨f⁻¹, isLF_inv v hf, ?_⟩
  have e : d⁻¹ - f⁻¹ = d⁻¹ * (f - d) * f⁻¹ := by
    rw [mul_sub, sub_mul, inv_mul_cancel₀ hd0, mul_assoc, mul_inv_cancel₀ hf0, mul_one, one_mul]
  rw [e, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_inv,
    hδ, hfv, AddValuation.map_sub_swap, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
  exact wt_le_of_int (wt_add_le (wt_add_le le_rfl (le_trans (show ((M + 2 * δ : ℤ) : WithTop ℤ) ≤
    ((max (M + 2 * δ) (δ + 1) : ℤ) : WithTop ℤ) by exact_mod_cast le_max_left _ _) h1)) le_rfl)
    (by omega)

/-- **The closure `K̄` of the left fractions of `R` in `D`**, a division subring. -/
def closureField : Subfield (CohnFieldL v) where
  carrier := clSet v
  mul_mem' := mul_mem_clSet v
  one_mem' := by simpa using mem_clSet_of_isLF v (isLF_emb v 1)
  add_mem' := add_mem_clSet v
  zero_mem' := zero_mem_clSet v
  neg_mem' := neg_mem_clSet v
  inv_mem' _ := inv_mem_clSet v

theorem embedL_mem_closureField (x : R) : embedL v x ∈ closureField v :=
  mem_clSet_of_isLF v (isLF_emb v x)

theorem isCompleteVal_closure :
    IsCompleteVal ((valD v).comap (closureField v).subtype) := by
  intro f hf
  obtain ⟨L, hL⟩ := isCompleteVal_valD v (fun n => (f n : CohnFieldL v)) (fun M => by
    obtain ⟨N, hN⟩ := hf M
    exact ⟨N, fun m n hm hn => hN m n hm hn⟩)
  have hLmem : L ∈ closureField v := mem_clSet_of_approx v fun M => by
    obtain ⟨N, hN⟩ := hL M
    refine ⟨f N, (f N).property, ?_⟩
    rw [AddValuation.map_sub_swap]; exact hN N le_rfl
  exact ⟨⟨L, hLmem⟩, fun M => by
    obtain ⟨N, hN⟩ := hL M
    exact ⟨N, fun n hn => hN n hn⟩⟩

end DartLean.CohnEmbedding
