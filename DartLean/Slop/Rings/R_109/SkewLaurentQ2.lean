module

public import DartLean.Slop.OreExtension.SkewLaurent
public import DartLean.Slop.Framework.StarRingOfAntiHom
public import DartLean.Slop.Regular.StableRange

@[expose] public section

open SkewMonoidAlgebra Multiplicative

namespace DartLean

namespace SkewLaurent

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-! # Twisted Laurent polynomials `k[t, t⁻¹; σ]`: an involution, and failure of stable range 1

* **Involution** (`PROP_000163`).  In `Rᵐᵒᵖ` the element `T = t⁻¹` satisfies
  `T ∘ σ(a) = σ(a) t⁻¹ … `, precisely: `op(t⁻ⁿ) · op(σⁿ a) = op(a) · op(t⁻ⁿ)` because
  `t⁻ⁿ σⁿ(a) = a t⁻ⁿ`.  So the universal property of the skew monoid algebra
  (`SkewMonoidAlgebra.liftNCRingHom`) gives an anti-endomorphism `a tⁿ ↦ t⁻ⁿ a`, which squares to
  the identity.  (`k` is commutative, so `a ↦ op a` is a ring hom.)
* **Stable range 1 fails**.  Take `α ∉ {0, 1}`,
  `b = t² − α`, `a = 1 + t`.  In `R/Rb` every `tᵐ` is congruent to `e·1` or `e·t` with `e ≠ 0`
  (`exists_T_even`/`exists_T_odd`: multiply `t² ≡ α` on the left by powers of `t`, both ways),
  while `ā = 1̄ + t̄` generates `R/Rb` (`x a ≡ 1` for `x = (α−1)⁻¹(t − 1)`).  A unit is a monomial
  `c tᵐ`, so `a + y·(x a − 1)` a unit would put a nonzero element of width `≤ 1` in `R b`, whose
  nonzero elements have width `≥ 2`. -/

/-! ### The involution -/

/-- The constants into the opposite ring (`k` is commutative). -/
noncomputable def CcOp : k →+* (SkewLaurent k)ᵐᵒᵖ :=
  (singleOneRingHom : k →+* SkewLaurent k).toOpposite fun a b => by
    change Cc a * Cc b = Cc b * Cc a
    rw [Cc_mul_Cc, Cc_mul_Cc, mul_comm]

/-- `tⁿ ↦ op(t⁻ⁿ)`. -/
noncomputable def TinvOp : Multiplicative ℤ →* (SkewLaurent k)ᵐᵒᵖ where
  toFun n := MulOpposite.op (T (-toAdd n))
  map_one' := by simp
  map_mul' m n := by
    apply MulOpposite.unop_injective
    simp only [toAdd_mul, MulOpposite.unop_op, MulOpposite.unop_mul, T_mul_T]
    congr 1; ring

theorem T_neg_mul_Cc_sg (n : ℤ) (x : k) :
    (T (-n) : SkewLaurent k) * Cc (sg n x) = Cc x * T (-n) := by
  rw [T_mul_Cc, ← sg_add, neg_add_cancel, sg_zero]

/-- The anti-endomorphism `a tⁿ ↦ t⁻ⁿ a`. -/
noncomputable def antiHom : SkewLaurent k →+* (SkewLaurent k)ᵐᵒᵖ :=
  liftNCRingHom CcOp TinvOp fun {x y} => by
    apply MulOpposite.unop_injective
    change T (-toAdd y) * Cc (sg (toAdd y) x) = Cc x * T (-toAdd y)
    exact T_neg_mul_Cc_sg _ x

theorem antiHom_single (n : ℤ) (a : k) :
    antiHom (single (ofAdd n) a : SkewLaurent k) = MulOpposite.op (T (-n) * Cc a) := by
  exact (liftNC_single _ _ _ _).trans rfl

theorem antiHom_Cc (a : k) : antiHom (Cc a : SkewLaurent k) = MulOpposite.op (Cc a) := by
  have h := antiHom_single (k := k) 0 a
  rw [← Cc_def] at h
  rw [h, neg_zero, T_zero, one_mul]

theorem antiHom_T (n : ℤ) : antiHom (T n : SkewLaurent k) = MulOpposite.op (T (-n)) := by
  rw [T_def, antiHom_single, Cc_one, mul_one]

theorem antiHomSq_antiHom : antiHomSq (antiHom (k := k)) = RingHom.id _ := by
  have hadd : ((antiHomSq (antiHom (k := k))).toAddMonoidHom : SkewLaurent k →+ SkewLaurent k)
      = (RingHom.id _).toAddMonoidHom := by
    refine SkewMonoidAlgebra.addHom_ext fun g a => ?_
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, ofAdd n = g := ⟨toAdd g, rfl⟩
    change antiHomSq antiHom (single (ofAdd n) a) = single (ofAdd n) a
    rw [antiHomSq_apply, antiHom_single, MulOpposite.unop_op, map_mul, MulOpposite.unop_mul,
      antiHom_Cc, antiHom_T, neg_neg, single_eq_Cc_mul_T]
    rfl
  exact RingHom.ext fun r => DFunLike.congr_fun hadd r

/-- **Twisted Laurent polynomial rings over a field are involutive** (`PROP_000163`). -/
@[instance_reducible] noncomputable def starRing_skewlaurentq2 : StarRing (SkewLaurent k) :=
  starRingOfAntiHom antiHom antiHomSq_antiHom

/-! ### Stable range 1 fails -/

section LM

variable (α : k)

/-- `b = t² − α`. -/
noncomputable def bLM : SkewLaurent k := T 2 - Cc α

theorem T_add_two (n : ℤ) :
    (T (n + 2) : SkewLaurent k) = T n * bLM α + Cc (sg n α) * T n := by
  rw [bLM, mul_sub, ← T_mul_Cc, T_mul_T, sub_add_cancel]

theorem exists_T (j : ℤ) :
    (∃ e : k, e ≠ 0 ∧ ∃ z, (T (2 * j) : SkewLaurent k) - Cc e = z * bLM α) ∧
    (∃ e : k, e ≠ 0 ∧ ∃ z, (T (2 * j + 1) : SkewLaurent k) - Cc e * T 1 = z * bLM α) ∨
    α = 0 := by
  rcases eq_or_ne α 0 with h0 | h0
  · exact Or.inr h0
  refine Or.inl ?_
  have hsg : ∀ n, sg n α ≠ 0 := fun n => by simpa using h0
  induction j using Int.induction_on with
  | zero =>
    refine ⟨⟨1, one_ne_zero, 0, by simp⟩, ⟨1, one_ne_zero, 0, by simp⟩⟩
  | succ j ih =>
    obtain ⟨⟨e, he, z, hz⟩, ⟨e', he', z', hz'⟩⟩ := ih
    refine ⟨⟨sg (2 * j) α * e, mul_ne_zero (hsg _) he, T (2 * j) + Cc (sg (2 * j) α) * z, ?_⟩,
      ⟨sg (2 * j + 1) α * e', mul_ne_zero (hsg _) he',
        T (2 * j + 1) + Cc (sg (2 * j + 1) α) * z', ?_⟩⟩
    · rw [show 2 * ((j : ℤ) + 1) = 2 * j + 2 by ring, T_add_two, ← Cc_mul_Cc, add_sub_assoc,
        ← mul_sub, hz, ← mul_assoc, ← add_mul]
    · rw [show 2 * ((j : ℤ) + 1) + 1 = (2 * j + 1) + 2 by ring, T_add_two, ← Cc_mul_Cc,
        mul_assoc, add_sub_assoc, ← mul_sub, hz', ← mul_assoc, ← add_mul]
  | pred j ih =>
    obtain ⟨⟨e, he, z, hz⟩, ⟨e', he', z', hz'⟩⟩ := ih
    set N : ℤ := 2 * (-(j : ℤ) - 1) with hN
    have hβ0 : sg N α ≠ 0 := hsg _
    have hβ0' : sg (N + 1) α ≠ 0 := hsg _
    refine ⟨⟨(sg N α)⁻¹ * e, mul_ne_zero (inv_ne_zero hβ0) he,
      Cc (sg N α)⁻¹ * (z - T N), ?_⟩,
      ⟨(sg (N + 1) α)⁻¹ * e', mul_ne_zero (inv_ne_zero hβ0') he',
        Cc (sg (N + 1) α)⁻¹ * (z' - T (N + 1)), ?_⟩⟩
    · have h2 := T_add_two α N
      rw [show N + 2 = 2 * -(j : ℤ) by rw [hN]; ring] at h2
      have hTN : Cc (sg N α) * T N = Cc e + (z - T N) * bLM α := by
        rw [sub_mul, ← hz, h2]; abel
      calc (T N : SkewLaurent k) - Cc ((sg N α)⁻¹ * e)
          = Cc (sg N α)⁻¹ * (Cc (sg N α) * T N) - Cc (sg N α)⁻¹ * Cc e := by
            rw [← mul_assoc, Cc_mul_Cc, inv_mul_cancel₀ hβ0, Cc_one, one_mul, Cc_mul_Cc]
        _ = Cc (sg N α)⁻¹ * (z - T N) * bLM α := by
            rw [← mul_sub, hTN, add_sub_cancel_left, mul_assoc]
    · have h2 := T_add_two α (N + 1)
      rw [show N + 1 + 2 = 2 * -(j : ℤ) + 1 by rw [hN]; ring] at h2
      have hTN : Cc (sg (N + 1) α) * T (N + 1) = Cc e' * T 1 + (z' - T (N + 1)) * bLM α := by
        rw [sub_mul, ← hz', h2]; abel
      calc (T (N + 1) : SkewLaurent k) - Cc ((sg (N + 1) α)⁻¹ * e') * T 1
          = Cc (sg (N + 1) α)⁻¹ * (Cc (sg (N + 1) α) * T (N + 1))
              - Cc (sg (N + 1) α)⁻¹ * (Cc e' * T 1) := by
            rw [← mul_assoc, Cc_mul_Cc, inv_mul_cancel₀ hβ0', Cc_one, one_mul, ← mul_assoc,
              Cc_mul_Cc]
        _ = Cc (sg (N + 1) α)⁻¹ * (z' - T (N + 1)) * bLM α := by
            rw [← mul_sub, hTN, add_sub_cancel_left, mul_assoc]


theorem Cc_sub' (a b : k) : (Cc (a - b) : SkewLaurent k) = Cc a - Cc b :=
  map_sub (singleOneRingHom : k →+* SkewLaurent k) a b

theorem Cc_neg' (a : k) : (Cc (-a) : SkewLaurent k) = -Cc a :=
  map_neg (singleOneRingHom : k →+* SkewLaurent k) a

theorem width_bLM (h0 : α ≠ 0) : width (bLM α) = 2 := by
  have hc : ∀ n, cf (bLM α) n = (if n = 2 then 1 else 0) - (if n = 0 then α else 0) := fun n => by
    simp [bLM]
  have hs : SuppIn (bLM α) 0 2 := fun n hn => by
    rw [hc] at hn; split_ifs at hn <;> simp_all
  have hne : bLM α ≠ 0 := fun h => by simpa [h] using hc 2
  have hd : deg (bLM α) = 2 :=
    le_antisymm (hs.deg_le hne) (le_deg (by rw [hc]; simp))
  have ho : ord (bLM α) = 0 :=
    le_antisymm (ord_le (by rw [hc]; simpa using h0)) (hs.le_ord hne)
  simp [width, hd, ho]

theorem false_of_mul_bLM (h0 : α ≠ 0) {F Z : SkewLaurent k} (hF : F ≠ 0) (hs : SuppIn F 0 1)
    (h : F = Z * bLM α) : False := by
  have hZ : Z ≠ 0 := by rintro rfl; exact hF (by rw [h, zero_mul])
  have hb : bLM α ≠ 0 := fun hb => by have := width_bLM α h0; rw [hb] at this; simp [width, deg, ord, zsupp] at this
  have h1 := hs.width_le
  rw [h, width_mul hZ hb, width_bLM α h0] at h1
  omega

/-- A twisted Laurent polynomial ring over a field with some
`α ∉ {0, 1}` does not have stable range 1. -/
theorem not_isStableRange1 (h0 : α ≠ 0) (h1 : α ≠ 1) : ¬ IsStableRange1 (SkewLaurent k) := by
  set v : k := (α - 1)⁻¹ with hv
  have hv1 : v * α - v = 1 := by
    rw [← mul_sub_one, hv, inv_mul_cancel₀ (sub_ne_zero.mpr h1)]
  set a : SkewLaurent k := T 0 + T 1 with ha
  set x : SkewLaurent k := Cc (-v) + Cc v * T 1 with hx
  set b : SkewLaurent k := -(Cc v) * bLM α with hb
  have hxab : x * a + b = 1 := by
    have e1 : (T 1 : SkewLaurent k) * T 1 = T 2 := by rw [T_mul_T]; norm_num
    rw [ha, hx, hb, bLM, T_zero]
    simp only [mul_add, add_mul, mul_one, mul_assoc, e1, mul_sub, neg_mul, Cc_mul_Cc, Cc_neg']
    rw [← Cc_one, ← hv1, Cc_sub']
    abel
  intro hsr
  obtain ⟨y, hy⟩ := hsr a b x hxab
  have hw0 : a + y * b ≠ 0 := hy.ne_zero
  have hw := eq_single_of_width_eq_zero hw0 (width_eq_zero_of_isUnit hy)
  set m := deg (a + y * b)
  set c := cf (a + y * b) m
  have hc : c ≠ 0 := cf_deg_ne_zero hw0
  rw [single_eq_Cc_mul_T] at hw
  -- `a - c tᵐ ∈ R b`
  have hrel : a - Cc c * T m = (y * Cc v) * bLM α := by
    rw [← hw, hb]; noncomm_ring
  have h1cf : ∀ n, cf (1 : SkewLaurent k) n = if n = 0 then 1 else 0 := fun n => by
    rw [← T_zero, cf_T]
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' m
  · obtain ⟨⟨e, he, z, hz⟩, -⟩ | h := exists_T α j
    swap; · exact h0 h
    rw [← hj] at hz
    have hF : a - Cc (c * e) = (y * Cc v + Cc c * z) * bLM α := by
      rw [add_mul, ← hrel, mul_assoc, ← hz, ← Cc_mul_Cc]; noncomm_ring
    have hcf : ∀ n, cf (a - Cc (c * e)) n
        = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - (if n = 0 then c * e else 0) := by
      intro n; simp [ha, h1cf]
    refine false_of_mul_bLM α h0 (fun h => ?_) (fun n hn => ?_) hF
    · have := hcf 1; rw [h] at this; simp at this
    · rw [hcf] at hn; split_ifs at hn <;> simp_all
  · obtain ⟨-, ⟨e, he, z, hz⟩⟩ | h := exists_T α j
    swap; · exact h0 h
    rw [← hj] at hz
    have hF : a - Cc (c * e) * T 1 = (y * Cc v + Cc c * z) * bLM α := by
      rw [add_mul, ← hrel, mul_assoc, ← hz, ← Cc_mul_Cc]; noncomm_ring
    have hcf : ∀ n, cf (a - Cc (c * e) * T 1) n
        = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - (if n = 1 then c * e else 0) := by
      intro n; simp [ha, cf_Cc_mul_T, h1cf]
    refine false_of_mul_bLM α h0 (fun h => ?_) (fun n hn => ?_) hF
    · have := hcf 0; rw [h] at this; simp at this
    · rw [hcf] at hn; split_ifs at hn <;> simp_all

end LM

end SkewLaurent

end DartLean
