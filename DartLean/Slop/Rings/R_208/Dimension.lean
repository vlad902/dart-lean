module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import DartLean.Slop.Rings.R_208.Properties

@[expose] public section

namespace DartLean

/-- **`#R_208 = 𝔠`** (DART `DIM_000003`): a countably infinite product of nontrivial countable
rings. -/
@[dart_ring_fact]
theorem R_208_card_eq : Cardinal.mk R_208 = Cardinal.continuum := by
  have hc : ∀ n : ℕ, Countable (Factor208 (n + 1)) := fun n =>
    haveI : Countable (Poly208 (n + 1)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      refine (MvPolynomial.cardinalMk_le_max (σ := Fin (n + 1)) (R := Polynomial ℚ)).trans ?_
      simp only [Cardinal.mk_fintype, Fintype.card_fin, sup_le_iff]
      refine ⟨⟨?_, ?_⟩, le_rfl⟩
      · exact (Polynomial.cardinalMk_le_max (R := ℚ)).trans (by simp)
      · exact Cardinal.mk_lt_aleph0.le
    (Ideal.Quotient.mk_surjective (I := I_208 (n + 1))).countable
  exact mk_pi_eq_continuum (fun n : ℕ => Factor208 (n + 1))
    (fun n => (Cardinal.mk_le_aleph0 (α := Factor208 (n + 1))).trans Cardinal.aleph0_le_continuum)

/-- Setting `x := 0` maps the factor `ℚ[x, y₁, …, yₙ]/(xyᵢ)` onto `ℚ[y₁, …, yₙ]`. -/
noncomputable def factor208ToPoly (n : ℕ) : Factor208 n →+* MvPolynomial (Fin n) ℚ :=
  Ideal.Quotient.lift (I_208 n) (MvPolynomial.map (Polynomial.evalRingHom 0)) fun a ha => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) ha
    rintro _ ⟨i, rfl⟩
    simp [x208]

theorem factor208ToPoly_surjective (n : ℕ) : Function.Surjective (factor208ToPoly n) := by
  intro p
  obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective _
    (fun a => ⟨Polynomial.C a, by simp⟩ : Function.Surjective (Polynomial.evalRingHom (0 : ℚ))) p
  exact ⟨Ideal.Quotient.mk _ q, rfl⟩

/-- **`ringKrullDim R_208 = ⊤`** (`DIM_000001`): the `n`-th factor `ℚ[x, y₁, …, y_{n+1}]/(xyᵢ)`
maps onto `ℚ[y₁, …, y_{n+1}]` (`x ↦ 0`), of dimension `n + 1`, and the product maps onto each
factor. -/
@[dart_ring_fact]
theorem R_208_krullDim_eq : ringClassicalKrullDim R_208 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun N => ?_
  change (N : WithBot ℕ∞) ≤ ringKrullDim (∀ n : ℕ, Factor208 (n + 1))
  have h1 : ringKrullDim (MvPolynomial (Fin (N + 1)) ℚ)
      ≤ ringKrullDim (∀ n : ℕ, Factor208 (n + 1)) :=
    ringKrullDim_le_of_surjective
      ((factor208ToPoly (N + 1)).comp (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) N))
      ((factor208ToPoly_surjective (N + 1)).comp fun y =>
        ⟨Pi.single (M := fun n : ℕ => Factor208 (n + 1)) N y, by simp⟩)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h1
  refine le_trans ?_ h1
  exact_mod_cast Nat.le_succ N

/-! ### Weak and global dimension `∞`

The first factor `R₁ = ℚ[x, y]/(xy)` has the annihilator pair `ann x = (y)`, `ann y = (x)`; in the
product this becomes the pair `a = (x, 0, 0, …)`, `b = (y, 1, 1, …)`, so Osofsky's Case A
(`GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair`) applies to `R_208` directly. -/

namespace R_208

open MvPolynomial R_208 BadRelation

theorem mem_span_yy_of_mul_xx {r : Factor208 1} (h : r * xx 1 = 0) :
    ∃ s, r = s * yy 0 := by
  have hB : phiB 1 r = 0 := by
    have := congrArg (phiB 1) h
    rw [map_mul, phiB_xx, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right Polynomial.X_ne_zero
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hf : f ∈ B_208 1 := mem_B_208_iff.mpr hB
  rw [B_208, Set.range_unique, Ideal.mem_span_singleton'] at hf
  obtain ⟨g, rfl⟩ := hf
  exact ⟨Ideal.Quotient.mk _ g, by rw [map_mul]; rfl⟩

theorem mem_span_xx_of_mul_yy {r : Factor208 1} (h : r * yy 0 = 0) :
    ∃ s, r = s * xx 1 := by
  have hA : phiA 1 r = 0 := by
    have := congrArg (phiA 1) h
    rw [map_mul, phiA_yy, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (MvPolynomial.X_ne_zero _)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hf : f ∈ A_208 1 := mem_A_208_iff.mpr hA
  rw [A_208, Ideal.mem_span_singleton'] at hf
  obtain ⟨g, rfl⟩ := hf
  exact ⟨Ideal.Quotient.mk _ g, by rw [map_mul]; rfl⟩

/-- `b = (y, 1, 1, …)`. -/
noncomputable def bb : R_208 := Function.update (1 : R_208) 0 (yy 0)

theorem aa_zero : DartLean.R_208.g 0 = xx 1 := Pi.single_eq_same _ _
theorem aa_succ (n : ℕ) : DartLean.R_208.g (n + 1) = 0 := Pi.single_eq_of_ne (Nat.succ_ne_zero n) _
theorem bb_zero : bb 0 = yy 0 := Function.update_self _ _ _
theorem bb_succ (n : ℕ) : bb (n + 1) = 1 := Function.update_of_ne (Nat.succ_ne_zero n) _ _

theorem aa_mul_bb : DartLean.R_208.g * bb = 0 := funext fun n => by
  rcases n with _ | n
  · change DartLean.R_208.g 0 * bb 0 = 0
    rw [aa_zero, bb_zero, xx_mul_yy]
  · change DartLean.R_208.g (n + 1) * bb (n + 1) = 0
    rw [aa_succ, zero_mul]

theorem ann_aa : ann DartLean.R_208.g = Ideal.span {bb} := by
  ext r
  rw [mem_ann, Ideal.mem_span_singleton']
  constructor
  · intro h
    obtain ⟨s, hs⟩ := mem_span_yy_of_mul_xx (r := r 0) (by
      have := congrFun h 0
      rwa [Pi.mul_apply, aa_zero] at this)
    refine ⟨Function.update r 0 s, funext fun n => ?_⟩
    rcases n with _ | n
    · rw [Pi.mul_apply, Function.update_self, bb_zero, hs]
    · rw [Pi.mul_apply, Function.update_of_ne (Nat.succ_ne_zero n), bb_succ, mul_one]
  · rintro ⟨s, rfl⟩
    rw [mul_assoc, mul_comm bb DartLean.R_208.g, aa_mul_bb, mul_zero]

theorem ann_bb : ann bb = Ideal.span {DartLean.R_208.g} := by
  ext r
  rw [mem_ann, Ideal.mem_span_singleton']
  constructor
  · intro h
    obtain ⟨s, hs⟩ := mem_span_xx_of_mul_yy (r := r 0) (by
      have := congrFun h 0
      rwa [Pi.mul_apply, bb_zero] at this)
    refine ⟨Function.update r 0 s, funext fun n => ?_⟩
    rcases n with _ | n
    · rw [Pi.mul_apply, aa_zero, hs, Function.update_self]
    · have := congrFun h (n + 1)
      rw [Pi.mul_apply, bb_succ, mul_one] at this
      rw [Pi.mul_apply, aa_succ, mul_zero, this]
      rfl
  · rintro ⟨s, rfl⟩
    rw [mul_assoc, aa_mul_bb, mul_zero]

/-- Evaluation of the first coordinate at the origin kills `a` and `b`. -/
noncomputable def χ : R_208 →+* ℚ := (ev0 1).comp (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) 0)

theorem span_sup_ne_top : Ideal.span {DartLean.R_208.g} ⊔ Ideal.span {bb} ≠ ⊤ := by
  intro h
  have hle : Ideal.span {DartLean.R_208.g} ⊔ Ideal.span {bb} ≤ RingHom.ker χ := by
    rw [sup_le_iff, Ideal.span_le, Ideal.span_le, Set.singleton_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · change ev0 1 (DartLean.R_208.g 0) = 0
      rw [aa_zero, ev0]
      simp
    · change ev0 1 (bb 0) = 0
      rw [bb_zero, ev0]
      simp
  rw [h] at hle
  have h1 := hle (Submodule.mem_top (x := (1 : R_208)))
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end R_208

/-- **`DIM_000005` for `RING_000208`: weak global dimension `∞`** — Osofsky's annihilator pair
`a = (x, 0, 0, …)`, `b = (y, 1, 1, …)` coming from the factor `ℚ[x, y]/(xy)`. -/
@[dart_ring_fact]
theorem R_208_weakGlobalDim_eq : weakGlobalDim R_208 = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair R_208.ann_aa R_208.ann_bb
    R_208.span_sup_ne_top

/-- **`DIM_000004` for `RING_000208`: global dimension `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_208_globalDimension_eq : globalDimension.{0} R_208 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_208_weakGlobalDim_eq

end DartLean
