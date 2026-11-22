module

public import DartLean.Slop.BaerStar.Completion
public import DartLean.Slop.Localization.MaximalQuotientRingNonsingular
public import DartLean.Slop.Annihilators.AWStarRing

@[expose] public section

/-! # `Ŝ ≅ Qʳ_max(A)`

Setting: `H : BaerDimData A` (a Baer \*-ring with the weak EP-axiom, `LP ~* RP` and a dimension
function `D`), `N = H.rank`, `Ŝ = H.Hat` its `N`-completion
(`DartLean/Slop/BaerStar/Completion.lean`).

`BaerDimData.hatEquiv : H.Hat ≃+* MaxRightQuotientRing A`, over `A`
(`hatEquiv_toHat : Φ (ŷ = a) = MaxRightQuotientRing.ofRing a`):

* `Φ ŷ = [J_ŷ, a ↦ ŷ a]` with `J_ŷ = {a | ŷ a ∈ A}` dense (E′4), in the `DenseHom` encoding of
  `Qʳ_max(A) = (Qˡ_max(Aᵐᵒᵖ))ᵐᵒᵖ`; a ring homomorphism (agreement on dense right ideals).
* injective: `ŷ J = 0` for a dense `J` forces `ŷ = 0` (E′4).
* surjective: for `q = [J, g]`, `g` right `A`-linear on the dense right ideal `J`,
  `g(z) = g(z) RP(z)` gives `N (g z) ≤ N z`; with projections `Pₙ ∈ J`, `D (1 - Pₙ) → 0`
  (E′4 (a)) the sequence `g(Pₙ)` is `N`-Cauchy with limit `ŷ`, and
  `N (g (Pₙ a) - g a) ≤ D (1 - Pₙ)` gives `ŷ a = lim g(Pₙ) a = g(a)` for every `a ∈ J`.

Consequently `Ŝ` is **von Neumann regular** (`isVonNeumannRegular_hat`): `A` has a proper
involution, hence is right nonsingular, and `Qʳ_max` of a right nonsingular ring is regular
(Johnson–Utumi, `MaxLeftQuotientRing.isVonNeumannRegular` on `Aᵐᵒᵖ`).  This is the route to
regularity of `Ŝ` — Goodearl's 19.6 does not apply because `A` itself is not regular.
-/

namespace DartLean

namespace BaerStar

open MulOpposite

namespace BaerDimData

variable {A : Type*} [Ring A] [StarRing A] (H : BaerDimData A)

/-- The value `ŷ a ∈ A` for `a ∈ J_ŷ` (junk otherwise). -/
noncomputable def val (y : H.Hat) (a : A) : A := by
  classical
  exact if h : ∃ s : A, y * H.toHat a = H.toHat s then h.choose else 0

theorem toHat_val {y : H.Hat} {a : Aᵐᵒᵖ} (ha : a ∈ H.dom y) :
    H.toHat (H.val y a.unop) = y * H.toHat a.unop := by
  classical
  have h : ∃ s : A, y * H.toHat a.unop = H.toHat s := ha
  unfold val
  split
  · next h' => exact h'.choose_spec.symm
  · next h' => exact absurd h h'

theorem val_eq {y : H.Hat} {a s : A} (h : y * H.toHat a = H.toHat s) : H.val y a = s :=
  H.toHat_injective (by
    have := H.toHat_val (a := op a) ⟨s, h⟩
    rw [unop_op] at this
    rw [this, h])

/-- `a ↦ ŷ a` on the dense right ideal `J_ŷ`, as a `DenseHom` of `Aᵐᵒᵖ`. -/
noncomputable def denseHom (y : H.Hat) : DenseHom Aᵐᵒᵖ where
  dom := H.dom y
  dense := H.isDenseLeftIdeal_dom y
  toFun a := op (H.val y a.unop)
  map_add' a ha b hb := by
    rw [← op_add]
    congr 1
    refine H.val_eq ?_
    rw [unop_add, map_add, mul_add, ← H.toHat_val ha, ← H.toHat_val hb, map_add]
  map_mul' r a ha := by
    rw [← op_unop r, ← op_mul]
    congr 1
    refine H.val_eq ?_
    rw [unop_mul, map_mul, ← mul_assoc, ← H.toHat_val ha, ← map_mul, unop_op]

theorem denseHom_toFun (y : H.Hat) (a : Aᵐᵒᵖ) : (H.denseHom y).toFun a = op (H.val y a.unop) :=
  rfl

/-- `Φ ŷ = [J_ŷ, a ↦ ŷ a]`, landing in `(Qˡ_max(Aᵐᵒᵖ))ᵐᵒᵖ = Qʳ_max(A)`. -/
noncomputable def toQ (y : H.Hat) : (MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖ :=
  op (MaxLeftQuotientRing.mk (H.denseHom y))

/-- **E′5**: `Φ : Ŝ → Qʳ_max(A)` is a ring homomorphism. -/
noncomputable def toQHom : H.Hat →+* (MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖ where
  toFun := H.toQ
  map_one' := by
    refine congrArg op (MaxLeftQuotientRing.mk_eq_mk.2 ⟨H.dom 1, H.isDenseLeftIdeal_dom 1,
      fun a _ => ?_⟩)
    change op (H.val 1 a.unop) = a
    rw [H.val_eq (s := a.unop) (one_mul _), op_unop]
  map_mul' x y := by
    change op (MaxLeftQuotientRing.mk (H.denseHom (x * y))) =
      op (MaxLeftQuotientRing.mk ((H.denseHom y).comp (H.denseHom x)))
    refine congrArg op (MaxLeftQuotientRing.mk_eq_mk.2 ⟨_, ((H.denseHom y).comp
      (H.denseHom x)).dense, fun a ha => ?_⟩)
    obtain ⟨hay, hax⟩ := ha
    change op (H.val (x * y) a.unop) = op (H.val x (unop (op (H.val y a.unop))))
    congr 1
    refine H.val_eq ?_
    have hax' : op (H.val y a.unop) ∈ H.dom x := hax
    have h1 := H.toHat_val hax'
    rw [unop_op] at h1
    rw [unop_op, h1, H.toHat_val hay, mul_assoc]
  map_zero' := by
    refine congrArg op (MaxLeftQuotientRing.mk_eq_mk.2 ⟨H.dom 0, H.isDenseLeftIdeal_dom 0,
      fun a _ => ?_⟩)
    change op (H.val 0 a.unop) = 0
    rw [H.val_eq (s := 0) (by rw [zero_mul, map_zero]), op_zero]
  map_add' x y := by
    change op (MaxLeftQuotientRing.mk (H.denseHom (x + y))) =
      op (MaxLeftQuotientRing.mk ((H.denseHom x).add (H.denseHom y)))
    refine congrArg op (MaxLeftQuotientRing.mk_eq_mk.2 ⟨_, ((H.denseHom x).add
      (H.denseHom y)).dense, fun a ha => ?_⟩)
    obtain ⟨hax, hay⟩ := ha
    change op (H.val (x + y) a.unop) = op (H.val x a.unop) + op (H.val y a.unop)
    rw [← op_add]
    congr 1
    refine H.val_eq ?_
    rw [map_add, H.toHat_val hax, H.toHat_val hay, add_mul]

theorem toQHom_apply (y : H.Hat) : H.toQHom y = op (MaxLeftQuotientRing.mk (H.denseHom y)) :=
  rfl

/-- **E′5, injectivity** (E′4: `ŷ J = 0` for dense `J` forces `ŷ = 0`). -/
theorem toQHom_injective : Function.Injective H.toQHom := by
  refine (injective_iff_map_eq_zero H.toQHom).2 fun y hy => ?_
  have hy' : op (MaxLeftQuotientRing.mk (H.denseHom y)) =
      op (MaxLeftQuotientRing.mk DenseHom.zero) := hy
  obtain ⟨E, hE, h⟩ := MaxLeftQuotientRing.mk_eq_mk.1 (op_injective hy')
  refine H.eq_zero_of_forall_mul_eq_zero (hE.inf (H.isDenseLeftIdeal_dom y)) fun a ha => ?_
  have h1 : op (H.val y a) = 0 := h (op a) ha.1
  rw [← unop_op a, ← H.toHat_val ha.2, unop_op, (op_eq_zero_iff _).1 h1, map_zero]

/-- On a dense right ideal, a right `A`-linear map `g` satisfies `N (g z) ≤ N z`
(`g z = g z · RP z`). -/
theorem rank_toFun_le (g : DenseHom Aᵐᵒᵖ) {z : Aᵐᵒᵖ} (hz : z ∈ g.dom) :
    H.rank (unop (g.toFun z)) ≤ H.rank (unop z) := by
  set t := H.rp (unop z) with ht
  have h0 : op (1 - t) * z = 0 := by
    rw [← op_unop z, ← op_mul, mul_sub, mul_one, ht, H.mul_rp, sub_self, op_zero]
  have h1 := g.map_mul' (op (1 - t)) z hz
  rw [h0, g.map_zero] at h1
  have h2 : unop (g.toFun z) * (1 - t) = 0 := by
    have := congrArg unop h1.symm
    rwa [unop_mul, unop_op, unop_zero] at this
  have h3 : unop (g.toFun z) = unop (g.toFun z) * t := by
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact h2
  calc H.rank (unop (g.toFun z)) = H.rank (unop (g.toFun z) * t) := by rw [← h3]
    _ ≤ H.rank t := H.rank.mul_le_right _ _
    _ = H.rank (unop z) := by rw [H.rank_proj (H.isStarProjection_rp _), rank_eq_D_rp]

/-- **E′5, surjectivity**. -/
theorem toQHom_surjective : Function.Surjective H.toQHom := by
  intro q
  obtain ⟨g, hg⟩ := MaxLeftQuotientRing.mk_surjective (unop q)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose P hP hPJ hPD using fun n : ℕ => H.exists_proj_of_isDenseLeftIdeal g.dense (hpos n)
  set u : ℕ → H.Hat := fun n => H.toHat (unop (g.toFun (op (P n)))) with hu
  -- `N (1 - P n) < 1 / (n + 1)`
  have hPN : ∀ n, H.rank (1 - P n) < 1 / (n + 1) := fun n => by
    rw [H.rank_proj (hP n).one_sub]; exact hPD n
  have hdist : ∀ m n, dist (u m) (u n) ≤ 1 / (m + 1) + 1 / (n + 1) := fun m n => by
    rw [hu, H.dist_toHat, ← unop_sub, ← g.map_sub (hPJ m) (hPJ n)]
    refine (H.rank_toFun_le g (g.dom.sub_mem (hPJ m) (hPJ n))).trans ?_
    rw [unop_sub, unop_op, unop_op,
      show P m - P n = -(1 - P m) + (1 - P n) by abel]
    refine (H.rank.add_le _ _).trans ?_
    rw [H.rank.map_neg]
    linarith [hPN m, hPN n]
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn => (hdist n N).trans_lt ?_⟩
    have : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- `ŷ a = g a` on `J = dom g`
  have hval : ∀ a ∈ g.dom, y * H.toHat (unop a) = H.toHat (unop (g.toFun a)) := by
    intro a ha
    have h1 := hy.mul_const (H.toHat (unop a))
    refine tendsto_nhds_unique h1 ?_
    have hmem : ∀ n, a * op (P n) ∈ g.dom := fun n => g.dom.smul_mem a (hPJ n)
    have heq : ∀ n, u n * H.toHat (unop a) = H.toHat (unop (g.toFun (a * op (P n)))) :=
      fun n => by
        rw [hu, ← map_mul, g.map_mul' a _ (hPJ n), unop_mul]
    refine (tendsto_iff_dist_tendsto_zero.2 ?_).congr' (Filter.Eventually.of_forall
      fun n => (heq n).symm)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [H.dist_toHat, ← unop_sub, ← g.map_sub (hmem n) ha]
    refine (H.rank_toFun_le g (g.dom.sub_mem (hmem n) ha)).trans ?_
    rw [unop_sub, unop_mul, unop_op, ← one_mul (unop a), ← mul_assoc, ← sub_mul, mul_one]
    refine (H.rank.mul_le_left _ _).trans ?_
    rw [← neg_sub, H.rank.map_neg]
    exact (hPN n).le
  refine ⟨y, ?_⟩
  rw [toQHom_apply, ← op_unop q, ← hg]
  refine congrArg op (MaxLeftQuotientRing.mk_eq_mk.2 ⟨g.dom, g.dense, fun a ha => ?_⟩)
  change op (H.val y a.unop) = g.toFun a
  rw [H.val_eq (hval a ha), op_unop]

/-- The rank completion `Ŝ` of `A` is (isomorphic to) Utumi's maximal right
quotient ring `Qʳ_max(A)`. -/
noncomputable def hatEquiv : H.Hat ≃+* MaxRightQuotientRing A :=
  RingEquiv.ofBijective H.toQHom ⟨H.toQHom_injective, H.toQHom_surjective⟩

/-- The isomorphism is over `A`. -/
theorem hatEquiv_toHat (a : A) : H.hatEquiv (H.toHat a) = MaxRightQuotientRing.ofRing a := by
  change op (MaxLeftQuotientRing.mk (H.denseHom (H.toHat a))) =
    op (MaxLeftQuotientRing.mk (DenseHom.ofElem (op a)))
  refine congrArg op (MaxLeftQuotientRing.mk_eq_mk.2 ⟨H.dom (H.toHat a),
    H.isDenseLeftIdeal_dom _, fun b _ => ?_⟩)
  change op (H.val (H.toHat a) b.unop) = b * op a
  rw [H.val_eq (s := a * b.unop) (map_mul _ _ _).symm, op_mul, op_unop]

/-- A Baer \*-ring is right nonsingular (its involution is proper). -/
theorem _root_.DartLean.BaerStar.isLeftNonsingular_op_of_isBaerStarRing (hB : IsBaerStarRing A) :
    IsLeftNonsingular Aᵐᵒᵖ :=
  isLeftNonsingular_op_of_star_mul_self fun _ hx => hB.eq_zero_of_star_mul_self hx

/-- **`Ŝ` is von Neumann regular** (via `Ŝ ≅ Qʳ_max(A)` and Johnson–Utumi). -/
theorem isVonNeumannRegular_hat : IsVonNeumannRegular H.Hat := by
  have hQ : IsVonNeumannRegular (MaxLeftQuotientRing Aᵐᵒᵖ)ᵐᵒᵖ :=
    PseudoRankFunction.isVonNeumannRegular_op (MaxLeftQuotientRing.isVonNeumannRegular
      (isLeftNonsingular_op_of_isBaerStarRing H.baer))
  intro x
  obtain ⟨z, hz⟩ := hQ (H.toQHom x)
  obtain ⟨w, rfl⟩ := H.toQHom_surjective z
  exact ⟨w, H.toQHom_injective (by rw [map_mul, map_mul]; exact hz)⟩

end BaerDimData

end BaerStar

end DartLean
