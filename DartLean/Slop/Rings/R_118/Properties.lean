module

public import DartLean.Slop.Rings.R_118.Def
public import DartLean.Slop.Rings.R_118.LeftDivision
public import DartLean.Slop.Rings.R_118.FFD
public import DartLean.Slop.Rings.R_118.MaxRingCamilloPair
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.Rings.R_118.Simplicity
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Rings.R_118.RightOreFailure
public import DartLean.Slop.Rings.R_118.OrePolyWeakAlgorithm
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

/-! # `R_118`: ring-property facts

Proofs of `P_m` facts about `R_118` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `R_118` × `PROP_000003` (simple): `true`

DaRT records `PROP_000003` for `RING_000118` as `true`, cited to `CITE_000710` (Cohn, Proc.
Amer. Math. Soc. **66** (1977) §5 p. 221) on the left and by symmetry on the right.

`P_3 R := IsSimpleRing R`.  All of the content is
`OrePoly.isSimpleRing_of_not_inner` (`OrePolySimple.lean`):

> If `char K = 0`, `σδ = δσ`, and `δ` is not inner on `im σᵐ` for any `m`, then `K[t; σ, δ]` is
> simple.

(a minimal-degree monic `g` in a nonzero ideal satisfies `g·b = σ^{deg g}(b)·g`; its
`t^{deg g − 1}`-coefficient exhibits `δ` as inner on `im σ^{deg g − 1}` unless `deg g = 0`).
This cell is the only consumer of `Param.charZero`, `Param.comm` and `Param.delta_not_inner`, and
it does not use `Param.alpha_not_surjective`. -/

/-- **`PROP_000003` ("simple") holds for every `R_118.Gen prm`**:
`OrePoly.isSimpleRing_of_not_inner` applied to `Param.comm`, `Param.delta_not_inner` and
`Param.charZero`. -/
theorem P_3_R_118_of_param (prm : R_118.Param.{u}) :
    P_3 (R_118.Gen prm) :=
  R_118.instIsSimpleRing prm

/-- **`RING_000118` is simple** (`PROP_000003`, both sides: `P_3` is symmetric). -/
@[dart_ring_property]
theorem P_3_R_118 : P_3 R_118 := P_3_R_118_of_param _

end

section

universe u

/-! ### `R_118` × `PROP_000027` (stable range 1): `false`

`R = K[t; α, δ]` is a domain with `α` injective, so degrees add and units have degree `0`.
With `a = t`, `b = 1 + t²`, `x = -t` we get `x a + b = 1`, but `t + y (1 + t²)` is never a unit:
for `y = 0` it is `t`, for `y ≠ 0` its degree is `deg y + 2 ≥ 2`. -/

theorem not_P_27_R_118_of_param (prm : R_118.Param.{u}) : ¬ P_27 (R_118.Gen prm) := by
  intro h0
  have h : ∀ a b x : OrePoly prm.δ, x * a + b = 1 → ∃ y : OrePoly prm.δ, IsUnit (a + y * b) := h0
  have hσ : Function.Injective prm.α := prm.alpha_injective
  let δ := prm.δ
  let t : OrePoly δ := OrePoly.X δ
  have ht2 : OrePoly.natDegree δ (t * t) = 2 := by
    rw [OrePoly.natDegree_mul δ hσ (OrePoly.X_ne_zero δ) (OrePoly.X_ne_zero δ)]
    simp
  have hb : OrePoly.natDegree δ (1 + t * t) = 2 := by
    have h1 : OrePoly.natDegree δ (t * t) ≤ max (OrePoly.natDegree δ (1 + t * t))
        (OrePoly.natDegree δ (1 : OrePoly δ)) := by
      have := OrePoly.natDegree_sub_le δ (1 + t * t) 1
      simpa using this
    have h2 : OrePoly.natDegree δ (1 + t * t) ≤ 2 := by
      refine (OrePoly.natDegree_add_le δ _ _).trans ?_
      rw [ht2]; simp
    simp only [OrePoly.natDegree_one] at h1
    omega
  have hb0 : (1 + t * t : OrePoly δ) ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb
  obtain ⟨y, hy⟩ := h t (1 + t * t) (-t) (by
    change -t * t + (1 + t * t) = 1
    noncomm_ring)
  have hy' : IsUnit (t + y * (1 + t * t) : OrePoly δ) := hy
  have h00 := OrePoly.natDegree_eq_zero_of_isUnit δ hσ hy'
  have : NoZeroDivisors (OrePoly δ) := OrePoly.noZeroDivisors_of_injective δ hσ
  by_cases hy0 : y = 0
  · subst hy0
    simp only [zero_mul, add_zero] at h00
    simp [t] at h00
  · have hyb : OrePoly.natDegree δ (y * (1 + t * t)) = OrePoly.natDegree δ y + 2 := by
      rw [OrePoly.natDegree_mul δ hσ hy0 hb0, hb]
    have hne : y * (1 + t * t) ≠ 0 := mul_ne_zero hy0 hb0
    have hc := OrePoly.coeff_natDegree δ (y * (1 + t * t))
    have hlc := OrePoly.leadingCoeff_ne_zero δ hne
    have hX : OrePoly.coeff δ t (OrePoly.natDegree δ (y * (1 + t * t))) = 0 := by
      apply OrePoly.coeff_eq_zero_of_natDegree_lt
      have hyb' := hyb
      simp only [t] at hyb' ⊢
      rw [OrePoly.natDegree_X]
      omega
    have : OrePoly.coeff δ (t + y * (1 + t * t)) (OrePoly.natDegree δ (y * (1 + t * t))) ≠ 0 := by
      rw [OrePoly.coeff_add, hX, zero_add, hc]; exact hlc
    have hle := OrePoly.le_natDegree_of_ne_zero δ this
    omega

/-- **`RING_000118` does not have stable range 1** (`PROP_000027`, symmetric). -/
@[dart_ring_property]
theorem not_P_27_R_118 : ¬ P_27 R_118 := not_P_27_R_118_of_param _

end

section

universe u

/-! ### `R_118` × `PROP_000064` (Noetherian): left yes, right no

DaRT records `PROP_000064` for `RING_000118` with `has_on_left = true` and `has_on_right = false`
(cited to `CITE_000710`).

* **Left.** A principal left ideal ring (`R_118.instIsPrincipalIdealRing`, `LeftDivision.lean`)
  is left Noetherian (`PrincipalIdealRing.isNoetherianRing`).  No `Param` hypothesis beyond
  "`K` is a division ring" is used.
* **Right.** Fix `c ∈ K ∖ α(K)` (`Param.exists_notMem_range_alpha`).  The chain of right ideals
  `J_N := Σ_{n=0}^{N} tⁿ·(c·t)·R` (`OrePoly.rightIdealChain`, as left ideals of `Rᵐᵒᵖ`) is
  strictly increasing: `t^{N+1}(c·t) ∈ J_N` would give a nontrivial right linear relation among
  the `tⁿ(c·t)`, which collapses onto `t·R ∩ (c·t)·R = 0` (`OrePoly.X_mul_ne_C_mul_X_mul`,
  `RightOreFailure.lean`).  The explicit chain avoids Goldie's theorem; the literature route is
  Rowen, *Ring Theory I*, Prop. 1.6.22 (p. 95: `σ` onto ⟺ principal right ideal domain ⟺ right
  Ore) with Cohn, *Skew Field Constructions*, Prop. 1.3.2 (p. 14: a right Noetherian domain is
  right Ore). -/

/-- **Every `R_118.Gen prm` is left Noetherian**: it is a principal left ideal ring. -/
theorem P_64_left_R_118_of_param (prm : R_118.Param.{u}) :
    P_64.left (R_118.Gen prm) :=
  PrincipalIdealRing.isNoetherianRing (R := R_118.Gen prm)

/-- **No `R_118.Gen prm` is right Noetherian**: the chain `J_N = Σ_{n ≤ N} tⁿ·(c·t)·R`,
`c ∈ K ∖ α(K)`, of right ideals is strictly increasing (`R_118.not_isNoetherianRing_op`). -/
theorem not_P_64_right_R_118_of_param (prm : R_118.Param.{u}) :
    ¬ P_64.right (R_118.Gen prm) :=
  R_118.not_isNoetherianRing_op prm

/-- **`RING_000118` is left Noetherian** (`PROP_000064` on the left). -/
@[dart_ring_property]
theorem P_64_left_R_118 : P_64.left R_118 := P_64_left_R_118_of_param _

/-- **`RING_000118` is not right Noetherian** (`PROP_000064` on the right). -/
@[dart_ring_property]
theorem not_P_64_right_R_118 : ¬ P_64.right R_118 := not_P_64_right_R_118_of_param _

end

section

universe u

/-- **Every member of the `RING_000118` family is a right free ideal ring** (`PROP_000093` on the
right): the degree filtration of `K[t; α, δ]` over a division ring has Cohn's right weak
algorithm (`OrePoly.hasWeakAlgorithm_op`), so every right ideal is free and the ring has IBN
(Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Thm. 2.4.6). -/
theorem P_93_right_R_118_of_param (prm : R_118.Param.{u}) : P_93.right (R_118.Gen prm) :=
  OrePoly.P_93_right_orePoly prm.δ

/-- **`RING_000118` is a right free ideal ring** (`PROP_000093`, right). -/
@[dart_ring_property]
theorem P_93_right_R_118 : P_93.right R_118 := P_93_right_R_118_of_param _

end

section

/-! ### `PROP_000094` ("Ore ring") fails on the right for `RING_000118`

For `c ∉ im α`, `t·R ∩ (c·t)·R = 0` (`R_118.X_mul_ne_C_mul_X_mul`), while `t` and `c·t` are
nonzero elements of a domain; a right Ore condition for them would give a nonzero common
multiple. -/

@[dart_ring_property]
theorem not_P_94_right_R_118 : ¬ P_94.right R_118 := by
  rintro ⟨inst⟩
  obtain ⟨c, hc⟩ := R_118.Param.exists_notMem_range_alpha R_118.Param.cohnOp
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, map_zero _⟩
  have hX : (R_118.X R_118.Param.cohnOp : R_118) ≠ 0 := OrePoly.X_ne_zero _
  have hCX : (R_118.C R_118.Param.cohnOp c * R_118.X R_118.Param.cohnOp : R_118) ≠ 0 :=
    mul_ne_zero (M₀ := R_118) (OrePoly.C_ne_zero _ hc0) hX
  have hmem : MulOpposite.op (R_118.C R_118.Param.cohnOp c * R_118.X R_118.Param.cohnOp)
      ∈ nonZeroDivisors R_118ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hCX (MulOpposite.op_injective h))
  have he := OreLocalization.ore_eq (S := nonZeroDivisors R_118ᵐᵒᵖ)
    (MulOpposite.op (R_118.X R_118.Param.cohnOp)) ⟨_, hmem⟩
  set s' := OreLocalization.oreDenom (S := nonZeroDivisors R_118ᵐᵒᵖ)
    (MulOpposite.op (R_118.X R_118.Param.cohnOp)) ⟨_, hmem⟩ with hs'
  set n := OreLocalization.oreNum (S := nonZeroDivisors R_118ᵐᵒᵖ)
    (MulOpposite.op (R_118.X R_118.Param.cohnOp)) ⟨_, hmem⟩ with hn
  have he' : (show R_118 from R_118.X R_118.Param.cohnOp) * (s' : R_118ᵐᵒᵖ).unop
      = (show R_118 from R_118.C R_118.Param.cohnOp c * R_118.X R_118.Param.cohnOp) * n.unop :=
    congrArg MulOpposite.unop he
  have hs0 : (s' : R_118ᵐᵒᵖ).unop ≠ 0 := fun h =>
    (nonZeroDivisors.coe_ne_zero s') (MulOpposite.unop_injective h)
  have hn0 : n.unop ≠ 0 := by
    intro h
    rw [h, mul_zero] at he'
    exact (mul_ne_zero (M₀ := R_118) hX hs0) he'
  rw [mul_assoc] at he'
  exact R_118.X_mul_ne_C_mul_X_mul R_118.Param.cohnOp hc hn0 he'

end

section

universe u

/-! ### `RING_000118` is not a left max ring (`PROP_000148`)

In `R = K[t; α, δ]` (`t a = α(a) t + δ(a)`):

* `R t` is a maximal left ideal: by left division `x = q t + c` with `c ∈ K`, and `c ≠ 0` when
  `x ∉ R t`, so `c⁻¹ x - c⁻¹ q t = 1`;
* `1 ∉ t R + R t` as soon as `1 ∉ δ(K)`: the constant coefficient of `t x + y t` is `δ(x₀)`;

so Camillo's two-element test (`R_118.not_P_148_left`, `a = b = t`) applies.  For
Cohn's witness `1 ∉ δ(K)` is `R_118.Witness.deltaK_ne_one` (`FFD.lean`).
-/

/-- In `k[t; σ, δ]`, the constant coefficient of `y t` vanishes. -/
theorem OrePoly.coeff_mul_X_zero {k : Type u} [Ring k] {σ : k →+* k} (δ : OreDerivation k σ)
    (y : OrePoly δ) : OrePoly.coeff δ (y * OrePoly.X δ) 0 = 0 := by
  rw [OrePoly.coeff_mul]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← pow_succ, OrePoly.X_pow, OrePoly.coeff_monomial]
  simp

namespace R_118

variable (prm : Param.{u})

/-- `R t` is a maximal left ideal of `K[t; α, δ]`. -/
theorem exists_mul_add_mul_X_eq_one (x : R_118.Gen prm) (hx : ¬ ∃ q, x = q * X prm) :
    ∃ a b : R_118.Gen prm, a * x + b * X prm = 1 := by
  have hX : (X prm : R_118.Gen prm) ≠ 0 := OrePoly.X_ne_zero prm.δ
  obtain ⟨q, r, hqr, hr⟩ := exists_leftDiv prm hX x
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hx ⟨q, by rw [hqr, add_zero]⟩
  have hdeg : natDegree prm r = 0 := by
    have : natDegree prm (X prm) = 1 := OrePoly.natDegree_X prm.δ
    have := hr.resolve_left hr0
    omega
  have hrC : r = C prm (coeff prm r 0) := OrePoly.eq_C_of_natDegree_eq_zero prm.δ hdeg
  set c := coeff prm r 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    exact hr0 (by rw [hrC, h, map_zero])
  refine ⟨C prm c⁻¹, -(C prm c⁻¹ * q), ?_⟩
  rw [hqr, hrC, mul_add, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  noncomm_ring

/-- `1 ∉ t R + R t` when `1 ∉ δ(K)`. -/
theorem X_mul_add_mul_X_ne_one (hδ : ∀ c : prm.K, prm.δ c ≠ 1) (x y : R_118.Gen prm) :
    X prm * x + y * X prm ≠ 1 := by
  intro h
  let x' : OrePoly prm.δ := x
  let y' : OrePoly prm.δ := y
  have h0 : OrePoly.coeff prm.δ (OrePoly.X prm.δ * x' + y' * OrePoly.X prm.δ) 0 =
      OrePoly.coeff prm.δ (OrePoly.C prm.δ 1) 0 := by
    rw [map_one]; exact congrArg (fun f => coeff prm f 0) h
  rw [OrePoly.coeff_add, OrePoly.coeff_X_mul_zero, OrePoly.coeff_C_zero] at h0
  have h1 : OrePoly.coeff prm.δ (y' * OrePoly.X prm.δ) 0 = 0 := OrePoly.coeff_mul_X_zero prm.δ y'
  rw [h1, add_zero] at h0
  exact hδ _ h0

/-- **A member of the `RING_000118` family with `1 ∉ δ(K)` is not a left max ring.** -/
theorem not_P_148_left_of_forall_delta_ne_one (hδ : ∀ c : prm.K, prm.δ c ≠ 1) :
    ¬ P_148.left (R_118.Gen prm) := by
  refine R_118.not_P_148_left (t := X prm) (fun x hx => ?_)
    (exists_mul_add_mul_X_eq_one prm) (X_mul_add_mul_X_ne_one prm hδ)
  exact (mul_eq_zero.mp hx).resolve_right (OrePoly.X_ne_zero prm.δ)

end R_118

/-- **`RING_000118` is not a left max ring** (`PROP_000148`): `R t` is a maximal left ideal and
`1 ∉ t R + R t` (`R_118.Witness.deltaK_ne_one`), so Camillo's two-element test fails. -/
@[dart_ring_property]
theorem not_P_148_left_R_118 : ¬ P_148.left R_118 := by
  let _ := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
  exact R_118.not_P_148_left_of_forall_delta_ne_one R_118.Param.cohnOp
    (R_118.Witness.deltaK_ne_one R_118.Param.isUniversalFieldOfFractions_cohnOp)

end

section

universe u

/-- A universal field of fractions of a countable ring is countable: it is generated as a division
ring by the countable image of the ring (`IsUniversalFieldOfFractions.subfield_eq_top`), and the
division ring generated by a countable set is countable. -/
theorem FreeField.IsUniversalFieldOfFractions.countable {R : Type u} [Ring R] [Countable R]
    {K : Type u} [DivisionRing K] {ι : R →+* K} (h : FreeField.IsUniversalFieldOfFractions K ι) :
    Countable K := by
  have hs : (Set.range ι).Countable := Set.countable_range ι
  have htop : Subfield.closure (Set.range ι) = ⊤ :=
    h.subfield_eq_top fun r => Subfield.subset_closure ⟨r, rfl⟩
  have hle : Cardinal.mk (Subfield.closure (Set.range ι)) ≤ Cardinal.aleph0 := by
    refine (Subfield.cardinalMk_closure_le_max _).trans ?_
    exact max_le (Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype) le_rfl
  rw [htop] at hle
  have : Cardinal.mk (⊤ : Subfield K) = Cardinal.mk K :=
    Cardinal.mk_congr (Equiv.Set.univ K)
  rw [this] at hle
  exact Cardinal.mk_le_aleph0_iff.mp hle

/-- `ℚ⟨x_{ij}⟩` is countable (words in countably many letters with rational coefficients). -/
theorem countable_freeAlgebra_rat_nat_prod : Countable (FreeAlgebra ℚ (ℕ × ℕ)) := by
  have h1 : Countable (FreeMonoid (ℕ × ℕ)) :=
    Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℚ (FreeMonoid (ℕ × ℕ))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

/-- **`RING_000118` is countable (`PROP_000149`).**  `K = Dᵒᵖ`, `D = 𝔉(ℚ⟨x_{ij}⟩)`, is a universal
field of fractions of a countable ring, hence countable; and `K[t; α, δ]` is in bijection with the
finitely supported sequences `ℕ →₀ K`. -/
@[dart_ring_property]
theorem P_149_R_118 : P_149 R_118 := by
  dsimp [P_149]
  have hR := countable_freeAlgebra_rat_nat_prod
  have hK : Countable R_118.Param.cohnOp.K := by
    let := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
    exact FreeField.IsUniversalFieldOfFractions.countable
      (R := FreeAlgebra ℚ (ℕ × ℕ)) R_118.Param.isUniversalFieldOfFractions_cohnOp
  change Countable (ℕ →₀ R_118.Param.cohnOp.K)
  infer_instance

end

end DartLean
