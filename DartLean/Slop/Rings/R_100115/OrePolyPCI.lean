module

public import DartLean.Slop.OreExtension.OrePolyDivision
public import DartLean.Slop.OreExtension.OrePolyRightOre
public import DartLean.Slop.RingTheorems.T_382
public import DartLean.Slop.RingTheorems.T_51
public import DartLean.Slop.RingTheorems.T_139
public import DartLean.Slop.RingTheorems.T_141
public import DartLean.Slop.RingTheorems.T_60
public import DartLean.Slop.RingProperties.P_147.Def
public import DartLean.Slop.Socle.VRingCountable
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace DartLean

universe u

/-! # PCI and V-ring properties of `K[t; σ, δ]` over a division ring

`OrePoly δ = K[t; σ, δ]` over a division ring `K`, with coefficients on the left and
`t a = σ(a) t + δ(a)`.

* `IsCFClosed δ` ("Cozzens–Faith closed"): for all nonzero `f, g` and every `m` there is `y` with
  `m − g y ∈ R f`, i.e. every proper cyclic left module `R ⧸ R f` is divisible.  (By Jain–Lam–Leroy
  Lemma 4.3 this is the same as: every `g(T_f)` is onto; by JLL Thm 3.2 it is the same as `R`
  being a left V-domain.)
* `injective_quotient_of_isCFClosed` / `P_147_left_of_isCFClosed`: divisible ⟹ injective over the
  left principal ideal domain `R` (Baer's criterion), so `R` is left PCI.  This is
  `OrePoly.DiffPCI.injective_quotient` of `DifferentialPolynomialPCI.lean` with its `σ = id`
  input replaced by the `IsCFClosed` hypothesis.
* `leftIndep_op_X_of_not_surjective`: if `c ∉ σ(K)` then `t R ∩ (c t) R = 0`
  (`OrePoly.X_mul_ne_C_mul_X_mul`), phrased in the opposite ring.
* `not_P_147_right_of_not_surjective`: if `σ` is not onto, `R` is not right PCI: a right PCI ring
  is right Noetherian (`T_382` at `Rᵐᵒᵖ`, Damiano) while `Rᵐᵒᵖ` is not Noetherian
  (`OrePoly.not_isNoetherianRing_op_of_not_surjective`).
* `not_P_75_right_of_not_surjective`: if moreover `K` is countable, `R` is not a right V-ring.
* `P_87_right`: `R` is always right coherent: a left PID is a left fir (`T_51`), hence a semifir
  (`T_139`), hence right semihereditary (`T_141`), hence right coherent (`T_60` at `Rᵐᵒᵖ`).
-/

namespace OrePoly

variable {K : Type u} [DivisionRing K] {σ : K →+* K} (δ : OreDerivation K σ)

/-- **Cozzens–Faith closedness**: every proper cyclic left module `R ⧸ R f` of `R = K[t; σ, δ]`
is divisible. -/
def IsCFClosed : Prop :=
  ∀ f : OrePoly δ, f ≠ 0 → ∀ g : OrePoly δ, g ≠ 0 → ∀ m : OrePoly δ,
    ∃ y : OrePoly δ, m - g * y ∈ Ideal.span ({f} : Set (OrePoly δ))

/-- Divisible ⟹ injective over the left PID `K[t; σ, δ]` (Baer). -/
theorem injective_quotient_of_isCFClosed (h : IsCFClosed δ) {I : Ideal (OrePoly δ)}
    (hI : I ≠ ⊥) : Module.Injective (OrePoly δ) (OrePoly δ ⧸ I) := by
  have : IsPrincipalIdealRing (OrePoly δ) := isPrincipalIdealRing δ
  obtain ⟨f, hfI, hf⟩ := Submodule.ne_bot_iff I |>.1 hI
  have hsub : Ideal.span {f} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfI
  refine Module.Baer.injective ?_
  intro J φ
  obtain ⟨g, hgJ⟩ := (IsPrincipalIdealRing.principal J)
  rcases eq_or_ne g 0 with rfl | hg0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [hgJ] at hx
      simpa using hx
    subst hx0
    simp only [LinearMap.zero_apply]
    have : (⟨0, hx⟩ : J) = 0 := Subtype.ext rfl
    rw [this, map_zero]
  · have hgmem : g ∈ J := by rw [hgJ]; exact Ideal.subset_span rfl
    obtain ⟨m₀, hm₀⟩ := Submodule.Quotient.mk_surjective I (φ ⟨g, hgmem⟩)
    obtain ⟨y, hy⟩ := h f hf g hg0 m₀
    refine ⟨LinearMap.toSpanSingleton _ _ (Submodule.Quotient.mk y : OrePoly δ ⧸ I),
      fun x hx => ?_⟩
    have hkey : φ ⟨g, hgmem⟩ = g • (Submodule.Quotient.mk y : OrePoly δ ⧸ I) := by
      rw [← hm₀]
      have : (Submodule.Quotient.mk (g * y) : OrePoly δ ⧸ I)
          = g • (Submodule.Quotient.mk y : OrePoly δ ⧸ I) := rfl
      rw [← this, Submodule.Quotient.eq]
      exact hsub hy
    have hx' : x ∈ Ideal.span ({g} : Set (OrePoly δ)) := by rw [hgJ] at hx; exact hx
    obtain ⟨u, hux⟩ := Ideal.mem_span_singleton'.1 hx'
    have hxe : (⟨x, hx⟩ : J) = u • ⟨g, hgmem⟩ := Subtype.ext hux.symm
    rw [hxe, map_smul, hkey, ← hux]
    simp [LinearMap.toSpanSingleton_apply, mul_smul]

/-- A Cozzens–Faith closed Ore extension is a **left PCI ring**. -/
theorem P_147_left_of_isCFClosed (h : IsCFClosed δ) : P_147.left (OrePoly δ) := by
  intro I hI
  refine injective_quotient_of_isCFClosed δ h ?_
  rintro rfl
  exact hI ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩

/-- `t R ∩ (c t) R = 0` for `c ∉ σ(K)`, in the opposite ring: `r * op t = s * op (c t) → r = 0`. -/
theorem leftIndep_op_X_of_not_surjective {c : K} (hc : c ∉ Set.range σ) :
    VRingCountable.LeftIndep (MulOpposite.op (X δ)) (MulOpposite.op (C δ c * X δ)) := by
  intro r s hrs
  have heq : X δ * MulOpposite.unop r = C δ c * (X δ * MulOpposite.unop s) := by
    have := congrArg MulOpposite.unop hrs
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using this
  rcases eq_or_ne (MulOpposite.unop s) 0 with hs | hs
  · have : IsDomain (OrePoly δ) := isDomain_of_injective δ σ.injective
    have hX : X δ ≠ 0 := X_ne_zero δ
    rw [hs, mul_zero, mul_zero] at heq
    exact MulOpposite.unop_injective ((mul_eq_zero.1 heq).resolve_left hX)
  · exact absurd heq (X_mul_ne_C_mul_X_mul δ hc hs)

/-- `K[t; σ, δ]` with `σ` not onto is **not right PCI**: right PCI ⟹ right Noetherian (Damiano,
`T_382` at `Rᵐᵒᵖ`), but `Rᵐᵒᵖ` is not Noetherian. -/
theorem not_P_147_right_of_not_surjective (hσ : ¬ Function.Surjective σ) :
    ¬ P_147.right (OrePoly δ) := by
  intro hpci
  have hleft : P_147.left (OrePoly δ)ᵐᵒᵖ := (RingProperty.right_iff_left_op _).1 hpci
  have hN : P_64.left (OrePoly δ)ᵐᵒᵖ := (T_382 hleft).1
  exact not_isNoetherianRing_op_of_not_surjective δ hσ hN

/-- `K[t; σ, δ]` with `σ` not onto and `K` countable is **not a right V-ring**: `t R ∩ c t R = 0`
for `c ∉ σ(K)` (`leftIndep_op_X_of_not_surjective`) and `R` is countable, so Lawrence's
cardinality argument (`VRingCountable.not_P_75_left_of_countable`) applies to `Rᵐᵒᵖ`. -/
theorem not_P_75_right_of_not_surjective [Countable K] (hσ : ¬ Function.Surjective σ) :
    ¬ P_75.right (OrePoly δ) := by
  obtain ⟨c, hc⟩ : ∃ c : K, c ∉ Set.range σ := by
    by_contra h
    exact hσ fun c => not_not.mp (not_exists.mp h c)
  have hdom : IsDomain (OrePoly δ) := isDomain_of_injective δ σ.injective
  have hcount : Countable (OrePoly δ) := inferInstanceAs (Countable (ℕ →₀ K))
  have hcount' : Countable (OrePoly δ)ᵐᵒᵖ := MulOpposite.op_surjective.countable
  have hb : MulOpposite.op (C δ c * X δ) ≠ 0 := by
    rw [ne_eq, MulOpposite.op_eq_zero_iff]
    have hc0 : c ≠ 0 := fun h0 => hc ⟨0, by rw [map_zero, h0]⟩
    exact mul_ne_zero (C_ne_zero δ hc0) (X_ne_zero δ)
  rw [RingProperty.right_iff_left_op]
  exact VRingCountable.not_P_75_left_of_countable hb (leftIndep_op_X_of_not_surjective δ hc)

/-- `K[t; σ, δ]` over a division ring is **right coherent**: it is a left PID, hence a left fir
(`T_51`), hence a semifir (`T_139`), hence right semihereditary (`T_141`), hence right coherent
(`T_60` at `Rᵐᵒᵖ`). -/
theorem P_87_right : P_87.right (OrePoly δ) := by
  have : IsDomain (OrePoly δ) := isDomain_of_injective δ σ.injective
  have hpid : P_65.left (OrePoly δ) := ⟨inferInstance, isPrincipalIdealRing δ⟩
  have h15 : P_15 (OrePoly δ) := T_139 (Or.inl (T_51.1 hpid).2)
  rw [RingProperty.right_iff_left_op]
  exact T_60 ((RingProperty.right_iff_left_op _).1 (T_141 h15).2)

end OrePoly

end DartLean
