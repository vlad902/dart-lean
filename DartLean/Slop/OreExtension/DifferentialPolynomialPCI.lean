module

public import DartLean.Slop.OreExtension.OrePolyInner
public import DartLean.Slop.RingProperties.P_147.Def
public import DartLean.Slop.OreExtension.OrePolyDivision

@[expose] public section

namespace DartLean

universe u

/-! # Differential polynomial rings over a "universal" differential field are PCI rings

Throughout, `K` is a field and `δ` a derivation of `K`, presented as an `OreDerivation` with
`σ = id`, so that `OrePoly δ = K[y; δ]` (`y a = a y + δ a`); `DiffPoly` is bridged to this by
`DiffPoly.equivOrePoly`.  Two solvability hypotheses on `(K, δ)` are assumed, both of which are
parts of Cozzens' definition of a universal differential field (Cozzens, *Homological properties
of the ring of differential polynomials*, Bull. Amer. Math. Soc. **76** (1970), 75–79, §1):

* `LinearRoots δ`: every homogeneous linear differential equation `∑_{i ≤ n} aᵢ δⁱ(x) = 0` of order
  `n ≥ 1` has a nonzero solution;
* `RiccatiSolvable δ` (misnomer kept short: it is the first-order *inhomogeneous linear*
  equation): `δ b + c b = r` has a solution `b` for all `c, r`.

Results:

* **Right linear factors** (`exists_eq_mul_X_sub_C`): every `f` of degree `≥ 1` is
  `f = h (y - α)`.  A nonzero solution `ξ` of `∑ fᵢ δⁱ(x) = 0` gives `f ξ ∈ R y` (the constant
  term of `f ξ` is `∑ fᵢ δⁱ ξ`), whence `f = h (y - α)` with `α = -ξ δ(ξ⁻¹)`.  This is the
  left-handed mirror of Cozzens' Lemma 1.2 and only needs the *linear* universality axiom.
* **Divisibility** (`exists_sub_mul_mem_span`): every `R ⧸ R f` with `f ≠ 0` is a divisible left
  `R`-module — Cozzens' Lemma 1.3, mirrored.
* **PCI** (`forall_proper_cyclic_injective`): divisible ⟹ injective over the left principal ideal
  domain `R` (Baer), so every proper cyclic left `R`-module is injective.
* **`R ≅ Rᵐᵒᵖ`** (`antiEquiv`): for commutative `K`, `a ↦ a`, `y ↦ -y` is an anti-automorphism
  of `K[y; δ]`.  So every left-handed statement transfers to the right.
-/

namespace OrePoly

namespace DiffPCI

variable {K : Type u} [Field K] (δ : OreDerivation K (RingHom.id K))

/-- Every homogeneous linear differential equation of order `≥ 1` has a nonzero solution. -/
def LinearRoots : Prop :=
  ∀ (n : ℕ) (a : ℕ → K), 0 < n → a n ≠ 0 →
    ∃ ξ : K, ξ ≠ 0 ∧ ∑ i ∈ Finset.range (n + 1), a i * (⇑δ)^[i] ξ = 0

/-- Every first-order inhomogeneous linear differential equation `δ b + c b = r` is solvable. -/
def FirstOrderSolvable : Prop := ∀ c r : K, ∃ b : K, δ b + c * b = r

/-! ### Constant terms -/

theorem coeff_X_pow_mul_C_zero (i : ℕ) (b : K) :
    coeff δ (X δ ^ i * C δ b) 0 = (⇑δ)^[i] b := by
  induction i with
  | zero => simp [C_apply]
  | succ i ih =>
      rw [pow_succ', mul_assoc, coeff_X_mul_zero, ih, Function.iterate_succ_apply']

theorem coeff_mul_C_zero (f : OrePoly δ) (b : K) :
    coeff δ (f * C δ b) 0 =
      ∑ i ∈ Finset.range (natDegree δ f + 1), coeff δ f i * (⇑δ)^[i] b := by
  classical
  rw [coeff_mul]
  simp_rw [coeff_X_pow_mul_C_zero]
  refine Finset.sum_subset (fun n hn => ?_) (fun n _ hn => ?_)
  · rw [Finset.mem_range]
    have := le_natDegree_of_ne_zero δ ((mem_support_iff δ).mp hn)
    omega
  · rw [mem_support_iff, not_not] at hn
    rw [hn, zero_mul]

theorem exists_eq_mul_X_add_C (g : OrePoly δ) :
    ∃ q : OrePoly δ, g = q * X δ + C δ (coeff δ g 0) := by
  induction g using induction_linear with
  | zero => exact ⟨0, by rw [zero_mul, zero_add, coeff_zero, map_zero]⟩
  | add p q hp hq =>
      obtain ⟨q₁, h₁⟩ := hp
      obtain ⟨q₂, h₂⟩ := hq
      refine ⟨q₁ + q₂, ?_⟩
      rw [coeff_add, map_add, add_mul]
      conv_lhs => rw [h₁, h₂]
      abel
  | mono n a =>
      cases n with
      | zero => exact ⟨0, by simp [C_apply]⟩
      | succ n =>
          refine ⟨monomial δ n a, ?_⟩
          rw [coeff_monomial, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n)), map_zero, add_zero, monomial_eq,
            monomial_eq, pow_succ, mul_assoc]

/-! ### Linear polynomials -/

theorem natDegree_X_sub_C (α : K) : natDegree δ (X δ - C δ α) = 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero δ ?_)
  · refine (natDegree_sub_le δ _ _).trans ?_
    rw [natDegree_X, natDegree_C]; simp
  · rw [coeff_sub, coeff_C_of_ne_zero δ α one_ne_zero, sub_zero, X, coeff_monomial]
    simp

theorem X_sub_C_ne_zero (α : K) : X δ - C δ α ≠ 0 := by
  intro h
  have := natDegree_X_sub_C δ α
  rw [h, natDegree_zero] at this
  exact zero_ne_one this

/-- `C c⁻¹ (y - α) = y C c⁻¹` for `α = -(c δ(c⁻¹))`. -/
theorem C_inv_mul_X_sub_C {c : K} (hc : c ≠ 0) :
    C δ c⁻¹ * (X δ - C δ (-(c * δ c⁻¹))) = X δ * C δ c⁻¹ := by
  rw [X_mul_C, RingHom.id_apply, mul_sub, ← map_mul, mul_neg, map_neg, sub_neg_eq_add, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

/-- **Right linear factors.**  Under `LinearRoots δ`, every `f` of degree `≥ 1` factors as
`f = h (y - α)`. -/
theorem exists_eq_mul_X_sub_C (hLin : LinearRoots δ) {f : OrePoly δ} (hf : 1 ≤ natDegree δ f) :
    ∃ (α : K) (h : OrePoly δ), f = h * (X δ - C δ α) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨ξ, hξ, hsum⟩ := hLin (natDegree δ f) (coeff δ f) hf (leadingCoeff_ne_zero δ hf0)
  have h0 : coeff δ (f * C δ ξ) 0 = 0 := by rw [coeff_mul_C_zero]; exact hsum
  obtain ⟨q, hq⟩ := exists_eq_mul_X_add_C δ (f * C δ ξ)
  rw [h0, map_zero, add_zero] at hq
  refine ⟨-(ξ * δ ξ⁻¹), q * C δ ξ⁻¹, ?_⟩
  rw [mul_assoc, C_inv_mul_X_sub_C δ hξ, ← mul_assoc, ← hq, mul_assoc, ← map_mul,
    mul_inv_cancel₀ hξ, map_one, mul_one]

/-! ### Divisibility of `R ⧸ R f` -/

/-- `R ⧸ R (y - α)` is divisible by `y - β`: every `m` is `(y - β) Y` modulo `R (y - α)`.  After
reducing `m` to a constant `r` by left division, this is the first-order equation
`δ b + (α - β) b = r` (Cozzens' Lemma 1.3, mirrored). -/
theorem exists_sub_X_sub_C_mul_mem (hFO : FirstOrderSolvable δ) (α β : K) (m : OrePoly δ) :
    ∃ Y : OrePoly δ, m - (X δ - C δ β) * Y ∈ Ideal.span {X δ - C δ α} := by
  obtain ⟨q, r, hm, hr⟩ := exists_leftDiv δ (X_sub_C_ne_zero δ α) m
  have hrC : r = C δ (coeff δ r 0) := by
    rcases hr with rfl | hr
    · rw [coeff_zero, map_zero]
    · rw [natDegree_X_sub_C] at hr
      exact eq_C_of_natDegree_eq_zero δ (by omega)
  obtain ⟨b, hb⟩ := hFO (α - β) (coeff δ r 0)
  have key : (X δ - C δ β) * C δ b = C δ b * (X δ - C δ α) + r := by
    have hb' : δ b - β * b = coeff δ r 0 - b * α := by rw [← hb]; ring
    rw [hrC, sub_mul, X_mul_C, RingHom.id_apply, mul_sub, ← map_mul, ← map_mul, add_sub_assoc,
      ← map_sub, hb', map_sub]
    abel
  refine ⟨C δ b, Ideal.mem_span_singleton'.2 ⟨q - C δ b, ?_⟩⟩
  rw [key, hm, sub_mul]
  abel

/-- `R ⧸ R (y - α)` is a divisible left `R`-module: `e ≠ 0` factors into linear factors
(`exists_eq_mul_X_sub_C`), each of which acts surjectively (`exists_sub_X_sub_C_mul_mem`). -/
theorem exists_sub_mul_mem_span_X_sub_C (hLin : LinearRoots δ) (hFO : FirstOrderSolvable δ)
    (α : K) : ∀ (n : ℕ) (e : OrePoly δ), e ≠ 0 → natDegree δ e = n →
      ∀ m : OrePoly δ, ∃ Y : OrePoly δ, m - e * Y ∈ Ideal.span {X δ - C δ α} := by
  intro n
  induction n with
  | zero =>
      intro e he hn m
      obtain ⟨c, rfl⟩ : ∃ c, e = C δ c := ⟨_, eq_C_of_natDegree_eq_zero δ hn⟩
      have hc : c ≠ 0 := fun h => he (by rw [h, map_zero])
      refine ⟨C δ c⁻¹ * m, ?_⟩
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, sub_self]
      exact Ideal.zero_mem _
  | succ n ih =>
      intro e he hn m
      obtain ⟨γ, h, rfl⟩ := exists_eq_mul_X_sub_C δ hLin (by omega : 1 ≤ natDegree δ e)
      have hh : h ≠ 0 := by rintro rfl; exact he (zero_mul _)
      have hdeg : natDegree δ h = n := by
        have := natDegree_mul δ (RingHom.id K).injective hh (X_sub_C_ne_zero δ γ)
        rw [natDegree_X_sub_C, hn] at this
        omega
      obtain ⟨Y₁, hY₁⟩ := ih h hh hdeg m
      obtain ⟨Y₂, hY₂⟩ := exists_sub_X_sub_C_mul_mem δ hFO α γ Y₁
      refine ⟨Y₂, ?_⟩
      have := Ideal.add_mem _ hY₁ (Ideal.mul_mem_left _ h hY₂)
      convert this using 1
      rw [mul_assoc, mul_sub]
      abel

/-- **Every `R ⧸ R f` with `f ≠ 0` is a divisible left `R`-module**: for `e ≠ 0` and any `m`
there is `Y` with `m ≡ e Y (mod R f)`.  Induction on `deg f`, splitting off a right linear factor
`f = h (y - α)` (Cozzens' Lemmas 1.2–1.3, mirrored). -/
theorem exists_sub_mul_mem_span (hLin : LinearRoots δ) (hFO : FirstOrderSolvable δ) :
    ∀ (n : ℕ) (f : OrePoly δ), f ≠ 0 → natDegree δ f = n →
      ∀ e : OrePoly δ, e ≠ 0 → ∀ m : OrePoly δ, ∃ Y, m - e * Y ∈ Ideal.span {f} := by
  intro n
  induction n with
  | zero =>
      intro f hf hn e _ m
      obtain ⟨c, rfl⟩ : ∃ c, f = C δ c := ⟨_, eq_C_of_natDegree_eq_zero δ hn⟩
      have hc : c ≠ 0 := fun h => hf (by rw [h, map_zero])
      refine ⟨0, Ideal.mem_span_singleton'.2 ⟨m * C δ c⁻¹, ?_⟩⟩
      rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one, mul_zero, sub_zero]
  | succ n ih =>
      intro f hf hn e he m
      obtain ⟨α, h, rfl⟩ := exists_eq_mul_X_sub_C δ hLin (by omega : 1 ≤ natDegree δ f)
      have hh : h ≠ 0 := by rintro rfl; exact hf (zero_mul _)
      have hdeg : natDegree δ h = n := by
        have := natDegree_mul δ (RingHom.id K).injective hh (X_sub_C_ne_zero δ α)
        rw [natDegree_X_sub_C, hn] at this
        omega
      obtain ⟨y₀, hy₀⟩ := exists_sub_mul_mem_span_X_sub_C δ hLin hFO α _ e he rfl m
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hy₀
      obtain ⟨w, hw⟩ := ih h hh hdeg e he z
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hw
      refine ⟨y₀ + w * (X δ - C δ α), Ideal.mem_span_singleton'.2 ⟨v, ?_⟩⟩
      calc v * (h * (X δ - C δ α)) = (v * h) * (X δ - C δ α) := by rw [mul_assoc]
        _ = (z - e * w) * (X δ - C δ α) := by rw [hv]
        _ = z * (X δ - C δ α) - (e * w) * (X δ - C δ α) := by rw [sub_mul]
        _ = (m - e * y₀) - e * (w * (X δ - C δ α)) := by rw [hz, mul_assoc]
        _ = m - e * (y₀ + w * (X δ - C δ α)) := by rw [mul_add]; abel

/-! ### Proper cyclic modules are injective -/

/-- Every quotient `R ⧸ I` by a nonzero left ideal is an injective left `R`-module: `R` is a left
principal ideal domain, so Baer's criterion reduces to the divisibility
`exists_sub_mul_mem_span`. -/
theorem injective_quotient (hLin : LinearRoots δ) (hFO : FirstOrderSolvable δ)
    {I : Ideal (OrePoly δ)} (hI : I ≠ ⊥) : Module.Injective (OrePoly δ) (OrePoly δ ⧸ I) := by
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
    obtain ⟨y, hy⟩ := exists_sub_mul_mem_span δ hLin hFO _ f hf rfl g hg0 m₀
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

/-- **`K[y; δ]` is a left PCI ring**: every proper cyclic left module is injective. -/
theorem forall_proper_cyclic_injective (hLin : LinearRoots δ) (hFO : FirstOrderSolvable δ) :
    P_147.left (OrePoly δ) := by
  intro I hI
  refine injective_quotient δ hLin hFO ?_
  rintro rfl
  exact hI ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩

/-! ### The anti-automorphism `y ↦ -y` -/

section Anti

/-- `a ↦ op (C a)`, a ring hom into the opposite ring because the constants commute. -/
noncomputable def opC : K →+* (OrePoly δ)ᵐᵒᵖ :=
  (C δ).toOpposite fun a b => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

@[simp] theorem unop_opC (a : K) : MulOpposite.unop (opC δ a) = C δ a := rfl

theorem opC_rel (a : K) :
    MulOpposite.op (-X δ) * opC δ a =
      opC δ (RingHom.id K a) * MulOpposite.op (-X δ) + opC δ (δ a) := by
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op,
    unop_opC, unop_opC, unop_opC, mul_neg, neg_mul, X_mul_C, RingHom.id_apply, RingHom.id_apply]
  abel

/-- The anti-endomorphism `a ↦ a`, `y ↦ -y` of `K[y; δ]`, as a ring hom into the opposite. -/
noncomputable def antiHom : OrePoly δ →+* (OrePoly δ)ᵐᵒᵖ :=
  lift δ (opC δ) (MulOpposite.op (-X δ)) (opC_rel δ)

theorem unop_antiHom_C (a : K) : MulOpposite.unop (antiHom δ (C δ a)) = C δ a := by
  rw [antiHom, lift_C, unop_opC]

theorem unop_antiHom_X : MulOpposite.unop (antiHom δ (X δ)) = -X δ := by
  rw [antiHom, lift_X, MulOpposite.unop_op]

theorem unop_antiHom_involutive (p : OrePoly δ) :
    MulOpposite.unop (antiHom δ (MulOpposite.unop (antiHom δ p))) = p := by
  induction p using induction_linear with
  | zero => rw [map_zero, MulOpposite.unop_zero, map_zero, MulOpposite.unop_zero]
  | add p q hp hq =>
      rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, hp, hq]
  | mono n a =>
      rw [monomial_eq, map_mul, MulOpposite.unop_mul, map_pow, MulOpposite.unop_pow,
        unop_antiHom_X, unop_antiHom_C, map_mul, MulOpposite.unop_mul, unop_antiHom_C, map_pow,
        MulOpposite.unop_pow, map_neg, MulOpposite.unop_neg, unop_antiHom_X, neg_neg]

/-- **`K[y; δ] ≅ K[y; δ]ᵐᵒᵖ`** for a commutative `K`: `a ↦ a`, `y ↦ -y` is an involutive
anti-automorphism (`y a = a y + δ a` becomes `a (-y) = (-y) a + δ a`). -/
noncomputable def antiEquiv : OrePoly δ ≃+* (OrePoly δ)ᵐᵒᵖ :=
  RingEquiv.ofBijective (antiHom δ)
    ⟨fun p q h => by
        rw [← unop_antiHom_involutive δ p, ← unop_antiHom_involutive δ q, h],
      fun x => ⟨MulOpposite.unop (antiHom δ (MulOpposite.unop x)), by
        apply MulOpposite.unop_injective
        rw [unop_antiHom_involutive]⟩⟩

end Anti

/-- **`K[y; δ]` is a right PCI ring** as well, by the anti-automorphism `antiEquiv`. -/
theorem forall_proper_cyclic_injective_right (hLin : LinearRoots δ)
    (hFO : FirstOrderSolvable δ) : P_147.right (OrePoly δ) :=
  P_147.well_defined (antiEquiv δ) (forall_proper_cyclic_injective δ hLin hFO)

end DiffPCI

end OrePoly

end DartLean
