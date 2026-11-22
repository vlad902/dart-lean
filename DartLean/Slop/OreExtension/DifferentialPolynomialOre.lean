module

public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import DartLean.Slop.OreExtension.OrePolyDegree
public import DartLean.Slop.Divisibility.PrincipalIdealOfLeftDiv

@[expose] public section

namespace DartLean

universe u

/-! # `k[x; d]` is the `σ = id` Ore extension, and right division when `σ` is onto

`DartLean.DiffPoly d` (`DartLean/Slop/OreExtension/DifferentialPolynomial.lean`) and
`DartLean.OrePoly δ` (`DartLean/Slop/OreExtension/OrePolynomial.lean`) are built by the same recipe on the
same carrier `ℕ →₀ k`; at `σ = RingHom.id k` the two multiplications coincide.  This file records

* `RingDerivation.toOreDerivation d : OreDerivation k (RingHom.id k)` and the ring isomorphism
  `DiffPoly.equivOrePoly d : DiffPoly d ≃+* OrePoly d.toOreDerivation` (identity on the carrier),
  so that the degree/division theory of `OrePoly` applies to `DiffPoly`;
* **right** division with remainder in `K[t; σ, δ]` for a division ring `K` and a *surjective*
  `σ` (`OrePoly.exists_rightDiv`), hence `IsPrincipalIdealRing (OrePoly δ)ᵐᵒᵖ`
  (`OrePoly.isPrincipalIdealRing_op_of_surjective`).  This is the converse half of Rowen,
  *Ring Theory I*, Prop. 1.6.22; the left half is `OrePoly.isPrincipalIdealRing`
  (`DartLean/Slop/OreExtension/OrePolyDivision.lean`).
-/

namespace RingDerivation

variable {k : Type u} [Ring k]

/-- A derivation is a `σ`-derivation for `σ = id`. -/
def toOreDerivation (d : RingDerivation k) : OreDerivation k (RingHom.id k) where
  toFun := d
  map_add' := d.map_add
  leibniz' a b := by rw [d.leibniz, add_comm]; rfl

@[simp] theorem toOreDerivation_apply (d : RingDerivation k) (a : k) :
    d.toOreDerivation a = d a := rfl

end RingDerivation

namespace DiffPoly

variable {k : Type u} [Ring k] (d : RingDerivation k)

theorem Xop_eq_orePolyXop : (Xop d : AddMonoid.End (ℕ →₀ k)) = OrePoly.Xop d.toOreDerivation :=
  Finsupp.addHom_ext fun n a =>
    (Xop_single d n a).trans (OrePoly.Xop_single d.toOreDerivation n a).symm

theorem act_eq_orePolyAct : act d = OrePoly.act d.toOreDerivation :=
  Finsupp.addHom_ext fun n a => by rw [act_single, OrePoly.act_single, Xop_eq_orePolyXop]; rfl

/-- **`k[x; d]` is the Ore extension `k[x; id, d]`**, via the identity of `ℕ →₀ k`. -/
noncomputable def equivOrePoly : DiffPoly d ≃+* OrePoly d.toOreDerivation where
  toFun f := (show ℕ →₀ k from f)
  invFun f := (show ℕ →₀ k from f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    change act d f g = OrePoly.act d.toOreDerivation f g
    rw [act_eq_orePolyAct]

end DiffPoly

namespace OrePoly

variable {K : Type u} [DivisionRing K] {σ : K →+* K} (δ : OreDerivation K σ)

/-- **One step of the right division algorithm**: if `σ` is onto and `deg g ≤ deg f`, there is a
monomial `q` with `deg (f - g q) < deg f` (or `f = g q`).  Here `lc (g · c tᵐ) =
lc g · σ^{deg g}(c)`, so `c` is chosen with `σ^{deg g}(c) = (lc g)⁻¹ · lc f` — this is where
surjectivity of `σ` is used. -/
theorem exists_rightDiv_step (hσ : Function.Surjective σ) {f g : OrePoly δ} (hf : f ≠ 0)
    (hg : g ≠ 0) (hle : natDegree δ g ≤ natDegree δ f) :
    ∃ q : OrePoly δ, f - g * q = 0 ∨ natDegree δ (f - g * q) < natDegree δ f := by
  have hinj : Function.Injective σ := σ.injective
  obtain ⟨c, hc⟩ := (hσ.iterate (natDegree δ g)) ((leadingCoeff δ g)⁻¹ * leadingCoeff δ f)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [iterate_map_zero] at hc
    exact mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero δ hg)) (leadingCoeff_ne_zero δ hf) hc.symm
  have hm0 : monomial δ (natDegree δ f - natDegree δ g) c ≠ 0 := monomial_ne_zero δ hc0
  refine ⟨monomial δ (natDegree δ f - natDegree δ g) c, ?_⟩
  have hdeg : natDegree δ (g * monomial δ (natDegree δ f - natDegree δ g) c) = natDegree δ f := by
    rw [natDegree_mul δ hinj hg hm0, natDegree_monomial δ hc0]; omega
  have hlc : leadingCoeff δ (g * monomial δ (natDegree δ f - natDegree δ g) c) =
      leadingCoeff δ f := by
    rw [leadingCoeff_mul δ hinj hg hm0, leadingCoeff_monomial δ hc0, hc, ← mul_assoc,
      mul_inv_cancel₀ (leadingCoeff_ne_zero δ hg), one_mul]
  by_cases hz : f - g * monomial δ (natDegree δ f - natDegree δ g) c = 0
  · exact Or.inl hz
  · exact Or.inr (natDegree_sub_lt_of_leadingCoeff_eq δ hdeg hlc hz)

/-- **Right division with remainder in `K[t; σ, δ]`** for `σ` onto: for `g ≠ 0` and any `f`
there are `q, r` with `f = g * q + r` and `r = 0` or `deg r < deg g`. -/
theorem exists_rightDiv (hσ : Function.Surjective σ) {g : OrePoly δ} (hg : g ≠ 0)
    (f : OrePoly δ) :
    ∃ q r : OrePoly δ, f = g * q + r ∧ (r = 0 ∨ natDegree δ r < natDegree δ g) := by
  suffices H : ∀ n : ℕ, ∀ f : OrePoly δ, natDegree δ f = n →
      ∃ q r : OrePoly δ, f = g * q + r ∧ (r = 0 ∨ natDegree δ r < natDegree δ g) from
    H _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hfn
    by_cases hlt : natDegree δ f < natDegree δ g
    · exact ⟨0, f, by rw [mul_zero, zero_add], Or.inr hlt⟩
    by_cases hf0 : f = 0
    · exact ⟨0, 0, by rw [hf0, mul_zero, zero_add], Or.inl rfl⟩
    obtain ⟨q₀, hq₀⟩ := exists_rightDiv_step δ hσ hf0 hg (not_lt.mp hlt)
    rcases hq₀ with hq₀ | hq₀
    · exact ⟨q₀, 0, by rw [add_zero, ← sub_eq_zero]; exact hq₀, Or.inl rfl⟩
    · obtain ⟨q, r, hqr, hr⟩ := ih (natDegree δ (f - g * q₀)) (hfn ▸ hq₀) _ rfl
      exact ⟨q₀ + q, r, by rw [mul_add, add_assoc, ← hqr]; abel, hr⟩

/-- **`K[t; σ, δ]` is a right principal ideal ring when `σ` is onto** (Rowen, *Ring Theory I*,
Prop. 1.6.22): every right ideal, i.e. every left ideal of the opposite ring, is principal. -/
theorem isPrincipalIdealRing_op_of_surjective (hσ : Function.Surjective σ) :
    IsPrincipalIdealRing (OrePoly δ)ᵐᵒᵖ := by
  refine isPrincipalIdealRing_of_leftDiv (fun x => natDegree δ (MulOpposite.unop x))
    fun g hg p => ?_
  have hg0 : MulOpposite.unop g ≠ 0 := fun h => hg (MulOpposite.unop_injective h)
  obtain ⟨q, r, hpr, hr⟩ := exists_rightDiv δ hσ hg0 (MulOpposite.unop p)
  refine ⟨MulOpposite.op q, MulOpposite.op r, MulOpposite.unop_injective (by simpa using hpr), ?_⟩
  rcases hr with hr | hr
  · exact Or.inl (by simp [hr])
  · exact Or.inr (by simpa using hr)

end OrePoly

end DartLean
