module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.ChainConditions.JohnsAnnihilatorChain
public import DartLean.Slop.ChainConditions.GinnMoss
public import DartLean.Slop.RingTheorems.T_100229

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_101055` — left Noetherian ∧ right continuous ⟹ left Artinian

**Proof.**  Let `R` be left Noetherian and right continuous, `J = J(R)`.

1. *`J ⊆ Z_r`* (Utumi; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, Thm 1.26, here
   `isEssential_leftAnnihilator_of_mem_jacobson_of_p92` on `Rᵐᵒᵖ`): every `j ∈ J` has essential
   right annihilator.
2. *`r(J)` is essential in `R_R`* (`JohnsChain.exists_mul_forall_mul_eq_zero`; ACC on left
   annihilators): for `x ≠ 0` take a right annihilator `r(Y)` meeting `x R` with `l(r(Y))`
   maximal; it lies in every `r(j)`.
3. *`J` is nilpotent* (`JohnsChain.isNilpotent_of_forall_exists_mul`): Johns' argument
   (N–Y Lemma 8.6(1) / Thm 1.50 Case 2) mirrored; the two-sided ideals `r(Jⁿ)` form an ascending
   chain of left ideals, which stops.
4. *`R/J` is von Neumann regular* (Utumi: a right continuous ring is semiregular, N–Y Thm 1.26,
   `isSemiregularRing_of_isCSRing_of_isC2` on `Rᵐᵒᵖ`), and left Noetherian, hence semisimple.
5. `R` is left Noetherian, `J` nilpotent and `R/J` left Artinian, so `R` is left Artinian
   (`GinnMoss.isArtinianRing_of_isNilpotent`, the `J`-adic filtration).

No source states the mixed-side result; the
matched-side analogue (left continuous ∧ ACC on essential left ideals ⟹ left Artinian) is
S. K. Jain, S. R. López-Permouth, S. T. Rizvi, Proc. AMS 108 (1990) 583–586. -/

variable {R : Type u} [Ring R]

/-- **T_101055**: left Noetherian ∧ right continuous ⟹ left Artinian. -/
@[dart_ring_theorem]
theorem T_101055 : P_64.left R ∧ P_92.right R → P_63.left R := by
  rintro ⟨h64, h92⟩
  have : IsNoetherianRing R := h64
  have h92' : P_92.left Rᵐᵒᵖ := h92
  obtain ⟨hcs, hC2⟩ := (p92_left_iff Rᵐᵒᵖ).mp h92'
  -- step 1: `J ⊆ Z_r`, elementwise
  have hJ : ∀ z ∈ (Ring.jacobson R : Set R), ∀ x : R, x ≠ 0 →
      ∃ c : R, x * c ≠ 0 ∧ z * (x * c) = 0 := by
    intro z hz x hx
    have hz' : op z ∈ Ring.jacobson Rᵐᵒᵖ := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hz
    obtain ⟨c, hc, hmem⟩ := JohnsChain.exists_mul_ne_zero_op_mem_of_isEssential
      (isEssential_leftAnnihilator_of_mem_jacobson_of_p92 h92' hz') hx
    refine ⟨c, hc, op_injective ?_⟩
    rw [mem_leftAnnihilator_singleton, ← op_mul] at hmem
    rw [hmem, op_zero]
  -- steps 2–3: `J` is nilpotent
  have hnil : IsNilpotent (Ring.jacobson R) :=
    JohnsChain.isNilpotent_of_forall_exists_mul _ fun x hx =>
      JohnsChain.exists_mul_forall_mul_eq_zero _ hJ hx
  -- step 4: `R ⧸ J` is regular, hence semisimple
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨e, -, he, hJe⟩ := isSemiregularRing_of_isCSRing_of_isC2 hcs hC2 (op a)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp he
    refine ⟨Ideal.Quotient.mk _ b.unop, ?_⟩
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    have h := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hJe
    convert h using 1
    simp [mul_sub, mul_assoc]
  have : IsNoetherianRing (R ⧸ Ring.jacobson R) :=
    GinnMoss.isNoetherianRing_quotient (Ring.jacobson R)
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular hreg
  -- step 5
  exact GinnMoss.isArtinianRing_of_isNilpotent _ hnil
    ((GinnMoss.isArtinian_quotient_iff _).mpr inferInstance)

end DartLean
