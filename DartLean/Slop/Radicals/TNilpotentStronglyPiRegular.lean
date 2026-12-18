module

public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

/-! # Strong π-regularity lifts along a T-nilpotent Jacobson radical

* `mem_of_mem_jacobson_of_P_97_left`: a left T-nilpotent `J(R)` lies in every prime two-sided
  ideal.
* `P_45_of_quotient_jacobson_of_P_97_left`: if moreover `R ⧸ J(R)` is strongly π-regular, then so
  is `R`, by the Fisher–Snider criterion (`FisherSnider.exists_pow_eq_of_forall_isPrimeIdeal`).
* `P_45_of_quotient_jacobson_of_P_97_right`: the same for a right T-nilpotent `J(R)`.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- A left T-nilpotent Jacobson radical is contained in every prime two-sided ideal. -/
theorem mem_of_mem_jacobson_of_P_97_left (hT : P_97.left R) {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) {x : R} (hx : x ∈ Ring.jacobson R) : x ∈ P := by
  by_contra hxP
  have hstep : ∀ y : {y : R // y ∉ P}, ∃ r : R, y.val * r * x ∉ P := by
    intro y
    by_contra! hall
    exact (hP.2 y.val x hall).elim y.property hxP
  choose r hr using hstep
  let s : ℕ → {y : R // y ∉ P} := Nat.rec ⟨x, hxP⟩ fun _ y => ⟨y.val * r y * x, hr y⟩
  let f : ℕ → R := fun i => i.casesOn x fun k => r (s k) * x
  have hf : ∀ i, f i ∈ Ring.jacobson R
    | 0 => hx
    | _ + 1 => (Ring.jacobson R).mul_mem_left _ hx
  have hprod : ∀ n, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = (s n).val := by
    intro n
    induction n with
    | zero => simp [f, s]
    | succ n ih =>
      rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      exact (mul_assoc _ _ _).symm
  obtain ⟨n, hn⟩ := hT f hf
  rw [hprod n] at hn
  exact (s n).property (hn ▸ P.zero_mem)

/-- If `J(R)` is left T-nilpotent and `R ⧸ J(R)` is strongly π-regular, then `R` is strongly
π-regular. -/
theorem P_45_of_quotient_jacobson_of_P_97_left (hT : P_97.left R)
    (h45 : P_45 (R ⧸ Ring.jacobson R)) : P_45 R := by
  intro a
  obtain ⟨n, ybar, hn, hy⟩ := h45 (Ideal.Quotient.mk (Ring.jacobson R) a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
  refine FisherSnider.exists_pow_eq_of_forall_isPrimeIdeal a fun P hP =>
    ⟨n, y, hn, mem_of_mem_jacobson_of_P_97_left hT hP ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, map_pow, hy, sub_self]

/-- If `J(R)` is right T-nilpotent and `R ⧸ J(R)` is strongly π-regular, then `R` is strongly
π-regular. -/
theorem P_45_of_quotient_jacobson_of_P_97_right (hT : P_97.right R)
    (h45 : P_45 (R ⧸ Ring.jacobson R)) : P_45 R :=
  (SymmetricRingProperty.symmetric_iff R P_45).mpr <|
    P_45_of_quotient_jacobson_of_P_97_left (R := Rᵐᵒᵖ) hT <|
      P_45.well_defined ((Ideal.quotEquivOfEq (ker_op_quotient_mk R).symm).trans
        (RingHom.quotientKerEquivOfSurjective
          (f := (Ideal.Quotient.mk (Ring.jacobson R)).op)
          (MulOpposite.op_surjective.comp
            (Ideal.Quotient.mk_surjective.comp MulOpposite.unop_surjective)))).symm
        (P_45.symmetric h45)

end DartLean
