module

public import DartLean.Slop.FPF.FPFRickartQuotient
public import DartLean.Slop.RingTheorems.T_101421
public import DartLean.Slop.RingTheorems.T_219
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

/-! # Left hereditary, right FPF rings are semiprime

The endomorphism ring `S` of the injective hull of the regular module is a ring of left fractions
of the given ring and is right self-injective (`FPFRickartQuotient`). Heredity passes to left
fractions, so `S` is left hereditary and right CS. By `T_101421` it is right nonsingular of finite
right uniform dimension, hence regular and semisimple.

If `a R a = 0`, then `L = {l | a R l = 0}` is an essential left ideal of `R`. The left ideal `S L`
is a summand of `S` and is essential, so it is `S`. Clearing the denominator of `1` gives a unit
of `S` in `L`. It is killed by `a`, so `a = 0`.

No published source is known.
-/

namespace DartLean

open MulOpposite LeftFractions

universe u

/-- A ring with a semisimple ring of left fractions is semiprime. -/
theorem LeftFractions.P_11_of_isSemisimpleRing {R S : Type u} [Ring R] [Ring S]
    [IsSemisimpleRing S] {φ : R →+* S} (hinj : Function.Injective φ) (hfr : IsLeftFractions φ) :
    P_11 R := by
  intro a ha
  let L : Ideal R :=
    { carrier := {l | ∀ r, a * r * l = 0}
      zero_mem' := fun r => mul_zero _
      add_mem' := fun {x y} hx hy r => by rw [mul_add, hx r, hy r, add_zero]
      smul_mem' := fun s x hx r => by
        rw [smul_eq_mul, ← mul_assoc, mul_assoc a r s]
        exact hx (r * s) }
  obtain ⟨N, hN⟩ := exists_isCompl (Ideal.span (φ '' L))
  have hdisj {b : R} (hb : b ∈ L) (hbN : φ b ∈ N) : b = 0 := hinj (by
    rw [map_zero]
    exact Submodule.disjoint_def.mp hN.disjoint _ (Ideal.subset_span ⟨b, hb, rfl⟩) hbN)
  have hN0 : N = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun n hn => ?_
    obtain ⟨t, b, ht, h⟩ := hfr n
    have hbN : φ b ∈ N := h ▸ N.mul_mem_left _ hn
    have hbL : b ∈ L := fun r => by
      refine hdisj (fun s => ?_) (by rw [map_mul]; exact N.mul_mem_left _ hbN)
      calc a * s * (a * r * b) = a * s * a * (r * b) := by simp only [mul_assoc]
        _ = 0 := by rw [ha s, zero_mul]
    rw [hdisj hbL hbN, map_zero] at h
    exact (ht.mul_right_eq_zero).mp h
  have htop : Ideal.span (φ '' L) = ⊤ := by simpa [hN0] using hN.sup_eq_top
  obtain ⟨t, l, ht, hl, h⟩ :=
    exists_of_mem_span hinj hfr (J := L) (y := 1) (htop ▸ Submodule.mem_top)
  rw [mul_one] at h
  have hal : a * l = 0 := by simpa using hl 1
  apply hinj
  rw [map_zero]
  exact (ht.mul_left_eq_zero).mp (by rw [h, ← map_mul, hal, map_zero])

variable {R : Type u} [Ring R]

/-- Right hereditary left FPF rings are semiprime. -/
theorem T_102608_mirror : P_70.right R ∧ P_79.left R → P_11 R := by
  rintro ⟨h70, h79⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hrick : IsRightRickartRing R := fun a => by
    obtain ⟨e, he, h⟩ := isLeftRickartRing_of_isLeftHereditaryRing (R := Rᵐᵒᵖ) h70 (op a)
    exact ⟨e.unop, congrArg unop he.eq, fun x =>
      ⟨fun hx => congrArg unop ((h (op x)).mp (congrArg op hx)),
        fun hx => congrArg unop ((h (op x)).mpr (congrArg op hx))⟩⟩
  have hinj := FPFRickartQuotient.multiplierHom_injective hι hrick h79
  have hfr := FPFRickartQuotient.isLeftFractions hι hrick h79
  have h80 := FPFRickartQuotient.selfInjective hι hrick h79
  obtain ⟨h73, h86⟩ := T_101421 (R := Module.End R E)
    ⟨P_70_left hinj hfr h70, P_110_of_isCSRing (isCSRing_of_injective h80)⟩
  have : IsSemisimpleRing (Module.End R E)ᵐᵒᵖ := OrthLift.isSemisimpleRing_of_orthogonallyFinite
    (T_219 ⟨h73, h80⟩) (orthogonallyFinite_of_hasFiniteUniformDimension_self h86.1)
  have : IsSemisimpleRing (Module.End R E) :=
    isSemisimpleRing_mulOpposite_iff.mp this
  exact (P_11.symmetric_iff R).mpr (P_11_of_isSemisimpleRing hinj hfr)

/-- Left hereditary right FPF rings are semiprime. -/
@[dart_ring_theorem]
theorem T_102608 : P_70.left R ∧ P_79.right R → P_11 R := fun ⟨h70, h79⟩ =>
  (P_11.symmetric_iff R).mpr
    (T_102608_mirror (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h70, h79⟩)

end DartLean
