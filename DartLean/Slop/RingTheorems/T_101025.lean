module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

universe u

namespace DartLean

/-! # `T_101025` — a commutative Armendariz FPF ring is arithmetical

**Citation.** None: this project's own proof.

**Proof.**  Let `R` be commutative, Armendariz and FPF, and `a, b ∈ R`.

1. `b · ann a ∩ a · ann b = 0`: if `d = λ b = -μ a` with `λ a = 0`, `μ b = 0`, then
   `(a + b X)(λ + μ X) = 0` in `R[X]` (the `X`-coefficient is `a μ + b λ = -d + d`), so the
   Armendariz property gives `b λ = 0`, i.e. `d = 0`.
2. Hence the 2-generated module `W = R² ⧸ R (b, -a)` is faithful (`d ∈ ann W` means `(d, 0)` and
   `(0, d)` are multiples of `(b, -a)`, i.e. `d ∈ b · ann a ∩ a · ann b`).
3. FPF: `W` generates, so `1` is a sum of values of linear maps `W → R`.  Such a map is a pair
   `(p, q) = (g(e₁), g(e₂))` with `b p = a q`, so `1 = s + t` with `s = ∑ rᵢ pᵢ`, `t = ∑ r'ᵢ qᵢ`,
   `s b = (∑ rᵢ qᵢ) a` and `t a = (∑ r'ᵢ pᵢ) b`: this is Jensen's elementwise criterion
   `1 ∈ ((a) : b) + ((b) : a)` (`ArithCriterion`), equivalent to a distributive ideal lattice.

The argument does not need Faith–Pillay's self-injective `Q_cl`, Griffin's Prüfer property or
Bazzoni–Glaz 2007 Thm 3.6: only faithful 2-generated modules of the form `W` are
used, and only the linear case `(a + bX)(c + dX) = 0` of the Armendariz property.
-/

namespace CommArmendarizFPF

open Polynomial

variable {A : Type u} [CommRing A]

/-- Step 1: `b · ann a ∩ a · ann b = 0` in a commutative Armendariz ring. -/
theorem eq_zero_of_armendariz (h155 : P_155 A) {a b l m d : A} (hl : a * l = 0) (hm : b * m = 0)
    (hdl : d = b * l) (hdm : d = -(a * m)) : d = 0 := by
  have hfg : (C a + C b * X) * (C l + C m * X) = 0 := by
    have : (C a + C b * X) * (C l + C m * X) =
        C (a * l) + C (a * m + b * l) * X + C (b * m) * X ^ 2 := by
      simp only [map_mul, map_add]; ring
    rw [this, hl, hm, show a * m + b * l = 0 by rw [← hdl, hdm]; ring]
    simp
  have := h155 _ _ hfg 1 0
  simp only [coeff_add, coeff_C, coeff_C_mul_X, one_ne_zero, ite_false, zero_add, ite_true,
    show (0 : ℕ) ≠ 1 from zero_ne_one, add_zero] at this
  rw [hdl, this]

/-- **T_101025, engine.**  A commutative Armendariz FPF ring satisfies Jensen's criterion. -/
theorem arithCriterion (h155 : P_155 A) (h79 : P_79.{u}.left A) : ArithCriterion A := by
  classical
  intro a b
  let U : Submodule A (A × A) := Submodule.span A {(b, -a)}
  let W := (A × A) ⧸ U
  have hmemU : ∀ x : A × A, x ∈ U ↔ ∃ r : A, r • ((b, -a) : A × A) = x := fun x =>
    Submodule.mem_span_singleton
  have hfa : FaithfulSMul A W := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have key : ∀ x : A × A, (r₁ - r₂) • x ∈ U := fun x => by
      have := h (Submodule.Quotient.mk x)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
        ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← sub_smul] at this
      exact this
    obtain ⟨l, hl⟩ := (hmemU _).1 (key (1, 0))
    obtain ⟨m, hm⟩ := (hmemU _).1 (key (0, 1))
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, mul_neg, Prod.mk.injEq] at hl hm
    rw [← sub_eq_zero]
    refine eq_zero_of_armendariz h155 (l := l) (m := m) (a := a) (b := b) ?_ ?_ ?_ ?_
    · rw [mul_comm]; exact neg_eq_zero.mp hl.2
    · rw [mul_comm]; exact hm.1
    · rw [← hl.1, mul_comm]
    · rw [← hm.2, mul_comm]
  have : Module.Finite A W := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  obtain ⟨n, F, hF⟩ := h79 W inferInstance hfa
  obtain ⟨v, hv⟩ := hF 1
  let h : Fin n → (A × A) →ₗ[A] A := fun i => F ∘ₗ LinearMap.single A (fun _ => W) i ∘ₗ U.mkQ
  have hU : ∀ i, ∀ p ∈ U, h i p = 0 := fun i p hp => by
    change F (Pi.single i (Submodule.Quotient.mk p)) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hp, Pi.single_zero, map_zero]
  have hval : ∀ i (p : A × A), h i p = p.1 * h i (1, 0) + p.2 * h i (0, 1) := by
    intro i p
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  have hrel : ∀ i, h i (1, 0) * b = h i (0, 1) * a := fun i => by
    have := hU i _ (Submodule.mem_span_singleton_self _)
    rw [hval] at this
    linear_combination this
  choose p hp using fun i => Submodule.Quotient.mk_surjective U (v i)
  have hFv : F v = ∑ i, h i (p i) := by
    rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = F (Pi.single i (Submodule.Quotient.mk (p i)))
    rw [hp]
  have h1 : (1 : A) = ∑ i, ((p i).1 * h i (1, 0) + (p i).2 * h i (0, 1)) :=
    hv.symm.trans (hFv.trans (Finset.sum_congr rfl fun i _ => hval i (p i)))
  refine ⟨∑ i, (p i).1 * h i (1, 0), ∑ i, (p i).2 * h i (0, 1), ∑ i, (p i).1 * h i (0, 1),
    ∑ i, (p i).2 * h i (1, 0), ?_, ?_, ?_⟩
  · exact Finset.sum_add_distrib.symm.trans h1.symm
  · rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hrel, mul_assoc]
  · rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← hrel, mul_assoc]

end CommArmendarizFPF

variable {R : Type u} [Ring R]

/-- **T_101025** (`0:1 ∧ 0:155 ∧ 2:79 ⟹ 0:159`). -/
@[dart_ring_theorem]
theorem T_101025 : P_1 R ∧ P_155 R ∧ P_79.{u}.left R → P_159 R := by
  rintro ⟨hcomm, h155, h79⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact (P_159_iff_arithCriterion R).2 (CommArmendarizFPF.arithCriterion h155 h79)

end DartLean
