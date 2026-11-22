module

public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open Cardinal MvPolynomial

namespace DartLean

/-- The irrelevant ideal `(x, y) ⊆ 𝔽₂[x, y]`. -/
noncomputable def J_23 : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))

theorem range_X_eq_pair :
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2))) = {X 0, X 1} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

theorem J_23_eq_span_pair : J_23 = Ideal.span {X 0, X 1} := by
  rw [J_23, range_X_eq_pair]

/-- The defining ideal of DART `RING_000023`: `(x, y)² ⊆ 𝔽₂[x, y]`. -/
noncomputable def I_23 : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := J_23 ^ 2

theorem I_23_le_J_23 : I_23 ≤ J_23 := Ideal.pow_le_self (by norm_num)

theorem J_23_le_ker : J_23 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ZMod 2)) := by
  rw [J_23, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp [RingHom.mem_ker]

theorem I_23_ne_top : I_23 ≠ ⊤ := by
  intro h
  have h1 : (1 : MvPolynomial (Fin 2) (ZMod 2)) ∈ I_23 := h ▸ Submodule.mem_top
  have := J_23_le_ker (I_23_le_J_23 h1)
  simp [RingHom.mem_ker] at this

/-- DART `RING_000023`, the eight-element local ring `𝔽₂[x, y]/(x, y)²`. -/
@[implicit_reducible]
noncomputable def R_23 := MvPolynomial (Fin 2) (ZMod 2) ⧸ I_23

noncomputable instance : CommRing R_23 := by unfold R_23; infer_instance

instance : Nontrivial R_23 := by
  unfold R_23
  exact Ideal.Quotient.nontrivial_iff.mpr I_23_ne_top

/-- The residue map `𝔽₂[x, y] → R_23`. -/
noncomputable def π_23 : MvPolynomial (Fin 2) (ZMod 2) →+* R_23 := Ideal.Quotient.mk I_23

theorem π_23_surjective : Function.Surjective π_23 := Ideal.Quotient.mk_surjective

theorem π_23_eq_zero_iff {f : MvPolynomial (Fin 2) (ZMod 2)} : π_23 f = 0 ↔ f ∈ I_23 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Evaluation at the origin descends to the residue field map `R_23 → 𝔽₂`. -/
noncomputable def ev_23 : R_23 →+* ZMod 2 :=
  Ideal.Quotient.lift I_23 (MvPolynomial.eval (0 : Fin 2 → ZMod 2))
    fun _ ha ↦ J_23_le_ker (I_23_le_J_23 ha)

@[simp]
theorem ev_23_π (f : MvPolynomial (Fin 2) (ZMod 2)) :
    ev_23 (π_23 f) = MvPolynomial.eval 0 f := rfl

theorem ev_23_surjective : Function.Surjective ev_23 := fun r ↦ ⟨π_23 (MvPolynomial.C r), by simp⟩

theorem R_23_ker_ev_isMaximal : (RingHom.ker ev_23).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ ev_23_surjective

/-- The maximal ideal `(x, y)/(x, y)²` squares to zero. -/
theorem mul_eq_zero_of_ev_eq_zero {x y : R_23} (hx : ev_23 x = 0) (hy : ev_23 y = 0) :
    x * y = 0 := by
  obtain ⟨f, rfl⟩ := π_23_surjective x
  obtain ⟨g, rfl⟩ := π_23_surjective y
  rw [← map_mul, π_23_eq_zero_iff, I_23, pow_two]
  exact Ideal.mul_mem_mul (mem_span_X_of_eval_zero hx) (mem_span_X_of_eval_zero hy)

/-! ### Cardinality: `𝔽₂[x, y]/(x, y)²` really has eight elements

The upper bound is the normal form `a + b x + c y`; the lower bound (that these eight elements
are distinct) is separation by the square-zero extension `𝔽₂ ⋉ 𝔽₂²`. -/

/-- The trivial square-zero extension `𝔽₂ ⋉ 𝔽₂²`, used only to separate the eight elements. -/
abbrev T23sub := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

/-- `𝔽₂[x, y] → 𝔽₂ ⋉ 𝔽₂²`, `x ↦ (0, (1, 0))`, `y ↦ (0, (0, 1))`. -/
noncomputable def aevalT_23 : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] T23sub :=
  MvPolynomial.aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]

theorem aevalT_23_mem_ker (f : MvPolynomial (Fin 2) (ZMod 2)) (hf : f ∈ I_23) :
    aevalT_23 f = 0 := by
  have hJ : ∀ g ∈ J_23, ∃ m, aevalT_23 g = TrivSqZeroExt.inr m := by
    intro g hg
    have hsub : J_23 ≤ Ideal.comap aevalT_23.toRingHom
        (RingHom.ker (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2))) := by
      rw [J_23, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [aevalT_23, RingHom.mem_ker]
    have h0 : (aevalT_23 g).fst = 0 := hsub hg
    refine ⟨(aevalT_23 g).snd, ?_⟩
    conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (aevalT_23 g)]
    rw [h0]
    simp
  rw [I_23, pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    obtain ⟨m, hm⟩ := hJ a ha
    obtain ⟨n, hn⟩ := hJ b hb
    rw [map_mul, hm, hn, TrivSqZeroExt.inr_mul_inr]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

/-- `R_23 → 𝔽₂ ⋉ 𝔽₂²`. -/
noncomputable def toT_23 : R_23 →+* T23sub :=
  Ideal.Quotient.lift I_23 aevalT_23.toRingHom aevalT_23_mem_ker

/-- The eight-element normal form: every element of `R_23` is `a + b x + c y`. -/
theorem R_23_exists_repr (z : R_23) :
    ∃ a b c : ZMod 2, z = π_23 (C a + C b * X 0 + C c * X 1) := by
  obtain ⟨f, rfl⟩ := π_23_surjective z
  have hf : f - C (MvPolynomial.eval 0 f) ∈ J_23 := sub_C_eval_zero_mem_span_X f
  rw [J_23_eq_span_pair, Ideal.mem_span_pair] at hf
  obtain ⟨p, q, hpq⟩ := hf
  refine ⟨MvPolynomial.eval 0 f, MvPolynomial.eval 0 p, MvPolynomial.eval 0 q, ?_⟩
  rw [← sub_eq_zero, ← map_sub, π_23_eq_zero_iff]
  have h2 : f - C (MvPolynomial.eval 0 f) = p * X 0 + q * X 1 := hpq.symm
  have hrw : f - (C (MvPolynomial.eval 0 f) + C (MvPolynomial.eval 0 p) * X 0
      + C (MvPolynomial.eval 0 q) * X 1)
      = (p - C (MvPolynomial.eval 0 p)) * X 0 + (q - C (MvPolynomial.eval 0 q)) * X 1 :=
    calc f - (C (MvPolynomial.eval 0 f) + C (MvPolynomial.eval 0 p) * X 0
          + C (MvPolynomial.eval 0 q) * X 1)
        = (f - C (MvPolynomial.eval 0 f))
          - (C (MvPolynomial.eval 0 p) * X 0 + C (MvPolynomial.eval 0 q) * X 1) := by ring
      _ = (p * X 0 + q * X 1)
          - (C (MvPolynomial.eval 0 p) * X 0 + C (MvPolynomial.eval 0 q) * X 1) := by rw [h2]
      _ = (p - C (MvPolynomial.eval 0 p)) * X 0
          + (q - C (MvPolynomial.eval 0 q)) * X 1 := by ring
  rw [hrw, I_23, pow_two]
  refine Ideal.add_mem _ ?_ ?_
  · exact Ideal.mul_mem_mul (sub_C_eval_zero_mem_span_X p)
      (Ideal.subset_span ⟨0, rfl⟩)
  · exact Ideal.mul_mem_mul (sub_C_eval_zero_mem_span_X q)
      (Ideal.subset_span ⟨1, rfl⟩)

theorem toT_23_repr (a b c : ZMod 2) :
    toT_23 (π_23 (C a + C b * X 0 + C c * X 1)) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr (b, c) :=
  by
  change aevalT_23 (C a + C b * X 0 + C c * X 1) = _
  simp [aevalT_23, TrivSqZeroExt.ext_iff, TrivSqZeroExt.algebraMap_eq_inl]

/-- `R_23` is in bijection with `𝔽₂ × 𝔽₂ × 𝔽₂`, hence has exactly eight elements. -/
noncomputable def coordEquiv_23 : (ZMod 2 × ZMod 2 × ZMod 2) ≃ R_23 :=
  Equiv.ofBijective (fun t ↦ π_23 (C t.1 + C t.2.1 * X 0 + C t.2.2 * X 1)) <| by
    constructor
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      have := congrArg toT_23 h
      rw [toT_23_repr, toT_23_repr] at this
      simp [TrivSqZeroExt.ext_iff, Prod.ext_iff] at this
      simp [this]
    · intro z
      obtain ⟨a, b, c, rfl⟩ := R_23_exists_repr z
      exact ⟨(a, b, c), rfl⟩

attribute [dart_ring] R_23

end DartLean
