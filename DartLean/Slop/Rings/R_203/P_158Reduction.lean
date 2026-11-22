module

public import DartLean.Slop.Matrix.ICMatrixPID
public import DartLean.Slop.Rings.R_203.HairyBall
public import DartLean.Slop.Rings.R_203.Def
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

namespace DartLean

open P158 MvPolynomial

namespace R_203

/-- A split surjection splits its source: if `φ ∘ τ = id` then `M = ker φ ⊕ range τ`. -/
theorem isCompl_ker_range {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (φ : M →ₗ[S] N) (τ : N →ₗ[S] M) (h : ∀ n, φ (τ n) = n) :
    IsCompl (LinearMap.ker φ) (LinearMap.range τ) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ hk ⟨n, rfl⟩
    rw [LinearMap.mem_ker, h] at hk
    rw [hk, map_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro m
    rw [Submodule.mem_sup]
    refine ⟨m - τ (φ m), ?_, τ (φ m), ⟨φ m, rfl⟩, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, h, sub_self]

theorem injective_of_leftInverse {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (φ : M →ₗ[S] N) (τ : N →ₗ[S] M) (h : ∀ n, φ (τ n) = n) :
    Function.Injective τ := fun a b hab => by rw [← h a, ← h b, hab]

/-- The coordinate functions `x, y, z ∈ R_202`. -/
noncomputable def t : Fin 3 → R_202 := fun i => π_202 (X i)

theorem sum_t_sq : t 0 * t 0 + t 1 * t 1 + t 2 * t 2 = 1 := by
  have h : π_202 f_202 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [f_202, map_sub, map_add, map_pow, map_one] at h
  simp only [t]
  linear_combination h

/-- `φ : R_202³ → R_202`, `(a, b, c) ↦ ax + by + cz`. -/
noncomputable def φ : (Fin 3 → R_202) →ₗ[R_202] R_202 where
  toFun w := w 0 * t 0 + w 1 * t 1 + w 2 * t 2
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' r a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `τ : R_202 → R_202³`, `r ↦ r • (x, y, z)`. -/
noncomputable def τ : R_202 →ₗ[R_202] (Fin 3 → R_202) := LinearMap.smulRight LinearMap.id t

theorem φ_τ (r : R_202) : φ (τ r) = r := by
  simp only [φ, τ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination r * sum_t_sq

theorem proj0_single (r : R_202) :
    (LinearMap.proj (R := R_202) (φ := fun _ : Fin 3 => R_202) 0)
      (LinearMap.single R_202 (fun _ : Fin 3 => R_202) 0 r) = r := by
  simp

/-- **Algebraic core.** If `R_202³` is internally cancellable, the tangent module `ker φ` has a
unimodular element: some `v` with `Σ vᵢ tᵢ = 0` and `Σ vᵢ cᵢ = 1`. -/
theorem exists_unimodular_tangent (h : ICMod R_202 (Fin 3 → R_202)) :
    ∃ v c : Fin 3 → R_202, v 0 * t 0 + v 1 * t 1 + v 2 * t 2 = 0 ∧
      v 0 * c 0 + v 1 * c 1 + v 2 * c 2 = 1 := by
  set p0 := LinearMap.proj (R := R_202) (φ := fun _ : Fin 3 => R_202) 0 with hp0
  set s0 := LinearMap.single R_202 (fun _ : Fin 3 => R_202) 0 with hs0
  have hA : LinearMap.range τ ≃ₗ[R_202] LinearMap.range s0 :=
    (LinearEquiv.ofInjective τ (injective_of_leftInverse φ τ φ_τ)).symm.trans
      (LinearEquiv.ofInjective s0 (injective_of_leftInverse p0 s0 proj0_single))
  obtain ⟨ψ⟩ := h _ _ _ _ (isCompl_ker_range φ τ φ_τ).symm
    (isCompl_ker_range p0 s0 proj0_single).symm ⟨hA⟩
  -- `e₁ ∈ ker p0`, with the coordinate functional `w ↦ w 1` sending it to `1`.
  let e1 : LinearMap.ker p0 := ⟨Pi.single 1 1, by simp [hp0]⟩
  let f : LinearMap.ker p0 →ₗ[R_202] R_202 :=
    (LinearMap.proj (R := R_202) (φ := fun _ : Fin 3 => R_202) 1) ∘ₗ (LinearMap.ker p0).subtype
  have hfe : f e1 = 1 := by simp [f, e1]
  -- The projection `w ↦ w - φ(w) • t` onto `ker φ`.
  let pr : (Fin 3 → R_202) →ₗ[R_202] LinearMap.ker φ :=
    LinearMap.codRestrict _ (LinearMap.id - τ ∘ₗ φ) (fun w => by
      simp [LinearMap.mem_ker, φ_τ])
  let g : (Fin 3 → R_202) →ₗ[R_202] R_202 := f ∘ₗ ψ.toLinearMap ∘ₗ pr
  let vv : LinearMap.ker φ := ψ.symm e1
  have hpr : pr vv = vv := by
    apply Subtype.ext
    have : φ (vv : Fin 3 → R_202) = 0 := vv.property
    simp [pr, this]
  have hg : g vv = 1 := by simp [g, hpr, vv, hfe]
  refine ⟨vv, fun i => g (Pi.single i 1), vv.property, ?_⟩
  have hsum : g vv = ∑ i, (vv : Fin 3 → R_202) i * g (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ (vv : Fin 3 → R_202)]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [← Fin.sum_univ_three (f := fun i => (vv : Fin 3 → R_202) i * g (Pi.single i 1)), ← hsum, hg]

/-- Evaluation `R_202 → ℝ` at a real point of the sphere. -/
noncomputable def ev (p : Fin 3 → ℝ) (hp : MvPolynomial.eval p f_202 = 0) : R_202 →+* ℝ :=
  Ideal.Quotient.lift I_202 (MvPolynomial.eval p) fun _ ha => I_202_le_ker_eval hp ha

theorem ev_π (p : Fin 3 → ℝ) (hp : MvPolynomial.eval p f_202 = 0) (P : MvPolynomial (Fin 3) ℝ) :
    ev p hp (π_202 P) = MvPolynomial.eval p P := rfl

theorem contDiff_eval (P : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 3) => MvPolynomial.eval (fun i => q i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (contDiff_piLp_apply (p := 2) (i := i))

/-- **Analytic core.** A unimodular tangent element gives a nowhere-zero polynomial tangent field
on `S²`. -/
theorem not_exists_unimodular_tangent (hb : R_203.Statement) :
    ¬ ∃ v c : Fin 3 → R_202, v 0 * t 0 + v 1 * t 1 + v 2 * t 2 = 0 ∧
      v 0 * c 0 + v 1 * c 1 + v 2 * c 2 = 1 := by
  rintro ⟨v, c, hv, hc⟩
  choose V hV using fun i => π_202_surjective (v i)
  choose C hC using fun i => π_202_surjective (c i)
  apply hb
  refine ⟨fun q => WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => q j) (V i)), ?_, ?_⟩
  · exact PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => contDiff_eval (V i))
  · intro q hq
    have hq2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq q
      rw [hq, Fin.sum_univ_three] at this
      linarith
    have hp : MvPolynomial.eval (fun j => q j) f_202 = 0 := by
      simp [f_202]; linarith
    have h1 := congrArg (ev _ hp) hv
    have h2 := congrArg (ev _ hp) hc
    simp only [map_add, map_mul, map_zero, map_one, t, ← hV, ← hC, ev_π, eval_X] at h1 h2
    refine ⟨?_, fun h0 => ?_⟩
    · simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      linear_combination h1
    · have h0' := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h0
      simp only [PiLp.zero_apply] at h0'
      rw [h0' 0, h0' 1, h0' 2] at h2
      norm_num at h2

end R_203

open R_203 in
/-- **The algebraic half of `¬ P_158 R_203`.** Granting the hairy ball theorem on `S²`, the matrix
ring `R_203 = M₃(R_202)` is not IC: IC for `M₃(R_202)` is IC for the module `R_202³`
(`ic_matrix_iff_icMod`), which applied to `R_202³ = ker φ ⊕ R_202·(x, y, z) = R_202² ⊕ R_202`
forces the tangent module `ker φ` to be free, hence to contain a unimodular element; evaluating a
polynomial lift of it on `S²` gives a nowhere-zero tangent field. -/
theorem not_P_158_R_203_of_hairyBall (h : R_203.Statement) : ¬ P_158 R_203 := by
  intro hic
  have h' : IC (Matrix (Fin 3) (Fin 3) R_202) := hic
  exact not_exists_unimodular_tangent h
    (exists_unimodular_tangent ((ic_matrix_iff_icMod 3).1 h'))

end DartLean
