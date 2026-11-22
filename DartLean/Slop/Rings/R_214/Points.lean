module

public import DartLean.Slop.Rings.R_214.Def
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # The `K[T]`-points of `RING_000214`

For `k : ℕ∞` the assignment `x_n ↦ T` (`n ≤ k`), `x_n ↦ 0` (`n > k`) kills every relation
`x_{n+1}(x_n − x_{n+1})`, giving `ρ k : S → K[T]`.  Its value at `T = 0` is `ev_214`, so an element
of `S ∖ 𝔪` has a nonzero image, and `ρ k` extends to `θ k : R_214 → K(T)`.  The kernels of the `θ k`
(`1 ≤ k ≤ ∞`) are the minimal primes `Q_k` of `R_214`; `θ 0` cuts out `𝔪`. -/

namespace R_214

variable (prm : R_214.Param.{u})

/-- The point `x_n ↦ T` for `n ≤ k`, `x_n ↦ 0` for `n > k`. -/
noncomputable def pt (k : ℕ∞) (n : ℕ+) : Polynomial prm.K :=
  if ((n : ℕ) : ℕ∞) ≤ k then Polynomial.X else 0

theorem I_214_le_ker_pt (k : ℕ∞) :
    I_214 prm ≤ RingHom.ker (aeval (pt prm k)).toRingHom := by
  rw [I_214, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_sub, aeval_X, pt]
  by_cases h : ((n : ℕ) : ℕ∞) + 1 ≤ k
  · have h' : ((n : ℕ) : ℕ∞) ≤ k := le_trans le_self_add h
    simp [h, h']
  · simp [h]

/-- `ρ k : S → K[T]`. -/
noncomputable def ρ (k : ℕ∞) : R_214Base prm →+* Polynomial prm.K :=
  Ideal.Quotient.lift (I_214 prm) (aeval (pt prm k)).toRingHom
    fun _ ha => RingHom.mem_ker.mp (I_214_le_ker_pt prm k ha)

theorem ρ_π (k : ℕ∞) (F : R_214Poly prm) : ρ prm k (π_214 prm F) = aeval (pt prm k) F := rfl

theorem ρ_x (k : ℕ∞) (n : ℕ+) : ρ prm k (x_214 prm n) = pt prm k n := by
  simp [x_214, ρ_π]

theorem eval_zero_ρ (k : ℕ∞) (f : R_214Base prm) :
    (ρ prm k f).eval 0 = ev_214 prm f := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm f
  rw [ρ_π, ev_214_π]
  have : (Polynomial.evalRingHom (0 : prm.K)).comp (aeval (pt prm k)).toRingHom = eval 0 := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun j => ?_)
    by_cases h : ((j : ℕ) : ℕ∞) ≤ k <;> simp [pt, h]
  exact RingHom.congr_fun this F

theorem ρ_ne_zero_of_mem (k : ℕ∞) {s : R_214Base prm} (hs : s ∈ (m_214 prm).primeCompl) :
    ρ prm k s ≠ 0 := by
  intro h
  apply hs
  change s ∈ m_214 prm
  rw [m_214_eq_ker, RingHom.mem_ker, ← eval_zero_ρ prm k, h, Polynomial.eval_zero]

/-- `θ k : R_214 → K(T)`, the extension of `ρ k`. -/
noncomputable def θ (k : ℕ∞) : R_214 prm →+* FractionRing (Polynomial prm.K) :=
  IsLocalization.lift (M := (m_214 prm).primeCompl)
    (g := (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K))).comp (ρ prm k))
    fun s => by
      refine Ne.isUnit ?_
      rw [RingHom.comp_apply, ← map_zero (algebraMap (Polynomial prm.K) _)]
      exact (IsFractionRing.injective (Polynomial prm.K)
        (FractionRing (Polynomial prm.K))).ne (ρ_ne_zero_of_mem prm k s.property)

theorem θ_algebraMap (k : ℕ∞) (f : R_214Base prm) :
    θ prm k (algebraMap (R_214Base prm) (R_214 prm) f)
      = algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)) (ρ prm k f) :=
  IsLocalization.lift_eq _ f

end R_214

end DartLean
