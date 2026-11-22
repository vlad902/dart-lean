module

public import DartLean.Slop.Rings.R_103.P_10
public import Mathlib.Algebra.Polynomial.Degree.Units

@[expose] public section

namespace DartLean

open Polynomial

/-! # The units of `RING_000103` are the nonzero scalars

DART records `SUBSET_000002` ("Units") for Hochster's ring as `ℚ` (directly input, `CITE_000592`),
i.e. the nonzero multiples of `[1]`.  `DartLean/Slop/Rings/R_103/Def.lean` proves the easy
inclusion `⊇` (`isUnit_single_one`); the inclusion `⊆` needs the family of level maps
`Ψ_w : ℚ[M] →ₐ[ℚ] ℚ[X]` built for `P_10`, and `Def.lean` cannot
import `P_10.lean`.  This file states the result in a module that *can*
import `P_10`.

The argument.  If `f` is a unit then so is `Ψ_w f` for every `w`, and a unit of `ℚ[X]` is a nonzero
constant, so `(Ψ_w f).coeff d = 0` for all `d ≥ 1`.  If the support of `f` met `L` at all, take `p₀`
in the support of *minimal* level `w = p₀.val`; then `(Ψ_w f).coeff p₀.len = f.coeff p₀ ≠ 0` with
`p₀.len ≥ 1` — a contradiction (`coeff_Psi_of_min`, the coefficient computation extracted from
`R_103.Reduced.exists_Psi_ne_zero`).  So `f` is supported on `{1}`, i.e. `f = single 1 c`, and
`c ≠ 0` because a unit of a nontrivial ring is nonzero. -/

namespace R_103

open R_103.Reduced

/-- **The coefficient computation at a minimal-level support element.**  If `p₀` lies in the
support of `f` and has minimal `ℚ`-level among the support elements coming from `L`, then the
`X^{p₀.len}`-coefficient of `Ψ_{p₀.val} f` is exactly `f p₀`.

(Support elements of level `> p₀.val`, and the adjoined `1`, contribute only in degree `0`;
elements of level exactly `p₀.val` contribute in degree their own length, and `p₀` is the only one
of length `p₀.len`.) -/
theorem coeff_Psi_of_min {f : MonoidAlgebra ℚ M_103} {p₀ : L_103}
    (hp₀ : (p₀ : M_103) ∈ f.coeff.support)
    (hmin : ∀ p : L_103, (p : M_103) ∈ f.coeff.support → p₀.val ≤ p.val) :
    (Psi p₀.val f).coeff (p₀.len : ℕ) = f.coeff (p₀ : M_103) := by
  classical
  have hd0 : (p₀.len : ℕ) ≠ 0 := p₀.len.ne_zero
  rw [coeff_Psi]
  refine (Finset.sum_eq_single_of_mem (p₀ : M_103) hp₀ ?_).trans ?_
  · intro g hg hne
    suffices h : (Phi p₀.val g).coeff (p₀.len : ℕ) = 0 by rw [h, mul_zero]
    rcases eq_one_or_coe g with rfl | ⟨p, rfl⟩
    · simp [Polynomial.coeff_one, hd0]
    · have hle : p₀.val ≤ p.val := hmin p hg
      rw [Phi_coe]
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hlen : (p₀.len : ℕ) ≠ (p.len : ℕ) := by
          intro hlen
          exact hne (WithOne.coe_inj.mpr (L_103.ext' heq.symm (PNat.coe_injective hlen.symm)))
        rw [wt_eq heq.symm, Polynomial.coeff_X_pow]; simp [hlen]
      · rw [wt_gt hlt]; simp [Polynomial.coeff_one, hd0]
  · rw [Phi_coe, wt_eq (rfl : p₀.val = p₀.val), Polynomial.coeff_X_pow]; simp

/-- A unit of `ℚ[M]` has no support outside the adjoined identity. -/
theorem notMem_support_of_isUnit {f : MonoidAlgebra ℚ M_103} (hf : IsUnit f) (p : L_103) :
    (p : M_103) ∉ f.coeff.support := by
  classical
  intro hp
  -- the support elements coming from `L`
  set T : Finset L_103 :=
    f.coeff.support.preimage (fun q : L_103 => (q : M_103))
      (Function.Injective.injOn WithOne.coe_injective) with hT
  have hmemT : ∀ q : L_103, q ∈ T ↔ (q : M_103) ∈ f.coeff.support := by
    intro q; rw [hT, Finset.mem_preimage]
  have hTne : T.Nonempty := ⟨p, (hmemT p).mpr hp⟩
  obtain ⟨p₀, hp₀T, hmin⟩ := T.exists_min_image L_103.val hTne
  have hp₀ : (p₀ : M_103) ∈ f.coeff.support := (hmemT p₀).mp hp₀T
  -- `Ψ_{p₀.val} f` is a unit of `ℚ[X]`, hence a constant
  have hu : IsUnit (Psi p₀.val f) := hf.map (Psi p₀.val)
  have hdeg : (Psi p₀.val f).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hzero : (Psi p₀.val f).coeff (p₀.len : ℕ) = 0 := by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [hdeg]
    exact Nat.pos_of_ne_zero p₀.len.ne_zero
  have hcoeff := coeff_Psi_of_min hp₀ (fun q hq => hmin q ((hmemT q).mpr hq))
  rw [hzero] at hcoeff
  exact (Finsupp.mem_support_iff.mp hp₀) hcoeff.symm

/-- **Every unit of `ℚ[M]` is a nonzero scalar.** -/
theorem eq_single_one_of_isUnit {f : MonoidAlgebra ℚ M_103} (hf : IsUnit f) :
    ∃ c : ℚ, c ≠ 0 ∧ f = MonoidAlgebra.single 1 c := by
  classical
  refine ⟨f.coeff 1, ?_, ?_⟩
  · intro hc
    -- if every coefficient vanishes then `f = 0`, which is not a unit
    have hf0 : f = 0 := by
      ext g
      rcases eq_one_or_coe g with rfl | ⟨p, rfl⟩
      · simpa using hc
      · have := notMem_support_of_isUnit hf p
        simpa [Finsupp.mem_support_iff] using this
    rw [hf0] at hf
    exact (not_isUnit_zero (M₀ := MonoidAlgebra ℚ M_103)) hf
  · ext g
    rcases eq_one_or_coe g with rfl | ⟨p, rfl⟩
    · simp
    · have hnot := notMem_support_of_isUnit hf p
      have h1 : f.coeff (p : M_103) = 0 := by
        simpa [Finsupp.mem_support_iff] using hnot
      have hne1 : (1 : M_103) ≠ (p : M_103) := fun h => WithOne.coe_ne_one h.symm
      have h2 : (MonoidAlgebra.single (1 : M_103) (f.coeff 1)).coeff (p : M_103) = 0 := by
        simp [MonoidAlgebra.coeff_single]
      rw [h1, h2]

end R_103

end DartLean
