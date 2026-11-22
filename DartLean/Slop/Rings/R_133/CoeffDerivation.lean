module

public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import DartLean.Slop.Rings.R_133.Basis
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace DartLean

universe u

namespace R_133

variable (prm : R_133.Param.{u})

open TrivSqZeroExt

/-- The ring hom `K → R ⊕ R·ε`, `c ↦ c + d(c) ε`. -/
noncomputable def psi (d : RingDerivation prm.K) :
    prm.K →+* TrivSqZeroExt (R_133 prm) (R_133 prm) where
  toFun c := inl (algebraMap prm.K (R_133 prm) c) + inr (algebraMap prm.K (R_133 prm) (d c))
  map_one' := by simp [← TrivSqZeroExt.inl_one]
  map_mul' a b := by
    ext
    · simp
    · simp only [map_mul, inl_mul, snd_add, snd_mul, fst_inl, snd_inl, smul_eq_mul, mul_zero,
        smul_zero, add_zero, snd_inr, zero_add, fst_add, fst_inr, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, RingDerivation.leibniz]
      rw [map_add, map_mul, map_mul]
      exact add_comm _ _
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp [add_comm]

theorem psi_fst (d : RingDerivation prm.K) (c : prm.K) :
    (psi prm d c).fst = algebraMap prm.K (R_133 prm) c := by simp [psi]

theorem psi_snd (d : RingDerivation prm.K) (c : prm.K) :
    (psi prm d c).snd = algebraMap prm.K (R_133 prm) (d c) := by simp [psi]

/-- `T = R ⊕ Rε` as a `K`-algebra via `psi`. -/
@[instance_reducible]
noncomputable def algT (d : RingDerivation prm.K) :
    Algebra prm.K (TrivSqZeroExt (R_133 prm) (R_133 prm)) :=
  (psi prm d).toAlgebra' (fun c x => by
    ext
    · simp [psi_fst, Algebra.commutes]
    · simp [psi_snd, psi_fst, Algebra.commutes, add_comm])

variable {prm}

theorem inl_hsame (x : prm.X) :
    (inl (gS prm x) : TrivSqZeroExt (R_133 prm) (R_133 prm)) * inl (gE prm x) = 1 := by
  rw [← inl_mul, gS_mul_gE_self, inl_one]

theorem inl_hdiff (x y : prm.X) (h : x ≠ y) :
    (inl (gS prm x) : TrivSqZeroExt (R_133 prm) (R_133 prm)) * inl (gE prm y) = 0 := by
  rw [← inl_mul, gS_mul_gE_of_ne prm h, inl_zero]

/-- The algebra map `R_133 → R ⊕ Rε`, `r ↦ r + D(r) ε`. -/
noncomputable def phi (d : RingDerivation prm.K) :
    @AlgHom prm.K (R_133 prm) (TrivSqZeroExt (R_133 prm) (R_133 prm)) _ _ _ _
      (algT prm d) :=
  @lift prm _ _ (fun x => inl (gE prm x)) (fun x => inl (gS prm x)) inl_hsame inl_hdiff (algT prm d)

theorem phi_algebraMap (d : RingDerivation prm.K) (c : prm.K) :
    phi d (algebraMap prm.K (R_133 prm) c) = psi prm d c :=
  @AlgHom.commutes prm.K (R_133 prm) _ _ _ _ _ (algT prm d) (phi d) c

theorem phi_fst (d : RingDerivation prm.K) (r : R_133 prm) : (phi d r).fst = r := by
  have hmem : r ∈ Algebra.adjoin prm.K (Set.range (gE prm) ∪ Set.range (gS prm)) := by
    rw [adjoin_eq_top prm _ (fun x => Or.inl ⟨x, rfl⟩) (fun x => Or.inr ⟨x, rfl⟩)]
    trivial
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact congrArg TrivSqZeroExt.fst
          (@lift_gE prm _ _ (fun x => inl (gE prm x)) (fun x => inl (gS prm x)) inl_hsame
            inl_hdiff (algT prm d) y)
      · exact congrArg TrivSqZeroExt.fst
          (@lift_gS prm _ _ (fun x => inl (gE prm x)) (fun x => inl (gS prm x)) inl_hsame
            inl_hdiff (algT prm d) y)
  | algebraMap c => rw [phi_algebraMap, psi_fst]
  | add x y _ _ hx hy => rw [map_add, TrivSqZeroExt.fst_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, TrivSqZeroExt.fst_mul, hx, hy]

/-- **A derivation of `K` extends to `R_133`** (coefficientwise): `D(c) = d(c)` on scalars,
`D(x) = D(x*) = 0`. -/
noncomputable def coeffDeriv (d : RingDerivation prm.K) : RingDerivation (R_133 prm) where
  toFun r := (phi d r).snd
  map_add' a b := by rw [map_add, TrivSqZeroExt.snd_add]
  leibniz' a b := by
    rw [map_mul, TrivSqZeroExt.snd_mul, phi_fst, phi_fst]
    simp [add_comm]

theorem coeffDeriv_algebraMap (d : RingDerivation prm.K) (c : prm.K) :
    coeffDeriv d (algebraMap prm.K (R_133 prm) c) = algebraMap prm.K (R_133 prm) (d c) := by
  change (phi d (algebraMap prm.K (R_133 prm) c)).snd = _
  rw [phi_algebraMap, psi_snd]

end R_133

end DartLean
