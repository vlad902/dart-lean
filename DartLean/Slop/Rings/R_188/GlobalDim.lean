module

public import DartLean.Slop.Rings.R_188.Dimension
public import DartLean.Slop.Dimension.OsofskyExact

@[expose] public section

/-! # `DIM_000004` for `RING_000188`: `l.gl.dim = r.gl.dim = alephIndex |Λ| + 1`

`R_188 = ℚ[A ⋊ H]` is von Neumann regular (`P_14_R_188`) of cardinality `|Λ|` (`R_188_card_eq`).
The commuting idempotents `e_λ = (1 + a_{0λ})/2`, `λ ∈ Λ`, of the commutative subalgebra `ℚ[A]` form
a nice family: for disjoint finite `U, V ⊆ Λ` the character `χ_V` of `A` with `χ_V(a_{0μ}) = -1`
for `μ ∈ V` and `= 1` otherwise sends `∏_U e_λ ∏_V (1 - e_μ)` to `1`, so that product is nonzero
in `ℚ[A]`, hence in `ℚ[A ⋊ H] ⊇ ℚ[A]` (`IsNiceFamily.of_ringHom`).  Osofsky's exact value
(`IsNiceFamily.globalDimension_eq_of_vonNeumannRegular`: Theorem A of B. L. Osofsky,
*Homological dimension and cardinality*, Trans. Amer. Math. Soc. 151 (1970) 641–649, with
Cor. 1.4 of B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968)
315–322) gives both global dimensions as `m + 1` when `|Λ| = ℵ_m`, and `∞` when `|Λ| ≥ ℵ_ω`. -/

namespace DartLean

universe u

open Cardinal

namespace R_188.GD

open R_188

variable (prm : R_188.Param.{u})

/-- The commutative group algebra `ℚ[A]`. -/
abbrev BA : Type u := MonoidAlgebra ℚ (Multiplicative (A prm))

/-- `e_λ = (1 + a_{0λ})/2 ∈ ℚ[A]`. -/
noncomputable def eA (l : Lam prm) : BA prm :=
  MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single (a prm 0 l) (1 / 2)

theorem eA_idem (l : Lam prm) : IsIdempotentElem (eA prm l) := by
  unfold IsIdempotentElem eA
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one, a_mul_self]
  rw [add_comm (MonoidAlgebra.single (a prm 0 l) _) (MonoidAlgebra.single 1 _), add_add_add_comm,
    ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  norm_num

/-- The sign character `ℤ/2 → ℚ`. -/
noncomputable def sgn2 : Multiplicative (ZMod 2) →* ℚ where
  toFun z := (-1) ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

/-- The character `χ_V` of `A`: `a_{iμ} ↦ -1` for `i = 0`, `μ ∈ V`, and `↦ 1` otherwise. -/
noncomputable def chi (V : Finset (Lam prm)) : Multiplicative (A prm) →* ℚ :=
  (sgn2).comp (AddMonoidHom.toMultiplicative
    (∑ μ ∈ V, Finsupp.applyAddHom ((0 : ℕ), μ) : A prm →+ ZMod 2))

open Classical in
theorem chi_a (V : Finset (Lam prm)) (l : Lam prm) :
    chi prm V (a prm 0 l) = if l ∈ V then -1 else 1 := by
  simp [chi, sgn2, a, Finsupp.single_apply]
  split_ifs <;> simp [ZMod.val_one]

/-- `χ_V` extended to `ℚ[A] → ℚ`. -/
noncomputable def psi (V : Finset (Lam prm)) : BA prm →+* ℚ :=
  (MonoidAlgebra.lift ℚ ℚ (Multiplicative (A prm)) (chi prm V)).toRingHom

open Classical in
theorem psi_eA (V : Finset (Lam prm)) (l : Lam prm) :
    psi prm V (eA prm l) = if l ∈ V then 0 else 1 := by
  simp [psi, eA, MonoidAlgebra.lift_single, chi_a]
  split_ifs <;> norm_num

/-- `ℚ[A] → ℚ[A ⋊ H]`. -/
noncomputable def incl : BA prm →+* R_188 prm :=
  MonoidAlgebra.mapDomainRingHom ℚ (SemidirectProduct.inl : Multiplicative (A prm) →* G prm)

theorem incl_injective : Function.Injective (incl prm) :=
  MonoidAlgebra.mapDomain_injective SemidirectProduct.inl_injective

/-- **The nice family `e_λ = (1 + a_{0λ})/2`, `λ ∈ Λ`, of `RING_000188`.** -/
theorem isNiceFamily : IsNiceFamily (fun l : Lam prm ↦ incl prm (eA prm l)) := by
  refine IsNiceFamily.of_ringHom (incl prm) (eA prm) (eA_idem prm) fun U V hUV h0 ↦ ?_
  have h1 := congrArg (psi prm V) ((map_eq_zero_iff _ (incl_injective prm)).mp h0)
  rw [map_zero, map_mul, map_prod, map_prod,
    Finset.prod_eq_one fun x hx ↦ by simp [psi_eA, Finset.disjoint_left.mp hUV hx],
    Finset.prod_eq_one fun x hx ↦ by simp [psi_eA, hx], one_mul] at h1
  exact one_ne_zero h1

end R_188.GD

/-- **`DIM_000004` (left) for `RING_000188`: `l.gl.dim R_188 = alephIndex |Λ| + 1`.** -/
@[dart_ring_fact]
theorem R_188_globalDimension_eq (prm : R_188.Param.{u}) :
    globalDimension.{u} (R_188 prm) =
      ((alephIndexENat #(R_188.Lam prm) + 1 : ℕ∞) : WithBot ℕ∞) :=
  (R_188.GD.isNiceFamily prm).globalDimension_eq_of_vonNeumannRegular (P_14_R_188 prm)
    (R_188_card_eq prm).le (aleph_one_le_continuum.trans (R_188.continuum_lt_card_Lam prm).le)

/-- **`DIM_000004` (right) for `RING_000188`: `r.gl.dim R_188 = alephIndex |Λ| + 1`.** -/
@[dart_ring_fact]
theorem R_188_globalDimension_op_eq (prm : R_188.Param.{u}) :
    globalDimension.{u} (R_188 prm)ᵐᵒᵖ =
      ((alephIndexENat #(R_188.Lam prm) + 1 : ℕ∞) : WithBot ℕ∞) :=
  (R_188.GD.isNiceFamily prm).globalDimension_op_eq_of_vonNeumannRegular (P_14_R_188 prm)
    (R_188_card_eq prm).le (aleph_one_le_continuum.trans (R_188.continuum_lt_card_Lam prm).le)

end DartLean
