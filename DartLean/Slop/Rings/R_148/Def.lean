module

public import DartLean.Slop.Rings.R_158.Def
public import Mathlib.Algebra.SkewPolynomial.Basic

@[expose] public section

namespace DartLean

open MvPolynomial Multiplicative

/-! # `RING_000148` — Ram's Ore extension ring

DART: *let `S = ℚ[…, x₋₁, x₀, x₁, …]`, `I = ({x_k x_{k+a} x_{k+2a} : k ∈ ℤ, a ∈ ℤ \ {0}})` an
ideal of `S`, and `σ` the `ℚ`-automorphism of `S` with `σ(xᵢ) = x_{i+1}`.  Then `σ` induces a
`ℚ`-automorphism of `T = S/I` (`T` is `R_158`).  The required ring is the skew polynomial ring
`R = T[x; σ]`.*

Source: J. Ram, *On the semisimplicity of skew polynomial rings*, Proc. Amer. Math. Soc. **90**
(1984) 347–351 (DART's `CITE_000555`, Example 2.2).

`T = R_158` is already formalized (`DartLean/Slop/Rings/R_158/Def.lean`), with `I` presented by
the exponent-vector generating set `R_158Gens`.  The shift `xᵢ ↦ x_{i+1}` is
`MvPolynomial.renameEquiv ℚ (Equiv.addRight 1)`; it permutes `R_158Gens` (the generator with
parameters `(z, a)` goes to the one with parameters `(z+1, a)`), so it carries `I` onto `I` and
descends to a ring automorphism `R_158Shift` of `T`.

Mathlib's `SkewPolynomial T` registers the twisting endomorphism through an action of
`Multiplicative ℕ`, so the automorphism is packaged as
`MulSemiringAction (Multiplicative ℕ) R_158` via `powersHom` into `RingAut R_158`; then
`R_148 := SkewPolynomial R_158`, whose multiplication is exactly `x · t = σ(t) · x`.

Note DART's generating set writes `a ∈ ℤ \ {0}`, while `R_158Gens` uses `0 < a`; the two generate
the same ideal, since `{z, z+a, z+2a} = {z', z'+(-a), z'+2(-a)}` for `z' = z + 2a`. -/

/-- The shift `xᵢ ↦ x_{i+1}` on `S = ℚ[xᵢ : i ∈ ℤ]`, as a ring automorphism. -/
noncomputable def shiftEquiv : MvPolynomial ℤ ℚ ≃+* MvPolynomial ℤ ℚ :=
  (renameEquiv ℚ (Equiv.addRight (1 : ℤ))).toRingEquiv

@[simp] theorem shiftEquiv_X (i : ℤ) : shiftEquiv (X i) = X (i + 1) := by
  simp [shiftEquiv]

theorem shiftEquiv_monomial (m : ℤ →₀ ℕ) (c : ℚ) :
    shiftEquiv (monomial m c) = monomial (Finsupp.mapDomain (· + 1) m) c := by
  simp [shiftEquiv, rename_monomial]

/-- The shift permutes the arithmetic-progression exponent vectors: it sends the generator with
parameters `(z, a)` to the one with parameters `(z + 1, a)`. -/
theorem mapDomain_image_R_158Gens :
    (Finsupp.mapDomain (fun i : ℤ => i + 1)) '' R_158Gens = R_158Gens := by
  ext g
  constructor
  · rintro ⟨h, ⟨z, a, ha, rfl⟩, rfl⟩
    refine ⟨z + 1, a, ha, ?_⟩
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    ring_nf
  · rintro ⟨z, a, ha, rfl⟩
    refine ⟨Finsupp.single (z - 1) 1 + Finsupp.single (z - 1 + a) 1 +
      Finsupp.single (z - 1 + 2 * a) 1, ⟨z - 1, a, ha, rfl⟩, ?_⟩
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    ring_nf

/-- The shift carries `I` onto `I`. -/
theorem map_shiftEquiv_R_158Ideal : R_158Ideal.map (shiftEquiv : _ →+* _) = R_158Ideal := by
  rw [R_158Ideal, Ideal.map_span, ← Set.image_comp]
  congr 1
  rw [show ((shiftEquiv : MvPolynomial ℤ ℚ →+* MvPolynomial ℤ ℚ) ∘
      fun s : ℤ →₀ ℕ => monomial s (1 : ℚ))
      = (fun s : ℤ →₀ ℕ => monomial s (1 : ℚ)) ∘ Finsupp.mapDomain (fun i : ℤ => i + 1) from
    funext fun s => shiftEquiv_monomial s 1]
  rw [Set.image_comp, mapDomain_image_R_158Gens]

/-- `σ`: the induced `ℚ`-automorphism `xᵢ ↦ x_{i+1}` of `T = R_158`. -/
noncomputable def R_158Shift : R_158 ≃+* R_158 :=
  Ideal.quotientEquiv R_158Ideal R_158Ideal shiftEquiv map_shiftEquiv_R_158Ideal.symm

theorem R_158Shift_mk (f : MvPolynomial ℤ ℚ) :
    R_158Shift (R_158.mk f) = R_158.mk (shiftEquiv f) := rfl

@[simp] theorem R_158Shift_x (i : ℤ) : R_158Shift (R_158.x i) = R_158.x (i + 1) := by
  rw [R_158.x, R_158Shift_mk, shiftEquiv_X, R_158.x]

/-- The action of `Multiplicative ℕ` on `T` by powers of the shift, as required by Mathlib's
`SkewPolynomial`. -/
noncomputable instance R_158ShiftAction : MulSemiringAction (Multiplicative ℕ) R_158 :=
  MulSemiringAction.compHom _ (powersHom (RingAut R_158) R_158Shift)

/-- **`RING_000148`, Ram's Ore extension ring** `R = T[x; σ]`, `T = R_158`. -/
@[implicit_reducible]
noncomputable def R_148 := SkewPolynomial R_158

noncomputable instance : Ring R_148 := inferInstanceAs (Ring (SkewPolynomial R_158))

instance : Nontrivial R_148 := inferInstanceAs (Nontrivial (SkewPolynomial R_158))

attribute [dart_ring] R_148

end DartLean
