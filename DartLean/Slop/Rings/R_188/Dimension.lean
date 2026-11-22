module

public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.Rings.R_188.Properties
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim
public import DartLean.Slop.Rings.R_188.P_70

@[expose] public section

/-! # Dimensions of `R_188` -/

namespace DartLean

universe u

/-! ## `DIM_000001` (classical Krull dimension) for `RING_000188`: `∞`

`Λ` is infinite, so it has a surjection `κ : Λ → Λ` that is not injective (`Λ ≃ Option Λ`).
Relabelling the generators `a_{iλ} ↦ a_{iκ(λ)}` commutes with the action of `H` (which only moves
`i`), so it extends to a surjective, non-injective endomorphism `θ` of `G = A ⋊ H`, and hence to a
surjective endomorphism of `ℚG` killing `a_{0λ₁} − a_{0λ₂}` for `κ λ₁ = κ λ₂`, `λ₁ ≠ λ₂`.  Since
`ℚG` is prime (`P_9_R_188`), the kernels of the iterates form an infinite strictly increasing chain
of primes (`ringClassicalKrullDim_eq_top_of_surjective_endo`). -/

namespace R_188.K

open R_188

variable (prm : R_188.Param.{u})

/-- `Option Λ ≃ Λ` for the infinite set `Λ`. -/
noncomputable def optEquiv : Option (Lam prm) ≃ Lam prm := by
  have := DartLean.R_188.infinite_Lam prm
  exact Classical.choice (Cardinal.eq.1 (by
    rw [Cardinal.mk_option, Cardinal.add_one_eq (Cardinal.infinite_iff.mp this)]))

/-- A surjection `κ : Λ → Λ` identifying two points. -/
noncomputable def kappa (l : Lam prm) : Lam prm :=
  ((optEquiv prm).symm l).elim (optEquiv prm none) id

theorem kappa_surjective : Function.Surjective (kappa prm) := fun m =>
  ⟨optEquiv prm (some m), by simp [kappa]⟩

theorem kappa_none : kappa prm (optEquiv prm none) = optEquiv prm none := by simp [kappa]

theorem kappa_some_none :
    kappa prm (optEquiv prm (some (optEquiv prm none))) = optEquiv prm none := by simp [kappa]

theorem optEquiv_none_ne :
    optEquiv prm none ≠ optEquiv prm (some (optEquiv prm none)) := fun h =>
  Option.some_ne_none _ ((optEquiv prm).injective h).symm

/-- The relabelling of indices. -/
noncomputable def idx (p : ℕ × Lam prm) : ℕ × Lam prm := (p.1, kappa prm p.2)

/-- The relabelling on `A`. -/
noncomputable def fA : Multiplicative (A prm) →* Multiplicative (A prm) :=
  AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom (idx prm))

theorem fA_apply (x : Multiplicative (A prm)) :
    fA prm x = Multiplicative.ofAdd (Finsupp.mapDomain (idx prm) x.toAdd) := rfl

theorem fA_comm (h : H) :
    (fA prm).comp (phi prm h).toMonoidHom = (phi prm h).toMonoidHom.comp (fA prm) := by
  refine MonoidHom.ext fun x => ?_
  change Multiplicative.ofAdd (Finsupp.mapDomain (idx prm)
      (Finsupp.equivMapDomain (idxEquiv prm h) x.toAdd)) =
    Multiplicative.ofAdd (Finsupp.equivMapDomain (idxEquiv prm h)
      (Finsupp.mapDomain (idx prm) x.toAdd))
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- The relabelling endomorphism `θ` of `G = A ⋊ H`. -/
noncomputable def theta : G prm →* G prm :=
  SemidirectProduct.map (fA prm) (MonoidHom.id H) (fA_comm prm)

theorem theta_surjective : Function.Surjective (theta prm) := by
  rintro ⟨n, g⟩
  obtain ⟨n', hn'⟩ := Finsupp.mapDomain_surjective
    (f := idx prm) (M := ZMod 2) (fun p => by
      obtain ⟨l, hl⟩ := kappa_surjective prm p.2
      exact ⟨(p.1, l), by simp [idx, hl]⟩) n.toAdd
  refine ⟨⟨Multiplicative.ofAdd n', g⟩, ?_⟩
  change (⟨fA prm (Multiplicative.ofAdd n'), g⟩ : G prm) = ⟨n, g⟩
  rw [fA_apply]
  change (⟨Multiplicative.ofAdd (Finsupp.mapDomain (idx prm) n'), g⟩ : G prm) = ⟨n, g⟩
  rw [hn']
  rfl

theorem theta_aG (i : ℕ) (l : Lam prm) : theta prm (aG prm i l) = aG prm i (kappa prm l) := by
  rw [theta, aG, SemidirectProduct.map_inl, aG, fA_apply]
  congr 1
  change Multiplicative.ofAdd (Finsupp.mapDomain (idx prm) (Finsupp.single (i, l) 1)) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- The induced endomorphism of `ℚG`. -/
noncomputable def rho : R_188 prm →+* R_188 prm :=
  MonoidAlgebra.mapDomainRingHom ℚ (theta prm)

theorem rho_surjective : Function.Surjective (rho prm) := by
  intro x
  obtain ⟨y, hy⟩ := Finsupp.mapDomain_surjective (theta_surjective prm)
    (MonoidAlgebra.coeff (x : MonoidAlgebra ℚ (G prm)))
  refine ⟨MonoidAlgebra.ofCoeff y, ?_⟩
  change MonoidAlgebra.mapDomain (theta prm) (MonoidAlgebra.ofCoeff y) = x
  rw [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff, hy, MonoidAlgebra.ofCoeff_coeff]

theorem rho_of (g : G prm) : rho prm (of prm g) = of prm (theta prm g) := by
  change MonoidAlgebra.mapDomain (theta prm) (MonoidAlgebra.single g 1) = _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

end R_188.K

section

open Cardinal

namespace R_188

variable (prm : R_188.Param.{u})

private theorem aG_injective : Function.Injective (fun l : R_188.Lam prm => R_188.aG prm 0 l) := by
  intro l l' h
  have h1 : R_188.a prm 0 l = R_188.a prm 0 l' := SemidirectProduct.inl_injective h
  exact (Prod.mk.inj (R_188.a_injective prm h1)).2

private theorem aleph0_le_Lam : ℵ₀ ≤ #(R_188.Lam prm) :=
  Cardinal.infinite_iff.mp (infinite_Lam prm)

private theorem card_A_le : #(R_188.A prm) ≤ #(R_188.Lam prm) := by
  have := infinite_Lam prm
  have : Infinite (ℕ × R_188.Lam prm) := inferInstance
  rw [R_188.A, Cardinal.mk_finsupp_lift_of_infinite]
  refine max_le ?_ ?_
  · rw [Cardinal.mk_prod, Cardinal.mk_nat]
    simp only [Cardinal.lift_aleph0, Cardinal.lift_id']
    exact (Cardinal.aleph0_mul_eq (aleph0_le_Lam prm)).le
  · exact (Cardinal.lift_le_aleph0.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)).trans
      (aleph0_le_Lam prm)

private theorem card_G_le : #(R_188.G prm) ≤ #(R_188.Lam prm) := by
  have hinj : Function.Injective
      (fun g : R_188.G prm => ((g.left : Multiplicative (R_188.A prm)), g.right)) := by
    intro g g' h
    exact SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_prod]
  have h1 : #(Multiplicative (R_188.A prm)) ≤ #(R_188.Lam prm) :=
    (Cardinal.mk_congr Multiplicative.toAdd).le.trans (card_A_le prm)
  have h1' : Cardinal.lift.{0, u} #(Multiplicative (R_188.A prm)) ≤ #(R_188.Lam prm) := by
    simpa using h1
  have h2 : Cardinal.lift.{u, 0} #R_188.H ≤ #(R_188.Lam prm) :=
    (Cardinal.lift_le_aleph0.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)).trans
      (aleph0_le_Lam prm)
  exact (mul_le_mul' h1' h2).trans_eq (Cardinal.mul_eq_self (aleph0_le_Lam prm))

end R_188

section
open R_188 R_188.K in
/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000188`: `∞`.**  `ℚG` is prime
and the relabelling `a_{iλ} ↦ a_{iκ(λ)}` (`κ` a non-injective surjection of `Λ`) induces a
surjective endomorphism with nonzero kernel. -/
@[dart_ring_fact]
theorem R_188_krullDim_eq (prm : R_188.Param.{u}) :
    ringClassicalKrullDim (R_188 prm) = ⊤ := by
  set l₁ := optEquiv prm none
  set l₂ := optEquiv prm (some (optEquiv prm none))
  have hne : aG prm 0 l₁ ≠ aG prm 0 l₂ := fun h => optEquiv_none_ne prm (by
    simp only [aG] at h
    have h2 : a prm 0 l₁ = a prm 0 l₂ := SemidirectProduct.inl_injective h
    have := @a_injective prm (0, l₁) (0, l₂) h2
    exact congrArg Prod.snd this)
  refine ringClassicalKrullDim_eq_top_of_surjective_endo (P_9_R_188 prm) (rho prm)
    (rho_surjective prm) (z := of prm (aG prm 0 l₁) - of prm (aG prm 0 l₂)) ?_ ?_
  · rw [map_sub, rho_of, rho_of, theta_aG, theta_aG, kappa_none, kappa_some_none, sub_self]
  · rw [sub_ne_zero]
    intro h
    exact hne (MonoidAlgebra.single_left_injective (r := (1 : ℚ)) one_ne_zero h)
end

/-- **Cardinality of `RING_000188`** (Domanov's `ℚG`, `G = A ⋊ H`): `|ℚG| = |Λ|`.  So it depends
on the free parameter `Λ` (any set with `|Λ| > 𝔠`), and is never `𝔠`. -/
@[dart_ring_fact]
theorem R_188_card_eq (prm : R_188.Param.{u}) :
    Cardinal.mk (R_188 prm) = Cardinal.mk (R_188.Lam prm) := by
  have hlam := R_188.infinite_Lam prm
  have : Infinite (R_188.G prm) := Infinite.of_injective _ (R_188.aG_injective prm)
  apply le_antisymm
  · change #(MonoidAlgebra ℚ (R_188.G prm)) ≤ _
    rw [Cardinal.mk_congr (MonoidAlgebra.coeffEquiv (R := ℚ) (M := R_188.G prm)),
      Cardinal.mk_finsupp_lift_of_infinite]
    refine max_le (by simpa using R_188.card_G_le prm) ?_
    exact (Cardinal.lift_le_aleph0.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)).trans
      (R_188.aleph0_le_Lam prm)
  · have hinj : Function.Injective
        (fun l : R_188.Lam prm => (MonoidAlgebra.single (R_188.aG prm 0 l) (1 : ℚ) : R_188 prm)) := by
      intro l l' h
      have := Finsupp.single_left_injective (b := (1 : ℚ)) one_ne_zero
        (by simpa using congrArg MonoidAlgebra.coeff h)
      exact R_188.aG_injective prm this
    exact Cardinal.mk_le_of_injective hinj

end

/-! ## `RING_000188`: global dimension `≥ 2` on both sides

The ZFC lower bound, for every value of the parameter: neither side is hereditary
(`not_P_70_left_R_188`, `not_P_70_right_R_188`; the left ideal `∑_λ ℚG (1 - a_{0λ})` is not
projective), so both global dimensions are `≥ 2`.

The exact value is `m + 1` where `|Λ| = ℵₘ` (`∞` if `|Λ| ≥ ℵ_ω`): the commuting idempotents
`(1 + a_{0λ})/2` form a nice set of size `|Λ|` (every product `∏_U e ∏_V (1 - e)` has identity
coefficient `2^{-|U|-|V|} ≠ 0`), so B. L. Osofsky, *Homological dimension and cardinality*, Trans.
Amer. Math. Soc. 151 (1970) 641–649, Theorem A gives `≥ m + 1`; the ring is von Neumann regular
of cardinality `|Λ|` (`DartLean.R_188_card_eq`), so B. L. Osofsky, *Upper bounds on homological dimensions*,
Nagoya Math. J. 32 (1968) 315–322, Cor. 1.6 gives `≤ m + 1`.  Since `|Λ| > 𝔠 ≥ ℵ₁`, every member
has `|Λ| ≥ ℵ₂`, so the value is `≥ 3` in ZFC; only the `n = 1` case of Theorem A (`≥ 2`) is
formalized here. -/

/-- **`2 ≤ l.gl.dim R_188`** for every parameter `Λ` (ZFC; the exact value is `m + 1`,
`|Λ| = ℵₘ`). -/
theorem two_le_globalDimension_R_188 (prm : R_188.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_188 prm) :=
  two_le_globalDimension_of_not_P_70_left (not_P_70_left_R_188 prm)

/-- **`2 ≤ r.gl.dim R_188`** for every parameter `Λ` (ZFC; the exact value is `m + 1`,
`|Λ| = ℵₘ`). -/
theorem two_le_globalDimension_R_188_op (prm : R_188.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_188 prm)ᵐᵒᵖ :=
  two_le_globalDimension_op_of_not_P_70_right (not_P_70_right_R_188 prm)

end DartLean
