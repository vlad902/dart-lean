module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_148.Base

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000148` is involutive (`PROP_000163`)

`ρ : xᵢ ↦ x_{-i}` permutes the progression generators of `T = R_158`, so it is a ring
automorphism of `T` with `ρ² = 1` and `σ ρ σ = ρ` (`σ` the shift).  Iterating, `σⁿ ρ σⁿ = ρ`.
The involution of `R = T[Y; σ]` is `f = Σ fₙ Yⁿ ↦ Σ Yⁿ ρ(fₙ) = Σ σⁿ(ρ fₙ) Yⁿ`: in coefficients
`(f*)ₙ = σⁿ(ρ fₙ)`.  Anti-multiplicativity is the coefficient identity
`σⁿ ρ (fᵢ σⁱ gⱼ) = σʲ ρ(gⱼ) · σⁿ ρ(fᵢ)` for `i + j = n` (using `σⁿ ρ σⁱ = σʲ ρ` and that `T` is
commutative), and `f** = f` is `σⁿ ρ σⁿ ρ = ρ² = 1`. -/

namespace R_148

/-- `xᵢ ↦ x_{-i}` on `S = ℚ[xᵢ : i ∈ ℤ]`. -/
noncomputable def negEquiv : MvPolynomial ℤ ℚ ≃+* MvPolynomial ℤ ℚ :=
  (renameEquiv ℚ (Equiv.neg ℤ)).toRingEquiv

theorem negEquiv_apply (f : MvPolynomial ℤ ℚ) : negEquiv f = rename (fun i : ℤ => -i) f := rfl

theorem negEquiv_monomial (m : ℤ →₀ ℕ) (c : ℚ) :
    negEquiv (monomial m c) = monomial (Finsupp.mapDomain (fun i : ℤ => -i) m) c := by
  rw [negEquiv_apply, rename_monomial]

theorem mapDomain_neg_image_R_158Gens :
    (Finsupp.mapDomain (fun i : ℤ => -i)) '' R_158Gens = R_158Gens := by
  ext g
  constructor
  · rintro ⟨h, ⟨z, a, ha, rfl⟩, rfl⟩
    refine ⟨-z - 2 * a, a, ha, ?_⟩
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      show -z - 2 * a + a = -(z + a) by ring, show -z - 2 * a + 2 * a = -z by ring,
      show -z - 2 * a = -(z + 2 * a) by ring]
    abel
  · rintro ⟨z, a, ha, rfl⟩
    refine ⟨Finsupp.single (-z - 2 * a) 1 + Finsupp.single (-z - a) 1 +
      Finsupp.single (-z) 1, ⟨-z - 2 * a, a, ha, ?_⟩, ?_⟩
    · rw [show -z - 2 * a + a = -z - a by ring, show -z - 2 * a + 2 * a = -z by ring]
    · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        show -(-z - 2 * a) = z + 2 * a by ring, show -(-z - a) = z + a by ring, neg_neg]
      abel

theorem map_negEquiv_R_158Ideal : R_158Ideal.map (negEquiv : _ →+* _) = R_158Ideal := by
  rw [R_158Ideal, Ideal.map_span, ← Set.image_comp]
  congr 1
  rw [show ((negEquiv : MvPolynomial ℤ ℚ →+* MvPolynomial ℤ ℚ) ∘
      fun s : ℤ →₀ ℕ => monomial s (1 : ℚ))
      = (fun s : ℤ →₀ ℕ => monomial s (1 : ℚ)) ∘ Finsupp.mapDomain (fun i : ℤ => -i) from
    funext fun s => negEquiv_monomial s 1]
  rw [Set.image_comp, mapDomain_neg_image_R_158Gens]

/-- `ρ : xᵢ ↦ x_{-i}` on `T = R_158`. -/
noncomputable def rho : R_158 ≃+* R_158 :=
  Ideal.quotientEquiv R_158Ideal R_158Ideal negEquiv map_negEquiv_R_158Ideal.symm

theorem rho_mk (f : MvPolynomial ℤ ℚ) : rho (R_158.mk f) = R_158.mk (negEquiv f) := rfl

theorem rho_rho (t : R_158) : rho (rho t) = t := by
  obtain ⟨f, rfl⟩ := R_158.mk_surjective t
  rw [rho_mk, rho_mk, negEquiv_apply, negEquiv_apply, rename_rename]
  congr 1
  rw [show ((fun i : ℤ => -i) ∘ fun i : ℤ => -i) = id from funext fun i => by simp, rename_id]
  rfl

/-- `σ ρ σ = ρ`. -/
theorem shift_rho_shift (t : R_158) : R_158Shift (rho (R_158Shift t)) = rho t := by
  obtain ⟨f, rfl⟩ := R_158.mk_surjective t
  rw [R_158Shift_mk, rho_mk, R_158Shift_mk, rho_mk]
  congr 1
  change rename (fun i : ℤ => i + 1) (rename (fun i : ℤ => -i) (rename (fun i : ℤ => i + 1) f))
    = rename (fun i : ℤ => -i) f
  rw [rename_rename, rename_rename]
  have e : (((fun i : ℤ => i + 1) ∘ fun i : ℤ => -i) ∘ fun i : ℤ => i + 1) = fun i : ℤ => -i :=
    funext fun i => by simp only [Function.comp_apply]; ring
  rw [e]

local notation "φ" => ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)

/-- `σⁿ ρ σⁿ = ρ`. -/
theorem phi_iterate_rho_phi_iterate (n : ℕ) (t : R_158) : φ^[n] (rho (φ^[n] t)) = rho t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', phi_apply, phi_apply,
        shift_rho_shift, ih]

/-- `σⁿ ρ σⁱ = σʲ ρ` when `i + j = n`. -/
theorem phi_iterate_rho_phi_iterate' {i j n : ℕ} (h : i + j = n) (t : R_158) :
    φ^[n] (rho (φ^[i] t)) = φ^[j] (rho t) := by
  subst h
  rw [add_comm, Function.iterate_add_apply, phi_iterate_rho_phi_iterate]

/-- The candidate involution, defined coefficientwise. -/
noncomputable def starFun (f : SkewPolynomial R_158) : SkewPolynomial R_158 :=
  f.sum fun n a => SkewPolynomial.monomial n (φ^[n] (rho a))

theorem coeff_starFun (f : SkewPolynomial R_158) (m : ℕ) :
    (starFun f).coeff m = φ^[m] (rho (f.coeff m)) := by
  classical
  rw [starFun, SkewPolynomial.sum_def, DartLean.SkewPolynomial.coeff_finset_sum]
  simp only [SkewPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [SkewPolynomial.notMem_support_iff.mp hm, map_zero, phi_iterate_zero]

theorem starFun_starFun (f : SkewPolynomial R_158) : starFun (starFun f) = f := by
  ext m
  rw [coeff_starFun, coeff_starFun, phi_iterate_rho_phi_iterate, rho_rho]

theorem starFun_add (f g : SkewPolynomial R_158) : starFun (f + g) = starFun f + starFun g := by
  ext m
  rw [SkewPolynomial.coeff_add, coeff_starFun, coeff_starFun, coeff_starFun,
    SkewPolynomial.coeff_add, map_add, ← RingHom.coe_pow, map_add]

theorem starFun_mul (f g : SkewPolynomial R_158) : starFun (f * g) = starFun g * starFun f := by
  ext n
  rw [coeff_starFun, DartLean.SkewPolynomial.coeff_mul, DartLean.SkewPolynomial.coeff_mul,
    map_sum, ← RingHom.coe_pow, map_sum, RingHom.coe_pow,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  simp only [Prod.fst_swap, Prod.snd_swap, coeff_starFun]
  rw [map_mul, ← RingHom.coe_pow, map_mul, RingHom.coe_pow,
    phi_iterate_rho_phi_iterate' (show ij.2 + ij.1 = n by omega), ← Function.iterate_add_apply,
    hij, mul_comm]

/-- **The involution of `R_148`.** -/
@[instance_reducible]
noncomputable def starRing : StarRing R_148 where
  star := starFun
  star_involutive := starFun_starFun
  star_mul := starFun_mul
  star_add := starFun_add

end R_148

/-- **`RING_000148` is involutive** (`PROP_000163`, `has:0`). -/
@[dart_ring_property]
theorem P_163_R_148 : P_163 R_148 := ⟨R_148.starRing⟩

end DartLean
