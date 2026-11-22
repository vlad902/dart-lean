module

public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.Rings.R_186.Def
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000186` is lift/rad (`PROP_000026`)

This is the easy half of Diesl–Dittmer–Nielsen, *Idempotent lifting and ring extensions*,
J. Algebra Appl. **15** (2016) 1650112, **Theorem 2.1** (`CITE_000632`): with
`B = k[a,b,c]`, `I = (a² - a + bc)` and `S` the localization of `B` at `1 + I`,

* `S ⧸ I·S ≅ B ⧸ I =: A`,
* `A` is a **domain** — the paper gets this from an explicit `ℕ × ℕ`-valued degree on the normal
  forms of `A`; here it is cheaper to note that `a² - a + bc` is a *monic quadratic in `a`* over
  `k[b, c]`, and it is irreducible because a factorization would make `1 - 4bc` a square in
  `k[b, c]`, which it is not (specialize `b := 1`: `1 - 4c` has odd degree),
* `A` is **semiprimitive** — the paper argues that `A` has no nontrivial units; here it is a
  finitely generated `ℚ`-algebra, hence a Jacobson ring, and a domain, so `J(A) = 0` (the same
  route `R_202`/`R_207` take),
* hence `J(S) = I·S` and `S ⧸ J(S) ≅ A` is a domain, whose only idempotents are `0` and `1` —
  and those lift trivially.

DDN's Theorem 2.1 continues by showing that `!![a, b; c, 1-a]`, which *is* idempotent modulo
`J(M₂(S))`, does **not** lift. -/

namespace R_186.Core

/-- `f` read in `(ℚ[b, c])[a]`: the monic quadratic `X² - X + C(bc)`. -/
noncomputable def g : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (X 0 * X 1)

theorem finSuccEquiv_f : MvPolynomial.finSuccEquiv ℚ 2 f = g := by
  have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := rfl
  have h2 : (2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
  rw [f, g, map_add, map_sub, map_pow, map_mul, MvPolynomial.finSuccEquiv_X_zero, h1, h2,
    MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.C_mul]

theorem g_monic : g.Monic := by
  unfold g
  monicity!

theorem g_natDegree : g.natDegree = 2 := by
  unfold g
  compute_degree!

theorem g_coeff_zero : g.coeff 0 = X 0 * X 1 := by
  simp [g, Polynomial.coeff_X_pow]

theorem g_coeff_one : g.coeff 1 = -1 := by
  simp [g, Polynomial.coeff_X_pow]

/-- `1 - 4bc` is not a square in `ℚ[b, c]`: specialize `b := 1`, `c := t`, and compare degrees —
`1 - 4t` has degree `1`, while a square has even degree. -/
theorem not_sq_one_sub_four_mul (s : MvPolynomial (Fin 2) ℚ) :
    s ^ 2 ≠ 1 - 4 * (X 0 * X 1) := by
  intro h
  have h' := congrArg (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X]) h
  simp only [map_pow, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h'
  set t : Polynomial ℚ := MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] s with ht
  have hdeg : (1 - 4 * Polynomial.X : Polynomial ℚ).natDegree = 1 := by compute_degree!
  have := congrArg Polynomial.natDegree h'
  rw [Polynomial.natDegree_pow, hdeg] at this
  omega

theorem g_irreducible : Irreducible g := by
  by_contra hcon
  obtain ⟨c₁, c₂, h0, h1⟩ :=
    (g_monic.not_irreducible_iff_exists_add_mul_eq_coeff g_natDegree).mp hcon
  rw [g_coeff_zero] at h0
  rw [g_coeff_one] at h1
  exact not_sq_one_sub_four_mul (c₁ - c₂) (by linear_combination 4 * h0 + (1 - c₁ - c₂) * h1)

theorem g_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp g_irreducible

theorem f_prime : Prime f :=
  (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv.toMulEquiv).mp
    (by rw [show ((MvPolynomial.finSuccEquiv ℚ 2).toRingEquiv.toMulEquiv f) =
      MvPolynomial.finSuccEquiv ℚ 2 f from rfl, finSuccEquiv_f]; exact g_prime)

instance I_isPrime : I.IsPrime := (Ideal.span_singleton_prime f_prime.ne_zero).mpr f_prime

/-- `A = ℚ[a, b, c] ⧸ (a² - a + bc)`.  This is `S ⧸ J(S)`. -/
abbrev A := MvPolynomial (Fin 3) ℚ ⧸ I

/-- `A` is semiprimitive: a finitely generated `ℚ`-algebra is a Jacobson ring, and `A` is a
domain, so `⊥` is radical and equal to its own Jacobson radical. -/
theorem A_jacobson_eq : Ring.jacobson A = ⊥ := by
  rw [← Ideal.jacobson_bot]
  exact IsJacobsonRing.out' _ Ideal.isRadical_bot

/-- Every denominator maps to `1` in `A`. -/
theorem mk_eq_one_of_mem_S {y : Base} (hy : y ∈ S) : Ideal.Quotient.mk I y = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_S_iff.mp hy

/-- The residue map `ℚ[a,b,c] → A` inverts `1 + I`, hence factors through the localization. -/
noncomputable def toA : R_186 →+* A :=
  IsLocalization.lift (M := S) (S := R_186) (g := Ideal.Quotient.mk I)
    fun y => (mk_eq_one_of_mem_S y.property) ▸ isUnit_one

theorem toA_algebraMap (x : Base) : toA (algebraMap Base R_186 x) = Ideal.Quotient.mk I x :=
  IsLocalization.lift_eq _ x

theorem toA_surjective : Function.Surjective toA := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap Base R_186 x, toA_algebraMap x⟩

/-- The kernel of `S ↠ A` is the principal ideal generated by the image of `f`. -/
theorem ker_toA : RingHom.ker toA = Ideal.span {f_186} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (S := R_186) S x
    have hspec : algebraMap Base R_186 (d : Base) * IsLocalization.mk' R_186 n d
        = algebraMap Base R_186 n := IsLocalization.mk'_spec' R_186 n d
    have hn : Ideal.Quotient.mk I n = 0 := by
      have h2 := congrArg toA hspec
      rw [map_mul, hx, mul_zero, toA_algebraMap] at h2
      exact h2.symm
    rw [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton] at hn
    obtain ⟨h, rfl⟩ := hn
    obtain ⟨u, hu'⟩ : IsUnit (algebraMap Base R_186 (d : Base)) :=
      IsLocalization.map_units R_186 d
    rw [Ideal.mem_span_singleton]
    refine ⟨(↑u⁻¹ : R_186) * algebraMap Base R_186 h, ?_⟩
    have key : algebraMap Base R_186 (d : Base) * IsLocalization.mk' R_186 (f * h) d
        = f_186 * algebraMap Base R_186 h := by
      rw [hspec, f_186, map_mul]
    calc IsLocalization.mk' R_186 (f * h) d
        = (↑u⁻¹ : R_186) * (algebraMap Base R_186 (d : Base)
            * IsLocalization.mk' R_186 (f * h) d) := by
          rw [← hu', ← mul_assoc, u.inv_mul, one_mul]
      _ = f_186 * ((↑u⁻¹ : R_186) * algebraMap Base R_186 h) := by
          rw [key]; ring
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, f_186,
      toA_algebraMap]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self f)

/-- `f·S ⊆ J(S)`: this is `isUnit_mul_add_one` packaged through `Ring.mem_jacobson_iff`. -/
theorem span_f_le_jacobson : Ideal.span {f_186} ≤ Ring.jacobson R_186 := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  refine Ring.mem_jacobson_iff.mpr fun y => ?_
  exact isUnit_mul_add_one f (Ideal.mem_span_singleton_self f) y

end R_186.Core

open R_186.Core in
/-- The Jacobson radical of `R_186`: `J(S) = f·S`. The inclusion `⊇` is `span_f_le_jacobson`, and
`⊆` because the quotient by `f·S` is `A`, which is semiprimitive. -/
@[dart_ring_fact]
theorem R_186_jacobson_eq : Ring.jacobson R_186 = RingHom.ker R_186.Core.toA := by
  refine le_antisymm ?_ (ker_toA ▸ span_f_le_jacobson)
  have hker : RingHom.ker toA ≤ Ring.jacobson R_186 := ker_toA ▸ span_f_le_jacobson
  have hjac : Ideal.jacobson (RingHom.ker toA) = Ring.jacobson R_186 := by
    refine le_antisymm ?_ ?_
    · rw [← Ideal.jacobson_bot]
      calc Ideal.jacobson (RingHom.ker toA)
          ≤ Ideal.jacobson (Ideal.jacobson (⊥ : Ideal R_186)) := by
            exact Ideal.jacobson_mono (by rwa [Ideal.jacobson_bot])
        _ = Ideal.jacobson (⊥ : Ideal R_186) := Ideal.jacobson_idem
    · rw [← Ideal.jacobson_bot]
      exact Ideal.jacobson_mono bot_le
  have hmap := Ideal.map_jacobson_of_surjective (f := toA) toA_surjective (I := RingHom.ker toA)
    le_rfl
  rw [hjac] at hmap
  have hbot : Ideal.map toA (RingHom.ker toA) = ⊥ :=
    le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) bot_le
  rw [hbot, Ideal.jacobson_bot, A_jacobson_eq] at hmap
  intro x hx
  rw [RingHom.mem_ker]
  have : toA x ∈ Ideal.map toA (Ring.jacobson R_186) := Ideal.mem_map_of_mem _ hx
  rw [hmap, Ideal.mem_bot] at this
  exact this

namespace R_186.Core

/-- `S ⧸ J(S) ≅ A`. -/
noncomputable def quotJacobsonEquiv : (R_186 ⧸ Ring.jacobson R_186) ≃+* A :=
  (Ideal.quotEquivOfEq DartLean.R_186_jacobson_eq).trans
    (RingHom.quotientKerEquivOfSurjective toA_surjective)

end R_186.Core

/-- `RING_000186` is lift/rad: `S ⧸ J(S) ≅ ℚ[a,b,c]/(a² - a + bc)` is a domain, so its only
idempotents are `0` and `1`, and those lift to `0` and `1`. -/
@[dart_ring_property]
theorem P_26_R_186 : P_26 R_186 := by
  dsimp [P_26]
  intro e' he'
  have h := (he'.map R_186.Core.quotJacobsonEquiv)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp h with h0 | h0
  · refine ⟨0, IsIdempotentElem.zero, ?_⟩
    have : e' = 0 := by
      have := congrArg R_186.Core.quotJacobsonEquiv.symm h0
      rwa [RingEquiv.symm_apply_apply, map_zero] at this
    rw [this, map_zero]
  · refine ⟨1, IsIdempotentElem.one, ?_⟩
    have : e' = 1 := by
      have := congrArg R_186.Core.quotJacobsonEquiv.symm h0
      rwa [RingEquiv.symm_apply_apply, map_one] at this
    rw [this, map_one]

end DartLean
