module

public import DartLean.Slop.Rings.R_33.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Radicals.DimensionOneJacobson
public import DartLean.Slop.Rings.R_33.FractionField
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Rings.R_33.Subsets
public import DartLean.Slop.Excellence.DenseSingularLocus
public import DartLean.Slop.CommutativeAlgebra.SquareRootDomains
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.CountabilityTools
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.RingProperties.P_68.Def
public import DartLean.Slop.Divisibility.BezoutRootExtraction
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! # `R_33`: ring-property facts

Proofs of `P_m` facts about `R_33` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_33 : P_1 R_33 := by
  dsimp [P_1, R_33]
  exact ⟨⟨mul_comm⟩⟩

end

section

/-! ### `RING_000033` (the algebraic integers) has stable range 1

DART records `PROP_000027 = true` with the citation "T.Y. Lam, *Exercises in Classical Ring
Theory*, p. 286" (primary reference: Estes–Ohm, *Stable range in commutative rings*,
J. Algebra **7** (1967) 343–362).

The proof here is elementary; it uses only that `\bar{ℤ}` is integrally closed in the
algebraically closed field `ℂ`. Given `x a + b = 1` with `b ≠ 0`:

1. `a, x` generate a subring `O = ℤ[a, x]` that is a finite free `ℤ`-module, so `O/bO` is finite
   and `a` is a unit there; hence `a^n ≡ 1 (mod b)` for some `n ≥ 1`, and so
   `(-a)^(k+1) = 1 + b t` for `k + 1 = 2n` (`R_33_exists_neg_pow_eq`).
2. Pick `p, q` with `p (-a)^k + q b^k = 1` (`a`, `b` are coprime) and put `e = -t p`, `f = -t q`.
   Let `w ∈ ℂ` be a root of the monic `W^(k+1) + e W^k + f`; it is an algebraic integer.
3. `u = a + w b` then satisfies `(u - a)^(k+1) + b e (u - a)^k + b^(k+1) f = 0`, while the same
   expression at `u = 0` equals `1`; since `u ∣ P(u) - P(0)`, `u ∣ 1`. -/

/-- In `\bar{ℤ}`, if `a` is invertible modulo `b ≠ 0` then some power `(-a)^(k+1)` is `≡ 1`
modulo `b`. -/
theorem R_33_exists_neg_pow_eq (a b x : R_33) (hb : b ≠ 0) (h : x * a + b = 1) :
    ∃ k : ℕ, ∃ t : R_33, (-a) ^ (k + 1) = 1 + b * t := by
  classical
  let O : Subalgebra ℤ R_33 := Algebra.adjoin ℤ {a, x}
  have : Module.Finite ℤ O := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _)
    (fun y _ => Algebra.IsIntegral.isIntegral y)
  have : Module.Free ℤ O := Module.free_of_finite_type_torsion_free'
  let a' : O := ⟨a, Algebra.subset_adjoin (by simp)⟩
  let x' : O := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let b' : O := 1 - x' * a'
  have hb' : (b' : R_33) = b := by
    simp only [b', a', x', Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [← h]; ring
  let I : Ideal O := Ideal.span {b'}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h0
    apply hb
    rw [← hb', h0]
    rfl
  have := I.finiteQuotientOfFreeOfNeBot hI
  have hu : IsUnit (Ideal.Quotient.mk I a') := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I x') ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    rw [show a' * x' - 1 = -b' by simp only [b']; ring]
    exact I.neg_mem (Ideal.subset_span rfl)
  obtain ⟨u, hu⟩ := hu
  let n := Nat.card (O ⧸ I)ˣ
  have hn : 0 < n := Nat.card_pos
  have hpow : Ideal.Quotient.mk I (a' ^ n) = Ideal.Quotient.mk I 1 := by
    rw [map_pow, ← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hpow
  obtain ⟨s, hs⟩ := hpow
  have hs' := congrArg ((↑) : O → R_33) hs
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, Subalgebra.coe_pow,
    hb'] at hs'
  refine ⟨2 * n - 1, 2 * s + b * s ^ 2, ?_⟩
  rw [show 2 * n - 1 + 1 = 2 * n by omega, pow_mul, neg_sq, ← pow_mul, mul_comm 2 n, pow_mul]
  have : (a : R_33) ^ n = 1 + b * s := by
    have : (a' : R_33) = a := rfl
    rw [this] at hs'
    linear_combination hs'
  rw [this]
  ring

/-- `PROP_000027` (stable range 1) for `RING_000033`, the ring of all algebraic integers. -/
@[dart_ring_property]
theorem P_27_R_33 : P_27 R_33 := by
  intro a b x h
  by_cases hb : b = 0
  · refine ⟨0, ?_⟩
    subst hb
    rw [add_zero] at h
    rw [mul_zero, add_zero]
    exact IsUnit.of_mul_eq_one x (by rw [mul_comm]; exact h)
  obtain ⟨k, t, ht⟩ := R_33_exists_neg_pow_eq a b x hb h
  have hcop : IsCoprime a b := ⟨x, 1, by rw [one_mul]; exact h⟩
  obtain ⟨p, q, hpq⟩ := (hcop.neg_left.pow_left (m := k)).pow_right (n := k)
  set e : R_33 := -t * p
  set f : R_33 := -t * q
  let φ : R_33 →+* ℂ := (integralClosure ℤ ℂ).val.toRingHom
  let _ : Algebra R_33 ℂ := φ.toAlgebra
  let gR : Polynomial R_33 :=
    Polynomial.X ^ (k + 1) + (Polynomial.C e * Polynomial.X ^ k + Polynomial.C f)
  have hlt : (Polynomial.C e * Polynomial.X ^ k + Polynomial.C f).degree
      < ((Polynomial.X : Polynomial R_33) ^ (k + 1)).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (b := (k : WithBot ℕ)) ?_ (by exact_mod_cast Nat.lt_succ_self k)
    compute_degree!
  have hmon : gR.Monic := by
    apply Polynomial.monic_X_pow_add
    simpa [Polynomial.degree_X_pow] using hlt
  have hdeg : (gR.map φ).degree ≠ 0 := by
    rw [hmon.degree_map, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact_mod_cast Nat.succ_ne_zero k
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hdeg
  have hwR : IsIntegral R_33 w := ⟨gR, hmon, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hw⟩
  have hwZ : IsIntegral ℤ w := isIntegral_trans w hwR
  let W : R_33 := ⟨w, hwZ⟩
  have hW : W ^ (k + 1) + e * W ^ k + f = 0 := by
    have h0 := hw
    simp only [Polynomial.IsRoot, Polynomial.eval_map, gR, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    apply R_33_val_injective
    change φ (W ^ (k + 1) + e * W ^ k + f) = φ 0
    rw [map_zero, ← h0, map_add, map_add, map_mul, map_pow, map_pow, add_assoc]
    rfl
  refine ⟨W, ?_⟩
  set u := a + W * b with hu
  have h1 : u ∣ (u - a) ^ (k + 1) - (-a) ^ (k + 1) := by
    have := sub_dvd_pow_sub_pow (u - a) (-a) (k + 1)
    rwa [sub_neg_eq_add, sub_add_cancel] at this
  have h2 : u ∣ (u - a) ^ k - (-a) ^ k := by
    have := sub_dvd_pow_sub_pow (u - a) (-a) k
    rwa [sub_neg_eq_add, sub_add_cancel] at this
  have key : -1 = ((u - a) ^ (k + 1) - (-a) ^ (k + 1)) + b * e * ((u - a) ^ k - (-a) ^ k) := by
    have hua : u - a = W * b := by rw [hu]; ring
    rw [hua]
    linear_combination (-(b ^ (k + 1))) * hW + ht - b * t * hpq
  have hd : u ∣ -1 := key ▸ dvd_add h1 (dvd_mul_of_dvd_right h2 _)
  exact isUnit_of_dvd_one (dvd_neg.mp hd)

end

section

open NumberField


/-!
# `PROP_000068` (Bézout domain) for `RING_000033`, the ring of all algebraic integers

DART records `PROP_000068` as **true** for `RING_000033` with the reason "Wikipedia".  This is
the classical theorem that `ℤ̄`, the integral closure of `ℤ` in `ℂ`, is a Bézout domain.

The proof is the standard one, factored through `DartLean.Slop.Divisibility.BezoutRootExtraction`:

* any two algebraic integers `a, b` lie in the ring of integers `𝓞 K` of the number field
  `K = ℚ(a, b)`;
* `𝓞 K` is a Dedekind domain with **finite class group**, so `(a, b)^n` is principal in `𝓞 K`
  for `n = #Cl(𝓞 K)` (`Ideal.exists_pow_isPrincipal_of_finite_classGroup`);
* extending to `ℤ̄` and extracting an `n`-th root `d` of the generator — which stays in `ℤ̄`,
  since `ℤ̄` is *absolutely* integrally closed
  (`exists_pow_eq_of_isAlgClosed_integralClosure`) — gives `(a, b)ⁿ = (d)ⁿ`;
* `ℤ̄` is root closed for divisibility (`dvd_of_pow_dvd_pow_integralClosure`), so `(a, b) ≤ (d)`,
  and the colon-ideal cancellation `Ideal.eq_span_singleton_of_pow_eq` upgrades this to
  `(a, b) = (d)`.
-/

/-- An element of `R_33`, read as a complex number, is integral over `ℤ`. -/
theorem R_33_isIntegral_int (a : R_33) : IsIntegral ℤ (a : ℂ) := a.property

/-- **Every pair in `R_33` generates an ideal with a principal power that is itself an `n`-th
power.**  Take `K = ℚ(a, b)`; in the Dedekind domain `𝓞 K` the ideal `(a, b)` has
`(a, b)^n = (c)` with `n = #Cl(𝓞 K)`, and `c` has an `n`-th root `d` in `R_33`. -/
theorem R_33_exists_pow_span_pair (a b : R_33) :
    ∃ (n : ℕ) (d : R_33), 0 < n ∧
      (Ideal.span {a, b} : Ideal R_33) ^ n = (Ideal.span {d} : Ideal R_33) ^ n := by
  classical
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({(a : ℂ), (b : ℂ)} : Set ℂ)
    with hKdef
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin_pair (R_33_isIntegral_rat a)
      (R_33_isIntegral_rat b)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := ⟨⟩
  -- the structure map `𝓞 K → ℂ` lands in `R_33`
  have hmem : ∀ x : 𝓞 K, algebraMap (𝓞 K) ℂ x ∈ R_33 := by
    intro x
    have hx : IsIntegral ℤ ((x : K)) := x.property
    have h2 := hx.map (IsScalarTower.toAlgHom ℤ K ℂ)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K ℂ]
    exact h2
  set φ : 𝓞 K →+* R_33 := RingHom.codRestrict (algebraMap (𝓞 K) ℂ) R_33 hmem with hφdef
  -- `a` and `b` as elements of `𝓞 K`
  have hmemK : ∀ z : R_33, (z : ℂ) ∈ ({(a : ℂ), (b : ℂ)} : Set ℂ) → (z : ℂ) ∈ K := by
    intro z hz
    exact IntermediateField.subset_adjoin ℚ _ hz
  have haK : (a : ℂ) ∈ K := hmemK a (by simp)
  have hbK : (b : ℂ) ∈ K := hmemK b (by simp)
  have hintK : ∀ (z : R_33) (hz : (z : ℂ) ∈ K), IsIntegral ℤ (⟨(z : ℂ), hz⟩ : K) := by
    intro z hz
    have : FaithfulSMul K ℂ := inferInstance
    refine (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).mp ?_
    simpa using R_33_isIntegral_int z
  set a' : 𝓞 K := ⟨⟨(a : ℂ), haK⟩, hintK a haK⟩ with ha'def
  set b' : 𝓞 K := ⟨⟨(b : ℂ), hbK⟩, hintK b hbK⟩ with hb'def
  have hφa : φ a' = a := rfl
  have hφb : φ b' = b := rfl
  -- the class-group step
  obtain ⟨n, hn, hprin⟩ :=
    Ideal.exists_pow_isPrincipal_of_finite_classGroup (Ideal.span {a', b'} : Ideal (𝓞 K))
  obtain ⟨c, hc⟩ := hprin.principal
  obtain ⟨d, hd⟩ : ∃ d : R_33, d ^ n = φ c :=
    exists_pow_eq_of_isAlgClosed_integralClosure (A := ℤ) (K := ℂ) (φ c) hn
  refine ⟨n, d, hn, ?_⟩
  have hmapJ : Ideal.map φ (Ideal.span {a', b'} : Ideal (𝓞 K)) = (Ideal.span {a, b} : Ideal R_33) := by
    rw [Ideal.map_span]
    congr 1
    simp [Set.image_insert_eq, hφa, hφb]
  calc (Ideal.span {a, b} : Ideal R_33) ^ n
      = Ideal.map φ ((Ideal.span {a', b'} : Ideal (𝓞 K)) ^ n) := by
        rw [Ideal.map_pow, hmapJ]
    _ = Ideal.map φ (Ideal.span {c}) := by rw [hc]
    _ = Ideal.span {φ c} := by rw [Ideal.map_span, Set.image_singleton]
    _ = Ideal.span {d ^ n} := by rw [hd]
    _ = (Ideal.span {d} : Ideal R_33) ^ n := (Ideal.span_singleton_pow d n).symm

/-- **The ring of all algebraic integers is a Bézout domain.** -/
instance R_33_isBezout : IsBezout R_33 :=
  isBezout_of_rootClosed_of_exists_pow_span_pair
    (fun _ _ _ hn h => dvd_of_pow_dvd_pow_integralClosure hn h)
    R_33_exists_pow_span_pair

/-- `PROP_000068` ("Bézout domain") holds for `RING_000033` on the left. -/
@[dart_ring_property]
theorem P_68_left_R_33 : P_68.left R_33 := ⟨inferInstance, R_33_isBezout⟩

/-- `PROP_000068` ("Bézout domain") holds for `RING_000033` on the right (`R_33` is
commutative). -/
@[dart_ring_property]
theorem P_68_right_R_33 : P_68.right R_33 :=
  RingProperty.right_of_isMulCommutative inferInstance P_68_left_R_33

end

section

/-- The ring of all algebraic integers is a Jacobson ring.  DART's reason is
*"krull dimension 1 + semiprimitive + domain implies Jacobson (Hilbert)"*: `R_33` is a domain of
Krull dimension `≤ 1` (`Ring.DimensionLEOne`, from `Ring.DimensionLEOne.integralClosure`) whose
Jacobson radical is zero (`P_6_R_33`), and
`isJacobsonRing_of_dimensionLEOne_of_jacobson_eq_bot` turns that into the Jacobson-ring
condition.

Note the finite-type route used for `R_34`/`R_76`/`R_77` (`isJacobsonRing_of_finiteType` over
`ℤ`) is unavailable here: `ℤ ⊆ R_33` is integral but not of finite type. -/
@[dart_ring_property]
theorem P_125_R_33 : P_125 R_33 := by
  dsimp [P_125]
  exact ⟨⟨⟨mul_comm⟩⟩, isJacobsonRing_of_dimensionLEOne_of_jacobson_eq_bot P_6_R_33⟩

end

noncomputable section

/-- `RING_000033 × PROP_000138`: **the ring of all algebraic integers is N-2 (Japanese).**

DART's reason is *"field of fractions is algebraically closed, + normal domain"*, and that is
exactly the proof: `Frac R_33 = 𝔸` is algebraically closed
(`R_33_fractionRing_isAlgClosed`), so a finite field extension `L` of it is generated by
integral elements and `algebraMap (Frac R_33) L` is bijective; and `R_33` is integrally closed
(`IsIntegrallyClosed R_33`), so the integral closure of `R_33` in `L` is just `R_33` itself —
in particular a cyclic, hence finitely generated, `R_33`-module.

The N-2 condition therefore holds *without* any finiteness theorem: the integral closure is
`⊥`. -/
@[dart_ring_property]
theorem P_138_R_33 : P_138 R_33 := by
  refine ⟨CommMagma.to_isCommutative, inferInstance, ?_⟩
  intro L _ _ _ _ hfin
  have hfin' : Module.Finite (FractionRing R_33) L := hfin
  have hint : Algebra.IsIntegral (FractionRing R_33) L := Algebra.IsIntegral.of_finite _ _
  have hKL : Function.Injective (algebraMap (FractionRing R_33) L) := RingHom.injective _
  have hsurj : Function.Surjective (algebraMap (FractionRing R_33) L) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := FractionRing R_33) (K := L)).2
  have hinj : Function.Injective (algebraMap R_33 L) := by
    rw [IsScalarTower.algebraMap_eq R_33 (FractionRing R_33) L]
    exact hKL.comp (IsFractionRing.injective R_33 (FractionRing R_33))
  have hbot : integralClosure R_33 L = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨k, rfl⟩ := hsurj x
    have hkint : IsIntegral R_33 k := IsIntegral.tower_bot hKL hx
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing R_33)).mp hkint
    refine ⟨y, ?_⟩
    change algebraMap R_33 L y = _
    rw [IsScalarTower.algebraMap_eq R_33 (FractionRing R_33) L, RingHom.comp_apply, hy]
  rw [hbot]
  exact Module.Finite.equiv (Algebra.botEquivOfInjective hinj).symm.toLinearEquiv

end

section

/-- **The algebraic integers are square-root closed.**  A square root of an algebraic integer
exists in `ℂ` (algebraically closed) and is again integral over `ℤ` (`IsIntegral.of_pow`), hence
lies in `integralClosure ℤ ℂ = R_33`. -/
theorem R_33_exists_sq (x : R_33) : ∃ y : R_33, y * y = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (n := 2) (by norm_num)
  have hzi : IsIntegral ℤ z := IsIntegral.of_pow (n := 2) (by norm_num) (by rw [hz]; exact x.property)
  refine ⟨⟨z, hzi⟩, Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul]
  simpa [← sq] using hz

/-- `RING_000033 × PROP_000142`: **the ring of all algebraic integers is not J-0.**  Its regular
locus is the generic point alone: every element is a square (`R_33_exists_sq`), so at a maximal
ideal `𝔪 = 𝔪²` locally and `R_𝔪` is not Noetherian (`SqDomain.notMem_regularLocus`).  And the
singular locus is dense: a nonzero `f` avoids some maximal ideal, since the Jacobson radical is
zero (`R_33_jacobson_eq`). -/
@[dart_ring_property]
theorem not_P_142_R_33 : ¬ P_142 R_33 := by
  refine not_P_142_of_dense_singular R_33 fun f hf => ?_
  have hfj : f ∉ Ring.jacobson R_33 := by rw [R_33_jacobson_eq, Ideal.mem_bot]; exact hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hfj
  push Not at hfj
  obtain ⟨m, hm, hfm⟩ := hfj
  have hm' : Ideal.IsMaximal m := hm
  have hm0 : m ≠ ⊥ := fun h => R_33_not_isField (Ring.isField_iff_maximal_bot.mpr (h ▸ hm'))
  have hmp : Ideal.IsPrime m := hm'.isPrime
  exact ⟨⟨m, hmp⟩, hfm, SqDomain.notMem_regularLocus ⟨m, hmp⟩ hm0
    (SqDomain.forall_mem_sq_of_forall_sq R_33_exists_sq m)⟩

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000033` (the algebraic
integers): `R_33 = integralClosure ℤ ℂ` is an algebraic extension of the countable ring `ℤ`, and
an algebraic extension of a countable domain is countable
(`countable_of_isAlgebraic`, from `Algebra.IsAlgebraic.cardinalMk_le_max`). -/
@[dart_ring_property]
theorem P_149_R_33 : P_149 R_33 := by
  dsimp [P_149]
  exact countable_of_isAlgebraic ℤ R_33

end

end DartLean
