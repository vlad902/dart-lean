module

public import DartLean.Slop.Rings.R_43.Def
public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.Rings.R_43.Socle

@[expose] public section

/-! # `R_43`: ring-property facts

Proofs of `P_m` facts about `R_43` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000043`. -/
@[dart_ring_property]
theorem P_1_R_43 : P_1 R_43 := by
  dsimp [P_1]
  infer_instance

end

section

/-- **DART's `PROP_000021` (nilpotent radical) for `RING_000043`.**

DART's reason: *"`J(R) = M` has square zero"* (Lam, *Exercises in Modules and Rings*, p. 214,
Ex. 8.18).  `R_43 = ℤ ⋉ M` is a trivial square-zero extension of the semiprimitive ring `ℤ`, so
`J(R_43) = 0 ⋉ M` (`TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot`) and that ideal squares to
zero. -/
@[dart_ring_property]
theorem P_21_R_43 : P_21 R_43 :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (R := ℤ) (M := R_43M) jacobson_int_eq_bot

end

section

open _root_.TrivSqZeroExt

/-! ### `RING_000043` is Kasch (`PROP_000081`, recorded **true** on both sides)

DART: *"by construction, all simple modules embed into `M`"* (Lam, *Exercises in Modules and
Rings*, p. 214, Ex. 8.18).

`R_43 = ℤ ⋉ ⨁_p ℤ/p`.  A simple module `M` is `R ⧸ 𝔪` for the maximal ideal
`𝔪 = ker(r ↦ r • x)`, and `𝔪` contains `J(R_43) = 0 ⋉ M`, so `R ⧸ 𝔪` is a quotient of `ℤ`,
hence `ℤ/p` for a prime `p`; concretely `𝔪 = { r : p ∣ r.fst }`.  On the other hand the minimal
ideal `K p = R ∙ (0, single p 1)` is simple with exactly the same annihilator, so
`M ≃ R ⧸ 𝔪 ≃ K p`. -/

namespace R_43

/-- `J(R_43) = 0 ⋉ M`. -/
theorem jacobson_eq :
    Ring.jacobson (TrivSqZeroExt ℤ R_43M) = kerIdeal ℤ R_43M :=
  Ideal.ext fun x => by
    rw [TrivSqZeroExt.mem_jacobson_iff, jacobson_int_eq_bot, TrivInt.mem_kerIdeal_iff_fst,
      Ideal.mem_bot]

/-- Every element is `inl` of its first coordinate, modulo the square-zero ideal. -/
theorem sub_inl_mem_kerIdeal (r : TrivSqZeroExt ℤ R_43M) :
    r - (inl (fst r) : TrivSqZeroExt ℤ R_43M) ∈ kerIdeal ℤ R_43M := by
  refine TrivInt.mem_kerIdeal_iff_fst.mpr ?_
  rw [TrivSqZeroExt.fst_sub, fst_inl, sub_self]

/-- `ker` of the map `r ↦ r · (0, single p 1)` is `{ r : p ∣ r.fst }`. -/
theorem mem_ker_toSpan_iff {p : Nat.Primes} {r : TrivSqZeroExt ℤ R_43M} :
    r * inr (R_43M.single p 1) = 0 ↔ ((p : ℕ) : ℤ) ∣ fst r := by
  rw [TrivInt.mul_inr, single_zsmul]
  constructor
  · intro h
    have h2 : ((fst r : ℤ) • (1 : ZMod (p : ℕ))) = 0 := by
      by_contra hc
      exact inr_single_ne_zero hc h
    rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    exact h2
  · intro h
    rw [zsmul_eq_mul, mul_one,
      show ((fst r : ℤ) : ZMod (p : ℕ)) = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h]
    exact inr_single_zero p

end R_43

/-- **`RING_000043` is Kasch.** -/
theorem P_81_R_43_left : P_81.left (TrivSqZeroExt ℤ R_43M) := by
  intro M _ _ hM
  classical
  have hnt : Nontrivial M := hM.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  set α := LinearMap.toSpanSingleton (TrivSqZeroExt ℤ R_43M) M x with hα
  have hαsurj : Function.Surjective α := IsSimpleModule.toSpanSingleton_surjective _ hx
  set m : Ideal (TrivSqZeroExt ℤ R_43M) := LinearMap.ker α with hm
  have hmmax : m.IsMaximal := by
    rw [hm, hα]
    exact IsSimpleModule.ker_toSpanSingleton_isMaximal _ hx
  have := hmmax
  -- `0 ⋉ M ≤ 𝔪`
  have hker : kerIdeal ℤ R_43M ≤ m := by
    rw [← R_43.jacobson_eq]
    exact Ring.jacobson_le_of_isMaximal m
  -- `ℤ ↠ R ⧸ 𝔪`
  set f : ℤ →+* (TrivSqZeroExt ℤ R_43M ⧸ m) :=
    (Ideal.Quotient.mk m).comp (TrivSqZeroExt.inlHom ℤ R_43M) with hf
  have hmk : ∀ r : TrivSqZeroExt ℤ R_43M, (Ideal.Quotient.mk m) r = f (fst r) := by
    intro r
    rw [hf, RingHom.comp_apply]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hker (R_43.sub_inl_mem_kerIdeal r))
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨fst r, (hmk r).symm⟩
  have hfield : IsField (TrivSqZeroExt ℤ R_43M ⧸ m) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hmmax
  have hkerf : (RingHom.ker f).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hfsurj).toMulEquiv.isField hfield)
  -- the maximal ideal of `ℤ` is `(n)` for a prime `n`
  obtain ⟨n, hn⟩ := IsPrincipalIdealRing.principal (RingHom.ker f)
  have hnspan : RingHom.ker f = Ideal.span {n} := hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hnspan, Ideal.span_singleton_eq_bot.mpr rfl] at hkerf
    have h2 : (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)} := by
      refine lt_of_le_of_ne bot_le (Ne.symm ?_)
      rw [Ne, Ideal.span_singleton_eq_bot]
      norm_num
    have htop := hkerf.out.2 _ h2
    rw [Ideal.span_singleton_eq_top] at htop
    exact absurd (Int.isUnit_iff.mp htop) (by norm_num)
  have hnprime : Prime n := (Ideal.span_singleton_prime hn0).mp (hnspan ▸ hkerf.isPrime)
  set p : Nat.Primes := ⟨n.natAbs, Int.prime_iff_natAbs_prime.mp hnprime⟩ with hp
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  -- `𝔪 = { r : p ∣ r.fst }`
  have hmem : ∀ r : TrivSqZeroExt ℤ R_43M, r ∈ m ↔ ((p : ℕ) : ℤ) ∣ fst r := by
    intro r
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk r, ← RingHom.mem_ker, hnspan,
      Ideal.mem_span_singleton]
    exact ⟨fun h => (Int.natAbs_dvd (a := n)).mpr h, fun h => (Int.natAbs_dvd (a := n)).mp h⟩
  -- the minimal ideal `K p` has the same annihilator
  have hKsimple : IsSimpleModule (TrivSqZeroExt ℤ R_43M) (R_43.K p) :=
    isSimpleModule_iff_isAtom.mpr (R_43.isAtom_K p)
  set g : (R_43.K p) := ⟨inr (R_43M.single p 1), Ideal.mem_span_singleton_self _⟩ with hg
  have hg0 : g ≠ 0 := fun h =>
    R_43.inr_single_ne_zero (p := p) (c := 1) one_ne_zero (congrArg Subtype.val h)
  set β := LinearMap.toSpanSingleton (TrivSqZeroExt ℤ R_43M) (R_43.K p) g with hβ
  have hβsurj : Function.Surjective β := IsSimpleModule.toSpanSingleton_surjective _ hg0
  have hkerβ : LinearMap.ker β = m := by
    refine Submodule.ext fun r => ?_
    rw [LinearMap.mem_ker, hβ, LinearMap.toSpanSingleton_apply, ← Submodule.coe_eq_zero,
      show ((r • g : R_43.K p) : TrivSqZeroExt ℤ R_43M) = r * inr (R_43M.single p 1) from rfl,
      R_43.mem_ker_toSpan_iff]
    exact (hmem r).symm
  refine ⟨R_43.K p, hKsimple, ⟨?_⟩⟩
  exact (LinearMap.quotKerEquivOfSurjective α hαsurj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hkerβ.symm).trans
      (LinearMap.quotKerEquivOfSurjective β hβsurj))

/-- **`RING_000043` is left Kasch.** -/
@[dart_ring_property]
theorem P_81_left_R_43 : P_81.left R_43 := P_81_R_43_left

/-- **`RING_000043` is right Kasch**, by commutativity from `P_81_left_R_43`. -/
@[dart_ring_property]
theorem P_81_right_R_43 : P_81.right R_43 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_81_left_R_43

end

section

/-- **`RING_000043` is a Jacobson ring** (`PROP_000125`): the square-zero ideal `0 ⋉ M` is nil and
`R_43 ⧸ (0 ⋉ M) = ℤ` is Jacobson, so `NilKernel.P_125_trivSqZeroExt` applies. -/
@[dart_ring_property]
theorem P_125_R_43 : P_125 R_43 := by
  exact NilKernel.P_125_trivSqZeroExt (D := ℤ) (M := R_43M)

end

section

/-- **`RING_000043` is universally catenary** (`PROP_000132`): its unique minimal prime is the nil
ideal `0 ⋉ M`, with quotient `ℤ`, which is universally catenary ("UCmin",
`NilKernel.P_132_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_132_R_43 : P_132 R_43 :=
  NilKernel.P_132_trivSqZeroExt (D := ℤ) (M := R_43M) isUniversallyCatenaryRing_int

end

section

/-- **`RING_000043` is universally Japanese** (`PROP_000139`): a finite-type `R_43`-domain kills the
nil ideal `0 ⋉ M`, so it is a finite-type `ℤ`-domain, and `ℤ` is universally Japanese ("UJmin",
`NilKernel.P_139_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_139_R_43 : P_139 R_43 :=
  NilKernel.P_139_trivSqZeroExt (D := ℤ) (M := R_43M) (P_139_of_finiteType_int ℤ inferInstance)

end

end DartLean
