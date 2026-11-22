module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_167.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Excellence.MvPolynomialInfiniteN2
public import DartLean.Slop.Excellence.PolynomialN2
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.Rings.R_128.NotJapanese
public import DartLean.Slop.Excellence.DenseSingularLocus
public import DartLean.Slop.RingProperties.P_166.Def
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.RingRelations.RR_19
public import DartLean.Slop.Rings.R_168.Properties
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import TauCeti.RingTheory.Coherent.MvPolynomial
public import DartLean.Slop.Rings.R_128.P_149
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

/-! # `R_167`: ring-property facts

Proofs of `P_m` facts about `R_167` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open MvPolynomial

/-- `PROP_000006` (semiprimitive) for `RING_000167 = ℤ[x₀, x₁, …]`: if `f ∈ J(R)` then
`f x₀ + 1` is a unit, hence a constant `C r` with `r = ±1`; evaluating at `x₀ = 0` gives
`r = 1`, so `f x₀ = 0` and `f = 0`. -/
@[dart_ring_property]
theorem P_6_R_167 : P_6 R_167 := by
  change Ring.jacobson (MvPolynomial ℕ ℤ) = ⊥
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced).mp (Ring.mem_jacobson_iff.mp hf (X 0))
  have h0 := congrArg (eval₂Hom (RingHom.id ℤ) (fun _ => (0 : ℤ))) hr
  have hr1 : r = 1 := by simpa using h0.symm
  subst hr1
  have hfX : f * X 0 = 0 := by simpa using hr
  rcases mul_eq_zero.mp hfX with h | h
  · simpa using h
  · exact absurd h (X_ne_zero 0)

end

section

/-- `RING_000167` (`ℤ[x₁, x₂, …]`) does **not** have stable range 1 (`PROP_000027`).  `R_168` is an
image of `R_167` (`RR_19`) and lacks it (`not_P_27_R_168`); stable range 1 passes to quotients
(`MP_4_P_27`). -/
@[dart_ring_property]
theorem not_P_27_R_167 : ¬ P_27 R_167 := fun h =>
  not_P_27_R_168 (RR_19.left_of_MP_4 MP_4_P_27 h)

end

section

/-! ### `RING_000167` (`ℤ[x₀, x₁, x₂, …]`) is coherent (`PROP_000087`)

A polynomial ring over a Noetherian commutative ring in any number of variables is coherent
(Stacks 05CV), which is TauCeti's `MvPolynomial.isCoherentRing`. -/

/-- DART records `PROP_000087` (coherent) as **true** for `RING_000167`. -/
@[dart_ring_property]
theorem P_87_left_R_167 : P_87.left R_167 :=
  (P_87_iff _).mp (inferInstanceAs (TauCeti.IsCoherentRing (MvPolynomial ℕ ℤ)))

end

section

/-- `PROP_000114` (unique factorization domain) for `RING_000167 = ℤ[x₀, x₁, …]`: Mathlib proves
`MvPolynomial σ D` is a UFD over a UFD `D` for arbitrary `σ`. -/
@[dart_ring_property]
theorem P_114_R_167 : P_114 R_167 := by
  dsimp [P_114, R_167]
  refine ⟨inferInstance, ?_, ?_⟩ <;> infer_instance

end

section

open MvPolynomial

/-! ### `RING_000167 = ℤ[x₀, x₁, …]` is **not** a Jacobson ring (`PROP_000125`)

DaRT's reason: `RING_000128` (Akizuki's ring `C_M`) is a homomorphic image of `RING_000167` and
is not Jacobson.  Every countable commutative ring is a quotient of `ℤ[x₀, x₁, …]`
(`exists_surjective_mvPolynomial_nat_int`: send `xₙ` to the `n`-th element of an enumeration),
`R_128` is countable (`P_149_R_128`), and a local domain that is not a field is not Jacobson
(`jacobson ⊥ = 𝔪 ≠ ⊥`).  Jacobson rings pass to quotients (`isJacobsonRing_of_surjective`). -/

/-- **Every countable commutative ring is a quotient of `ℤ[x₀, x₁, …]`.** -/
theorem exists_surjective_mvPolynomial_nat_int (A : Type*) [CommRing A] [Countable A] :
    ∃ f : MvPolynomial ℕ ℤ →+* A, Function.Surjective f := by
  obtain ⟨g, hg⟩ := exists_surjective_nat A
  refine ⟨(MvPolynomial.aeval g : MvPolynomial ℕ ℤ →ₐ[ℤ] A).toRingHom, fun a => ?_⟩
  obtain ⟨n, rfl⟩ := hg a
  exact ⟨X n, by simp⟩

/-- `R_128` is a quotient of `R_167`. -/
theorem exists_surjective_R_167_R_128 (prm : R_128.Param) :
    ∃ f : R_167 →+* R_128 prm, Function.Surjective f := by
  have : Countable (R_128 prm) := P_149_R_128 prm
  exact exists_surjective_mvPolynomial_nat_int (R_128 prm)

/-- A local domain whose maximal ideal is nonzero is not a Jacobson ring. -/
theorem not_isJacobsonRing_of_isLocalRing_of_isDomain (A : Type*) [CommRing A] [IsLocalRing A]
    [IsDomain A] (h : IsLocalRing.maximalIdeal A ≠ ⊥) : ¬ IsJacobsonRing A := by
  intro hJ
  have h1 : (⊥ : Ideal A).jacobson = ⊥ := hJ.out Ideal.isPrime_bot.isRadical
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h1
  exact h h1

/-- `RING_000128` (Akizuki's `C_M`) is not a Jacobson ring. -/
theorem not_isJacobsonRing_R_128 (prm : R_128.Param) : ¬ IsJacobsonRing (R_128 prm) :=
  not_isJacobsonRing_of_isLocalRing_of_isDomain _ (R_128_maximalIdeal_ne_bot prm)

/-- DaRT records `PROP_000125` (Jacobson) as **false** for `RING_000167`. -/
@[dart_ring_property]
theorem not_P_125_R_167 : ¬ P_125 R_167 := by
  rintro ⟨_, hJ⟩
  obtain ⟨prm⟩ := R_128.Param.nonempty
  obtain ⟨f, hf⟩ := exists_surjective_R_167_R_128 prm
  have : IsJacobsonRing R_167 := hJ
  exact not_isJacobsonRing_R_128 prm (isJacobsonRing_of_surjective ⟨f, hf⟩)

end

section

/-- `RING_000167 × PROP_000138`: **`ℤ[x_0, x_1, …]` is N-2.** Every `ℤ[x_0, …, x_{n-1}]` is N-2
(Stacks 032O over the N-2 Noetherian domain `ℤ`), so `InfPolyN2.isN2_mvPolynomial_nat` applies:
a finite extension of `Frac ℤ[x_ℕ]` descends to `Frac ℤ[x_<n]`, and the integral closure is
`C_n[x_n, x_{n+1}, …]` for the (finite) integral closure `C_n` of `ℤ[x_<n]` there. -/
@[dart_ring_property]
theorem P_138_R_167 : P_138 R_167 :=
  InfPolyN2.P_138_of_isN2 (R := MvPolynomial ℕ ℤ)
    (InfPolyN2.isN2_mvPolynomial_nat fun n => isN2_mvPolynomial (Fin n) (isN2_of_charZero ℤ))

end

section

/-- DaRT records `PROP_000139` (universally Japanese) as **false** for `RING_000167`: its
homomorphic image `RING_000128` (Akizuki's `C_M`, `exists_surjective_R_167_R_128`) is a
finite-type `R_167`-algebra and a domain, but not Japanese (`not_isJapanese_R_128`). -/
@[dart_ring_property]
theorem not_P_139_R_167 : ¬ P_139 R_167 := by
  rintro ⟨_, hJ⟩
  obtain ⟨prm⟩ := R_128.Param.nonempty
  obtain ⟨f, hf⟩ := exists_surjective_R_167_R_128 prm
  let : Algebra R_167 (R_128 prm) := f.toAlgebra
  exact not_isJapanese_R_128 prm
    (hJ (R_128 prm) (RingHom.FiniteType.of_surjective f hf) inferInstance)

end

section

open MvPolynomial

/-! ### `RING_000167 = ℤ[x₀, x₁, …]` is **not** J-0 (`PROP_000142`)

`IsRegularLocalRing` includes Noetherianity, so a prime `q` with non-Noetherian `R_q` is a
singular point.  Given `f ≠ 0`, let `N` exceed every variable of `f` and let
`q = ker (xᵢ ↦ 0 for i ≥ N)`; then `f ∉ q`, and `q` contains the strictly increasing chain of
primes `pₖ = ker (xᵢ ↦ 0 for N ≤ i < N + k)`, which stays strictly increasing in `R_q`.  So the
singular locus is dense (`not_P_142_of_dense_singular`). -/

/-- If a prime `q` contains a strictly increasing chain of primes, `A_q` is not Noetherian. -/
theorem not_isNoetherianRing_atPrime_of_strictMono {A : Type*} [CommRing A] (q : Ideal A)
    [q.IsPrime] (p : ℕ → Ideal A) (hp : ∀ k, (p k).IsPrime) (hpq : ∀ k, p k ≤ q)
    (hmono : StrictMono p) : ¬ IsNoetherianRing (Localization.AtPrime q) := by
  intro hN
  let F : ℕ →o Ideal (Localization.AtPrime q) :=
    ⟨fun k => (p k).map (algebraMap A (Localization.AtPrime q)),
      fun _ _ hab => Ideal.map_mono (hmono.monotone hab)⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian (R := Localization.AtPrime q)
    (M := Localization.AtPrime q)).mpr hN F
  have hc : ∀ k, ((p k).map (algebraMap A (Localization.AtPrime q))).comap
      (algebraMap A (Localization.AtPrime q)) = p k := fun k =>
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) (hp k)
      (Set.disjoint_left.mpr fun _ ha hpa => ha (hpq k hpa))
  have h := congrArg (Ideal.comap (algebraMap A (Localization.AtPrime q))) (hn (n + 1) n.le_succ)
  change ((p n).map _).comap _ = ((p (n + 1)).map _).comap _ at h
  rw [hc, hc] at h
  exact (hmono n.lt_succ_self).ne h

namespace R_167

open Classical in
/-- `κ_s : ℤ[x₀, x₁, …] → ℤ[x₀, x₁, …]` kills the variables in `s` and fixes the others. -/
noncomputable def killSet (s : Set ℕ) : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
  (aeval fun i => if i ∈ s then 0 else X i : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ).toRingHom

open Classical in
theorem killSet_X (s : Set ℕ) (i : ℕ) : killSet s (X i) = if i ∈ s then 0 else X i := by
  simp [killSet]

theorem killSet_C (s : Set ℕ) (r : ℤ) : killSet s (C r) = C r := by
  simp [killSet]

theorem killSet_comp {s t : Set ℕ} (h : s ⊆ t) : (killSet t).comp (killSet s) = killSet t := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp only [RingHom.comp_apply, killSet_X]
    by_cases hi : i ∈ s
    · simp [hi, h hi]
    · simp [hi, killSet_X]

theorem ker_killSet_mono {s t : Set ℕ} (h : s ⊆ t) :
    RingHom.ker (killSet s) ≤ RingHom.ker (killSet t) := fun f hf => by
  rw [RingHom.mem_ker] at hf ⊢
  rw [← killSet_comp h, RingHom.comp_apply, hf, map_zero]

theorem killSet_eq_self {s : Set ℕ} {f : MvPolynomial ℕ ℤ} (h : ∀ i ∈ f.vars, i ∉ s) :
    killSet s f = f := by
  have := MvPolynomial.hom_congr_vars (f₁ := killSet s) (f₂ := RingHom.id _) (p₁ := f) (p₂ := f)
    (by ext r; simp) (fun i hi _ => by simp [killSet_X, h i hi]) rfl
  simpa using this

theorem X_notMem_ker_killSet {s : Set ℕ} {i : ℕ} (hi : i ∉ s) : X i ∉ RingHom.ker (killSet s) := by
  rw [RingHom.mem_ker, killSet_X]
  simp [hi]

theorem X_mem_ker_killSet {s : Set ℕ} {i : ℕ} (hi : i ∈ s) : X i ∈ RingHom.ker (killSet s) := by
  rw [RingHom.mem_ker, killSet_X]
  simp [hi]

/-- Every nonzero `f` avoids a prime `q` with `R_q` not Noetherian. -/
theorem exists_singular (f : MvPolynomial ℕ ℤ) (hf : f ≠ 0) :
    ∃ q : PrimeSpectrum (MvPolynomial ℕ ℤ), f ∉ q.asIdeal ∧
      ¬ IsNoetherianRing (Localization.AtPrime q.asIdeal) := by
  set N : ℕ := f.vars.sup id + 1 with hN
  have hvars : ∀ i ∈ f.vars, i < N := fun i hi => by
    have := Finset.le_sup (f := id) hi
    simp only [id] at this
    omega
  let q : PrimeSpectrum (MvPolynomial ℕ ℤ) :=
    ⟨RingHom.ker (killSet {i | N ≤ i}), RingHom.ker_isPrime _⟩
  have : q.asIdeal.IsPrime := q.isPrime
  refine ⟨q, ?_, ?_⟩
  · change f ∉ RingHom.ker (killSet {i | N ≤ i})
    rw [RingHom.mem_ker, killSet_eq_self fun i hi => by
      simpa using hvars i hi]
    exact hf
  · refine not_isNoetherianRing_atPrime_of_strictMono q.asIdeal
      (fun k => RingHom.ker (killSet {i | N ≤ i ∧ i < N + k})) (fun _ => RingHom.ker_isPrime _)
      (fun k => ker_killSet_mono fun i hi => hi.1) (strictMono_nat_of_lt_succ fun k => ?_)
    refine lt_of_le_of_ne
      (ker_killSet_mono fun i hi => ⟨hi.1, lt_of_lt_of_le hi.2 (by omega)⟩) fun h => ?_
    have h1 : X (N + k) ∈ RingHom.ker (killSet {i | N ≤ i ∧ i < N + (k + 1)}) :=
      X_mem_ker_killSet ⟨by omega, by omega⟩
    rw [← h] at h1
    exact X_notMem_ker_killSet (by simp) h1

end R_167

/-- DaRT records `PROP_000142` (J-0) as **false** for `RING_000167`: the singular locus is dense
(`R_167.exists_singular`). -/
@[dart_ring_property]
theorem not_P_142_R_167 : ¬ P_142 R_167 :=
  not_P_142_of_dense_singular R_167 fun f hf => by
    obtain ⟨q, hfq, hq⟩ := R_167.exists_singular f hf
    exact ⟨q, hfq, fun hreg => hq hreg.toIsNoetherian⟩

end

section

open MvPolynomial

/-! ### `RING_000167 = ℤ[x₀, x₁, …]` is **not** an `h`-local domain (`PROP_000166`)

The nonzero proper ideal `(x₀)` lies in the maximal ideal `(p, x₀, x₁, …) = ker (xᵢ ↦ 0, ℤ → 𝔽ₚ)`
for every prime `p`, and these maximal ideals are pairwise distinct, so the finiteness clause of
`IsHLocal` fails. -/

namespace R_167

/-- Evaluation `ℤ[x₀, x₁, …] → 𝔽ₚ` sending every variable to `0`. -/
noncomputable def ev (p : ℕ) : MvPolynomial ℕ ℤ →+* ZMod p :=
  eval₂Hom (Int.castRingHom (ZMod p)) (fun _ => 0)

theorem ev_surjective (p : ℕ) : Function.Surjective (ev p) := fun a => by
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective a
  exact ⟨C n, by simp [ev, hn]⟩

theorem ev_X (p : ℕ) (i : ℕ) : ev p (X i) = 0 := by simp [ev]

theorem ev_C (p : ℕ) (n : ℤ) : ev p (C n) = (n : ZMod p) := by simp [ev]

theorem isMaximal_ker_ev (p : ℕ) [Fact p.Prime] : (RingHom.ker (ev p)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ev_surjective p)

theorem not_isHLocal : ¬ IsHLocal (MvPolynomial ℕ ℤ) := by
  intro hhl
  have hne : (Ideal.span {(X 0 : MvPolynomial ℕ ℤ)}) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_ne_zero 0
  have hfin := hhl.finite_maximal _ hne
  let M : Nat.Primes → Ideal (MvPolynomial ℕ ℤ) := fun p => RingHom.ker (ev p)
  have hmem : ∀ p : Nat.Primes, M p ∈ {m : Ideal (MvPolynomial ℕ ℤ) | m.IsMaximal ∧
      (Ideal.span {(X 0 : MvPolynomial ℕ ℤ)}) ≤ m} := by
    intro p
    have := Fact.mk p.property
    refine ⟨isMaximal_ker_ev p, ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).mpr (ev_X p 0)
  have hinj : Function.Injective M := by
    intro p q hpq
    have hp : (C (p : ℤ) : MvPolynomial ℕ ℤ) ∈ M p := by
      change ev p (C (p : ℤ)) = 0
      rw [ev_C]; simp
    rw [hpq] at hp
    change ev q (C (p : ℤ)) = 0 at hp
    rw [ev_C] at hp
    have hdvd : (q : ℕ) ∣ p := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) q).mp hp
      exact_mod_cast this
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hdvd).symm
  exact hfin.not_infinite (Set.infinite_of_injective_forall_mem hinj hmem)

end R_167

/-- `PROP_000166` (`h`-local domain) fails for `RING_000167`. -/
@[dart_ring_property]
theorem not_P_166_R_167 : ¬ P_166 R_167 := by
  rintro ⟨hcomm, hdom, hhl⟩
  exact R_167.not_isHLocal hhl

end

end DartLean
