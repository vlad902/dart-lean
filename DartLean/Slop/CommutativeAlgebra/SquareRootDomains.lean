module

public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.RingProperties.P_112.Def
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Domains in which every element is a square, and other small shared tools

Rings like the algebraic integers `R_33`, Osofsky's ring `R_144 = D₁ ∩ D₂` and the valuation
rings of an algebraically closed field have "too many roots" to be Noetherian locally.  This file
collects the generic consequences used by several DART cells.

* `ValuationSubring.mem_of_mul_self_mem` — a valuation subring is closed under square roots.
* `SqDomain.not_isNoetherianRing_atPrime` — if every element of a nonzero prime `m` of a domain is
  a square (of an element of `m`), then `R_m` is not Noetherian (Nakayama: `𝔪 = 𝔪²`), so `m` is
  not a regular point (`SqDomain.notMem_regularLocus`).
* `SqDomain.not_isJ2_of_valuationRing` — a valuation domain, not a field, in which every element
  is a square is not J-2 (NN at the minimal prime over a nonzero nonunit `a`, with the chain of
  iterated square roots `a^{1/2ⁿ}`).
* `SqDomain.P_138_of_isAlgClosed` — an integrally closed domain with algebraically closed
  fraction field is N-2 (the integral closure in any finite extension is the ring itself).
* `SqDomain.P_112_of_isBezout` — a Bézout domain is Prüfer.
* `SqDomain.not_P_176_left_of_le_mul_self` — a nonzero ideal `N ≤ J(R)` with `N ≤ N²` has no
  maximal submodule (Nakayama), refuting semi-Noetherian (`P_176`).
* `SqDomain.P_101_of_forall_le` — a nonzero ideal contained in every nonzero ideal makes the socle
  essential (`P_101`).
-/

universe u

namespace DartLean

theorem ValuationSubring.mem_of_mul_self_mem {K : Type*} [Field K] (V : ValuationSubring K)
    {r : K} (h : r * r ∈ V) : r ∈ V := by
  rcases V.mem_or_inv_mem r with h1 | h1
  · exact h1
  rcases eq_or_ne r 0 with rfl | hr
  · exact V.zero_mem
  have : r = r * r * r⁻¹ := by field_simp
  rw [this]
  exact V.mul_mem _ _ h h1

namespace SqDomain

section Local

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Square roots kill Noetherianity locally.**  If `m ≠ ⊥` is a prime of a domain and every
element of `m` is the square of an element of `m`, then `𝔪 = 𝔪²` in `R_m`, so by Nakayama `R_m`
cannot be Noetherian (it would force `𝔪 = 0`, i.e. `m = 0`). -/
theorem not_isNoetherianRing_atPrime (m : Ideal R) [m.IsPrime] (hm : m ≠ ⊥)
    (hsq : ∀ a ∈ m, ∃ b ∈ m, b * b = a) : ¬ IsNoetherianRing (Localization.AtPrime m) := by
  intro hN
  set L := Localization.AtPrime m
  set 𝔐 := IsLocalRing.maximalIdeal L
  have hle : 𝔐 ≤ 𝔐 • 𝔐 := by
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    change IsLocalization.mk' L a s ∈ 𝔐 at hz
    have ha : a ∈ m := (IsLocalization.AtPrime.mk'_mem_maximal_iff L m a s).mp hz
    obtain ⟨b, hb, rfl⟩ := hsq a ha
    change IsLocalization.mk' L (b * b) s ∈ 𝔐 • 𝔐
    rw [← IsLocalization.mul_mk'_eq_mk'_of_mul]
    exact Submodule.smul_mem_smul ((IsLocalization.AtPrime.to_map_mem_maximal_iff L m b).mpr hb)
      ((IsLocalization.AtPrime.mk'_mem_maximal_iff L m b s).mpr hb)
  have hfg : 𝔐.FG := IsNoetherian.noetherian 𝔐
  have hjac : 𝔐 ≤ Ring.jacobson _ := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hbot : 𝔐 = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔐 𝔐 hfg hle hjac
  obtain ⟨a, ham, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have h1 : algebraMap R L a ∈ 𝔐 := (IsLocalization.AtPrime.to_map_mem_maximal_iff L m a).mpr ham
  rw [hbot, Ideal.mem_bot, IsLocalization.map_eq_zero_iff m.primeCompl] at h1
  obtain ⟨⟨c, hc⟩, hca⟩ := h1
  have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ m.zero_mem)
  exact ha0 ((mul_eq_zero.mp hca).resolve_left hc0)

/-- A nonzero prime all of whose elements are squares (of elements of the prime) is a singular
point: `R_m` is not even Noetherian. -/
theorem notMem_regularLocus (m : PrimeSpectrum R) (hm : m.asIdeal ≠ ⊥)
    (hsq : ∀ a ∈ m.asIdeal, ∃ b ∈ m.asIdeal, b * b = a) : m ∉ regularLocus R := fun h => by
  have : IsRegularLocalRing (Localization.AtPrime m.asIdeal) := h
  exact not_isNoetherianRing_atPrime m.asIdeal hm hsq inferInstance

omit [IsDomain R] in
/-- If every element of a domain is a square, every element of a prime is the square of an
element of that prime. -/
theorem forall_mem_sq_of_forall_sq (hsq : ∀ a : R, ∃ b : R, b * b = a) (m : Ideal R)
    [hm : m.IsPrime] : ∀ a ∈ m, ∃ b ∈ m, b * b = a := by
  intro a ha
  obtain ⟨b, rfl⟩ := hsq a
  exact ⟨b, (hm.mem_or_mem ha).elim id id, rfl⟩

end Local

section J2

variable {L : Type u} [CommRing L] [IsDomain L] [ValuationRing L]

/-- The chain of iterated square roots `α, √α, √√α, …`. -/
noncomputable def sqChain (hsq : ∀ x : L, ∃ y : L, y * y = x) (α : L) : ℕ → L
  | 0 => α
  | n + 1 => (hsq (sqChain hsq α n)).choose

omit [IsDomain L] [ValuationRing L] in
theorem sqChain_succ_mul (hsq : ∀ x : L, ∃ y : L, y * y = x) (α : L) (n : ℕ) :
    sqChain hsq α (n + 1) * sqChain hsq α (n + 1) = sqChain hsq α n :=
  (hsq (sqChain hsq α n)).choose_spec

omit [IsDomain L] [ValuationRing L] in
theorem sqChain_pow (hsq : ∀ x : L, ∃ y : L, y * y = x) (α : L) (n : ℕ) :
    sqChain hsq α n ^ (2 ^ n) = α := by
  induction n with
  | zero => simp [sqChain]
  | succ n ih =>
    rw [pow_succ', pow_mul, sq, sqChain_succ_mul, ih]

/-- **The local core of the NN refutation.**  A local valuation domain with square roots in
which the maximal ideal is the radical of a nonzero principal ideal `(α)` is not J-2. -/
theorem not_isJ2_of_radical (hsq : ∀ x : L, ∃ y : L, y * y = x) {α : L}
    (hα : α ∈ IsLocalRing.maximalIdeal L) (hα0 : α ≠ 0)
    (hrad : ∀ t ∈ IsLocalRing.maximalIdeal L, ∃ N : ℕ, α ∣ t ^ N) : ¬ IsJ2 L := by
  set b := sqChain hsq α with hbdef
  have hbpow : ∀ n, b n ^ (2 ^ n) = α := sqChain_pow hsq α
  have hbne : ∀ n, b n ≠ 0 := fun n h0 => hα0 (by rw [← hbpow n, h0, zero_pow (by positivity)])
  have hbmem : ∀ n, b n ∈ IsLocalRing.maximalIdeal L := by
    intro n
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.pow (2 ^ n)
    rw [hbpow n] at this
    exact (IsLocalRing.mem_maximalIdeal α).mp hα this
  have hsucc : ∀ n, b (n + 1) * b (n + 1) = b n := sqChain_succ_mul hsq α
  let _ : Field (L ⧸ IsLocalRing.maximalIdeal L) := Ideal.Quotient.field _
  refine NotJ2.not_isJ2_of_chain (IsLocalRing.maximalIdeal L) (fun n => Ideal.span {b n})
    ?_ ?_ ?_ ?_
  · refine monotone_nat_of_le_succ fun n => Ideal.span_singleton_le_span_singleton.mpr ?_
    exact ⟨b (n + 1), (hsucc n).symm⟩
  · intro n
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hbmem n
  · intro t ht
    by_cases ht0 : t = 0
    · exact ⟨0, ht0 ▸ Ideal.zero_mem _⟩
    obtain ⟨N, hN⟩ := hrad t ht
    refine ⟨N, Ideal.mem_span_singleton.mpr ?_⟩
    by_contra hnd
    have htd := (ValuationRing.dvd_total (b N) t).resolve_left hnd
    have h1 : t ^ (2 ^ N) ∣ t ^ N := ((pow_dvd_pow_of_dvd htd _).trans (hbpow N).dvd).trans hN
    have htu : ¬ IsUnit t := (IsLocalRing.mem_maximalIdeal t).mp ht
    have := (pow_dvd_pow_iff ht0 htu).mp h1
    exact absurd this (not_le.mpr Nat.lt_two_pow_self)
  · intro n
    refine ⟨b (n + 1), fun hmem => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      have hu : IsUnit (b (n + 1)) := by
        refine isUnit_iff_exists_inv.mpr ⟨c, ?_⟩
        have h2 : b (n + 1) * (1 - b (n + 1) * c) = 0 := by
          rw [mul_sub, mul_one]
          calc b (n + 1) - b (n + 1) * (b (n + 1) * c) = b (n + 1) - c * b n := by
                rw [← hsucc n]; ring
            _ = 0 := by rw [hc, sub_self]
        have := (mul_eq_zero.mp h2).resolve_left (hbne (n + 1))
        linear_combination -this
      exact (IsLocalRing.mem_maximalIdeal _).mp (hbmem (n + 1)) hu
    · rw [sq, hsucc n]
      exact Ideal.mem_span_singleton_self _

/-- **A valuation domain, not a field, in which every element is a square is not J-2.**
Pick a nonzero nonunit `a` and a minimal prime `P` over `(a)`.  In `V_P` the maximal ideal is the
radical of `(a)`, square roots persist, and NN with the chain `(a^{1/2ⁿ})` refutes J-2 for `V_P`;
J-2 passes to localizations. -/
theorem not_isJ2_of_valuationRing (hnf : ¬ IsField L) (hsq : ∀ x : L, ∃ y : L, y * y = x) :
    ¬ IsJ2 L := by
  intro hJ
  have hmne : IsLocalRing.maximalIdeal L ≠ ⊥ := by
    intro h0
    exact hnf (Ring.isField_iff_maximal_bot.mpr (h0 ▸ IsLocalRing.maximalIdeal.isMaximal L))
  obtain ⟨a, ham, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmne
  have hle : Ideal.span {a} ≤ IsLocalRing.maximalIdeal L := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact ham
  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hP : P.IsPrime := hPmin.1.1
  have haP : a ∈ P := hPmin.1.2 (Ideal.mem_span_singleton_self a)
  set W := Localization.AtPrime P
  have : ValuationRing W := NotJ2.valuationRing_localization_atPrime P
  have hJW : IsJ2 W := hJ.of_isLocalization P.primeCompl W
  set α := algebraMap L W a
  have hαm : α ∈ IsLocalRing.maximalIdeal W :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff W P a).mpr haP
  have hinj : Function.Injective (algebraMap L W) :=
    IsLocalization.injective W (P.primeCompl_le_nonZeroDivisors)
  have hα0 : α ≠ 0 := fun h => ha0 (hinj (by rw [map_zero]; exact h))
  -- square roots in `W`
  have hsqW : ∀ x : W, ∃ y : W, y * y = x := by
    intro x
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    obtain ⟨y, rfl⟩ := hsq r
    obtain ⟨u, hu⟩ := hsq (s : L)
    have huP : u ∈ P.primeCompl := fun h => s.property (by rw [← hu]; exact P.mul_mem_left u h)
    refine ⟨IsLocalization.mk' W y ⟨u, huP⟩, ?_⟩
    rw [← IsLocalization.mk'_mul]
    congr 1
    exact Subtype.ext hu
  -- the maximal ideal of `W` is the radical of `(α)`
  have hrad : ∀ t ∈ IsLocalRing.maximalIdeal W, ∃ N : ℕ, α ∣ t ^ N := by
    intro t ht
    have : t ∈ (Ideal.span {α}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro Q ⟨hαQ, hQ⟩
      have hQc : (Ideal.comap (algebraMap L W) Q).IsPrime := Ideal.comap_isPrime _ _
      have hQle : Q ≤ IsLocalRing.maximalIdeal W := IsLocalRing.le_maximalIdeal hQ.ne_top
      have h1 : (IsLocalRing.maximalIdeal W).under L = P :=
        IsLocalization.AtPrime.under_maximalIdeal W P
      have hcle : Ideal.comap (algebraMap L W) Q ≤ P :=
        calc Ideal.comap (algebraMap L W) Q ≤ (IsLocalRing.maximalIdeal W).under L :=
              Ideal.comap_mono hQle
          _ = P := h1
      have hPle : P ≤ Ideal.comap (algebraMap L W) Q := by
        refine hPmin.2 ⟨hQc, ?_⟩ hcle
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hαQ (Ideal.mem_span_singleton_self α)
      have hc : Ideal.under L Q = (IsLocalRing.maximalIdeal W).under L :=
        (le_antisymm hcle hPle).trans h1.symm
      have hEq : Q = IsLocalRing.maximalIdeal W :=
        calc Q = Ideal.map (algebraMap L W) (Ideal.under L Q) :=
              (IsLocalization.map_under P.primeCompl W Q).symm
          _ = Ideal.map (algebraMap L W) ((IsLocalRing.maximalIdeal W).under L) := by rw [hc]
          _ = IsLocalRing.maximalIdeal W := IsLocalization.map_under P.primeCompl W _
      rw [hEq]; exact ht
    obtain ⟨N, hN⟩ := this
    exact ⟨N, Ideal.mem_span_singleton.mp hN⟩
  exact not_isJ2_of_radical hsqW hαm hα0 hrad hJW

end J2

section N2

/-- **An integrally closed domain with algebraically closed fraction field is N-2.**  The only
finite extension of `K = Frac R` is `K` itself, and the integral closure of `R` in `K` is `R`. -/
theorem P_138_of_isAlgClosed (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsAlgClosed (FractionRing R)] : P_138 R := by
  refine ⟨CommMagma.to_isCommutative, inferInstance, ?_⟩
  intro L _ _ _ _ hfin
  have hfin' : Module.Finite (FractionRing R) L := hfin
  have hint : Algebra.IsIntegral (FractionRing R) L := Algebra.IsIntegral.of_finite _ _
  have hKL : Function.Injective (algebraMap (FractionRing R) L) := RingHom.injective _
  have hsurj : Function.Surjective (algebraMap (FractionRing R) L) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := FractionRing R) (K := L)).2
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) L]
    exact hKL.comp (IsFractionRing.injective R (FractionRing R))
  have hbot : integralClosure R L = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨k, rfl⟩ := hsurj x
    have hkint : IsIntegral R k := IsIntegral.tower_bot hKL hx
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing R)).mp hkint
    refine ⟨y, ?_⟩
    change algebraMap R L y = _
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) L, RingHom.comp_apply, hy]
  rw [hbot]
  exact Module.Finite.equiv (Algebra.botEquivOfInjective hinj).symm.toLinearEquiv

/-- A Bézout domain is integrally closed (it is a GCD domain). -/
theorem isIntegrallyClosed_of_isBezout (R : Type*) [CommRing R] [IsDomain R] [IsBezout R] :
    IsIntegrallyClosed R := inferInstance

end N2

section Prufer

/-- **A Bézout domain is Prüfer**: a finitely generated ideal is principal, hence free. -/
theorem P_112_of_isBezout (R : Type u) [CommRing R] [IsDomain R] [IsBezout R] : P_112 R := by
  refine ⟨⟨⟨mul_comm⟩⟩, inferInstance, fun I hI => ?_⟩
  have hp : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
  rcases eq_or_ne I ⊥ with rfl | hI0
  · have : Module.Free R (⊥ : Ideal R) := Module.Free.of_subsingleton R _
    exact Module.Projective.of_free
  · have : Module.Free R I := Module.Free.of_equiv (Ideal.isoBaseOfIsPrincipal hI0)
    exact Module.Projective.of_free

end Prufer

section Ideals

variable {R : Type u} [CommRing R]

/-- **An idempotent nonzero ideal inside the Jacobson radical has no maximal submodule**, so the
ring is not (left) semi-Noetherian.  If `M < N` were maximal, pick `n ∈ N \ M`; then
`M ⊔ (n) = N`, so `(n) ≤ N ≤ N·N ≤ M ⊔ N·(n)`, and Nakayama (`N ≤ J(R)`) gives `(n) ≤ M`. -/
theorem not_P_176_left_of_le_mul_self {N : Ideal R} (hN0 : N ≠ ⊥) (hNN : N ≤ N * N)
    (hjac : N ≤ Ideal.jacobson ⊥) : ¬ P_176.left R := by
  intro h
  obtain ⟨M, hMN, hMne, hmax⟩ := h N hN0
  obtain ⟨n, hnN, hnM⟩ : ∃ n ∈ N, n ∉ M := by
    by_contra hcon
    push Not at hcon
    exact hMne (le_antisymm hMN hcon)
  have hsup : M ⊔ Ideal.span {n} = N := by
    rcases hmax (M ⊔ Ideal.span {n}) le_sup_left
      (sup_le hMN ((Ideal.span_singleton_le_iff_mem N).mpr hnN)) with h1 | h1
    · exact absurd (h1 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self n)) hnM
    · exact h1
  have hle : Ideal.span {n} ≤ M ⊔ N • Ideal.span {n} := by
    calc Ideal.span {n} ≤ N := (Ideal.span_singleton_le_iff_mem N).mpr hnN
      _ ≤ N * N := hNN
      _ = N * (M ⊔ Ideal.span {n}) := by rw [hsup]
      _ = N * M ⊔ N * Ideal.span {n} := Ideal.mul_sup N M _
      _ ≤ M ⊔ N • Ideal.span {n} := sup_le_sup_right (Ideal.mul_le.mpr fun r _ t ht => M.mul_mem_left r ht) _
  have := Submodule.le_of_le_smul_of_le_jacobson (Submodule.fg_span_singleton n) (by rwa [Ideal.jacobson_bot] at hjac) hle
  exact hnM (this (Ideal.mem_span_singleton_self n))

/-- **A nonzero ideal below every nonzero ideal makes the socle essential.**  It is an atom, so
it lies in the socle, and it meets every nonzero ideal. -/
theorem P_101_of_forall_le {K : Ideal R} (hK0 : K ≠ ⊥) (hK : ∀ J : Ideal R, J ≠ ⊥ → K ≤ J) :
    P_101.left R := by
  have hatom : IsAtom K := by
    refine ⟨hK0, fun J hJ => ?_⟩
    by_contra hJ0
    exact (lt_irrefl K) (lt_of_le_of_lt (hK J hJ0) hJ)
  have hsoc : K ≤ Ring.socle R := le_socle_of_isAtom hatom
  intro J hJ hbot
  exact hK0 (le_bot_iff.mp (hbot ▸ le_inf hsoc (hK J hJ)))

end Ideals

end SqDomain

end DartLean
