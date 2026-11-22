module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingTheorems.T_100657
public import DartLean.Slop.RingTheorems.T_306
public import DartLean.Slop.FPF.CommFPFQuotientInjective

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100812` — commutative ∧ Noetherian ∧ FPF ⟹ Gorenstein

**Citation** (`T_100812/CITE.yaml`): Endo's theorem (S. Endo, *Completely faithful modules and
quasi-Frobenius algebras*, J. Math. Soc. Japan 19 (1967) 437–456), as stated in T. G. Faticoni,
*FPF rings I: the Noetherian case*, Comm. Algebra 13 (1985) 2119–2136, introduction (the
commutative case of its Thm 2.4): a commutative Noetherian ring is FPF iff it is a finite product
of Dedekind domains and a QF ring.  Every factor is Gorenstein.

**Proof here** (not via the structure theorem).  Let `R` be commutative, Noetherian and FPF, and
`p` a prime.
1. If `p` is not both maximal and minimal, `R_p` is a regular local ring
   (`NoetherianFPF.isRegularLocalRing_localization`, the argument of T_100657), hence Gorenstein.
2. Let `p` be maximal and minimal, `A = R_p`, `Q = ker (R → A)`.  The maximal ideal of `A` is nil
   (`p` minimal), so every prime containing `Q` contains `p`; hence `Q + sR = R` for `s ∉ p`, and
   `R → A` is surjective (`algebraMap_surjective`).  `Q` is finitely generated, so some `t ∉ p`
   kills it; by Fitting's lemma for multiplication by `t`, `u = tⁿ` (`n ≥ 1`) has
   `ann u ∩ uR = 0`, so `Q ∩ uR = 0` (`exists_splitting`).
3. *`A` is FPF* (`p79_left_localization`): for a f.g. faithful `A`-module `M`, the `R`-module
   `M × R/uR` is f.g. and faithful (its annihilator is `Q ∩ uR = 0`), so some
   `g : (M × R/uR)ⁿ → R` is onto; the `R/uR`-part of `g` is killed by `u`, a unit of `A`, so
   `v ↦ g(v, 0)` followed by `R → A` is an `A`-linear surjection `Mⁿ → A`.
4. In `A` every non-zero-divisor is a unit (non-units are nilpotent), so `A` is self-injective
   (Faith–Pillay Thm 2.21, classical case:
   `CommFPFQuotientInjective.injective_of_classical_of_P_79`),
   hence of injective dimension `0`: Gorenstein. -/

namespace NoetherianFPFGorenstein

variable {R : Type u} [CommRing R] (p : Ideal R) [hp : p.IsPrime]

local notation "A" => Localization.AtPrime p

/-- At a minimal prime `p`, the maximal ideal of `R_p` is nil. -/
theorem isNilpotent_of_mem_maximalIdeal (hmin : p ∈ minimalPrimes R) {y : A}
    (hy : y ∈ maximalIdeal A) : IsNilpotent y := by
  have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
    (Localization.AtPrime p) p ⊥ hmin
  rw [Ideal.map_bot, Localization.AtPrime.map_eq_maximalIdeal] at h
  rw [← h] at hy
  obtain ⟨n, hn⟩ := hy
  exact ⟨n, by simpa using hn⟩

/-- At a minimal prime `p`, every `x ∈ p` has a power in `ker (R → R_p)`. -/
theorem exists_pow_mem_ker (hmin : p ∈ minimalPrimes R) {x : R} (hx : x ∈ p) :
    ∃ n : ℕ, algebraMap R A (x ^ n) = 0 := by
  have hx' : algebraMap R A x ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A p x).mpr hx
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_maximalIdeal p hmin hx'
  exact ⟨n, by rw [map_pow, hn]⟩

/-- At a prime that is maximal and minimal, `R → R_p` is surjective. -/
theorem algebraMap_surjective (hmax : p.IsMaximal) (hmin : p ∈ minimalPrimes R) :
    Function.Surjective (algebraMap R A) := by
  have key : ∀ s ∉ p, ∃ a : R, algebraMap R A (s * a) = 1 := by
    intro s hs
    have htop : RingHom.ker (algebraMap R A) ⊔ Ideal.span {s} = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      have hpM : p ≤ M := by
        intro x hx
        obtain ⟨n, hn⟩ := exists_pow_mem_ker p hmin hx
        exact hM.isPrime.mem_of_pow_mem n (hle (Ideal.mem_sup_left hn))
      have : p = M := hmax.eq_of_le hM.ne_top hpM
      exact hs (this ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)))
    have h1 : (1 : R) ∈ RingHom.ker (algebraMap R A) ⊔ Ideal.span {s} := by
      rw [htop]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨a, ?_⟩
    have : s * a = 1 - y := by rw [← hyz]; ring
    rw [this, map_sub, map_one, RingHom.mem_ker.mp hy, sub_zero]
  intro w
  obtain ⟨⟨x, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl w
  obtain ⟨a, ha⟩ := key s hs
  refine ⟨x * a, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  calc algebraMap R A x = algebraMap R A x * algebraMap R A (s * a) := by rw [ha, mul_one]
    _ = algebraMap R A (x * a) * algebraMap R A s := by rw [← map_mul, ← map_mul]; ring_nf

variable [IsNoetherianRing R]

/-- Some `t ∉ p` kills `ker (R → R_p)`. -/
theorem exists_mul_eq_zero_of_mem_ker :
    ∃ t ∉ p, ∀ x ∈ RingHom.ker (algebraMap R A), t * x = 0 := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (RingHom.ker (algebraMap R A)) :
    (RingHom.ker (algebraMap R A)).FG)
  have hfin : ∀ T : Finset R, (∀ x ∈ T, x ∈ RingHom.ker (algebraMap R A)) →
      ∃ t ∉ p, ∀ x ∈ T, t * x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
    | insert a T _ ih =>
      intro hT
      obtain ⟨t, ht, htT⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
      obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl A a).mp
        (RingHom.mem_ker.mp (hT a (Finset.mem_insert_self a T)))
      refine ⟨s * t, fun h => (hp.mem_or_mem h).elim hs ht, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [mul_comm s, mul_assoc, hsa, mul_zero]
      · rw [mul_assoc, htT x hx, mul_zero]
  obtain ⟨t, ht, htS⟩ := hfin S fun x hx => hS ▸ Submodule.subset_span hx
  refine ⟨t, ht, fun x hx => ?_⟩
  have hle : Submodule.span R (S : Set R) ≤ LinearMap.ker (LinearMap.mulLeft R t) :=
    Submodule.span_le.mpr fun y hy => by simpa using htS y hy
  rw [hS] at hle
  simpa using hle hx

/-- **The splitting element.**  Some `u ∉ p` has `ker (R → R_p) ∩ uR = 0`. -/
theorem exists_splitting :
    ∃ u ∉ p, ∀ x ∈ RingHom.ker (algebraMap R A), x ∈ Ideal.span {u} → x = 0 := by
  obtain ⟨t, ht, htQ⟩ := exists_mul_eq_zero_of_mem_ker p
  obtain ⟨n, hn, hn1⟩ := ((Module.End.eventually_disjoint_ker_pow_range_pow
    (LinearMap.mulLeft R t)).and (Filter.eventually_ge_atTop 1)).exists
  rw [LinearMap.pow_mulLeft] at hn
  refine ⟨t ^ n, fun h => ht (hp.mem_of_pow_mem n h), fun x hx hxu => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hxu
  refine (Submodule.disjoint_def.mp hn) _ ?_ ⟨c, by simp [mul_comm]⟩
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  linear_combination (t ^ k) * htQ _ hx

/-- **FPF passes to `R_p` at a prime that is maximal and minimal.** -/
theorem p79_left_localization (hmax : p.IsMaximal) (hmin : p ∈ minimalPrimes R)
    (h79 : P_79.left R) : P_79.left A := by
  have hsurj := algebraMap_surjective p hmax hmin
  obtain ⟨u, hu, hQu⟩ := exists_splitting p
  intro M _ _ hfin hfaith
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite R A := Module.Finite.of_surjective (Algebra.linearMap R A) hsurj
  have : Module.Finite R M := Module.Finite.trans A M
  set N := M × (R ⧸ Ideal.span {u})
  have hfaithN : FaithfulSMul R N := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp ?_⟩
    have hk : ∀ n : N, (r₁ - r₂) • n = 0 := fun n => by rw [sub_smul, h n, sub_self]
    apply hQu
    · rw [RingHom.mem_ker]
      refine hfaith.eq_of_smul_eq_smul fun m => ?_
      have := congrArg Prod.fst (hk (m, 0))
      change (r₁ - r₂) • m = 0 at this
      rw [zero_smul]
      exact this
    · have := congrArg Prod.snd (hk (0, Ideal.Quotient.mk _ 1))
      change (r₁ - r₂) • (Ideal.Quotient.mk (Ideal.span {u}) 1) = 0 at this
      rw [ Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
        Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
  obtain ⟨n, g, hg⟩ := h79 N inferInstance hfaithN
  let gR : (Fin n → M) →ₗ[R] A :=
    Algebra.linearMap R A ∘ₗ g ∘ₗ LinearMap.compLeft (LinearMap.inl R M (R ⧸ Ideal.span {u})) _
  refine ⟨n, gR.extendScalarsOfSurjective hsurj, fun c => ?_⟩
  obtain ⟨r, rfl⟩ := hsurj c
  obtain ⟨w, rfl⟩ := hg r
  set w₂ : Fin n → N := fun i => (0, (w i).2)
  have hw : w = (fun i => ((w i).1, 0)) + w₂ := by
    ext i <;> simp [w₂]
  have hu₂ : u • w₂ = 0 := by
    ext i
    · simp [w₂]
    · change u • (w i).2 = 0
      obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (w i).2
      rw [← hr', Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self u)
  have hz : algebraMap R A (g w₂) = 0 := by
    have hunit : IsUnit (algebraMap R A u) := IsLocalization.map_units A (⟨u, hu⟩ : p.primeCompl)
    have : algebraMap R A u * algebraMap R A (g w₂) = 0 := by
      rw [← map_mul, ← smul_eq_mul, ← map_smul, hu₂, map_zero, map_zero]
    exact (hunit.mul_right_eq_zero).mp this
  refine ⟨fun i => (w i).1, ?_⟩
  change algebraMap R A (g (fun i => ((w i).1, 0))) = algebraMap R A (g w)
  conv_rhs => rw [hw, map_add, map_add, hz, add_zero]

/-- **Step 4.** At a prime that is maximal and minimal, `R_p` is Gorenstein. -/
theorem isGorensteinLocalRing_of_isMaximal_of_mem_minimalPrimes (hmax : p.IsMaximal)
    (hmin : p ∈ minimalPrimes R) (h79 : P_79.left R) : IsGorensteinLocalRing A := by
  have hcl : ∀ x : A, (∀ y : A, y * x = 0 → y = 0) → IsUnit x := by
    intro x hreg
    by_contra hx
    obtain ⟨n, hn⟩ := isNilpotent_of_mem_maximalIdeal p hmin
      ((IsLocalRing.mem_maximalIdeal x).mpr hx)
    have key : ∀ k : ℕ, x ^ k = 0 → (1 : A) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact fun h => ih (hreg _ (by rw [← pow_succ, h]))
    exact one_ne_zero (key n hn)
  have hinj : Module.Injective A A :=
    CommFPFQuotientInjective.injective_of_classical_of_P_79 hcl
      (p79_left_localization p hmax hmin h79)
  exact (isGorensteinLocalRing_def A).mpr (T_306.injectiveDimension_ne_top_of_injective A hinj)

/-- **A commutative Noetherian FPF ring is Gorenstein.** -/
theorem isGorensteinRing (h79 : P_79.left R) : IsGorensteinRing R := by
  refine (isGorensteinRing_def R).mpr fun p hp => ?_
  by_cases h : p.IsMaximal ∧ p ∈ minimalPrimes R
  · exact isGorensteinLocalRing_of_isMaximal_of_mem_minimalPrimes p h.1 h.2 h79
  · have := NoetherianFPF.isRegularLocalRing_localization h79 p h
    exact IsRegularLocalRing.isGorensteinLocalRing _

end NoetherianFPFGorenstein

variable {R : Type u} [Ring R]

/-- **T_100812** (matching `T_100812/LOG.yaml`, side codes `0:1 ∧ 2:64 ∧ 2:79 ⟹ 0:121`):
*commutative ∧ Noetherian ∧ FPF ⟹ Gorenstein.* -/
@[dart_ring_theorem]
theorem T_100812 : P_1 R ∧ P_64.left R ∧ P_79.left R → P_121 R := by
  rintro ⟨h1, h64, h79⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := h64
  exact ⟨hc, this, NoetherianFPFGorenstein.isGorensteinRing h79⟩

/-- **T_100812, mirror** (side codes `0:1 ∧ 3:64 ∧ 3:79 ⟹ 0:121`). -/
theorem T_100812_right : P_1 R ∧ P_64.right R ∧ P_79.right R → P_121 R := by
  rintro ⟨h1, h64, h79⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_121).mpr
    (T_100812 (R := Rᵐᵒᵖ) ⟨P_1.symmetric h1, h64, h79⟩)

end DartLean
