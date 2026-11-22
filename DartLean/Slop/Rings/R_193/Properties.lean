module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.Rings.R_193.Prufer
public import DartLean.Slop.Excellence.DenseSingularLocus
public import DartLean.Slop.Valuation.Prufer
public import DartLean.Slop.RingProperties.P_166.Meta
public import DartLean.Slop.Regular.StableRangeRefutations

@[expose] public section

/-! # `R_193`: ring-property facts

Proofs of `P_m` facts about `R_193` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000193`: `Int(ℤ)` is a
subring of the commutative ring `ℚ[X]`. -/
@[dart_ring_property]
theorem P_1_R_193 : P_1 R_193 := by
  dsimp [P_1, R_193]
  infer_instance

end

section

open Polynomial

/-! ### `RING_000193` (`Int(ℤ)`) does not have stable range 1

DART's witness, verbatim: "`a = x = X`, `b = 1 - X²`, cannot produce `X + y(1-X²)` into a unit".
Both `X` and `1 - X²` are integer-valued, and `X · X + (1 - X²) = 1`.  Working in the ambient
`ℚ[X]` (units of `Int(ℤ)` map to units of `ℚ[X]`, i.e. nonzero constants), a putative unit
`X + s(1 - X²)` would be a constant `c`; evaluating at `1` gives `c = 1` and evaluating at `-1`
gives `c = -1`. -/

theorem R_193_X_mem : (X : ℚ[X]) ∈ R_193 := fun z => ⟨z, by simp⟩

theorem R_193_one_sub_X_sq_mem : (1 - X ^ 2 : ℚ[X]) ∈ R_193 := fun z => ⟨1 - z ^ 2, by push_cast; simp⟩

/-- `PROP_000027` (stable range 1) fails for `RING_000193`. -/
@[dart_ring_property]
theorem not_P_27_R_193 : ¬ P_27 R_193 := by
  have key : ∀ s : ℚ[X], ¬ IsUnit (X + s * (1 - X ^ 2)) := by
    intro s hs
    have hC := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hs)
    have e1 := congrArg (Polynomial.eval (1 : ℚ)) hC
    have e2 := congrArg (Polynomial.eval (-1 : ℚ)) hC
    simp only [eval_add, eval_X, eval_mul, eval_sub, eval_one, eval_pow, one_pow, sub_self,
      mul_zero, add_zero, coeff_add, coeff_X_zero, mul_coeff_zero, coeff_sub, AddMonoidAlgebra.coeff_one_zero,
      coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, sub_zero, mul_one, zero_add, eval_C, even_two,
      Even.neg_pow] at e1 e2
    rw [← e1] at e2
    norm_num at e2
  refine StableRangeRefute.not_isStableRange1_of_hom (R_193.subtype)
    ⟨X, R_193_X_mem⟩ ⟨1 - X ^ 2, R_193_one_sub_X_sq_mem⟩ ⟨X, R_193_X_mem⟩ ?_ ?_
  · apply Subtype.ext
    push_cast
    ring
  · intro s
    exact key s

end

section

/-! ### `RING_000193 = Int(ℤ)` **is** a Prüfer domain (`PROP_000112`)

DART records `PROP_000112` (Prüfer domain) as **true** for `RING_000193`, on both sides (`P_112`
is symmetric, so a single proof of `P_112 R_193` suffices).

This is the classical theorem that `Int(ℤ)` is a (two-dimensional, non-Noetherian) Prüfer domain:
**P.-J. Cahen and J.-L. Chabert, *Integer-Valued Polynomials*, AMS Surveys and Monographs 48,
1997**, Chapter VI, specifically:

* Lemma VI.1.4 (p. 125): if `V` is a discrete valuation domain with finite residue field, then
  `Int(V)` is a Prüfer domain — proved by exhibiting, for each finitely generated *unitary* ideal
  `𝔄`, an explicit inverse using a Stone–Weierstrass-type continuity argument (Corollary III.3.5);
* Proposition VI.1.6 (p. 126): the local case glues to give `Int(D)` Prüfer whenever `D` is an
  almost Dedekind domain with finite residue fields and `Int(D)` "behaves well under
  localization" (automatic when `D` is Noetherian, e.g. `D = ℤ`);
* Theorem VI.1.7 (p. 126): so in particular, since `ℤ` is a Dedekind domain with finite residue
  fields, `Int(ℤ)` is a Prüfer domain.

## Proof shape used here

`P_112`'s predicate (`DartLean/RingProperties/P_112/Def.lean`) is "domain, and every finitely
generated ideal is a projective module" — one of the standard equivalent formulations of "Prüfer
domain". We factor the argument in two pieces:

1. **Pure algebra, proved here in full.** `Ideal.projective_of_dualBasis` below: if a (not
   necessarily finitely generated a priori) ideal `I` of a commutative ring carries a finite
   *dual basis* — elements `a 1, …, a n ∈ I` and `R`-linear maps `b 1, …, b n : I →ₗ[R] R` with
   `∀ x ∈ I, x = Σⱼ (b j x) • a j` — then `I` is a projective `R`-module. This is exactly the
   classical fact that an invertible ideal is projective: if `Σⱼ aⱼ bⱼ = 1` in the sense above
   with `aⱼ ∈ I` and `bⱼ ∈ I⁻¹` (thought of as `R`-linear maps `I → R`, i.e. as elements of the
   fraction field with `bⱼ I ⊆ R`), then `x ↦ (b j x)ⱼ` splits the surjection
   `(Fin n → R) → I, v ↦ Σⱼ v j • a j` from the free (hence projective) module `Fin n → R`, so `I`
   is a direct summand of a free module.
2. **The genuine number theory**, `R_193_exists_dualBasis`: every finitely generated ideal of
   `Int(ℤ)` admits such a dual basis. All of Lemma VI.1.4's content (the `𝔐_{p,α}`-indexed
   maximal ideals, `p`-adic valuations, and the continuity argument producing an inverse of a
   unitary ideal) lives in `Slop/Rings/R_193/Prufer.lean` and `DartLean/Slop/Rings/R_193/IntValuedPolyPadic.lean`,
   with the Mahler approximation in `DartLean/Slop/Rings/R_193/Prufer.lean`. -/

/-- **Pure algebra**: if an ideal `I` of a commutative ring `R` has a finite *dual basis* —
`a : Fin n → I` and `b : Fin n → (I →ₗ[R] R)` with `x = Σⱼ (b j x) • a j` for every `x : I` — then
`I` is a projective `R`-module.

This is the standard "invertible ideal is projective" fact, phrased without ever introducing the
fraction field: `aⱼ` are generators of `I` and `bⱼ` is `I`-multiplication-then-division by the
`j`-th coefficient of an inverse, recorded directly as a map into `R` (which is what makes sense
of "`bⱼ ∈ I⁻¹`" without needing `I` invertible as a `FractionalIdeal` first). -/
theorem Ideal.projective_of_dualBasis {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (a : Fin n → I) (b : Fin n → (I →ₗ[R] R))
    (hab : ∀ x : I, (∑ j, (b j x) • a j) = x) : Module.Projective R I := by
  classical
  -- `ι : I →ₗ[R] (Fin n → R)` records the "dual basis coordinates" of `x ∈ I`.
  set ι : I →ₗ[R] (Fin n → R) := LinearMap.pi (fun j => b j) with hι
  -- `π : (Fin n → R) →ₗ[R] I` reconstructs `Σⱼ v j • a j`.
  set π : (Fin n → R) →ₗ[R] I :=
    { toFun := fun v => ∑ j, v j • a j
      map_add' := by
        intro v w
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := by
        intro r v
        simp [Finset.smul_sum, mul_smul] } with hπ
  have H : π.comp ι = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hπ, hι, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.pi_apply]
    exact congrArg Subtype.val (hab x)
  -- `Fin n → R` is free, hence projective, and `I` is a direct summand of it via `ι`/`π`.
  exact Module.Projective.of_split ι π H

/-! ### The genuine content: `Int(ℤ)` is Prüfer

Every finitely generated ideal of `Int(ℤ)` is invertible, i.e. carries a dual basis in the sense
of `Ideal.projective_of_dualBasis`. This is Lemma VI.1.4 + Proposition VI.1.6 of Cahen–Chabert
(applied with `D = ℤ`, an almost Dedekind domain — in fact Dedekind — with finite residue fields
`ℤ/p`, whose Noetherianity gives "`Int(ℤ)` behaves well under localization" for free).

The invertibility itself is `DartLean.R_193.invIdeal_eq_top` (in `Prufer.lean`): for a
generating family `f : Fin n → Int(ℤ)` of `I` with `f i₁ ≠ 0`, it produces `u : Fin n → Int(ℤ)`
with `f i₁ ∣ u j * f i` for all `i, j` and `∑ j, u j * f j = f i₁`.  The maps
`b j : I →ₗ Int(ℤ)`, `x ↦ (u j * x)/f i₁` (`divLinearMapOfDvd`) are then the dual basis
coordinates for the generators `a j = f j`. -/

theorem R_193_exists_dualBasis (I : Ideal R_193) (hI : I.FG) :
    ∃ (n : ℕ) (a : Fin n → I) (b : Fin n → (I →ₗ[R_193] R_193)),
      ∀ x : I, (∑ j, (b j x) • a j) = x := by
  classical
  rcases eq_or_ne I ⊥ with rfl | hI0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun x => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (Subtype.ext (Ideal.mem_bot.mp x.property)).symm
  -- a finite generating family, one member of which is nonzero
  obtain ⟨n, f, hspan⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hex : ∃ i, f i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hI0 ?_
    rw [← hspan, Ideal.span_eq_bot]
    rintro x ⟨i, rfl⟩
    exact hcon i
  obtain ⟨i₁, hi₁⟩ := hex
  have hfI : ∀ i, f i ∈ I := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  -- invertibility of `I`
  obtain ⟨u, hu, husum⟩ :=
    (R_193.invIdeal_eq_top f i₁ hi₁ ▸ Submodule.mem_top : (1 : R_193) ∈ _)
  rw [one_mul] at husum
  -- `f i₁` divides `u j * x` for every `x ∈ I`
  have hdvdI : ∀ (j : Fin n) (x : R_193), x ∈ I → f i₁ ∣ u j * x := by
    intro j x hx
    rw [← hspan] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hu i j
    | zero => simp
    | add y z _ _ hy hz =>
        rw [mul_add]
        exact dvd_add hy hz
    | smul t y _ hy =>
        rw [smul_eq_mul, ← mul_assoc, mul_comm (u j) t, mul_assoc]
        exact Dvd.dvd.mul_left hy t
  refine ⟨n, fun j => ⟨f j, hfI j⟩,
    fun j => divLinearMapOfDvd hi₁ (hdvdI j), fun x => ?_⟩
  refine Subtype.ext ?_
  have hcoe : ((∑ j, (divLinearMapOfDvd hi₁ (hdvdI j) x) • (⟨f j, hfI j⟩ : I) : I) : R_193)
      = ∑ j, (divLinearMapOfDvd hi₁ (hdvdI j) x) * f j := by
    simp
  rw [hcoe]
  refine mul_left_cancel₀ hi₁ ?_
  calc f i₁ * ∑ j, (divLinearMapOfDvd hi₁ (hdvdI j) x) * f j
      = ∑ j, (f i₁ * divLinearMapOfDvd hi₁ (hdvdI j) x) * f j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, (u j * (x : R_193)) * f j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [divLinearMapOfDvd_spec hi₁ (hdvdI j) x]
    _ = (x : R_193) * ∑ j, u j * f j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = f i₁ * (x : R_193) := by rw [husum]; ring

/-- **`RING_000193 = Int(ℤ)` has `PROP_000112` (Prüfer domain)**, matching DART's `[left=T]
(symmetric)` cell. `P_112` is symmetric, so this single statement (no `.left`/`.right`) settles
both sides. -/
@[dart_ring_property]
theorem P_112_R_193 : P_112 R_193 :=
  ⟨inferInstance, inferInstance, fun I hI =>
    let ⟨n, a, b, hab⟩ := R_193_exists_dualBasis I hI
    Ideal.projective_of_dualBasis I n a b hab⟩

end

section

/-- **A prime of a Prüfer domain lying strictly above a nonzero prime is singular.**  `R_𝔪` is a
valuation domain; if it were regular it would be Noetherian, hence a PID, in which the nonzero
prime `Q R_𝔪` is maximal, i.e. equal to `𝔪 R_𝔪`; contracting gives `Q = 𝔪`. -/
theorem prufer_notMem_regularLocus_of_lt {R : Type*} [CommRing R] [IsDomain R]
    (hpr : ∀ I : Ideal R, I.FG → Module.Projective R I) (m : PrimeSpectrum R) {Q : Ideal R}
    [hQ : Q.IsPrime] (hQ0 : Q ≠ ⊥) (hQm : Q < m.asIdeal) : m ∉ regularLocus R := by
  intro hreg
  have hreg' : IsRegularLocalRing (Localization.AtPrime m.asIdeal) := hreg
  set L := Localization.AtPrime m.asIdeal
  have : ValuationRing L := valuationRing_localization_atPrime hpr m.asIdeal
  have : IsDomain L :=
    IsLocalization.isDomain_localization m.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsPrincipalIdealRing L := inferInstance
  have hdisj : Disjoint (m.asIdeal.primeCompl : Set R) (Q : Set R) := by
    rw [Set.disjoint_left]
    intro x hx hxQ
    exact hx (hQm.le hxQ)
  have hQL : (Q.map (algebraMap R L)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.asIdeal.primeCompl L Q hQ hdisj
  have hinj : Function.Injective (algebraMap R L) :=
    IsLocalization.injective L m.asIdeal.primeCompl_le_nonZeroDivisors
  have hQL0 : Q.map (algebraMap R L) ≠ ⊥ := by
    obtain ⟨a, haQ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
    intro h
    have : algebraMap R L a ∈ Q.map (algebraMap R L) := Ideal.mem_map_of_mem _ haQ
    rw [h, Ideal.mem_bot] at this
    exact ha0 (hinj (by rw [this, map_zero]))
  have hmax : (Q.map (algebraMap R L)).IsMaximal := IsPrime.to_maximal_ideal hQL0
  have heq : Q.map (algebraMap R L) = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal hmax
  have h1 : (Q.map (algebraMap R L)).under R = Q :=
    IsLocalization.under_map_of_isPrime_disjoint m.asIdeal.primeCompl L hQ hdisj
  have h2 : (IsLocalRing.maximalIdeal L).under R = m.asIdeal :=
    IsLocalization.AtPrime.under_maximalIdeal L m.asIdeal
  rw [heq, h2] at h1
  exact hQm.ne h1.symm

/-- `RING_000193 × PROP_000142`: **`Int(ℤ)` is not J-0.**  For `f ≠ 0` pick `n` with
`f(n) ≠ 0` and a prime `p > |f(n)|`.  The maximal ideal `M_{p,n} = {g : p ∣ g(n)}` avoids `f`
and lies strictly above the nonzero prime `ker(ev_n) ∋ X − n` (it contains `p`); in the Prüfer
domain `Int(ℤ)` such a maximal ideal is singular (`prufer_notMem_regularLocus_of_lt`). -/
@[dart_ring_property]
theorem not_P_142_R_193 : ¬ P_142 R_193 := by
  obtain ⟨_, _, hpr⟩ := P_112_R_193
  refine not_P_142_of_dense_singular R_193 fun f hf => ?_
  obtain ⟨n, hn⟩ := exists_eval_ne_zero hf
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes ((evalInt n f).natAbs + 1)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmaxZ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  set M : Ideal R_193 := (Ideal.span {(p : ℤ)}).comap (evalInt n)
  have hM : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (evalInt_surjective n)
  have hfM : f ∉ M := by
    intro h
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h
    have h1 := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast] at h1
    have h2 : (evalInt n f).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
    omega
  set Q : Ideal R_193 := RingHom.ker (evalInt n)
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have hQM : Q < M := by
    refine lt_of_le_of_ne (fun g hg => ?_) fun h => ?_
    · rw [Ideal.mem_comap, (RingHom.mem_ker).mp hg]; exact Ideal.zero_mem _
    · have hpM : ((p : ℤ) : R_193) ∈ M := by
        rw [Ideal.mem_comap, map_intCast]; exact Ideal.mem_span_singleton_self _
      rw [← h, RingHom.mem_ker, map_intCast] at hpM
      exact hp.ne_zero (by simpa using hpM)
  have hQ0 : Q ≠ ⊥ := by
    let q : Polynomial ℤ := Polynomial.X - Polynomial.C n
    let g : R_193 := ⟨q.map (Int.castRingHom ℚ), R_193.intPoly_map_mem q⟩
    have hg : g ∈ Q := by
      rw [RingHom.mem_ker]
      have : ((evalInt n g : ℤ) : ℚ) = 0 := by rw [evalInt_apply]; simp [g, q]
      exact_mod_cast this
    intro h
    rw [h, Ideal.mem_bot] at hg
    have h1 : ((evalInt (n + 1) g : ℤ) : ℚ) = 1 := by rw [evalInt_apply]; simp [g, q]
    rw [hg, map_zero] at h1
    norm_num at h1
  exact ⟨⟨M, hM.isPrime⟩, hfM, prufer_notMem_regularLocus_of_lt hpr ⟨M, hM.isPrime⟩ hQ0 hQM⟩

end

section

/-- **`RING_000193 = Int(ℤ)` is not an `h`-local domain (`PROP_000166`, lacks)**: evaluation at `0`
is a surjection `Int(ℤ) ↠ ℤ` whose kernel is a nonzero prime (it contains `X`) lying under the two
distinct maximal ideals pulled back from `(2)` and `(3)` (`not_isHLocal_of_surjective`). -/
@[dart_ring_property]
theorem not_P_166_R_193 : ¬ P_166 R_193 := by
  rintro ⟨hcomm, hdom, hhl⟩
  refine not_isHLocal_of_surjective (S := R_193) (B := ℤ) (evalInt 0) (evalInt_surjective 0)
    (fun hbot => ?_) (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible)
    (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible)
    span_two_ne_span_three hhl
  let X' : R_193 := ⟨Polynomial.X, fun z => ⟨z, by simp⟩⟩
  have hX : X' ∈ RingHom.ker (evalInt 0) := by
    rw [RingHom.mem_ker]
    have h : ((evalInt 0 X' : ℤ) : ℚ) = 0 := by rw [evalInt_apply]; simp [X']
    exact_mod_cast h
  rw [hbot, Ideal.mem_bot] at hX
  exact Polynomial.X_ne_zero (congrArg Subtype.val hX)

end

end DartLean
