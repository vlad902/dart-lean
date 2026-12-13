module

public import DartLean.Slop.Completion.AB5StarJ1
public import DartLean.Slop.Completion.AB5StarScalarDivision
public import DartLean.Slop.Completion.AtomicCompactDomain
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Dimension.CatenaryDimOne
public import DartLean.Slop.Dimension.JacobsonHLocal
public import DartLean.Slop.Dimension.RatliffFlatDescent
public import DartLean.Slop.Excellence.J2LinearlyCompactDomain
public import DartLean.Slop.RingProperties.P_174.Meta
public import DartLean.Slop.Dimension.UniversallyCatenaryValuationHull

@[expose] public section

/-! # Compact methods for universal catenarity

A linearly compact (equivalently AB5*) local domain that is almost maximal is
universally catenary.  Reduction to local and to prime quotients, the
Noetherianity criterion for separated AB5* domains, the valuation residue
criterion in dimension one, the coarsening reduction, and the dimension
transfer and polynomial-division steps of the pullback argument.

The results are used by `T_102107` (commutative catenary dual rings are J-1)
and `T_102109` (Jacobson almost maximal rings are universally catenary).

-/

-- (merged from DartLean/Slop/Completion/CompactCatenaryReduction.lean)

section

/-! # Reductions for universal catenarity of compact rings

A Noetherian local domain with lower-continuous ideals has domain completion: every
ideal of the completion extends its contraction, and faithful flatness recovers
the contraction of a product of extended ideals. This applies the analytically
irreducible case of Ratliff's criterion (Matsumura, *Commutative Ring Theory*,
Theorem 31.6(iv)).

More generally, reduction to prime quotients reduces the lower-continuous case to
finite-dimensional local domains. The Jacobson almost maximal case reduces to
almost maximal local domains of dimension at most one, by Brandal's characterization
(*Almost maximal integral domains and finitely generated modules*, Theorem 2.9).
-/

universe u

namespace DartLean.CompactCatenary

open IsLocalRing

/-- All ideals of the completion extend their contractions. For principal ideals this
descends the absence of zero divisors from the coefficient ring to its completion. -/
theorem isDomain_localCompletion {A : Type u} [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsNoetherianRing A] (hab : IsAB5Star A A) :
    IsDomain (localCompletion A) := by
  let C := localCompletion A
  let f : A →+* C := algebraMap A C
  have hext (I : Ideal C) : (I.comap f).map f = I := AB5Ring.map_comap_adicCompletion hab I
  have : Module.FaithfullyFlat A C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  suffices h : (⊥ : Ideal C).IsPrime from IsDomain.of_bot_isPrime C
  refine ⟨bot_ne_top, fun {a b} hab => ?_⟩
  let I : Ideal C := Ideal.span {a}
  let J : Ideal C := Ideal.span {b}
  have hIJ : I * J = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot]
    exact Ideal.mem_bot.mp hab
  have hbase : I.comap f * J.comap f = ⊥ := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) (I.comap f * J.comap f),
      Ideal.map_mul, hext, hext, hIJ, ← (Ideal.map_bot (f := f)),
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  rcases mul_eq_zero.mp hbase with hI | hJ
  · left
    have := hext I
    rw [show I.comap f = ⊥ from hI, Ideal.map_bot] at this
    exact this ▸ Ideal.mem_span_singleton_self a
  · right
    have := hext J
    rw [show J.comap f = ⊥ from hJ, Ideal.map_bot] at this
    exact this ▸ Ideal.mem_span_singleton_self b

/-- The Noetherian case follows from Ratliff's criterion. -/
theorem uc_of_noetherian {A : Type u} [CommRing A] [IsLocalRing A]
    [IsDomain A] [IsNoetherianRing A] (hab : IsAB5Star A A) :
    IsUniversallyCatenaryRing A := by
  let : IsDomain (localCompletion A) := isDomain_localCompletion hab
  exact RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion A

/-- Catenarity and lower continuity descend to minimal-prime quotients. The quotients are
local, and catenarity bounds their Krull dimensions. -/
theorem uc_of_catenary_of_local_cases {R : Type u} [CommRing R]
    (hloc : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A],
      IsAB5Star A A → (∃ n, MaximalRing.DimLE A n) → IsUniversallyCatenaryRing A)
    (hab : IsAB5Star R R) (hcat : IsCatenaryOrder (PrimeSpectrum R)) :
    IsUniversallyCatenaryRing R := by
  refine isUniversallyCatenaryRing_of_forall_minimalPrimes fun p hp => ?_
  let : p.IsPrime := hp.1.1
  let hab' := AB5Ring.isAB5Star_quotient hab p
  let : IsLocalRing (R ⧸ p) := AB5Ring.isLocalRing_of_isDomain hab'
  exact hloc (R ⧸ p) hab'
    (AB5Ring.exists_dimLE_of_catenary hab' (isCatenaryOrder_quotient p hcat))

/-- The dimension-one local cases suffice for Jacobson almost maximal rings. -/
theorem uc_of_jacobson_of_local_cases {R : Type u} [CommRing R] [IsJacobsonRing R]
    (hloc : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Ring.DimensionLEOne A],
      (∀ J : Ideal A, J ≠ ⊥ → IsLinearlyCompact (A ⧸ J) (A ⧸ J)) →
      IsUniversallyCatenaryRing A)
    (hquot : ∀ J : Ideal R, J ≠ ⊥ → P_171 (R ⧸ J)) :
    IsUniversallyCatenaryRing R := by
  refine isUniversallyCatenaryRing_of_forall_minimalPrimes fun p hp => ?_
  let : p.IsPrime := hp.1.1
  let A := R ⧸ p
  have hq (J : Ideal A) (hJ : J ≠ ⊥) : IsLinearlyCompact (A ⧸ J) (A ⧸ J) := by
    have h := P_174_quotients_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective hquot J hJ
    exact (p170_left_iff_isLinearlyCompact _).mp h.2
  have hhl := isHLocal_of_isLinearlyCompact_quotient hq
  let : Ring.DimensionLEOne A := JacobsonHLocal.dimensionLEOne hhl
  refine isUniversallyCatenaryRing_of_localization_atPrime (R := A) fun m _ => ?_
  let : Ring.DimensionLEOne (Localization.AtPrime m) :=
    Ring.DimensionLEOne.localization _ m.primeCompl_le_nonZeroDivisors
  by_cases hm : m = ⊥
  · subst m
    let K := Localization.AtPrime (⊥ : Ideal A)
    have : IsFractionRing A K := by
      simpa [K, Ideal.primeCompl_bot] using
        (Localization.isLocalization (M := (⊥ : Ideal A).primeCompl))
    let : Field K := IsFractionRing.toField A
    exact isUniversallyCatenaryRing_of_field K
  · let hm' := JacobsonHLocal.isMaximal_of_isPrime hhl ‹m.IsPrime› hm
    exact hloc (Localization.AtPrime m)
      (isLinearlyCompact_localization_quotient hhl hq m hm')

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/Completion/CompactCatenarySeparated.lean)

section

/-! # Noetherianity of higher-dimensional separated AB5* domains

The intersection of the powers of the maximal ideal is divisible by that ideal.
If a nonzero nonmaximal prime fails to contain the intersection, lower continuity
constructs an infinite divisibility chain outside the prime. The powers of a nonzero
element of the prime then give a forbidden descending chain of saturated ideals.
Once the intersection lies in the prime, the determinant of scalar multiplication
on finitely many generators forces the intersection to vanish.

The argument uses the lower-continuity formulation for commutative rings of
Ánh, Herbera and Menini, *Baer duality for commutative rings*, §1.
-/

namespace DartLean.CompactCatenary

open IsLocalRing
open MaximalRing (powInf span_pow_antitone)

variable {A : Type*} [CommRing A] [IsLocalRing A]

private theorem isNoetherianRing_of_separated (hab : IsAB5Star A A)
    (hsep : J2LC.omegaIdeal A = ⊥) : IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  obtain ⟨F, hF, hFJ, hJF⟩ := AB5Ring.exists_fg_le_sup hab J
  have hpow (n : ℕ) : J ≤ F ⊔ maximalIdeal A ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply hJF.trans (sup_le le_sup_left ?_)
      calc
        maximalIdeal A * J ≤ maximalIdeal A * (F ⊔ maximalIdeal A ^ n) :=
          Ideal.mul_mono_right ih
        _ ≤ F ⊔ maximalIdeal A ^ (n + 1) := by
          rw [Ideal.mul_sup, pow_succ']
          exact sup_le_sup_right Ideal.mul_le_right _
  have hanti : Antitone (fun n : ℕ => maximalIdeal A ^ n) :=
    fun _ _ h => Ideal.pow_le_pow_right h
  have hJF' := (le_iInf hpow).trans (AB5Ring.iInf_sup_le hab F _ hanti)
  change J ≤ F ⊔ J2LC.omegaIdeal A at hJF'
  rw [hsep, sup_bot_eq] at hJF'
  exact (le_antisymm hJF' hFJ).symm ▸ hF

/-- The quotient by the intersection of the maximal ideal powers is Noetherian. -/
theorem isNoetherianRing_quotient_omegaIdeal (hab : IsAB5Star A A) :
    IsNoetherianRing (A ⧸ J2LC.omegaIdeal A) := by
  let I := J2LC.omegaIdeal A
  obtain ⟨hloc, hmax⟩ := J2LC.isLocalRing_quotient (J2LC.omegaIdeal_le_maximalIdeal (D := A))
  have hsep : J2LC.omegaIdeal (A ⧸ I) = ⊥ := by
    have hs := J2LC.isHausdorff_quotient_omegaIdeal (D := A)
    rw [← hmax hloc] at hs
    refine le_antisymm (fun x hx => Ideal.mem_bot.mpr (hs.haus x fun n => ?_)) bot_le
    have hm := (Submodule.mem_iInf _).mp hx n
    simpa [SModEq.zero, Ideal.smul_eq_mul] using hm
  exact isNoetherianRing_of_separated (AB5Ring.isAB5Star_quotient hab I) hsep

private theorem omegaIdeal_le_mul (hab : IsAB5Star A A) :
    J2LC.omegaIdeal A ≤ maximalIdeal A * J2LC.omegaIdeal A := by
  let I := J2LC.omegaIdeal A
  let m := maximalIdeal A
  have hN := isNoetherianRing_quotient_omegaIdeal hab
  obtain ⟨F, hF, hFI, hIF⟩ := AB5Ring.exists_fg_le_sup hab I
  let : IsNoetherianRing (A ⧸ m * I) :=
    J2LC.isNoetherianRing_quotient_mul hN J2LC.omegaIdeal_le_maximalIdeal hF hFI hIF
  obtain ⟨hloc', hmax'⟩ := J2LC.isLocalRing_quotient (show m * I ≤ m from Ideal.mul_le_left)
  let q := Ideal.Quotient.mk (m * I)
  have hkrull := Ideal.iInf_pow_eq_bot_of_isLocalRing (R := A ⧸ m * I) (m.map q)
    (by rw [← hmax' hloc']; exact (maximalIdeal.isMaximal _).ne_top)
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q x = 0
  rw [← Ideal.mem_bot, ← hkrull, Submodule.mem_iInf]
  intro n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem q (J2LC.omegaIdeal_le_pow n hx)

private theorem omegaIdeal_le_mul_pow (hab : IsAB5Star A A) (n : ℕ) :
    J2LC.omegaIdeal A ≤ maximalIdeal A ^ n * J2LC.omegaIdeal A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (omegaIdeal_le_mul hab).trans (Ideal.mul_mono_right ih)

omit [IsLocalRing A] in
private theorem exists_maximal_missing {p : Ideal A} {x : A} (hx : x ∉ p) :
    ∃ K : Ideal A, p ≤ K ∧ x ∉ K ∧ ∀ L : Ideal A, K ≤ L → x ∉ L → L = K := by
  have hb (c : Set (Ideal A)) (hc : c ⊆ {J : Ideal A | x ∉ J})
      (hchain : IsChain (· ≤ ·) c) (j : Ideal A) (hj : j ∈ c) :
      ∃ ub ∈ {J : Ideal A | x ∉ J}, ∀ z ∈ c, z ≤ ub := by
    refine ⟨sSup c, ?_, fun _ => le_sSup⟩
    exact fun he => by
      obtain ⟨J, hJ, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨j, hj⟩ hchain.directedOn).mp he
      exact hc hJ hxJ
  obtain ⟨K, hK, hmax⟩ := zorn_le_nonempty₀ {J : Ideal A | x ∉ J} hb p hx
  exact ⟨K, hK, hmax.1, fun L hKL hL => (hmax.2 hL hKL).antisymm hKL⟩

variable [IsDomain A]

private theorem false_of_chain_outside_prime (hab : IsAB5Star A A) {p : Ideal A}
    [p.IsPrime] (hp : p ≠ ⊥) {z ρ : ℕ → A} (hzp : z 0 ∉ p)
    (hz : ∀ n, z n = z (n + 1) * ρ n) (hρ : ∀ n, powInf (ρ n) = ⊥) : False := by
  obtain ⟨y, hyp, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  let B := Localization.Away (z 0)
  let f := algebraMap A B
  have hz0 : z 0 ≠ 0 := fun h => hzp (h ▸ p.zero_mem)
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hz0))
  have hinj : Function.Injective f := IsLocalization.injective _ (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr hz0))
  have hdis : Disjoint (Submonoid.powers (z 0) : Set A) p := by
    rw [Set.disjoint_left]
    rintro a ⟨n, rfl⟩ ha
    exact hzp (‹p.IsPrime›.mem_of_pow_mem n ha)
  have hpB : (p.map f).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B p ‹p.IsPrime› hdis
  have hyB : ¬ IsUnit (f y) := fun hu => hpB.ne_top
    ((p.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hyp) hu)
  have hyB' : f y ≠ 0 := fun h => hy (hinj (h.trans (map_zero f).symm))
  let Q n : Ideal A := (Ideal.span {f y ^ n}).comap f
  refine AB5Ring.false_of_saturated_chain hab hz hρ Q (fun n => ?_) fun n a ha => ?_
  · apply lt_of_le_of_ne (Ideal.comap_mono (span_pow_antitone (f y) (Nat.le_succ n)))
    intro hQ
    have hm : y ^ n ∈ Q n := by
      change f (y ^ n) ∈ Ideal.span {f y ^ n}
      rw [map_pow]
      exact Ideal.subset_span (by simp)
    change Q (n + 1) = Q n at hQ
    rw [← hQ] at hm
    change f (y ^ n) ∈ Ideal.span {f y ^ (n + 1)} at hm
    rw [map_pow] at hm
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
    have hone : 1 = f y * r := by
      apply mul_left_cancel₀ (pow_ne_zero n hyB')
      rw [mul_one, ← mul_assoc, ← pow_succ, ← hr]
    exact hyB (isUnit_iff_exists_inv.mpr ⟨r, hone.symm⟩)
  · change f (z 0 * a) ∈ Ideal.span {f y ^ n} at ha
    rw [map_mul] at ha
    change f a ∈ Ideal.span {f y ^ n}
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit (S := B) (z 0))).mp ha

private theorem omegaIdeal_le_prime (hab : IsAB5Star A A) {p : Ideal A} [p.IsPrime] (hp : p ≠ ⊥)
    (hsep : ∀ x : A, x ≠ 0 → x ∈ maximalIdeal A → powInf x = ⊥) :
    J2LC.omegaIdeal A ≤ p := by
  classical
  by_contra h
  obtain ⟨x, hxI, hxp⟩ := Set.not_subset.mp h
  obtain ⟨K, hpK, hxK, hK⟩ := exists_maximal_missing hxp
  let I := J2LC.omegaIdeal A
  let m := maximalIdeal A
  have step {d : A} (hd : ¬ Ideal.span {d} * I ≤ K) :
      ∃ (r : A), r ∈ m ∧ ¬ Ideal.span {d * r} * I ≤ K := by
    by_contra! hcon
    apply hd
    refine (Ideal.mul_mono_right (omegaIdeal_le_mul hab)).trans ?_
    have hm : (⨆ r : m, Ideal.span {(r : A)}) = m := by
      rw [← Ideal.span_range_eq_iSup, Subtype.range_coe, Ideal.span_eq]
    change Ideal.span {d} * (m * I) ≤ K
    rw [← mul_assoc, ← hm, Ideal.mul_iSup, Ideal.iSup_mul]
    refine iSup_le fun r => ?_
    rw [Ideal.span_singleton_mul_span_singleton]
    exact hcon r r.property
  have h1 : ¬ Ideal.span {(1 : A)} * I ≤ K := by
    simpa using (show ¬ I ≤ K from fun h => hxK (h hxI))
  let D := {d : A // ¬ Ideal.span {d} * I ≤ K}
  choose r hr hnext using fun (d : D) => step d.property
  let e : ℕ → D := Nat.rec ⟨1, h1⟩ (fun _ d => ⟨d.val * r d, hnext d⟩)
  let d (n : ℕ) : A := (e n).val
  have hdstep (n : ℕ) : d (n + 1) = d n * r (e n) := rfl
  have hspan : Antitone (fun n => Ideal.span {d n}) :=
    antitone_nat_of_succ_le fun n => Ideal.span_singleton_le_span_singleton.mpr
      (show d n ∣ d (n + 1) from ⟨r (e n), hdstep n⟩)
  have hmem (n : ℕ) : x ∈ K ⊔ Ideal.span {d n} := by
    by_contra hcon
    have hle := sup_le_iff.mp (hK _ le_sup_left hcon).le
    exact (e n).property (Ideal.mul_le_left.trans hle.2)
  have hx : x ∈ K ⊔ ⨅ n, Ideal.span {d n} :=
    AB5Ring.iInf_sup_le hab K _ hspan ((Submodule.mem_iInf _).mpr hmem)
  obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.mp hx
  have hwK : w ∉ K := fun h => hxK (hkw ▸ K.add_mem hk h)
  have hw0 : w ≠ 0 := fun e => hwK (e ▸ K.zero_mem)
  have hdiv (n : ℕ) : d n ∣ w := Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp hw n)
  choose z hz using hdiv
  have hz0 : z 0 ∉ p := fun h => hwK (hpK (hz 0 ▸ p.mul_mem_left _ h))
  have hchain n : z n = z (n + 1) * r (e n) := by
    have hd0 : d n ≠ 0 := fun h => hw0 (by rw [hz n, h, zero_mul])
    apply mul_left_cancel₀ hd0
    calc
      d n * z n = w := (hz n).symm
      _ = d (n + 1) * z (n + 1) := hz (n + 1)
      _ = d n * (z (n + 1) * r (e n)) := by rw [hdstep]; ring
  have hρ n : powInf (r (e n)) = ⊥ := by
    refine hsep _ (fun h => hw0 ?_) (hr _)
    rw [hz (n + 1), hdstep, h, mul_zero, zero_mul]
  exact false_of_chain_outside_prime hab hp hz0 hchain hρ

omit [IsLocalRing A] in
/-- If multiplication by a scalar sends a nonzero finitely generated ideal into its
multiples by each ideal of a family, a power of the scalar belongs to their intersection. -/
private theorem exists_pow_mem_iInf {F : Ideal A}
    (hF : F.FG) (hF0 : F ≠ ⊥) {c : A}
    (P : ℕ → Ideal A) (hc : ∀ n : ℕ, Ideal.span {c} * F ≤ P n * F) :
    ∃ k : ℕ, c ^ k ∈ ⨅ n, P n := by
  classical
  obtain ⟨d, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hF
  change Ideal.span (Set.range g) = F at hg
  have hg0 : ∃ i : Fin d, g i ≠ 0 := by
    by_contra! h
    apply hF0
    rw [← hg, Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact h i
  obtain ⟨i, hi⟩ := hg0
  refine ⟨d, (Submodule.mem_iInf _).mpr fun n => ?_⟩
  let I := P n
  let q := Ideal.Quotient.mk I
  have hcoef (j : Fin d) : ∃ b : Fin d → A, (∀ l, b l ∈ I) ∧
      ∑ l, b l * g l = c * g j := by
    have hmem : c * g j ∈ I * F :=
      hc n (Ideal.mul_mem_mul (Ideal.subset_span (by simp))
        (hg ▸ Ideal.subset_span (Set.mem_range_self _)))
    rw [← hg, ← Ideal.smul_eq_mul] at hmem
    obtain ⟨b, hb, hbg⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I g _).mp hmem
    refine ⟨b, hb, ?_⟩
    simpa [Finsupp.sum_fintype, smul_eq_mul] using hbg
  choose b hb hbg using hcoef
  let M : Matrix (Fin d) (Fin d) A := fun j l => b j l
  let N := Matrix.diagonal (fun _ : Fin d => c) - M
  have hNg : N.mulVec g = 0 := by
    funext j
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.diagonal_const_mulVec, Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mpr (hbg j).symm
  have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hNg
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
  have hNq : N.map q = Matrix.diagonal (fun _ : Fin d => q c) := by
    ext j l
    change q (Matrix.diagonal (fun _ : Fin d => c) j l - b j l) = _
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hb j l), sub_zero]
    by_cases h : j = l <;> simp [h]
  have he := congrArg q hdet
  rw [q.map_det] at he
  change (N.map q).det = q 0 at he
  rw [hNq, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_zero, ← map_pow] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

/-- A local AB5* domain of dimension at least two with separated principal powers
is Noetherian. -/
theorem isNoetherianRing_of_punctured_separated (hab : IsAB5Star A A) {p : Ideal A}
    [p.IsPrime] (hp : p ≠ ⊥) (hpm : p < maximalIdeal A)
    (hsep : ∀ x : A, x ≠ 0 → x ∈ maximalIdeal A → powInf x = ⊥) :
    IsNoetherianRing A := by
  let I := J2LC.omegaIdeal A
  refine isNoetherianRing_of_separated hab ?_
  by_contra hI
  have hpI := omegaIdeal_le_prime hab hp hsep
  obtain ⟨f, hfm, hfp⟩ := Set.not_subset.mp hpm.not_ge
  have hf0 : f ≠ 0 := fun h => hfp (h ▸ p.zero_mem)
  obtain ⟨n, F, hF, hFI, hle⟩ := AB5Ring.exists_fg_inf_le hab (hsep f hf0 hfm) I
  have hmul : Ideal.span {f ^ n} * I ≤ F := (le_inf Ideal.mul_le_right Ideal.mul_le_left).trans hle
  have hF0 : F ≠ ⊥ := by
    intro e
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hm := hmul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (f ^ n)) hx)
    exact (mul_ne_zero (pow_ne_zero n hf0) hx0) (Ideal.mem_bot.mp (e ▸ hm))
  have hmove (k : ℕ) : Ideal.span {f ^ n} * F ≤ maximalIdeal A ^ k * F := by
    refine (Ideal.mul_mono_right (hFI.trans (omegaIdeal_le_mul_pow hab k))).trans ?_
    rw [mul_left_comm]
    exact Ideal.mul_mono_right hmul
  obtain ⟨d, hd⟩ := exists_pow_mem_iInf hF hF0 (fun k => maximalIdeal A ^ k) hmove
  exact hfp (‹p.IsPrime›.mem_of_pow_mem (n * d) (by rw [pow_mul]; exact hpI hd))


omit [IsLocalRing A] [IsDomain A] in
/-- In a dimension-at-most-one domain, every nonzero Noetherian ideal quotient is Artinian. -/
theorem isArtinianRing_quotient_of_nonzero [Ring.DimensionLEOne A] {J : Ideal A}
    (hJ : J ≠ ⊥) (hN : IsNoetherianRing (A ⧸ J)) : IsArtinianRing (A ⧸ J) := by
  let q := Ideal.Quotient.mk J
  have : Ring.KrullDimLE 0 (A ⧸ J) := (Ring.krullDimLE_zero_iff).mpr fun Q hQ => by
    have hQC := Ideal.comap_isPrime q Q
    have hle : J ≤ Q.comap q := by
      intro x hx
      change Ideal.Quotient.mk J x ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have hne : Q.comap q ≠ ⊥ := fun h => hJ (le_bot_iff.mp (h ▸ hle))
    have hm := Ring.DimensionLEOne.maximalOfPrime hne hQC
    have h := Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective hm
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h
    exact h.resolve_left hQ.ne_top
  exact hN.isArtinianRing_of_krullDimLE_zero

omit [IsLocalRing A] [IsDomain A] in
private theorem exists_le_of_antitone_of_artinian (hab : IsAB5Star A A) (X : ℕ → Ideal A)
    (hX : Antitone X) (hsep : ⨅ n, X n = ⊥) (J : Ideal A)
    (hArt : IsArtinianRing (A ⧸ J)) : ∃ n, X n ≤ J := by
  let q := Ideal.Quotient.mk J
  let Y n := (X n).map q
  have hY (n : ℕ) : (Y n).comap q = J ⊔ X n := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_comm]
  have hi : (⨅ n, Y n) = ⊥ := by
    apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    rw [Ideal.comap_iInf]
    simp only [hY]
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    have hle := AB5Ring.iInf_sup_le hab J X hX
    rw [hsep, sup_bot_eq] at hle
    exact le_antisymm hle (le_iInf fun _ => le_sup_left)
  obtain ⟨Ymin, ⟨n, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range Y) ⟨Y 0, ⟨0, rfl⟩⟩
  have hYn : Y n ≤ ⨅ k, Y k := by
    refine le_iInf fun j => ?_
    have hle : Y (max n j) ≤ Y n := Ideal.map_mono (hX (le_max_left _ _))
    exact ((lt_or_eq_of_le hle).resolve_left (hmin _ ⟨max n j, rfl⟩)).symm.le.trans
      (Ideal.map_mono (hX (le_max_right _ _)))
  refine ⟨n, ?_⟩
  have he := le_bot_iff.mp (hi ▸ hYn)
  have := (Ideal.map_eq_bot_iff_le_ker _).mp he
  rwa [Ideal.mk_ker] at this

omit [IsDomain A] in
/-- A separated descending family in a nonfield local AB5* domain of dimension one
eventually lies in a proper principal ideal. -/
theorem exists_le_principal_of_antitone [Ring.DimensionLEOne A]
    (hab : IsAB5Star A A) (hm : maximalIdeal A ≠ ⊥) (X : ℕ → Ideal A)
    (hX : Antitone X) (hsep : ⨅ n, X n = ⊥) :
    ∃ (n : ℕ) (t : A), t ∈ maximalIdeal A ∧ X n ≤ Ideal.span {t} := by
  let I := J2LC.omegaIdeal A
  by_cases hI : I = ⊥
  · have := isNoetherianRing_of_separated hab hI
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    obtain ⟨n, hn⟩ := exists_le_of_antitone_of_artinian hab X hX hsep (Ideal.span {a})
      (isArtinianRing_quotient_of_nonzero (Ideal.span_singleton_eq_bot.not.mpr ha0) inferInstance)
    exact ⟨n, a, ha, hn⟩
  · have hArt := isArtinianRing_quotient_of_nonzero hI (isNoetherianRing_quotient_omegaIdeal hab)
    obtain ⟨n, hn⟩ := exists_le_of_antitone_of_artinian hab X hX hsep I hArt
    obtain ⟨k, F, hF, hFI, hk⟩ := AtomicCompactDomain.exists_fg_inf_le hab X hX.directed_ge hsep I
    have habI := hab.submodule I
    have hdiv : maximalIdeal A • (⊤ : Submodule A I) = ⊤ := by
      apply (Submodule.map_injective_of_injective (Submodule.subtype_injective I))
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
      exact le_antisymm Ideal.mul_le_right (omegaIdeal_le_mul hab)
    obtain ⟨s, hs⟩ := hF
    have hsI (a : s) : (a : A) ∈ I := hFI (hs ▸ Ideal.subset_span a.property)
    classical
    let sI : Finset I := s.attach.image fun (a : s) => (⟨a.val, hsI a⟩ : I)
    obtain ⟨t, htm, ht⟩ := habI.exists_common_scalar (AB5Ring.finite_maximal hab)
      (maximalIdeal A) (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) hdiv sI
    refine ⟨max n k, t, htm, ?_⟩
    refine (le_inf ((hX (le_max_left _ _)).trans hn) (hX (le_max_right _ _))).trans (hk.trans ?_)
    rw [← hs]
    refine Ideal.span_le.mpr fun a ha => ?_
    have hmem : (⟨a, hsI ⟨a, ha⟩⟩ : I) ∈ sI := Finset.mem_image.mpr
      ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨b, hb⟩ := ht _ hmem
    exact Ideal.mem_span_singleton.mpr ⟨b, (congrArg Subtype.val hb).symm⟩

/-- The nonzero principal conductor has radical equal to the center of the attained chart. -/
theorem radical_powInf_eq_chartPrime (hab : IsAB5Star A A)
    (s : AtomicCompactDomain.deepDenominators A)
    (hatt : AtomicCompactDomain.chartPrime hab s = AtomicCompactDomain.separationPrime hab)
    (hs : (s : A) ∈ maximalIdeal A) :
    (powInf (s : A)).radical = AtomicCompactDomain.chartPrime hab s := by
  let C := powInf (s : A)
  let p := AtomicCompactDomain.chartPrime hab s
  let : p.IsPrime := AtomicCompactDomain.chartPrime_isPrime hab s
  have hs0 := AtomicCompactDomain.deep_nonzero s
  apply le_antisymm
  · suffices hCp : C ≤ p by exact (Ideal.radical_mono hCp).trans_eq ‹p.IsPrime›.radical
    intro x hx
    by_contra hxp
    obtain ⟨n, hn⟩ := (AtomicCompactDomain.not_mem_chartPrime_iff hab s x).mp hxp
    obtain ⟨b, hb⟩ := hn
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (MaximalRing.mem_powInf.mp hx (n + 1))
    have hunit : (1 : A) = (s : A) * (c * b) := by
      apply mul_left_cancel₀ (pow_ne_zero n hs0)
      calc (s : A) ^ n * 1 = (s : A) ^ n := mul_one _
           _ = x * b := hb
           _ = (s : A) ^ n * ((s : A) * (c * b)) := by rw [hc, pow_succ]; ring
    exact (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨c * b, hunit.symm⟩)) hs
  · intro x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ Ideal.zero_mem _
    have hsep : powInf x = ⊥ := (AtomicCompactDomain.mem_separationPrime_iff hab x).mp (hatt ▸ hx)
    obtain ⟨n, F, hF, hFC, hle⟩ := AB5Ring.exists_fg_inf_le hab hsep C
    have hmul : Ideal.span {x ^ n} * C ≤ F :=
      (le_inf Ideal.mul_le_right Ideal.mul_le_left).trans hle
    have hF0 : F ≠ ⊥ := by
      intro e
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
      have hm := hmul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ n)) hy)
      exact (mul_ne_zero (pow_ne_zero n hx0) hy0) (Ideal.mem_bot.mp (e ▸ hm))
    have hC (k : ℕ) : C ≤ Ideal.span {(s : A) ^ k} * C := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Ideal.span_singleton_mul_span_singleton, mul_assoc]
        exact (MaximalRing.powInf_le_mul hs0).trans (Ideal.mul_mono_right ih)
    have hmove (k : ℕ) : Ideal.span {x ^ n} * F ≤ Ideal.span {(s : A) ^ k} * F := by
      refine (Ideal.mul_mono_right (hFC.trans (hC k))).trans ?_
      rw [mul_left_comm]
      exact Ideal.mul_mono_right hmul
    obtain ⟨k, hk⟩ := exists_pow_mem_iInf hF hF0 (fun k => Ideal.span {(s : A) ^ k}) hmove
    exact Ideal.mem_radical_iff.mpr ⟨n * k, by rw [pow_mul]; exact hk⟩

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/Dimension/CompactCatenaryValuation.lean)

section

/-! # A valuation residue criterion for universal catenarity in dimension one

For a prime interval crossing the two primes of a one-dimensional local domain, take
a valuation of the fraction field of the lower prime quotient, centered at the
upper prime. Restrict it to the base fraction field. If the restricted valuation
has algebraic residue field, an algebraically independent family in the upper
fiber lifts to one in the lower fiber. A polynomial relation would acquire a unit
coefficient by valuation division, so its reduction would contradict algebraic
independence. The dimension inequality then gives universal catenarity.

This is the valuation-residue form of the dimension-one criterion of Bouvier,
Dobbs and Fontana, *Universally catenarian integral domains*, Corollary 6.3.
-/

namespace DartLean.CompactCatenary

open IsLocalRing UCPrufer

/-- A valuation of the fraction field centered at a given prime. -/
theorem exists_centered_valuation {D : Type*} [CommRing D] [IsDomain D]
    (p : Ideal D) [p.IsPrime] :
    ∃ (W : ValuationSubring (FractionRing D)) (f : D →+* W),
      W.toSubring.subtype.comp f = algebraMap D (FractionRing D) ∧
        (maximalIdeal W).comap f = p := by
  let k := algebraMap D (FractionRing D)
  let e : D ≃+* k.range := RingEquiv.ofLeftInverse (IsFractionRing.injective D (FractionRing D)).hasLeftInverse.choose_spec
  -- Use the ring equivalence onto the image to form the local subring at the prescribed prime.
  let p' : Ideal k.range := p.map e.toRingHom
  have hp' : p'.IsPrime := Ideal.map_isPrime_of_surjective e.surjective (by
    change RingHom.ker e.toRingHom ≤ p; rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]; exact bot_le)
  let B := LocalSubring.ofPrime k.range p'
  let j : k.range →+* B.toSubring := Subring.inclusion (LocalSubring.le_ofPrime _ _)
  have hc : (maximalIdeal B.toSubring).comap j = p' := by
    let l := LocalSubring.ofPrimeEquiv (A := k.range) (P := p')
    have hj : j = l.toRingHom.comp (algebraMap k.range (Localization.AtPrime p')) := by
      exact RingHom.ext fun x => (l.commutes x).symm
    let : IsLocalHom l.toRingEquiv.toRingHom := ⟨fun x h => by
      simpa using h.map l.symm.toRingEquiv⟩
    rw [hj, ← Ideal.comap_comap,
      show (maximalIdeal B.toSubring).comap l.toRingHom = maximalIdeal (Localization.AtPrime p') from
        IsLocalRing.maximalIdeal_comap l.toRingHom]
    exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p') p'
  obtain ⟨W, hW⟩ := B.exists_le_valuationSubring
  let i : B.toSubring →+* W := Subring.inclusion hW.1
  let : IsLocalHom i := hW.2
  refine ⟨W, i.comp (j.comp e.toRingHom), ?_, ?_⟩
  · ext x
    rfl
  · rw [← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap, ← Ideal.comap_comap, hc]
    exact Ideal.comap_map_of_bijective e.toRingHom e.bijective

/-- A local domain has algebraic valuation residues if this holds for every valuation of
its fraction field centered at the maximal ideal. -/
def HasAlgebraicValuationResidues (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] : Prop :=
  ∀ (V : ValuationSubring (FractionRing R)) (f : R →+* V),
    V.toSubring.subtype.comp f = algebraMap R (FractionRing R) →
    ∀ hf : (maximalIdeal V).comap f = maximalIdeal R,
      let g := Ideal.quotientMap (maximalIdeal V) f hf.ge
      letI : Algebra (R ⧸ maximalIdeal R) (V ⧸ maximalIdeal V) := g.toAlgebra
      Algebra.IsIntegral (R ⧸ maximalIdeal R) (V ⧸ maximalIdeal V)

/-- Restricting a valuation along a field map induces a local map of valuation rings. -/
private theorem isLocalHom_comap {K L : Type*} [Field K] [Field L]
    (W : ValuationSubring L) (f : K →+* L) :
    IsLocalHom ((f.comp (W.comap f).toSubring.subtype).codRestrict W.toSubring (fun x => x.property)) := by
  refine ⟨fun x hx => ?_⟩
  let V := W.comap f
  let j : V →+* W := (f.comp V.toSubring.subtype).codRestrict W.toSubring (fun x => x.property)
  change IsUnit (j x) at hx
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have hx0 : (x : K) ≠ 0 := by
    intro h
    apply hx.ne_zero
    exact Subtype.ext (by change f (x : K) = 0; rw [h, map_zero])
  have hy' : f ((x : K)⁻¹) = (y : L) := by
    have he : f (x : K) * (y : L) = 1 := congrArg Subtype.val hy
    apply mul_left_cancel₀ ((map_ne_zero f).mpr hx0)
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, he]
  have hyV : (x : K)⁻¹ ∈ V := by change f ((x : K)⁻¹) ∈ W; exact hy' ▸ y.property
  exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hyV⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

universe u

variable {R A : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing A] [Algebra R A]

/-- Algebraic valuation residues imply the dimension inequality across the closed fiber. -/
theorem relTrdeg_le_of_algebraicValuationResidues [Algebra.FiniteType R A]
    (hval : HasAlgebraicValuationResidues R)
    {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q)
    (hP0 : P.comap (algebraMap R A) = ⊥)
    (hQm : Q.comap (algebraMap R A) = maximalIdeal R) :
    relTrdeg R Q ≤ relTrdeg R P := by
  classical
  let D := A ⧸ P
  let F := FractionRing D
  let q := Q.map (Ideal.Quotient.mk P)
  let : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ)
  obtain ⟨W, w, hw, hwq⟩ := exists_centered_valuation q
  let θ : A →+* W := w.comp (Ideal.Quotient.mk P)
  have hθQ : (maximalIdeal W).comap θ = Q := by
    rw [← Ideal.comap_comap, hwq]
    exact (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective Q).trans
      (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPQ])
  let π : A →+* F := (algebraMap D F).comp (Ideal.Quotient.mk P)
  have hπ : W.toSubring.subtype.comp θ = π := by
    change W.toSubring.subtype.comp (w.comp (Ideal.Quotient.mk P)) = π
    rw [← RingHom.comp_assoc, hw]
  let ρ := π.comp (algebraMap R A)
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hr' : r ∈ P.comap (algebraMap R A) := Ideal.mem_comap.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective D F (hr.trans (map_zero (algebraMap D F)).symm)))
    rwa [hP0, Ideal.mem_bot] at hr'
  let K := FractionRing R
  let kF : K →+* F := IsFractionRing.lift hρ
  let V := W.comap kF
  let j : V →+* W := (kF.comp V.toSubring.subtype).codRestrict W.toSubring (fun x => x.property)
  let : IsLocalHom j := isLocalHom_comap W kF
  have hkF (r : R) : kF (algebraMap R K r) = (θ (algebraMap R A r) : F) :=
    (IsFractionRing.lift_algebraMap hρ r).trans (congrArg (fun f : A →+* F => f (algebraMap R A r)) hπ).symm
  let fV : R →+* V := (algebraMap R K).codRestrict V.toSubring fun r => by
    change kF (algebraMap R K r) ∈ W
    rw [hkF]
    exact (θ (algebraMap R A r)).property
  have hjf : j.comp fV = θ.comp (algebraMap R A) := RingHom.ext fun r => Subtype.ext (hkF r)
  have hfV : (maximalIdeal V).comap fV = maximalIdeal R := by
    rw [← IsLocalRing.maximalIdeal_comap j, Ideal.comap_comap, hjf, ← Ideal.comap_comap, hθQ, hQm]
  let m := maximalIdeal R
  let η : R ⧸ m →+* V ⧸ maximalIdeal V := Ideal.quotientMap _ fV hfV.ge
  let : Algebra (R ⧸ m) (V ⧸ maximalIdeal V) := η.toAlgebra
  have hInt : Algebra.IsIntegral (R ⧸ m) (V ⧸ maximalIdeal V) := hval V fV rfl hfV
  let C := W ⧸ maximalIdeal W
  let κ : A ⧸ Q →+* C := Ideal.quotientMap _ θ hθQ.ge
  have hκ : Function.Injective κ := Ideal.quotientMap_injective' hθQ.le
  let k := R ⧸ Q.comap (algebraMap R A)
  let kC := κ.comp (algebraMap k (A ⧸ Q))
  let : Algebra k C := kC.toAlgebra
  let κa : (A ⧸ Q) →ₐ[k] C := { κ with commutes' := fun _ => rfl }
  let ρV : V →+* C := (Ideal.Quotient.mk _).comp j
  let τ : V ⧸ maximalIdeal V →+* C :=
    Ideal.quotientMap _ j (IsLocalRing.maximalIdeal_comap j).ge
  let r : R ⧸ m →+* k := (Ideal.quotEquivOfEq hQm.symm).toRingHom
  have hcomm : (algebraMap k C).comp r = τ.comp (algebraMap (R ⧸ m) (V ⧸ maximalIdeal V)) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (θ (algebraMap R A a)) =
      Ideal.Quotient.mk _ (j (fV a))
    exact congrArg (Ideal.Quotient.mk _) (congrArg (fun g : R →+* W => g a) hjf).symm
  have hρVint (v : V) : IsIntegral k (ρV v) :=
    IsIntegral.map_of_comp_eq r τ hcomm (hInt.isIntegral (Ideal.Quotient.mk _ v))
  let S : Subalgebra k C := Algebra.adjoin k (Set.range ρV)
  have : Algebra.IsIntegral k S := by
    refine ⟨fun y => (isIntegral_algHom_iff S.val Subtype.val_injective).mp ?_⟩
    have hle : S ≤ integralClosure k C := Algebra.adjoin_le (by
      rintro _ ⟨v, rfl⟩
      exact hρVint v)
    exact hle y.property
  obtain ⟨z, hind, -⟩ := exists_lift_basis (R := R) Q
  have hind' : AlgebraicIndependent k (κ ∘ Ideal.Quotient.mk Q ∘ z) := hind.map' (f := κa) hκ
  have hindS : AlgebraicIndependent S (κ ∘ Ideal.Quotient.mk Q ∘ z) :=
    hind'.extendScalars_of_isIntegral S
  refine card_le_relTrdeg P ((algebraicIndependent_mk_iff P z).mpr fun G hG m₀ => ?_)
  rw [hP0, Ideal.mem_bot]
  by_contra hm₀
  let a := fun n => fV (G.coeff n)
  obtain ⟨i₀, hi₀, hdvd⟩ :=
    UCHull.exists_dvd_all a G.support ⟨m₀, MvPolynomial.mem_support_iff.mpr hm₀⟩
  choose! c hc using hdvd
  have ha₀ : a i₀ ≠ 0 := by
    intro h
    apply MvPolynomial.mem_support_iff.mp hi₀
    exact IsFractionRing.injective R K (show algebraMap R K (G.coeff i₀) = algebraMap R K 0 by
      rw [map_zero]; exact congrArg Subtype.val h)
  have hc₀ : c i₀ = 1 := (mul_right_eq_self₀.mp (hc i₀ hi₀).symm).resolve_right ha₀
  have hrel : ∑ n ∈ G.support, j (c n) * ∏ i ∈ n.support, θ (z i) ^ n i = 0 := by
    have h0 : θ (MvPolynomial.aeval z G) = 0 := by
      change w (Ideal.Quotient.mk P (MvPolynomial.aeval z G)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
    rw [MvPolynomial.map_aeval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq] at h0
    have h1 : ∀ n ∈ G.support, (θ.comp (algebraMap R A)) (G.coeff n) *
        ∏ i ∈ n.support, θ (z i) ^ n i =
        j (a i₀) * (j (c n) * ∏ i ∈ n.support, θ (z i) ^ n i) := by
      intro n hn
      rw [← hjf, RingHom.comp_apply, ← mul_assoc, ← map_mul, ← hc n hn]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left fun h => ha₀ (by
      apply Subtype.ext
      apply kF.injective
      change kF (a i₀ : K) = kF 0
      rw [map_zero]
      exact congrArg Subtype.val h)
  let H : MvPolynomial (Fin (relTrdeg R Q)) S := ∑ n ∈ G.support,
    MvPolynomial.monomial n ⟨ρV (c n), Algebra.subset_adjoin ⟨c n, rfl⟩⟩
  have hH : MvPolynomial.aeval (κ ∘ Ideal.Quotient.mk Q ∘ z) H = 0 := by
    have hx : ∀ i, (κ ∘ Ideal.Quotient.mk Q ∘ z) i = Ideal.Quotient.mk _ (θ (z i)) :=
      fun i => Ideal.quotientMap_mk
    have := congrArg (Ideal.Quotient.mk (maximalIdeal W)) hrel
    rw [map_zero, map_sum] at this
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
    simp only [hx, map_pow]
    rfl
  have hH0 : H = 0 := (injective_iff_map_eq_zero _).mp hindS H hH
  have hcoef : H.coeff i₀ = 1 := by
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hi₀,
      ↓reduceIte, hc₀]
    exact Subtype.ext (by simp [ρV])
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal W).ne_top
  exact one_ne_zero (hcoef.symm.trans (by simp [hH0]))

/-- A local domain with at most two primes and algebraic valuation residues is universally
catenary. -/
theorem uc_of_algebraicValuationResidues (hval : HasAlgebraicValuationResidues R)
    (hp : ∀ p : Ideal R, p.IsPrime → p = ⊥ ∨ p = maximalIdeal R) :
    IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  exact UCHull.isCatenaryOrder_of_two_primes (maximalIdeal R) hp
    fun _ _ _ _ hPQ hP hQ => relTrdeg_le_of_algebraicValuationResidues hval hPQ hP hQ

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/Coarsening.lean)

section

/-! # Reduction to rank-one valuation residues

Every nonzero prime of a valuation overring of a one-dimensional local domain
contracts to the maximal ideal. Localizing the valuation ring at its least
nonzero prime therefore gives a rank-one valuation with the same center.
If the residue field of this coarsening is algebraic over the base residue
field, a minimal-polynomial argument forces the original valuation to equal
its coarsening. This is the coarsening argument for the dimension-one
criterion in Bouvier, Dobbs and Fontana, Corollary 6.3.
-/

namespace DartLean.CompactCatenary

open IsLocalRing

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
variable {V : ValuationSubring (FractionRing R)}

/-- With compatible embeddings centered at the maximal ideal, algebraicity of the
coarser residue field forces equality of the two valuation subrings. -/
theorem eq_of_le_of_coarser_residue_integral
    {W : ValuationSubring (FractionRing R)} (hle : V ≤ W) (f : R →+* V)
    (hf : (maximalIdeal V).comap f = maximalIdeal R)
    (hg : (maximalIdeal W).comap ((V.inclusion W hle).comp f) = maximalIdeal R)
    (hint : letI : Algebra (R ⧸ maximalIdeal R) (W ⧸ maximalIdeal W) :=
      (Ideal.quotientMap _ ((V.inclusion W hle).comp f) hg.ge).toAlgebra
      Algebra.IsIntegral (R ⧸ maximalIdeal R) (W ⧸ maximalIdeal W)) : V = W := by
  let k := ResidueField R
  let i := V.inclusion W hle
  let g := i.comp f
  let j : k →+* ResidueField W := Ideal.quotientMap _ g hg.ge
  let : Algebra k (ResidueField W) := j.toAlgebra
  apply le_antisymm hle
  intro x hxW
  by_contra hxV
  have hxinv := (V.mem_or_inv_mem x).resolve_left hxV
  let y : V := ⟨x⁻¹, hxinv⟩
  have hy : y ∈ maximalIdeal V := by
    refine (mem_maximalIdeal y).mpr fun hunit => hxV ?_
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hunit
    have hz' : (z : FractionRing R) = x := by
      have := congrArg Subtype.val hz
      change x⁻¹ * (z : FractionRing R) = 1 at this
      exact eq_inv_of_mul_eq_one_right this |>.trans (inv_inv x)
    exact hz' ▸ z.property
  have hiy : IsUnit (i y) := by
    have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
    refine isUnit_iff_exists_inv.mpr ⟨⟨x, hxW⟩, Subtype.ext ?_⟩
    exact inv_mul_cancel₀ hx0
  let z : ResidueField W := residue W (i y)
  have hz0 : z ≠ 0 := hiy.map (residue W) |>.ne_zero
  have hzi : IsIntegral k z := hint.isIntegral z
  let p := minpoly k z
  have hp0 : p.coeff 0 ≠ 0 := by
    change (minpoly k z).coeff 0 ≠ 0
    exact minpoly.coeff_zero_ne_zero (A := k) hzi hz0
  obtain ⟨P, hP⟩ := Polynomial.map_surjective (residue R) residue_surjective p
  let t : V := Polynomial.eval₂ f y P
  have htW : i t ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff]
    change residue W (i (Polynomial.eval₂ f y P)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    have hh : (residue W).comp (i.comp f) = j.comp (residue R) := rfl
    rw [hh, ← Polynomial.eval₂_map, hP]
    change Polynomial.aeval z p = 0
    exact minpoly.aeval k z
  have htV : t ∈ maximalIdeal V :=
    (V.idealOfLE_le_of_le V W le_rfl hle hle) (show t ∈ V.idealOfLE W hle from htW)
  let jV : k →+* ResidueField V := Ideal.quotientMap _ f hf.ge
  have he : residue V t = jV (p.coeff 0) := by
    change residue V (Polynomial.eval₂ f y P) = jV (p.coeff 0)
    rw [Polynomial.hom_eval₂, (residue_eq_zero_iff y).mpr hy, Polynomial.eval₂_at_zero]
    have hcoeff := congrArg (fun q : Polynomial k => q.coeff 0) hP
    rw [Polynomial.coeff_map] at hcoeff
    exact congrArg jV hcoeff
  exact hp0 (jV.injective (he.symm.trans (((residue_eq_zero_iff t).mpr htV).trans jV.map_zero.symm)))

private theorem radical_isPrime_of_valuationRing {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    (I : Ideal A) (hI : I ≠ ⊤) : I.radical.IsPrime := by
  refine ⟨fun h => hI ((Ideal.radical_eq_top).mp h), ?_⟩
  intro x y hxy
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hxy
  rcases ValuationRing.dvd_total x y with h | h
  · right
    refine Ideal.mem_radical_iff.mpr ⟨2 * n, ?_⟩
    rw [pow_mul, pow_two]
    exact I.mem_of_dvd (pow_dvd_pow_of_dvd (mul_dvd_mul h dvd_rfl) n) hn
  · left
    refine Ideal.mem_radical_iff.mpr ⟨2 * n, ?_⟩
    rw [pow_mul, pow_two]
    exact I.mem_of_dvd (pow_dvd_pow_of_dvd (mul_dvd_mul dvd_rfl h) n) hn

variable [Ring.DimensionLEOne R]

private theorem comap_eq_maximalIdeal_of_nonzero_prime (f : R →+* V)
    (hcompat : V.toSubring.subtype.comp f = algebraMap R (FractionRing R))
    (Q : Ideal V) [Q.IsPrime] (hQ : Q ≠ ⊥) : Q.comap f = maximalIdeal R := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors R) (v : FractionRing R)
  have he (r : R) : (f r : FractionRing R) = algebraMap R (FractionRing R) r :=
    congrArg (fun g : R →+* FractionRing R => g r) hcompat
  have ha : f a = v * f d := by
    apply Subtype.ext
    change (f a : FractionRing R) = (v : FractionRing R) * (f d : FractionRing R)
    rw [he a, he d, ← hd]
  have hne : a ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at ha
    exact ha.elim hv0 (fun h => nonZeroDivisors.ne_zero d.property
      (IsFractionRing.injective R (FractionRing R) ((he _).symm.trans (by simp [h]))))
  have hmem : a ∈ Q.comap f := by
    change f a ∈ Q
    rw [ha]
    exact Q.mul_mem_right _ hv
  have hcomap : Q.comap f ≠ ⊥ := fun h => hne (Ideal.mem_bot.mp (h ▸ hmem))
  exact IsLocalRing.eq_maximalIdeal
    (Ring.DimensionLEOne.maximalOfPrime hcomap (Ideal.comap_isPrime f Q))

private theorem exists_coarsening_with_two_primes (f : R →+* V)
    (hcompat : V.toSubring.subtype.comp f = algebraMap R (FractionRing R))
    (hf : (maximalIdeal V).comap f = maximalIdeal R) {a : R}
    (ha : a ∈ maximalIdeal R) (ha0 : a ≠ 0) :
    ∃ (W : ValuationSubring (FractionRing R)) (h : V ≤ W),
      (maximalIdeal W).comap ((V.inclusion W h).comp f) = maximalIdeal R ∧
      ∀ Q : Ideal W, Q.IsPrime → Q = ⊥ ∨ Q = maximalIdeal W := by
  let I : Ideal V := Ideal.span {f a}
  have hfa : f a ∈ maximalIdeal V := show a ∈ (maximalIdeal V).comap f from hf.symm ▸ ha
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal V).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hfa)
  let P := I.radical
  let : P.IsPrime := radical_isPrime_of_valuationRing I hI
  have hP0 : P ≠ ⊥ := by
    intro h
    have hfa0 : f a = 0 := Ideal.mem_bot.mp (h ▸ Ideal.le_radical (Ideal.subset_span (by simp)))
    apply ha0 (IsFractionRing.injective R (FractionRing R) ?_)
    have he := congrArg (fun g : R →+* FractionRing R => g a) hcompat
    simpa [RingHom.comp_apply, hfa0] using he.symm
  let W := V.ofPrime P
  let h := V.le_ofPrime P
  refine ⟨W, h, ?_, ?_⟩
  · rw [← Ideal.comap_comap, show (maximalIdeal W).comap (V.inclusion W h) = P from
      V.idealOfLE_ofPrime P]
    exact comap_eq_maximalIdeal_of_nonzero_prime f hcompat P hP0
  · intro Q hQ
    let e := IsLocalization.AtPrime.orderIsoOfPrime W P
    let Q' : Ideal V := Q.comap (algebraMap V W)
    have hle : Q' ≤ P := (e ⟨Q, hQ⟩).property.2
    have hprime : Q'.IsPrime := hQ.comap (algebraMap V W)
    have hcomapMax : (maximalIdeal W).comap (algebraMap V W) = P := V.idealOfLE_ofPrime P
    by_cases hne : Q' = ⊥
    · left
      apply congrArg Subtype.val
        (e.injective (show e ⟨Q, hQ⟩ = e ⟨⊥, Ideal.isPrime_bot⟩ from Subtype.ext ?_))
      change Q' = (⊥ : Ideal W).comap (algebraMap V W)
      rw [Ideal.comap_bot_of_injective _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)]
      exact hne
    · right
      have haQ : a ∈ Q'.comap f := (comap_eq_maximalIdeal_of_nonzero_prime f hcompat Q' hne).symm ▸ ha
      have hPQ' : P ≤ Q' := hprime.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haQ)
      apply congrArg Subtype.val
        (e.injective (show e ⟨Q, hQ⟩ = e ⟨maximalIdeal W, inferInstance⟩ from Subtype.ext ?_))
      change Q' = (maximalIdeal W).comap (algebraMap V W)
      rw [hcomapMax]
      exact hle.antisymm hPQ'

omit [IsLocalRing R] [Ring.DimensionLEOne R] in
private theorem mulArchimedean_of_two_primes
    (W : ValuationSubring (FractionRing R))
    (hprime : ∀ Q : Ideal W, Q.IsPrime → Q = ⊥ ∨ Q = maximalIdeal W) :
    MulArchimedean W.ValueGroup := by
  constructor
  intro x y hy
  by_cases hx : x ≤ 1
  · exact ⟨0, by rwa [pow_zero]⟩
  have hx' : 1 < x := lt_of_not_ge hx
  obtain ⟨a, ha⟩ := W.valuation_surjective x⁻¹
  obtain ⟨b, hb⟩ := W.valuation_surjective y⁻¹
  have hav : W.valuation a < 1 := ha.symm ▸ inv_lt_one_of_one_lt₀ hx'
  have hbv : W.valuation b < 1 := hb.symm ▸ inv_lt_one_of_one_lt₀ hy
  let a' : W := ⟨a, W.mem_of_valuation_le_one a hav.le⟩
  let b' : W := ⟨b, W.mem_of_valuation_le_one b hbv.le⟩
  let I : Ideal W := Ideal.span {a'}
  have ha0 : a' ≠ 0 := by
    intro h
    change W.valuation (a' : FractionRing R) = _ at ha
    rw [h, ZeroMemClass.coe_zero, map_zero] at ha
    exact (inv_ne_zero (ne_of_gt (zero_lt_one.trans hx'))) ha.symm
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal W).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr ((W.valuation_lt_one_iff a').mpr hav))
  have hr : I.radical = maximalIdeal W := (hprime _ (radical_isPrime_of_valuationRing I hI)).resolve_left
    (fun h => ha0 (Ideal.mem_bot.mp (h ▸ Ideal.le_radical (Ideal.subset_span (by simp)))))
  have hb' : b' ∈ I.radical := hr.symm ▸ (W.valuation_lt_one_iff b').mpr hbv
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb'
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
  have hval : W.valuation b ^ n ≤ W.valuation a := by
    have hz' : (z : FractionRing R) * a = b ^ n := congrArg Subtype.val hz
    rw [← map_pow, ← hz', map_mul]
    exact mul_le_of_le_one_left' (W.valuation_le_one z)
  rw [ha, hb, inv_pow] at hval
  exact ⟨n, (inv_le_inv₀ (pow_pos (zero_lt_one.trans hy) _) (zero_lt_one.trans hx')).mp hval⟩

/-- It suffices to check algebraic residues for centered valuations with an
Archimedean value group in dimension one. -/
theorem algebraicValuationResidues_of_archimedean (hm : maximalIdeal R ≠ ⊥)
    (hres : ∀ (V : ValuationSubring (FractionRing R)) (f : R →+* V),
      V.toSubring.subtype.comp f = algebraMap R (FractionRing R) →
      MulArchimedean V.ValueGroup →
      ∀ hf : (maximalIdeal V).comap f = maximalIdeal R,
        let g := Ideal.quotientMap (maximalIdeal V) f hf.ge
        letI : Algebra (R ⧸ maximalIdeal R) (V ⧸ maximalIdeal V) := g.toAlgebra
        Algebra.IsIntegral (R ⧸ maximalIdeal R) (V ⧸ maximalIdeal V)) :
    HasAlgebraicValuationResidues R := by
  intro V f hcompat hf
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨W, hle, hg, hwprime⟩ := exists_coarsening_with_two_primes f hcompat hf ha ha0
  let g := (V.inclusion W hle).comp f
  have hgcompat : W.toSubring.subtype.comp g = algebraMap R (FractionRing R) := hcompat
  have hW := mulArchimedean_of_two_primes W hwprime
  have hint := hres W g hgcompat hW hg
  have he := eq_of_le_of_coarser_residue_integral hle f hf hg hint
  exact hres V f hcompat (he.symm ▸ hW) hf

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/Completion/CompactCatenaryInduction.lean)

section

/-! # Dimension reduction for universal catenarity of lower-continuous domains

In finite dimension the separation prime is the maximal-ideal contraction of a
single principal chart. If it is proper and nonzero, both its quotient and the
chart have smaller dimension and remain lower continuous. When all nonzero
nonunits have separated principal powers, dimension at least two implies
Noetherianity and the analytic irreducibility criterion applies.

The remaining geometric transfer in the nontrivial chart case is the pullback
argument of Jarboui and Jerbi, *Pullbacks and universal catenarity*,
Corollary 2.6, for the spectrum-preserving enlargement defined by the common
conductor.
-/

namespace DartLean.CompactCatenary

open IsLocalRing AtomicCompactDomain
open MaximalRing (DimLE powInf mem_powInf)

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

omit [IsLocalRing R] in
/-- In finite dimension some principal chart attains the separation prime. -/
theorem exists_attained_separationPrime (hab : IsAB5Star R R) {n : ℕ} (h : DimLE R n) :
    ∃ s : deepDenominators R, chartPrime hab s = separationPrime hab := by
  classical
  let p (s : deepDenominators R) : PrimeSpectrum R := ⟨chartPrime hab s, chartPrime_isPrime hab s⟩
  have hfin (s : deepDenominators R) : Order.height (p s) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (Order.height_le fun t _ => by exact_mod_cast h t)
  let N (s : deepDenominators R) := (Order.height (p s)).toNat
  have hex : ∃ k, ∃ s, N s = k := ⟨N 1, 1, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, le_antisymm (le_iInf fun t => ?_) (iInf_le _ s)⟩
  obtain ⟨k, hks, hkt⟩ := chartPrime_directed hab s t
  refine (show chartPrime hab s ≤ chartPrime hab k from ?_).trans hkt
  by_contra hn
  have hlt : p k < p s := lt_of_le_not_ge hks hn
  have hstep := Order.height_add_one_le hlt
  have hk : N k + 1 ≤ N s := by
    have := ENat.toNat_le_toNat hstep (hfin s)
    rwa [ENat.toNat_add (hfin k) (by simp)] at this
  exact (not_lt_of_ge (Nat.find_min' hex ⟨k, rfl⟩)) (hs ▸ Nat.lt_of_succ_le hk)

/-- If a deep nonunit exists, an attained chart has nonzero proper center and can be
chosen with a nonunit denominator. -/
theorem exists_nontrivial_separationChart (hab : IsAB5Star R R) {n : ℕ} (h : DimLE R n)
    (t : deepDenominators R) (ht : (t : R) ∈ maximalIdeal R) :
    ∃ s : deepDenominators R, chartPrime hab s = separationPrime hab ∧
      (s : R) ∈ maximalIdeal R ∧ chartPrime hab s ≠ ⊥ := by
  obtain ⟨s, hs⟩ := exists_attained_separationPrime hab h
  have htP : (t : R) ∉ chartPrime hab s := by
    rw [hs, mem_separationPrime_iff hab]
    exact t.property
  obtain ⟨k, hk⟩ := (not_mem_chartPrime_iff hab s t).mp htP
  have hsm : (s : R) ∈ maximalIdeal R :=
    (maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem k (Ideal.span_singleton_le_iff_mem _ |>.mpr ht
      (Ideal.mem_span_singleton.mpr hk))
  refine ⟨s, hs, hsm, fun hz => ?_⟩
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
  obtain ⟨j, hj⟩ := (not_mem_chartPrime_iff hab s d).mp (by rwa [hz, Ideal.mem_bot])
  obtain ⟨b, hb⟩ := hj
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (mem_powInf.mp hd (j + 1))
  have hone : (1 : R) = (s : R) * (c * b) := by
    apply mul_left_cancel₀ (pow_ne_zero j (deep_nonzero s))
    calc (s : R) ^ j * 1 = (s : R) ^ j := mul_one _
         _ = d * b := hb
         _ = (s : R) ^ j * ((s : R) * (c * b)) := by rw [hc, pow_succ]; ring
  exact (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨c * b, hone.symm⟩)) hsm

omit [IsLocalRing R] in
private theorem dimLE_quotient_nonzero {p : Ideal R} (hp : p ≠ ⊥) {n : ℕ}
    (h : DimLE R (n + 1)) : DimLE (R ⧸ p) n := by
  intro t
  let π := Ideal.Quotient.mk p
  let j := PrimeSpectrum.comap π
  have hj : StrictMono j := Monotone.strictMono_of_injective
    (fun _ _ hle => Ideal.comap_mono (f := π) hle)
    (PrimeSpectrum.comap_injective_of_surjective π Ideal.Quotient.mk_surjective)
  let s := t.map j hj
  have hs : (⊥ : PrimeSpectrum R) < s.head := bot_lt_iff_ne_bot.mpr fun e => by
    have hle : p ≤ s.head.asIdeal := by
      intro x hx
      change π x ∈ t.head.asIdeal
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx ▸ t.head.asIdeal.zero_mem
    rw [e] at hle
    exact hp (le_bot_iff.mp hle)
  have hb := h (s.cons ⊥ hs)
  simp only [RelSeries.cons_length, s, LTSeries.map_length] at hb
  omega

/-- It suffices to prove the dimension-one base case and the transfer from a
nontrivial separation chart and its residue coefficient ring. -/
theorem uc_of_finiteDim_of_separation_transfer
    (hsmall : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A]
      [Ring.DimensionLEOne A], IsAB5Star A A → IsUniversallyCatenaryRing A)
    (htransfer : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A]
      (hab : IsAB5Star A A) (s : deepDenominators A),
      chartPrime hab s = separationPrime hab → (s : A) ∈ maximalIdeal A →
      IsUniversallyCatenaryRing (Localization.Away (s : A)) →
      IsUniversallyCatenaryRing (A ⧸ chartPrime hab s) → IsUniversallyCatenaryRing A)
    (hab : IsAB5Star R R) (hdim : ∃ n, DimLE R n) : IsUniversallyCatenaryRing R := by
  obtain ⟨n, hn⟩ := hdim
  revert R
  induction n with
  | zero =>
    intro R _ _ _ hab hn
    have : Ring.DimensionLEOne R := ⟨fun {p} hp hp' => False.elim (by
      let q : PrimeSpectrum R := ⟨p, hp'⟩
      have hq : (⊥ : PrimeSpectrum R) < q := bot_lt_iff_ne_bot.mpr (fun e => hp (congrArg PrimeSpectrum.asIdeal e))
      have hh := hn ((RelSeries.singleton _ (⊥ : PrimeSpectrum R)).snoc q hq)
      change 1 ≤ 0 at hh
      omega)⟩
    exact hsmall R hab
  | succ n ih =>
    intro R _ _ _ hab hn
    by_cases hdim1 : Ring.DimensionLEOne R
    · exact hsmall R hab
    · by_cases hsep : ∀ x : R, x ≠ 0 → x ∈ maximalIdeal R → powInf x = ⊥
      · have hex : ∃ p : Ideal R, p.IsPrime ∧ p ≠ ⊥ ∧ p < maximalIdeal R := by
          by_contra! hcon
          apply hdim1
          refine ⟨fun {p} hp hp' => ?_⟩
          have hle := le_maximalIdeal hp'.ne_top
          have hpM : p = maximalIdeal R := (lt_or_eq_of_le hle).resolve_left (hcon p hp' hp)
          exact hpM ▸ maximalIdeal.isMaximal R
        obtain ⟨p, hp, hp0, hpM⟩ := hex
        let : IsNoetherianRing R := isNoetherianRing_of_punctured_separated hab hp0 hpM hsep
        exact uc_of_noetherian hab
      · push Not at hsep
        obtain ⟨t, -, htm, ht⟩ := hsep
        obtain ⟨s, hs, hsm, hsp⟩ := exists_nontrivial_separationChart hab hn ⟨t, ht⟩ htm
        let : (chartPrime hab s).IsPrime := chartPrime_isPrime hab s
        obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
        have hAb := AB5Ring.isAB5Star_away hab hd0 (deep_nonzero s) hd
        let : IsDomain (Localization.Away (s : R)) := Localization.Away.isDomain (deep_nonzero s)
        let : IsLocalRing (Localization.Away (s : R)) := chart_isLocalRing hab s
        have hqb := AB5Ring.isAB5Star_quotient hab (chartPrime hab s)
        let : IsLocalRing (R ⧸ chartPrime hab s) := AB5Ring.isLocalRing_of_isDomain hqb
        exact htransfer R hab s hs hsm (ih hAb (MaximalRing.dimLE_away hsm hn))
          (ih hqb (dimLE_quotient_nonzero hsp hn))

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/Completion/CompactCatenaryPullback.lean)

section

/-! # Catenarity along an attained separation chart

For an attained chart, the polynomial extension of the conductor is unchanged by
division by the chart denominator. Adding it to a prime in the localization open
therefore gives an ideal saturated with respect to the denominator. This keeps
the first prime in the closed part of a crossing interval inside the open part.
The catenary grades of the two parts agree there after shifting by the grade of
the extended chart prime.

The interval argument is related to Jarboui and Jerbi, *Pullbacks and universal
catenarity*, Corollary 2.6. -/

namespace DartLean.CompactCatenary

open AtomicCompactDomain IsLocalRing MvPolynomial

universe u

section Order

variable {α : Type*} [PartialOrder α]

private noncomputable def satLength (h : IsCatenaryOrder α) (a b : α) (hab : a ≤ b) : ℕ :=
  (h.1 a b hab).choose.length

private theorem satLength_eq (h : IsCatenaryOrder α) {a b : α} (hab : a ≤ b)
    {t : LTSeries α} (ht : IsSaturatedChain a b t) : satLength h a b hab = t.length :=
  h.2 a b _ t (h.1 a b hab).choose_spec ht

private theorem satLength_add (h : IsCatenaryOrder α) {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    satLength h a c (hab.trans hbc) = satLength h a b hab + satLength h b c hbc := by
  obtain ⟨s, hs⟩ := h.1 a b hab
  obtain ⟨t, ht⟩ := h.1 b c hbc
  rw [satLength_eq h hab hs, satLength_eq h hbc ht]
  exact satLength_eq h (hab.trans hbc) (hs.smash ht (hs.2.1.trans ht.1.symm))

private theorem satLength_pos (h : IsCatenaryOrder α) {a b : α} (hab : a < b) :
    0 < satLength h a b hab.le := by
  obtain ⟨s, hs⟩ := h.1 a b hab.le
  rw [satLength_eq h hab.le hs]
  exact Nat.pos_of_ne_zero fun he => hab.ne (hs.eq_of_length_eq_zero he)

private theorem satLength_covBy (h : IsCatenaryOrder α) {a b : α} (hab : a ⋖ b) :
    satLength h a b hab.le = 1 := by
  exact satLength_eq h hab.le
    (RatliffUC.isSaturatedChain_snoc (s := RelSeries.singleton _ a) ⟨rfl, rfl, fun i => i.elim0⟩ hab)

private theorem catenary_of_open_closed [OrderBot α] (D : Set α) (hD : IsLowerSet D)
    {m : α} (hm : m ∈ D) (hL : IsCatenaryOrder D) (hU : IsCatenaryOrder (Set.Ici m))
    (hcover : ∀ x : α, x ∈ D ∨ m ≤ x)
    (hboundary : ∀ ⦃x y : α⦄, ¬ m ≤ x → m ≤ y → x ≤ y →
      ∃ z, x ≤ z ∧ z ≤ y ∧ m ≤ z ∧ z ∈ D ∧ (x ⋖ y → z = y)) :
    IsCatenaryOrder α := by
  classical
  let d (x : α) (hx : x ∈ D) : D := ⟨x, hx⟩
  let u (x : α) (hx : m ≤ x) : Set.Ici m := ⟨x, hx⟩
  let lo (x : α) (hx : x ∈ D) := satLength hL (d ⊥ (hD bot_le hm)) (d x hx) (show ⊥ ≤ x from bot_le)
  let hi (x : α) (hx : m ≤ x) := lo m hm + satLength hU (u m le_rfl) (u x hx) hx
  have hagree {x : α} (hx : x ∈ D) (hxm : m ≤ x) : lo x hx = hi x hxm := by
    obtain ⟨t, ht⟩ := hU.1 (u m le_rfl) (u x hxm) hxm
    have htD (i) : (t i).val ∈ D := by
      apply hD _ hx
      change t i ≤ u x hxm
      rw [← ht.2.1]
      exact t.monotone (Fin.le_last i)
    let t' : LTSeries D := ⟨t.length, fun i => d (t i).val (htD i), fun i => t.step i⟩
    have ht' : IsSaturatedChain (d m hm) (d x hx) t' := by
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, fun i => (covBy_coe_iff hD.ordConnected).mp ?_⟩
      · exact congrArg (fun z : Set.Ici m => z.val) ht.1
      · exact congrArg (fun z : Set.Ici m => z.val) ht.2.1
      · exact (covBy_coe_iff (IsUpperSet.Ici (a := m)).ordConnected).mpr (ht.2.2 i)
    change satLength hL _ (d x hx) _ = satLength hL _ (d m hm) _ + satLength hU _ _ _
    rw [satLength_add hL (show d ⊥ (hD bot_le hm) ≤ d m hm from bot_le) (show d m hm ≤ d x hx from hxm),
      satLength_eq hL _ ht', satLength_eq hU _ ht]
  let grade (x : α) := if hx : m ≤ x then hi x hx else lo x ((hcover x).resolve_right hx)
  have gradeLo {x : α} (hx : x ∈ D) : grade x = lo x hx := by
    dsimp [grade]
    split
    · exact (hagree hx ‹_›).symm
    · rfl
  have gradeHi {x : α} (hx : m ≤ x) : grade x = hi x hx := dite_eq_left hx
  have loStep {x y : α} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≤ y) :
      lo y hy = lo x hx + satLength hL (d x hx) (d y hy) hxy :=
    satLength_add hL (show d ⊥ (hD bot_le hm) ≤ d x hx from bot_le) hxy
  have hiStep {x y : α} (hx : m ≤ x) (hy : m ≤ y) (hxy : x ≤ y) :
      hi y hy = hi x hx + satLength hU (u x hx) (u y hy) hxy := by
    change lo m hm + satLength hU _ (u y hy) _ = _
    rw [satLength_add hU (show u m le_rfl ≤ u x hx from hx) (show u x hx ≤ u y hy from hxy)]
    exact (Nat.add_assoc ..).symm
  have loCov {x y : α} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ⋖ y) :
      grade y = grade x + 1 := by
    rw [gradeLo hy, gradeLo hx, loStep hx hy hxy.le]
    rw [satLength_covBy hL ((covBy_coe_iff hD.ordConnected).mp hxy :
      d x hx ⋖ d y hy)]
  refine isCatenaryOrder_of_grade grade (fun x y hxy => ?_) (fun x y hxy => ?_)
  · by_cases hy : m ≤ y
    · by_cases hx : m ≤ x
      · rw [gradeHi hy, gradeHi hx, hiStep hx hy hxy.le]
        have := satLength_pos hU (show u x hx < u y hy from hxy)
        omega
      · obtain ⟨z, hxz, hzy, hmz, hz, _⟩ := hboundary hx hy hxy.le
        have hxD := hD hxz hz
        have hxz' : x < z := lt_of_le_of_ne hxz (fun he => hx (he ▸ hmz))
        rw [gradeHi hy, gradeLo hxD, hiStep hmz hy hzy, ← hagree hz hmz, loStep hxD hz hxz]
        have := satLength_pos hL (show d x hxD < d z hz from hxz')
        omega
    · have hyD := (hcover y).resolve_right hy
      have hxD := hD hxy.le hyD
      rw [gradeLo hyD, gradeLo hxD, loStep hxD hyD hxy.le]
      have := satLength_pos hL (show d x hxD < d y hyD from hxy)
      omega
  · by_cases hy : m ≤ y
    · by_cases hx : m ≤ x
      · rw [gradeHi hy, gradeHi hx, hiStep hx hy hxy.le]
        rw [satLength_covBy hU ((covBy_coe_iff (IsUpperSet.Ici (a := m)).ordConnected).mp hxy :
          u x hx ⋖ u y hy)]
      · obtain ⟨z, hxz, _, _, hz, he⟩ := hboundary hx hy hxy.le
        obtain rfl := he hxy
        exact loCov (hD hxz hz) hz hxy
    · have hyD := (hcover y).resolve_right hy
      exact loCov (hD hxy.le hyD) hyD hxy

end Order

section Ring

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]

private theorem isCatenaryOrder_of_conductor {x : R} [IsLocalization.Away x S]
    {J I : Ideal R} [I.IsPrime] (hxI : x ∉ I)
    (hspan : J ≤ Ideal.span {x}) (hdiv : J ≤ Ideal.span {x} * J) (hJI : J ≤ I)
    (hrad : ∀ p : Ideal R, p.IsPrime → J ≤ p → I ≤ p)
    (hL : IsCatenaryOrder (PrimeSpectrum S)) (hU : IsCatenaryOrder (PrimeSpectrum (R ⧸ I))) :
    IsCatenaryOrder (PrimeSpectrum R) := by
  let D : Set (PrimeSpectrum R) := {p | x ∉ p.asIdeal}
  let m : PrimeSpectrum R := ⟨I, inferInstance⟩
  have hD : IsLowerSet D := fun _ _ hle hy hx => hy (hle hx)
  have heq : {p : PrimeSpectrum R | Disjoint (Submonoid.powers x : Set R) p.asIdeal} = D := by
    ext p
    change Disjoint (Submonoid.powers x : Set R) (p.asIdeal : Set R) ↔ x ∉ p.asIdeal
    rw [Set.disjoint_left]
    constructor
    · exact fun h => h ⟨1, pow_one _⟩
    · rintro hx _ ⟨n, rfl⟩ hn
      exact hx (p.isPrime.mem_of_pow_mem n hn)
  have hLo : IsCatenaryOrder D := by
    rw [← heq]
    exact .of_orderIso (IsLocalization.primeSpectrumOrderIso (Submonoid.powers x) S) hL
  have hHi : IsCatenaryOrder (Set.Ici m) :=
    .of_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus hU
  refine catenary_of_open_closed D hD hxI hLo hHi (fun p => ?_) (fun {p q} hp hq hpq => ?_)
  · by_cases hx : x ∈ p.asIdeal
    · exact Or.inr (hrad _ p.isPrime (hspan.trans ((Ideal.span_singleton_le_iff_mem _).mpr hx)))
    · exact Or.inl hx
  · have hpx : x ∉ p.asIdeal := fun hx =>
      hp (hrad _ p.isPrime (hspan.trans ((Ideal.span_singleton_le_iff_mem _).mpr hx)))
    have hJq : J ≤ q.asIdeal := hJI.trans hq
    obtain ⟨K, hK, hKq⟩ := Ideal.exists_minimalPrimes_le
      (J := q.asIdeal) (sup_le hpq hJq : p.asIdeal ⊔ J ≤ q.asIdeal)
    let k : PrimeSpectrum R := ⟨K, hK.isPrime⟩
    have hpk : p ≤ k := le_sup_left.trans hK.le
    have hmk : m ≤ k := hrad K hK.isPrime (le_sup_right.trans hK.le)
    refine ⟨k, hpk, hKq, hmk, ?_, ?_⟩
    · intro hxK
      obtain ⟨a, ha, hxa⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hK hxK
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hxa
      obtain ⟨d, hd, rfl⟩ := Ideal.mem_span_singleton_mul.mp (hdiv hc)
      have hxb : x * (a - d) = b := by rw [mul_sub, ← hbc]; ring
      have hab : a - d ∈ p.asIdeal := (p.isPrime.mem_or_mem (hxb ▸ hb)).resolve_left hpx
      apply ha
      exact Submodule.mem_sup.mpr ⟨a - d, hab, d, hd, sub_add_cancel _ _⟩
    · intro hcov
      have hne : p ≠ k := fun he => hp (he ▸ hmk)
      by_contra hn
      exact hcov.2 (lt_of_le_of_ne hpk hne) (lt_of_le_of_ne hKq hn)

end Ring

/-- Universal catenarity descends from the attained principal chart and its closed centre. -/
theorem uc_of_separationChart {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    (hab : IsAB5Star A A) (s : deepDenominators A)
    (hs : chartPrime hab s = separationPrime hab) (hsm : (s : A) ∈ maximalIdeal A)
    (ha : IsUniversallyCatenaryRing (Localization.Away (s : A)))
    (hq : IsUniversallyCatenaryRing (A ⧸ chartPrime hab s)) : IsUniversallyCatenaryRing A := by
  intro B _ _ hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  suffices hcat : IsCatenaryOrder (PrimeSpectrum (MvPolynomial (Fin n) A)) by
    exact .of_orderIso
      (PrimeSpectrum.comapEquiv (Ideal.quotientKerAlgEquivOfSurjective hf).toRingEquiv)
      (isCatenaryOrder_quotient _ hcat)
  let C₀ := MaximalRing.powInf (s : A)
  let P := chartPrime hab s
  let : P.IsPrime := chartPrime_isPrime hab s
  let R := MvPolynomial (Fin n) A
  let S := MvPolynomial (Fin n) (Localization.Away (s : A))
  let J : Ideal R := C₀.map MvPolynomial.C
  let I : Ideal R := P.map MvPolynomial.C
  let x : R := MvPolynomial.C (s : A)
  let f₀ : R →+* MvPolynomial (Fin n) (A ⧸ P) := MvPolynomial.map (Ideal.Quotient.mk P)
  have hker : RingHom.ker f₀ = I := by rw [MvPolynomial.ker_map, Ideal.mk_ker]
  let : I.IsPrime := hker ▸ RingHom.ker_isPrime _
  let : Algebra R S := MvPolynomial.algebraMvPolynomial
  let : IsLocalization.Away x S := by
    change IsLocalization (Submonoid.powers (MvPolynomial.C (σ := Fin n) (s : A))) S
    rw [← Submonoid.map_powers]
    exact MvPolynomial.isLocalization _ _
  have hxI : x ∉ I := by
    intro hx
    have hx' := MvPolynomial.mem_map_C_iff.mp hx (0 : Fin n →₀ ℕ)
    apply (not_mem_chartPrime_iff hab s s).2 ⟨1, by simp⟩
    simpa [x] using hx'
  have hC₀ : C₀.radical = P := radical_powInf_eq_chartPrime hab s hs hsm
  have hspan : J ≤ Ideal.span {x} := by
    have hbase : C₀ ≤ Ideal.span {(s : A)} := fun a ha => by
      simpa using MaximalRing.mem_powInf.mp ha 1
    simpa [J, x, Ideal.map_span] using (Ideal.map_mono (f := MvPolynomial.C (σ := Fin n)) hbase)
  have hdiv : J ≤ Ideal.span {x} * J := by
    simpa [J, x, Ideal.map_mul, Ideal.map_span] using
      (Ideal.map_mono (f := MvPolynomial.C (σ := Fin n)) (MaximalRing.powInf_le_mul (deep_nonzero s)))
  have hJI : J ≤ I := Ideal.map_mono (hC₀ ▸ Ideal.le_radical)
  have hrad (p : Ideal R) (hp : p.IsPrime) (hle : J ≤ p) : I ≤ p := by
    rw [Ideal.map_le_iff_le_comap] at hle ⊢
    rw [← hC₀]
    exact (Ideal.comap_isPrime _ p).radical_le_iff.mpr hle
  have hcatL : IsCatenaryOrder (PrimeSpectrum S) := ha S inferInstance
  have hcatU : IsCatenaryOrder (PrimeSpectrum (R ⧸ I)) :=
    .of_orderIso
      (PrimeSpectrum.comapEquiv (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin n) P).toRingEquiv)
      (hq _ inferInstance)
  exact isCatenaryOrder_of_conductor (S := S) hxI hspan hdiv hJI hrad hcatL hcatU

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/Completion/CompactCatenaryPowerTrace.lean)

section

/-! # A common denominator for the idealizers of ideal powers

In a one-dimensional local lower-continuous domain, a descending family of
ideals with zero intersection eventually enters a proper principal ideal.
The traces of the powers of a nonzero ideal cannot do so: containment in
`aA` would force arbitrarily many powers of `a⁻¹` into the inverse of the
same power ideal. Thus a nonzero common trace element clears the denominators
of all the power idealizers.
-/

namespace DartLean.CompactCatenary

open IsLocalRing
open scoped nonZeroDivisors

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Ring.DimensionLEOne A]

private theorem eq_zero_of_dvd_every_pow {a : A} (ha : a ∈ maximalIdeal A)
    {x : A} (hdvd : ∀ n : ℕ, a ^ n ∣ x) : x = 0 := by
  by_contra hx
  have ha0 : a ≠ 0 := fun h => hx (by obtain ⟨y, hy⟩ := hdvd 1; simpa [h] using hy)
  have hrad : a ∈ (Ideal.span {x} : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.mpr fun p hp => ?_
    have hp0 : p ≠ ⊥ := fun h => hx (Ideal.mem_bot.mp (h ▸ hp.1 (Ideal.mem_span_singleton_self x)))
    have hm := Ring.DimensionLEOne.maximalOfPrime hp0 hp.2
    rwa [IsLocalRing.eq_maximalIdeal hm]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
  obtain ⟨y, hy⟩ := hdvd (n + 1)
  have hone : (1 : A) = a * (y * b) := by
    apply mul_left_cancel₀ (pow_ne_zero n ha0)
    calc a ^ n * 1 = a ^ n := mul_one _
         _ = x * b := hb
         _ = a ^ n * (a * (y * b)) := by rw [hy, pow_succ]; ring
  exact (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨y * b, hone.symm⟩)) ha

variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

/-- Every nonzero ideal in a one-dimensional local AB5* domain has a nonzero
common denominator for the idealizers of all its powers in the fraction field. -/
theorem exists_mul_mem_base_of_powerIdealizers (hab : IsAB5Star A A) (hm : maximalIdeal A ≠ ⊥)
    (I : Ideal A) (hI : I ≠ ⊥) :
    ∃ d : A, d ≠ 0 ∧ ∀ (n : ℕ) (x : K),
      (∀ y ∈ (↑(I ^ n) : FractionalIdeal A⁰ K),
        x * y ∈ (↑(I ^ n) : FractionalIdeal A⁰ K)) →
      (algebraMap A K d * x) ∈ (1 : FractionalIdeal A⁰ K) := by
  classical
  let F : FractionalIdeal A⁰ K := I
  let D (n : ℕ) := 1 / F ^ n
  let E (n : ℕ) := F ^ n * D n
  have hFpow (n : ℕ) : F ^ n ≠ 0 := by
    change (I : FractionalIdeal A⁰ K) ^ n ≠ 0
    rw [← FractionalIdeal.coeIdeal_pow, FractionalIdeal.coeIdeal_ne_zero]
    exact pow_ne_zero n hI
  have hF1 (n : ℕ) : F ^ n ≤ 1 := by
    rw [← FractionalIdeal.coeIdeal_pow]
    exact FractionalIdeal.coeIdeal_le_one
  have hE1 (n : ℕ) : E n ≤ 1 := FractionalIdeal.mul_one_div_le_one
  have hFE (n : ℕ) : F ^ n ≤ E n := FractionalIdeal.le_self_mul_one_div (hF1 n)
  have hD (n : ℕ) : F * D (n + 1) ≤ D n := by
    apply (FractionalIdeal.le_div_iff_mul_le (hFpow n)).mpr
    rw [mul_right_comm, ← pow_succ']
    exact hE1 _
  have hantiE : Antitone E := antitone_nat_of_succ_le fun n => by
    calc E (n + 1) = F ^ n * (F * D (n + 1)) := by simp only [E, pow_succ, mul_assoc]
         _ ≤ E n := FractionalIdeal.mul_le.mpr fun x hx y hy =>
           FractionalIdeal.mul_mem_mul hx (hD n hy)
  choose J hJ using fun n => FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hE1 n)
  have hanti : Antitone J := fun m n h =>
    (FractionalIdeal.coeIdeal_le_coeIdeal K).mp (by
      rw [hJ n, hJ m]
      exact hantiE h)
  have hnot (n : ℕ) (a : A) (ha : a ∈ maximalIdeal A) : ¬J n ≤ Ideal.span {a} := by
    intro hle
    have hLE : E n ≤ FractionalIdeal.spanSingleton A⁰ (algebraMap A K a) := by
      rw [← hJ n, ← FractionalIdeal.coeIdeal_span_singleton]
      exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hle
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero n hI)
    let f := algebraMap A K
    have hb' : f b ∈ F ^ n := by
      rw [← FractionalIdeal.coeIdeal_pow]
      exact FractionalIdeal.mem_coeIdeal_of_mem A⁰ hb
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at hLE
      have hmem := hLE (hFE n hb')
      exact hb0 ((IsFractionRing.injective A K)
        (((FractionalIdeal.mem_zero_iff A⁰).mp hmem).trans (map_zero f).symm))
    have haK : f a ≠ 0 := fun h => ha0 (IsFractionRing.injective A K (h.trans (map_zero f).symm))
    have hinv (y : K) (hy : y ∈ D n) : (f a)⁻¹ * y ∈ D n := by
      apply (FractionalIdeal.mem_div_iff_of_ne_zero (hFpow n)).mpr
      intro z hz
      have h := hLE (show y * z ∈ E n from mul_comm z y ▸ FractionalIdeal.mul_mem_mul hz hy)
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_spanSingleton A⁰).mp h
      have he : (f a)⁻¹ * y * z = f c := by
        rw [mul_assoc, ← hc, Algebra.smul_def]
        field_simp [f]
        ring
      rw [he]
      exact FractionalIdeal.coe_mem_one A⁰ c
    have hone : (1 : K) ∈ D n :=
      (FractionalIdeal.mem_div_iff_of_ne_zero (hFpow n)).mpr fun z hz => by
        rw [one_mul]; exact hF1 n hz
    have hmD (k : ℕ) : (f a)⁻¹ ^ k ∈ D n := by
      induction k with
      | zero => simpa using hone
      | succ k ih => rw [pow_succ']; exact hinv _ ih
    have hdvd (k : ℕ) : a ^ k ∣ b := by
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff A⁰).mp
        ((FractionalIdeal.mem_div_iff_of_ne_zero (hFpow n)).mp (hmD k) _ hb')
      refine ⟨c, IsFractionRing.injective A K ?_⟩
      rw [map_mul, map_pow, hc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ haK, one_pow, one_mul]
    exact hb0 (eq_zero_of_dvd_every_pow ha hdvd)
  have hInf : (⨅ n, J n) ≠ ⊥ := by
    intro h
    obtain ⟨n, a, ha, hle⟩ := exists_le_principal_of_antitone hab hm J hanti h
    exact hnot n a ha hle
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hInf
  refine ⟨d, hd0, fun n x hx => ?_⟩
  have hx' : x ∈ F ^ n / F ^ n := (FractionalIdeal.mem_div_iff_of_ne_zero (hFpow n)).mpr (by
    change ∀ y ∈ (I : FractionalIdeal A⁰ K) ^ n, x * y ∈ (I : FractionalIdeal A⁰ K) ^ n
    simpa only [← FractionalIdeal.coeIdeal_pow] using hx)
  have hxdvd : FractionalIdeal.spanSingleton A⁰ x * F ^ n ≤ F ^ n :=
    (FractionalIdeal.spanSingleton_mul_le_iff).mpr
      ((FractionalIdeal.mem_div_iff_of_ne_zero (hFpow n)).mp hx')
  have hdx : algebraMap A K d ∈ E n := by
    rw [← hJ n]
    exact FractionalIdeal.mem_coeIdeal_of_mem A⁰ ((Submodule.mem_iInf _).mp hd n)
  have hp : FractionalIdeal.spanSingleton A⁰ x * E n ≤ 1 := by
    rw [show E n = F ^ n * D n from rfl, ← mul_assoc]
    refine (show (FractionalIdeal.spanSingleton A⁰ x * F ^ n) * D n ≤ E n from
      FractionalIdeal.mul_le.mpr fun v hv y hy => FractionalIdeal.mul_mem_mul (hxdvd hv) hy).trans (hE1 n)
  exact mul_comm x _ ▸ (FractionalIdeal.spanSingleton_mul_le_iff.mp hp) _ hdx

/-- Multiplication by a sufficiently high power of a fixed nonzero nonunit clears
any denominator in a one-dimensional local domain. -/
theorem exists_mul_pow_mem_base (a : A) (ha : a ∈ maximalIdeal A) (x : K) :
    ∃ (n : ℕ) (b : A), (algebraMap A K a) ^ n * x = algebraMap A K b := by
  obtain ⟨⟨b, c⟩, h⟩ := IsLocalization.surj A⁰ x
  have hc : (c : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have hrad : a ∈ (Ideal.span {(c : A)} : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.mpr fun p hp => ?_
    have hp0 : p ≠ ⊥ := fun h => hc
      (Ideal.mem_bot.mp (h ▸ hp.1 (Ideal.mem_span_singleton_self (c : A))))
    rwa [IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hp0 hp.2)]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hn
  refine ⟨n, b * d, ?_⟩
  rw [← map_pow, hd, map_mul, map_mul, mul_right_comm, mul_comm (algebraMap A K (c : A)), h]

/-- In a dimension-one AB5* domain, a bounded submodule of the fraction field
containing the base ring cannot have infinitely many independent nonzero cyclic
submodules in its quotient of the fraction field. -/
theorem false_of_bounded_quotient_independent (hab : IsAB5Star A A) (hm : maximalIdeal A ≠ ⊥)
    (T : Submodule A K) (hone : (1 : K) ∈ T)
    {d : A} (hd : d ≠ 0)
    (hbound : ∀ x ∈ T, ∃ r : A, algebraMap A K r = algebraMap A K d * x)
    (ψ : ℕ → K) (hψ : ∀ i, ψ i ∉ T)
    (hind : ∀ (s : Finset ℕ) (r : ℕ → A),
      ∑ i ∈ s, r i • ψ i ∈ T → ∀ i ∈ s, r i • ψ i ∈ T) : False := by
  classical
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  let f := Algebra.linearMap A K
  let g : K →ₗ[A] K := (LinearMap.mulLeft K (f a)).restrictScalars A
  let U := T.comap g
  let L : Submodule A U := T.comap U.subtype
  have hK0 : f (d * a) ≠ 0 := by
    change algebraMap A K (d * a) ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mul_ne_zero hd ha0)
  let M : U →ₗ[A] K := ((LinearMap.mulLeft K (f (d * a))).restrictScalars A).comp U.subtype
  have hrange (z : U) : M z ∈ LinearMap.range f := by
    obtain ⟨r, hr⟩ := hbound (g z) z.property
    refine ⟨r, hr.trans ?_⟩
    change algebraMap A K d * (algebraMap A K a * z) = algebraMap A K (d * a) * z
    rw [map_mul, mul_assoc]
  let e := LinearEquiv.ofInjective f (IsFractionRing.injective A K)
  let j : U →ₗ[A] A := e.symm.toLinearMap.comp (M.codRestrict _ hrange)
  have hfj (x : U) : f (j x) = M x :=
    congrArg Subtype.val (e.apply_symm_apply ((M.codRestrict _ hrange) x))
  have hj : Function.Injective j := by
    intro x y heq
    have hM : M x = M y := by rw [← hfj, heq, hfj]
    exact Subtype.ext (mul_left_cancel₀ hK0 hM)
  have hU : IsAB5Star A U :=
    (hab.submodule (LinearMap.range j)).of_linearEquiv (LinearEquiv.ofInjective j hj).symm
  have hquot := hU.quotient L
  have hclears (i : ℕ) : ∃ n : ℕ, (f a) ^ n * ψ i ∈ T := by
    obtain ⟨n, b, hb⟩ := exists_mul_pow_mem_base K a ha (ψ i)
    refine ⟨n, ?_⟩
    change algebraMap A K a ^ n * ψ i ∈ T
    rw [hb, ← mul_one (algebraMap A K b), ← Algebra.smul_def]
    exact T.smul_mem b hone
  let k (i : ℕ) := Nat.find (hclears i)
  have hkpos (i : ℕ) : 0 < k i := by
    by_contra! h
    exact hψ i (by have he := Nat.find_spec (hclears i); simpa [k, Nat.eq_zero_of_le_zero h] using he)
  let u (i : ℕ) : U := ⟨(f a) ^ (k i - 1) * ψ i, by
    change f a * ((f a) ^ (k i - 1) * ψ i) ∈ T
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (hkpos i)]
    exact Nat.find_spec (hclears i)⟩
  let v (i : ℕ) := L.mkQ (u i)
  let N (i : ℕ) := Submodule.span A {v i}
  have hv (i : ℕ) : v i ≠ 0 := by
    intro h
    have hT := (Submodule.Quotient.mk_eq_zero L).mp h
    exact (Nat.find_min (hclears i) (Nat.sub_lt (hkpos i) (by decide))) hT
  refine AB5Ring.not_iSupIndep hquot (AB5Ring.finite_maximal hab) N
    (fun i h => hv i (by have he : v i ∈ N i := Submodule.mem_span_singleton_self _; simpa [h] using he)) ?_
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s w hw hw0 i hi
  choose! r hr using fun l hl => Submodule.mem_span_singleton.mp (hw l hl)
  have hsum : ∑ l ∈ s, r l • u l ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (∑ l ∈ s, r l • u l) = 0
    rw [map_sum]
    exact (Finset.sum_congr rfl fun l hl => (map_smul (L.mkQ) (r l) (u l)).trans (hr l hl)).trans hw0
  have hsumT : ∑ l ∈ s, (r l * a ^ (k l - 1)) • ψ l ∈ T := by
    simpa [L, map_sum, map_smul, u, mul_smul, Algebra.smul_def, f, map_mul, map_pow, mul_assoc] using hsum
  have htermT := hind s (fun l => r l * a ^ (k l - 1)) hsumT i hi
  have hterm : r i • u i ∈ L := by
    simpa [L, u, mul_smul, Algebra.smul_def, f, map_mul, map_pow, mul_assoc] using htermT
  rw [← hr i hi, ← map_smul]
  exact (Submodule.Quotient.mk_eq_zero L).mpr hterm

end DartLean.CompactCatenary

end

-- (merged from DartLean/Slop/Completion/CompactCatenaryPolynomial.lean)

section

/-! # Polynomial division in the union of the power idealizers

For a fraction `z`, the submodule spanned by `1,z,…,zⁿ` is the scaled
`n`th power of a two-generated integral ideal. Its idealizers form an
increasing union, which is integral and has a common denominator by the
power-trace estimate. Division by `X-z` preserves this union when the
polynomial vanishes at `z`: the low and high expressions for each
quotient coefficient control its products by the first powers of `z`.
-/

namespace DartLean.CompactCatenary

open IsLocalRing
open scoped nonZeroDivisors Pointwise
open Polynomial

universe u

variable {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The submodule spanned by the first powers of a fraction. -/
private def powerSpan (z : K) (n : ℕ) : Submodule A K :=
  (Submodule.span A {1, z}) ^ n

omit [IsDomain A] [IsFractionRing A K] in
private theorem powerSpan_eq (z : K) (n : ℕ) :
    powerSpan (A := A) z n = Submodule.span A (Set.range fun i : Fin (n + 1) => z ^ (i : ℕ)) := by
  induction n with
  | zero =>
    simp [powerSpan, Submodule.one_eq_span]
  | succ n ih =>
    rw [powerSpan, pow_succ, ← powerSpan, ih, Submodule.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, y, (rfl | rfl), rfl⟩
      · exact ⟨⟨j.val, by omega⟩, by simp⟩
      · exact ⟨⟨j.val + 1, by omega⟩, by simp [pow_succ]⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rcases lt_or_ge j (n + 1) with h | h
      · exact ⟨z ^ j, ⟨⟨j, h⟩, rfl⟩, 1, by simp, by simp⟩
      · have he : j = n + 1 := by omega
        exact ⟨z ^ n, ⟨⟨n, by omega⟩, rfl⟩, z, by simp, by simp [he, pow_succ]⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem pow_mem_powerSpan (z : K) {j n : ℕ} (hj : j ≤ n) :
    z ^ j ∈ powerSpan (A := A) z n := by
  rw [powerSpan_eq]
  exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩

omit [IsDomain A] [IsFractionRing A K] in
private theorem powerSpan_add (z : K) (n m : ℕ) :
    powerSpan (A := A) z (n + m) = powerSpan (A := A) z n * powerSpan (A := A) z m :=
  pow_add _ _ _

private def idealizer (P : Submodule A K) : Subalgebra A K where
  carrier := {x | ∀ y ∈ P, x * y ∈ P}
  mul_mem' hx hy y hyP := by rw [mul_assoc]; exact hx _ (hy _ hyP)
  one_mem' y hy := by simpa using hy
  add_mem' hx hy y hyP := by rw [add_mul]; exact P.add_mem (hx _ hyP) (hy _ hyP)
  zero_mem' y _ := by simp
  algebraMap_mem' r y hy := by rw [← Algebra.smul_def]; exact P.smul_mem r hy

omit [IsDomain A] [IsFractionRing A K] in
private theorem idealizer_powerSpan_mono (z : K) :
    Monotone fun n => idealizer (powerSpan (A := A) z n) := by
  refine monotone_nat_of_le_succ fun n x hx y hy => ?_
  rw [powerSpan_add] at hy ⊢
  change ∀ y ∈ powerSpan (A := A) z n, x * y ∈ powerSpan z n at hx
  refine Submodule.mul_induction_on hy (fun u hu v hv => ?_) fun a b ha hb => ?_
  · rw [← mul_assoc]
    exact Submodule.mul_mem_mul (hx u hu) hv
  · rw [mul_add]
    exact Submodule.add_mem _ ha hb

private def powerIdealizers (z : K) : Subalgebra A K := ⨆ n, idealizer (powerSpan z n)

omit [IsDomain A] [IsFractionRing A K] in
private theorem mem_powerIdealizers (z x : K) :
    x ∈ powerIdealizers (A := A) z ↔ ∃ n, ∀ y ∈ powerSpan (A := A) z n,
      x * y ∈ powerSpan (A := A) z n := by
  change x ∈ ((⨆ n, idealizer (powerSpan z n) : Subalgebra A K) : Set K) ↔ _
  rw [Subalgebra.coe_iSup_of_directed (idealizer_powerSpan_mono (A := A) z).directed_le]
  exact Set.mem_iUnion

omit [IsDomain A] [IsFractionRing A K] in
private theorem isIntegral_of_mem_powerIdealizers {z x : K}
    (hx : x ∈ powerIdealizers (A := A) z) : IsIntegral A x := by
  obtain ⟨n, hn⟩ := (mem_powerIdealizers _ _).mp hx
  let L := powerSpan (A := A) z n
  have hL : L ≠ ⊥ := by
    intro he
    have hm := pow_mem_powerSpan (A := A) z (show 0 ≤ n from Nat.zero_le _)
    change z ^ 0 ∈ L at hm
    rw [he, pow_zero] at hm
    simp at hm
  have hfg : L.FG := (Submodule.fg_span (Set.toFinite {1, z})).pow n
  exact isIntegral_of_smul_mem_submodule L hL hfg x hn

private theorem exists_bound_powerIdealizers [IsLocalRing A] [Ring.DimensionLEOne A]
    (hab : IsAB5Star A A) (hm : maximalIdeal A ≠ ⊥) (z : K) :
    ∃ d : A, d ≠ 0 ∧ ∀ x ∈ powerIdealizers (A := A) z,
      ∃ r : A, algebraMap A K r = algebraMap A K d * x := by
  obtain ⟨⟨b, c⟩, hz⟩ := IsLocalization.surj A⁰ z
  let f := algebraMap A K
  let I : Ideal A := Ideal.span {↑c, b}
  let F : FractionalIdeal A⁰ K := I
  let B : Submodule A K := Submodule.span A {f c}
  let L := powerSpan (A := A) z
  have hc : (c : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have hI : I ≠ ⊥ := fun h => hc (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (by simp)))
  have hBL : B * L 1 = (F : Submodule A K) := by
    change B * (Submodule.span A {1, z}) ^ 1 = _
    rw [pow_one, Submodule.span_mul_span,
      FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule_span]
    congr 1
    rw [Set.singleton_mul, Set.image_pair, mul_one, mul_comm (f c) z]
    change z * f c = f b at hz
    rw [hz]
    ext x
    simp [f]
  obtain ⟨d, hd, hbound⟩ := exists_mul_mem_base_of_powerIdealizers K hab hm I hI
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (mem_powerIdealizers _ _).mp hx
  refine (FractionalIdeal.mem_one_iff _).mp (hbound n x ?_)
  have hpow : B ^ n * L n = (↑(I ^ n) : FractionalIdeal A⁰ K).val := by
    rw [show L n = L 1 ^ n by simp [L, powerSpan], ← mul_pow, hBL,
      FractionalIdeal.coeIdeal_pow]
    exact (FractionalIdeal.coeToSubmodule_pow F n).symm
  intro y hy
  change y ∈ ((↑(I ^ n) : FractionalIdeal A⁰ K).val : Submodule A K) at hy
  change x * y ∈ ((↑(I ^ n) : FractionalIdeal A⁰ K).val : Submodule A K)
  rw [← hpow] at hy ⊢
  refine Submodule.mul_induction_on hy (fun u hu v hv => ?_) fun a b ha hb => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hu (hn _ hv)
  · rw [mul_add]
    exact Submodule.add_mem _ ha hb

omit [IsDomain A] [IsFractionRing A K] in
private theorem powerIdealizers_coeff_div_linear {z : K} {F : K[X]}
    (hF : ∀ i, F.coeff i ∈ powerIdealizers (A := A) z) (hzero : F.eval z = 0) :
    ∀ i, (F /ₘ (X - C z)).coeff i ∈ powerIdealizers (A := A) z := by
  classical
  let G := F /ₘ (X - C z)
  have heq : F = (X - C z) * G := by
    conv_lhs => rw [← F.modByMonic_add_div (X - C z)]
    simp [G, modByMonic_X_sub_C_eq_C_eval, hzero]
  have hlow (i : ℕ) : G.coeff i * z ^ (i + 1) =
      -(∑ j ∈ Finset.range (i + 1), F.coeff j * z ^ j) := by
    induction i with
    | zero =>
      have h := congrArg (fun p : K[X] => p.coeff 0) heq
      simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul] at h
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, mul_one]
      linear_combination h
    | succ i ih =>
      have h := congrArg (fun p : K[X] => p.coeff (i + 1)) heq
      simp only [coeff_X_sub_C_mul] at h
      have ih' := congrArg Neg.neg ih
      simp only [neg_neg] at ih'
      rw [Finset.sum_range_succ, ← ih', pow_succ]
      linear_combination (z ^ (i + 1)) * h
  let D := F.natDegree
  choose b hb using fun j => (mem_powerIdealizers _ _).mp (hF j)
  let N := (Finset.range (D + 1)).sup b
  let Tn := (idealizer (powerSpan (A := A) z N)).toSubmodule
  let L := powerSpan (A := A) z
  have hb' (j : ℕ) (hj : j ≤ D) : F.coeff j ∈ Tn :=
    (idealizer_powerSpan_mono z (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega))))
      (hb j)
  have hassim : Tn * L N ≤ L N := Submodule.mul_le.mpr fun x hx y hy => hx y hy
  intro i
  have hmon (u : ℕ) (hu : u ≤ D) : G.coeff i * z ^ u ∈ Tn * L D := by
    by_cases h : u ≤ i
    · change (F /ₘ (X - C z)).coeff i * z ^ u ∈ _
      rw [coeff_divByMonic_X_sub_C, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j hj => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hj
      rw [mul_right_comm, ← pow_add, mul_comm (z ^ _)]
      exact Submodule.mul_mem_mul (hb' j hh) (pow_mem_powerSpan _ (show j - (i + 1) + u ≤ D by omega))
    · have hsplit : u = (i + 1) + (u - (i + 1)) := by omega
      rw [hsplit, pow_add, ← mul_assoc, hlow, neg_mul, Finset.sum_mul]
      apply Submodule.neg_mem
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [mul_assoc, ← pow_add]
      have hjlt := Finset.mem_range.mp hj
      exact Submodule.mul_mem_mul (hb' j (by omega)) (pow_mem_powerSpan _ (show j + (u - (i + 1)) ≤ D by omega))
  have hone (y : K) (hy : y ∈ L D) : G.coeff i * y ∈ Tn * L D := by
    change y ∈ powerSpan (A := A) z D at hy
    rw [powerSpan_eq] at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hmon k (by omega)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r hx
  refine (mem_powerIdealizers _ _).mpr ⟨D + N, fun y hy => ?_⟩
  rw [powerSpan_add] at hy ⊢
  refine Submodule.mul_induction_on hy (fun v hv w hw => ?_) fun a b ha hb => ?_
  · rw [← mul_assoc]
    have hmem := Submodule.mul_mem_mul (hone v hv) hw
    change G.coeff i * v * w ∈ (Tn * L D) * L N at hmem
    rw [mul_comm Tn (L D), mul_assoc] at hmem
    exact (Submodule.mul_le.mpr fun x hx y hy =>
      Submodule.mul_mem_mul hx (hassim hy)) hmem
  · rw [mul_add]
    exact Submodule.add_mem _ ha hb

/-- Pairwise coprime monic denominators over any coefficient ring, including over a
finite residue field. Each subsequent polynomial reduces to one modulo all preceding ones. -/
private noncomputable def denominators (S : Type*) [CommRing S] : ℕ → S[X]
  | 0 => X
  | n + 1 => denominators S n * (denominators S n - 1) + 1

omit [IsFractionRing A K] in
private theorem denominators_monic_pos (n : ℕ) :
    (denominators A n).Monic ∧ 0 < (denominators A n).natDegree := by
  induction n with
  | zero => simp [denominators]
  | succ n ih =>
    let p := denominators A n
    have hp : (p - 1).Monic := ih.1.sub_of_left
      (degree_lt_degree (show (1 : A[X]).natDegree < p.natDegree by simpa using ih.2))
    have hdeg : (p - 1).natDegree = p.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by simpa using ih.2)
    have hl : (1 : A[X]).natDegree < (p * (p - 1)).natDegree := by
      rw [ih.1.natDegree_mul hp, hdeg, natDegree_one]
      omega
    exact ⟨(ih.1.mul hp).add_of_left (degree_lt_degree hl), by
      change 0 < (p * (p - 1) + 1).natDegree
      rw [natDegree_add_eq_left_of_natDegree_lt hl, ih.1.natDegree_mul hp, hdeg]
      omega⟩

private theorem denominators_coprime {S : Type*} [CommRing S] {i j : ℕ}
    (hij : i ≠ j) : IsCoprime (denominators S i) (denominators S j) := by
  have hdvd : ∀ {i j : ℕ}, i < j → denominators S i ∣ denominators S j - 1 := by
    intro i j h
    induction j with
    | zero => omega
    | succ j ih =>
      rw [denominators, add_sub_cancel_right]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
      · exact dvd_mul_of_dvd_right (ih hlt) _
      · exact dvd_mul_right _ _
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨a, ha⟩ := hdvd h
    refine ⟨-a, 1, ?_⟩
    linear_combination ha
  · obtain ⟨a, ha⟩ := hdvd h
    refine ⟨1, -a, ?_⟩
    linear_combination ha

private theorem map_denominators {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (n : ℕ) : (denominators S n).map f = denominators T n := by
  induction n with
  | zero => simp [denominators]
  | succ n ih =>
    rw [denominators, denominators, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      ih, Polynomial.map_one]

omit [IsDomain A] [IsFractionRing A K] in
private theorem div_mem_powerIdealizers_of_dvd {z : K}
    (P U : (powerIdealizers (A := A) z)[X]) (r : powerIdealizers (A := A) z)
    (hP : P.Monic) (hP0 : P.natDegree ≠ 0) (hU : U.natDegree < P.natDegree)
    (hdiv : P.map (powerIdealizers (A := A) z).val.toRingHom ∣
      (X - C z) * U.map (powerIdealizers (A := A) z).val.toRingHom - C (r : K))
    (hPz : (P.map (powerIdealizers (A := A) z).val.toRingHom).eval z ≠ 0) :
    (r : K) / (P.map (powerIdealizers (A := A) z).val.toRingHom).eval z ∈
      powerIdealizers (A := A) z := by
  let T := powerIdealizers (A := A) z
  let f := T.val.toRingHom
  let P' := P.map f
  let U' := U.map f
  let H : K[X] := (X - C z) * U' - C (r : K)
  obtain ⟨Q, hQ⟩ := hdiv
  change H = P' * Q at hQ
  have hP' : P'.Monic := hP.map f
  have heP : P'.natDegree = P.natDegree := hP.natDegree_map f
  have hH : H.natDegree ≤ P'.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C, heP, natDegree_map_eq_of_injective (f := f) Subtype.val_injective U]
      omega
    · simp
  have hQdegree : Q.natDegree ≤ 0 := by
    by_cases hzQ : Q = 0
    · simp [hzQ]
    rw [hQ, natDegree_mul' (by simp [hP'.leadingCoeff, leadingCoeff_ne_zero.mpr hzQ])] at hH
    omega
  have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQdegree
  let j := P.natDegree - 1
  have hj : j + 1 = P.natDegree := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hP0)
  have hc : Q.coeff 0 = ((U.coeff j : T) : K) := by
    have h := congrArg (fun p : K[X] => p.coeff (j + 1)) hQ
    have hzero : U'.coeff (j + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by
      rw [hj, natDegree_map_eq_of_injective (f := f) Subtype.val_injective U]
      exact hU)
    have hpc : P'.coeff (j + 1) = 1 := by rw [hj, ← heP, hP'.coeff_natDegree]
    change ((X - C z) * U' - C (r : K)).coeff (j + 1) = (P' * Q).coeff (j + 1) at h
    rw [hQC] at h
    simp only [coeff_sub, coeff_X_sub_C_mul, hzero, mul_zero, sub_zero, coeff_C_succ,
      coeff_mul_C, hpc, one_mul] at h
    rw [show U'.coeff j = (U.coeff j : K) from coeff_map f _] at h
    exact h.symm
  have hval := congrArg (Polynomial.eval z) hQ
  have hz : -(r : K) = P'.eval z * Q.coeff 0 := by
    change ((X - C z) * U' - C (r : K)).eval z = (P' * Q).eval z at hval
    rw [hQC] at hval
    simpa only [eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul, zero_sub] using hval
  have hr : (r : K) / P'.eval z = -Q.coeff 0 := by
    apply (div_eq_iff hPz).mpr
    linear_combination -hz
  rw [hr, hc]
  exact T.neg_mem (U.coeff j).property

omit [IsDomain A] [IsFractionRing A K] in
private theorem rational_independence {z : K}
    (P : ℕ → (powerIdealizers (A := A) z)[X])
    (hmon : ∀ i, (P i).Monic) (hpos : ∀ i, (P i).natDegree ≠ 0)
    (hcop : ∀ ⦃i j⦄, i ≠ j → IsCoprime (P i) (P j))
    (hval : ∀ i, ((P i).map (powerIdealizers (A := A) z).val.toRingHom).eval z ≠ 0)
    (s : Finset ℕ) (r : ℕ → powerIdealizers (A := A) z)
    (hs : ∑ i ∈ s, (r i : K) / ((P i).map (powerIdealizers (A := A) z).val.toRingHom).eval z ∈
      powerIdealizers (A := A) z) :
    ∀ i ∈ s, (r i : K) / ((P i).map (powerIdealizers (A := A) z).val.toRingHom).eval z ∈
      powerIdealizers (A := A) z := by
  classical
  let T := powerIdealizers (A := A) z
  let f := T.val.toRingHom
  let g := Polynomial.mapRingHom f
  let τ : T := ⟨_, hs⟩
  let D := ∏ i ∈ s, P i
  let D₀ (i : ℕ) := ∏ j ∈ s.erase i, P j
  let F : T[X] := (∑ i ∈ s, C (r i) * D₀ i) - C τ * D
  let v (i : ℕ) := ((P i).map f).eval z
  have heval (i : ℕ) (hi : i ∈ s) :
      (g (D₀ i)).eval z = (g D).eval z / v i := by
    apply (eq_div_iff (hval i)).mpr
    have hprod : D₀ i * P i = D := Finset.prod_erase_mul _ _ hi
    have h := congrArg (fun p : T[X] => (g p).eval z) hprod
    rw [map_mul, eval_mul] at h
    exact h
  have hF0 : (g F).eval z = 0 := by
    change (g ((∑ i ∈ s, C (r i) * D₀ i) - C τ * D)).eval z = 0
    rw [map_sub, eval_sub, map_mul, eval_mul, map_sum, eval_finsetSum]
    have hgi (i : ℕ) : g (C (r i)) = C (r i : K) := map_C f
    have hgτ : g (C τ) = C (τ : K) := map_C f
    rw [hgτ, eval_C]
    refine sub_eq_zero.mpr ?_
    calc
      ∑ i ∈ s, (g (C (r i) * D₀ i)).eval z =
          ∑ i ∈ s, ((r i : K) / v i) * (g D).eval z := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_mul, eval_mul, hgi, eval_C, heval i hi]
        ring
      _ = (τ : K) * (g D).eval z := by rw [← Finset.sum_mul]
  let G' := g F /ₘ (X - C z)
  have hc : ∀ k, (g F).coeff k ∈ T := fun k => by
    change ((F.map f).coeff k) ∈ T
    rw [coeff_map]
    exact (F.coeff k).property
  have hG' (k : ℕ) : G'.coeff k ∈ T := powerIdealizers_coeff_div_linear hc hF0 k
  obtain ⟨G, hG⟩ := (Polynomial.mem_map_range f).mpr
    (fun k => ⟨⟨G'.coeff k, hG' k⟩, rfl⟩)
  change g G = G' at hG
  have hFG : g F = (X - C z) * g G := by
    rw [hG]
    conv_lhs => rw [← (g F).modByMonic_add_div (X - C z)]
    simp [G', modByMonic_X_sub_C_eq_C_eval, hF0]
  intro i hi
  obtain ⟨B, E, hBez⟩ := IsCoprime.prod_left
    (t := s.erase i) (s := P) (x := P i) (fun j hj => hcop (Finset.ne_of_mem_erase hj))
  change B * D₀ i + E * P i = 1 at hBez
  let U := (B * G) %ₘ P i
  let Q : Ideal K[X] := Ideal.span {g (P i)}
  let q := Ideal.Quotient.mk Q
  let φ := q.comp g
  have hφP : φ (P i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hφD : φ D = 0 := by
    have hprod : D₀ i * P i = D := Finset.prod_erase_mul _ _ hi
    rw [← hprod, map_mul, hφP, mul_zero]
  have hφD₀ (j : ℕ) (hj : j ∈ s) (hji : j ≠ i) : φ (D₀ j) = 0 := by
    have hmem : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
    obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem P hmem
    change D₀ j = P i * a at ha
    rw [ha, map_mul, hφP, zero_mul]
  have hφF : φ F = φ (C (r i)) * φ (D₀ i) := by
    change φ ((∑ j ∈ s, C (r j) * D₀ j) - C τ * D) = _
    rw [map_sub, map_mul, hφD, mul_zero, sub_zero, map_sum,
      Finset.sum_eq_single i (fun j hj hji => by rw [map_mul, hφD₀ j hj hji, mul_zero])
        (fun h => False.elim (h hi)), map_mul]
  have hφB : φ B * φ (D₀ i) = 1 := by
    have h := congrArg φ hBez
    rwa [map_add, map_mul, map_mul, hφP, mul_zero, add_zero, map_one] at h
  have hφU : φ U = φ B * φ G := by
    have h := congrArg φ ((B * G).modByMonic_add_div (P i))
    rw [map_add, map_mul, hφP, zero_mul, add_zero, map_mul] at h
    exact h
  have hdiv : g (P i) ∣ (X - C z) * g U - C (r i : K) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q ((X - C z) * g U - C (r i : K)) = 0
    rw [map_sub, map_mul, ← show g (C (r i)) = C (r i : K) from map_C f]
    change q (X - C z) * φ U - φ (C (r i)) = 0
    rw [hφU]
    have h := congrArg q hFG
    rw [map_mul] at h
    change φ F = q (X - C z) * φ G at h
    rw [mul_left_comm, ← h, hφF, mul_left_comm, hφB, mul_one, sub_self]
  have hPi : P i ≠ 1 := fun h => hpos i (by simp [h])
  exact div_mem_powerIdealizers_of_dvd (P i) U (r i) (hmon i) (hpos i)
    (natDegree_modByMonic_lt _ (hmon i) hPi) hdiv (hval i)

/-- Centered valuations of a one-dimensional local AB5\* domain have algebraic
residue extension. Otherwise reciprocals of pairwise coprime monic denominators
give infinitely many independent cyclic submodules modulo the bounded union of
the power idealizers. -/
theorem hasAlgebraicValuationResidues_of_isAB5Star (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [Ring.DimensionLEOne A] (hab : IsAB5Star A A) (hm : maximalIdeal A ≠ ⊥) :
    HasAlgebraicValuationResidues A := by
  classical
  intro V f hf hv
  let m := maximalIdeal A
  let k := A ⧸ m
  let C₀ := V ⧸ maximalIdeal V
  let ρ := Ideal.Quotient.mk (maximalIdeal V)
  let η : k →+* C₀ := Ideal.quotientMap _ f hv.ge
  let : Algebra k C₀ := η.toAlgebra
  let : Field k := Ideal.Quotient.field _
  let : Field C₀ := Ideal.Quotient.field _
  let : Algebra A V := f.toAlgebra
  let K := FractionRing A
  let e : V →ₐ[A] K :=
    { V.toSubring.subtype with commutes' := fun a => congrArg (fun g : A →+* K => g a) hf }
  refine ⟨fun x => ?_⟩
  by_contra hx
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective x
  let z : K := w
  let T := powerIdealizers (A := A) z
  let P (n : ℕ) : T[X] := denominators T n
  let g := T.val.toRingHom
  let v (n : ℕ) : V := (denominators A n).eval₂ f w
  let a (n : ℕ) : K := ((P n).map g).eval z
  have ha (n : ℕ) : a n = (v n : K) := by
    change ((denominators T n).map g).eval z = V.toSubring.subtype ((denominators A n).eval₂ f w)
    rw [hom_eval₂, hf]
    rw [map_denominators, ← (map_denominators (algebraMap A K) n), eval_map]
    rfl
  have hvNI (n : ℕ) : ¬ IsIntegral k (ρ (v n)) := by
    let B : k[X] := (denominators A n).map (Ideal.Quotient.mk m)
    have hB : B.Monic := (denominators_monic_pos (A := A) n).1.map _
    have hBx : ρ (v n) = aeval x B := by
      change ρ ((denominators A n).eval₂ f w) = aeval x B
      rw [hom_eval₂, ← hw, aeval_def, eval₂_map]
      rfl
    intro hint
    obtain ⟨Q, hQ, hroot⟩ := hint
    apply hx
    have hB0 : B.natDegree ≠ 0 := by
      change ((denominators A n).map (Ideal.Quotient.mk m)).natDegree ≠ 0
      rw [(denominators_monic_pos (A := A) n).1.natDegree_map]
      exact (denominators_monic_pos (A := A) n).2.ne'
    refine ⟨Q.comp B, hQ.comp hB hB0, ?_⟩
    change aeval x (Q.comp B) = 0
    rwa [aeval_comp, ← hBx]
  have hun (n : ℕ) : IsUnit (v n) := IsLocalRing.notMem_maximalIdeal.mp fun h =>
    hvNI n (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr h]; exact isIntegral_zero)
  have han (n : ℕ) : a n ≠ 0 := by
    rw [ha]
    exact fun h => (hun n).ne_zero (Subtype.ext h)
  let ψ (n : ℕ) := (a n)⁻¹
  have hψ (n : ℕ) : ψ n ∉ T := by
    intro hψn
    let inv : V := ↑((hun n).unit⁻¹)
    have hinv : (inv : K) = ψ n := by
      change (inv : K) = (a n)⁻¹
      apply mul_right_cancel₀ (han n)
      rw [inv_mul_cancel₀ (han n), ha]
      exact congrArg Subtype.val ((hun n).unit.inv_mul)
    have hint : IsIntegral A inv := (isIntegral_algHom_iff e Subtype.val_injective).mp
      (show IsIntegral A (inv : K) from hinv ▸ isIntegral_of_mem_powerIdealizers hψn)
    have hred : IsIntegral k (ρ inv) :=
      IsIntegral.map_of_comp_eq (Ideal.Quotient.mk m) ρ
        (RingHom.ext fun _ => rfl) hint
    have hprod : ρ inv * ρ (v n) = 1 := by
      rw [← map_mul, show inv * v n = 1 from (hun n).unit.inv_mul, map_one]
    have hri : ρ inv ≠ 0 := fun h => by simp [h] at hprod
    have hres : ρ (v n) = (ρ inv)⁻¹ := by
      apply mul_left_cancel₀ hri
      rw [hprod, mul_inv_cancel₀ hri]
    exact hvNI n (hres ▸ hred.isAlgebraic.inv.isIntegral)
  obtain ⟨d, hd, hbound⟩ := exists_bound_powerIdealizers hab hm z
  refine false_of_bounded_quotient_independent K hab hm T.toSubmodule T.one_mem hd
    hbound ψ hψ (fun s r hr i hi => ?_)
  let r' (i : ℕ) : T := algebraMap A T (r i)
  have hterm (i : ℕ) : (r' i : K) / ((P i).map g).eval z = r i • ψ i := by
    change algebraMap A K (r i) / a i = r i • (a i)⁻¹
    rw [div_eq_mul_inv, Algebra.smul_def]
  have hsum : ∑ i ∈ s, (r' i : K) / ((P i).map g).eval z ∈ T := by
    simp_rw [hterm]
    exact hr
  have hh (i : ℕ) : (P i).Monic ∧ 0 < (P i).natDegree := denominators_monic_pos i
  have hiT := rational_independence P (fun n => (hh n).1) (fun n => (hh n).2.ne')
    (fun i j h => denominators_coprime h) han s r' hsum i hi
  rwa [hterm] at hiT

end DartLean.CompactCatenary

end
