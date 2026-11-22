module

public import DartLean.Slop.Divisibility.AtomicClosureAtoms
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

@[expose] public section

/-!
# Normality of Roitman's `𝒜(R; S)` and `𝒜^∞(R)`

M. Roitman, *Polynomial extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993),
187–199: Lemma 2.12 / Lemma 3.2(7) (`R` normal ⟹ `𝒜(R; S)` normal) and Theorem 3.3(8)
(`R` normal ⟹ `𝒜^∞(R)` normal).

Roitman adjoins one variable at a time; here `𝒜(R; S)` is built in one step, so the proof is a
multivariate variant of his Lemma 2.12: if `z ∈ K = Frac R[X_s]` is integral over `𝒜(R; S)`,
then `z · X^d = g` is Laurent (`R[X_s]` is normal, `TauCeti.MvPolynomial.isIntegrallyClosed`),
and for each multidegree `e` the field endomorphism `θ_U` (`X_s ↦ s X_s` for
`s ∈ U = {e_s < d_s}`), which maps `𝒜(R; S)` into the Laurent ring, shows
`∏_t t^{(d-e)_t} ∣ g_e`: exactly the normal form of `𝒜(R; S)` (`mem_stepSubring_of_dvd`, the
converse of `isStepNF_of_mem`).

## Main results

* `exists_mul_eq_algebraMap_of_monic` — clearing denominators in an integral equation.
* `isIntegrallyClosed_of_increasing_union` — increasing unions (along injective maps) of normal
  domains are normal.
* `isIntegrallyClosed_subring_of_monic` — a subring of a field closed under roots of monic
  polynomials over it is normal.
* `isIntegrallyClosed_step`, `isIntegrallyClosed_stage`, `isIntegrallyClosed_atomicClosure`.
-/

namespace DartLean
namespace Roitman

open MvPolynomial

universe u v

section General

open Polynomial

/-- **Clearing denominators in an integral equation.**  Let `P` be an integrally closed domain with
fraction field `F`, and `M ≤ P` a submonoid.  If `w ∈ F` is a root of a monic `p ∈ F[X]` each of
whose coefficients becomes an element of `P` after multiplication by an element of `M`, then so
does `w`.  (With `M = 1`: an element integral over a subring of `P` lies in `P`.) -/
theorem exists_mul_eq_algebraMap_of_monic {P F : Type*} [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [Field F] [Algebra P F] [IsFractionRing P F] (M : Submonoid P)
    {p : F[X]} (hp : p.Monic) {w : F} (hw : p.eval w = 0)
    (hc : ∀ i, ∃ m ∈ M, ∃ q : P, algebraMap P F m * p.coeff i = algebraMap P F q) :
    ∃ m ∈ M, ∃ q : P, algebraMap P F m * w = algebraMap P F q := by
  classical
  choose mf hmf qf hqf using hc
  set n := p.natDegree with hn
  set m : P := ∏ i ∈ Finset.range n, mf i with hmdef
  have hmM : m ∈ M := Submonoid.prod_mem _ fun i _ ↦ hmf i
  set r : F := algebraMap P F m with hr
  have hlift : scaleRoots p r ∈ Polynomial.lifts (algebraMap P F) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_or_ge i n with hi | hi
    · have hsplit : m = mf i * ∏ j ∈ (Finset.range n).erase i, mf j :=
        (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)).symm
      have hexp : n - i = (n - i - 1) + 1 := by omega
      have key : r ^ (n - i) = algebraMap P F (mf i)
          * algebraMap P F (∏ j ∈ (Finset.range n).erase i, mf j) * r ^ (n - i - 1) := by
        rw [hexp, pow_succ, ← map_mul, ← hsplit, Nat.add_sub_cancel, mul_comm]
      refine ⟨qf i * (∏ j ∈ (Finset.range n).erase i, mf j) * m ^ (n - i - 1), ?_⟩
      rw [key, map_mul, map_mul, ← hqf i, map_pow, ← hr]
      ring
    · rcases eq_or_lt_of_le hi with rfl | hi'
      · exact ⟨1, by rw [map_one, hp.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]⟩
      · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt hi', zero_mul]⟩
  obtain ⟨q, hqmap, -, hqmon⟩ :=
    lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff r).mpr hp)
  have hint : IsIntegral P (r * w) := by
    refine ⟨q, hqmon, ?_⟩
    rw [← Polynomial.eval_map, hqmap]
    have := scaleRoots_eval₂_mul (p := p) (RingHom.id F) w r
    simp only [Polynomial.eval₂_id, RingHom.id_apply] at this
    rw [this, hw, mul_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨m, hmM, y, hy.symm⟩

/-- In an integrally closed domain, a "homogeneous integral equation"
`aⁿ + c_{n-1} aⁿ⁻¹ b + ⋯ + c₀ bⁿ = 0` (i.e. `(scaleRoots p b).eval a = 0` for a monic `p`) forces
`b ∣ a`. -/
theorem dvd_of_eval_scaleRoots_eq_zero {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] {p : A[X]} (hp : p.Monic) {a b : A} (hb : b ≠ 0)
    (h : (scaleRoots p b).eval a = 0) : b ∣ a := by
  let K := FractionRing A
  set f := algebraMap A K
  have hb' : f b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb
  set x : K := f a / f b
  have hx : f b * x = f a := by rw [mul_div_cancel₀ _ hb']
  have key := scaleRoots_eval₂_mul (p := p) f x b
  rw [hx, eval₂_at_apply, h, map_zero] at key
  have hpx : p.eval₂ f x = 0 :=
    (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hb')
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (⟨p, hp, hpx⟩ : IsIntegral A x)
  refine ⟨y, IsFractionRing.injective A K ?_⟩
  rw [map_mul, hy, hx]

/-- The converse criterion: a domain in which every homogeneous integral equation
`(scaleRoots p b).eval a = 0` (`p` monic, `b ≠ 0`) forces `b ∣ a` is integrally closed. -/
theorem isIntegrallyClosed_of_dvd {A : Type*} [CommRing A] [IsDomain A]
    (H : ∀ p : A[X], p.Monic → ∀ a b : A, b ≠ 0 → (scaleRoots p b).eval a = 0 → b ∣ a) :
    IsIntegrallyClosed A := by
  let K := FractionRing A
  rw [isIntegrallyClosed_iff K]
  rintro x ⟨p, hp, hpx⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  have h0 := scaleRoots_aeval_eq_zero_of_aeval_mk'_eq_zero (p := p) (S := K) hpx
  rw [Polynomial.aeval_def, eval₂_at_apply,
    map_eq_zero_iff _ (IsFractionRing.injective A K)] at h0
  obtain ⟨y, hy⟩ := H p hp a b (nonZeroDivisors.ne_zero b.property) h0
  refine ⟨y, ?_⟩
  simp only
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, hy, map_mul, mul_comm]

/-- **An increasing union of integrally closed domains is integrally closed.**  Here the union is
presented as a domain `B` with injective maps `f n : A n → B` from integrally closed domains,
whose ranges increase and exhaust `B`.  (No hypothesis on fraction fields is needed: injectivity
makes a homogeneous integral equation in `B` come from one in some `A n`.) -/
theorem isIntegrallyClosed_of_increasing_union {B : Type*} [CommRing B] [IsDomain B]
    {A : ℕ → Type*} [∀ n, CommRing (A n)] [∀ n, IsDomain (A n)]
    (hA : ∀ n, IsIntegrallyClosed (A n)) (f : ∀ n, A n →+* B)
    (hinj : ∀ n, Function.Injective (f n))
    (hmono : ∀ n m, n ≤ m → Set.range (f n) ⊆ Set.range (f m))
    (hcover : ∀ y : B, ∃ n, y ∈ Set.range (f n)) : IsIntegrallyClosed B := by
  classical
  have hfin : ∀ s : Finset B, ∃ n, ∀ y ∈ s, y ∈ Set.range (f n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert y s _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := hcover y
      refine ⟨max n k, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hmono k _ (le_max_right n k) hk
      · exact hmono n _ (le_max_left n k) (hn z hz)
  refine isIntegrallyClosed_of_dvd fun p hp a b hb h ↦ ?_
  obtain ⟨n, hn⟩ := hfin (insert a (insert b ((Finset.range (p.natDegree + 1)).image p.coeff)))
  have hlift : p ∈ Polynomial.lifts (f n) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rcases le_or_gt i p.natDegree with hi | hi
    · exact hn _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)))
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt hi]⟩
  obtain ⟨q, hq, -, hqmon⟩ := lifts_and_natDegree_eq_and_monic hlift hp
  obtain ⟨a', rfl⟩ := hn a (Finset.mem_insert_self _ _)
  obtain ⟨b', rfl⟩ := hn _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hb' : b' ≠ 0 := fun h0 ↦ hb (by rw [h0, map_zero])
  have h' : (scaleRoots q b').eval a' = 0 := by
    refine hinj n ?_
    rw [map_zero, ← eval₂_at_apply, ← Polynomial.eval_map, map_scaleRoots _ _ _
      (by rw [hqmon.leadingCoeff, map_one]; exact one_ne_zero), hq, h]
  obtain ⟨y, hy⟩ := dvd_of_eval_scaleRoots_eq_zero hqmon hb' h'
  exact ⟨f n y, by rw [hy, map_mul]⟩

/-- A subring `A` of a field `F` that contains every root in `F` of every monic polynomial with
coefficients in `A` is integrally closed.  (No need to identify `F` with the fraction field of
`A`.) -/
theorem isIntegrallyClosed_subring_of_monic {F : Type*} [Field F] (A : Subring F)
    (H : ∀ p : F[X], p.Monic → (∀ i, p.coeff i ∈ A) → ∀ z : F, p.eval z = 0 → z ∈ A) :
    IsIntegrallyClosed A := by
  refine isIntegrallyClosed_of_dvd fun p hp a b hb h ↦ ?_
  set φ : A →+* F := A.subtype
  have hb' : φ b ≠ 0 := fun h0 ↦ hb (Subtype.ext h0)
  set x : F := φ a / φ b
  have hx : φ b * x = φ a := mul_div_cancel₀ _ hb'
  have key := scaleRoots_eval₂_mul (p := p) φ x b
  rw [hx, eval₂_at_apply, h, map_zero] at key
  have hpx : p.eval₂ φ x = 0 := (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hb')
  have hmem : x ∈ A := H (p.map φ) (hp.map φ)
    (fun i ↦ by rw [Polynomial.coeff_map]; exact (p.coeff i).property) x (by rw [Polynomial.eval_map, hpx])
  exact ⟨⟨x, hmem⟩, Subtype.ext hx.symm⟩

end General

/-! ## `𝒜(R; S)` is normal when `R` is -/

section StepNormal

variable {R : Type u} [CommRing R] [IsDomain R] {S : Set R}

/-- `∏_{s ∈ U} s^{m_s}`: the factor by which `X_s ↦ c_s X_s` (`c_s = s` on `U`, `1` off `U`)
rescales the monomial `X^m`. -/
noncomputable def scaleWeight (U : Finset S) (m : S →₀ ℕ) : R := ∏ s ∈ U, (s : R) ^ m s

open Classical in
/-- The `R`-algebra endomorphism `X_s ↦ c_s X_s` of `R[X_s : s ∈ S]`, where `c_s = s` for
`s ∈ U` and `c_s = 1` otherwise. -/
noncomputable def scaleVars (U : Finset S) : StepPoly R S →ₐ[R] StepPoly R S :=
  aeval fun s ↦ C (if s ∈ U then (s : R) else 1) * X s

omit [IsDomain R] in
theorem scaleVars_monomial (U : Finset S) (m : S →₀ ℕ) (r : R) :
    scaleVars U (monomial m r) = monomial m (r * scaleWeight U m) := by
  classical
  rw [scaleVars, aeval_monomial]
  have h1 : (m.prod fun i k ↦ (C (if i ∈ U then (i : R) else 1) * X i : StepPoly R S) ^ k)
      = m.prod fun i k ↦ C ((if i ∈ U then (i : R) else 1) ^ k) * (X i : StepPoly R S) ^ k := by
    refine Finsupp.prod_congr fun i _ ↦ ?_
    rw [mul_pow, map_pow]
  have h2 : (m.prod fun i k ↦ (if i ∈ U then (i : R) else 1) ^ k) = scaleWeight U m := by
    rw [Finsupp.prod, scaleWeight]
    simp_rw [ite_pow, one_pow]
    rw [Finset.prod_ite_mem]
    refine Finset.prod_subset Finset.inter_subset_right fun i _ hi ↦ ?_
    have : m i = 0 := by
      by_contra h
      exact hi (Finset.mem_inter.mpr ⟨Finsupp.mem_support_iff.mpr h, ‹_›⟩)
    rw [this, pow_zero]
  rw [h1, Finsupp.prod_mul, ← map_finsuppProd, h2]
  have h3 : (m.prod fun i k ↦ (X i : StepPoly R S) ^ k) = monomial m 1 := prod_X_pow_eq_monomial
  rw [h3, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

omit [IsDomain R] in
theorem coeff_scaleVars (U : Finset S) (g : StepPoly R S) (e : S →₀ ℕ) :
    (scaleVars U g).coeff e = g.coeff e * scaleWeight U e := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [scaleVars_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq, add_mul]

theorem scaleWeight_ne_zero (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) (m : S →₀ ℕ) :
    scaleWeight U m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hS s)

theorem scaleVars_injective (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) :
    Function.Injective (scaleVars (R := R) (S := S) U) := by
  refine (injective_iff_map_eq_zero _).mpr fun g hg ↦ ?_
  ext e
  have := congrArg (fun p : StepPoly R S ↦ p.coeff e) hg
  simp only [coeff_scaleVars] at this
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this ⊢
  exact (mul_eq_zero.mp this).resolve_right (scaleWeight_ne_zero hS U e)

/-- The field endomorphism `θ_U` of `K = Frac (R[X_s : s ∈ S])` extending `scaleVars U`. -/
noncomputable def scaleFrac (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) :
    StepFrac R S →+* StepFrac R S :=
  IsFractionRing.lift (g := (algebraMap (StepPoly R S) (StepFrac R S)).comp
    (scaleVars U : StepPoly R S →+* StepPoly R S))
    ((IsFractionRing.injective (StepPoly R S) (StepFrac R S)).comp (scaleVars_injective hS U))

theorem scaleFrac_algebraMap (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) (g : StepPoly R S) :
    scaleFrac hS U (algebraMap (StepPoly R S) (StepFrac R S) g)
      = algebraMap (StepPoly R S) (StepFrac R S) (scaleVars U g) :=
  IsFractionRing.lift_algebraMap _ _

theorem scaleFrac_baseHom (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) (r : R) :
    scaleFrac hS U (baseHom R S r) = baseHom R S r := by
  rw [baseHom, RingHom.comp_apply, scaleFrac_algebraMap]
  congr 1
  rw [← MvPolynomial.algebraMap_eq]
  exact (scaleVars U).commutes r

open Classical in
theorem scaleFrac_xGen (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) (s : S) :
    scaleFrac hS U (xGen R S s)
      = baseHom R S (if s ∈ U then (s : R) else 1) * xGen R S s := by
  rw [xGen, scaleFrac_algebraMap, scaleVars, aeval_X, map_mul]
  rfl

variable (R S) in
/-- Membership in the "Laurent ring" `R[X_s^{±1}]` inside `K`: `w · X^d` is a polynomial for
some monomial `X^d`. -/
def IsLaurent (w : StepFrac R S) : Prop :=
  ∃ d : S →₀ ℕ, ∃ q : StepPoly R S, w * monGen R S d = algebraMap (StepPoly R S) (StepFrac R S) q

omit [IsDomain R] in
theorem isLaurent_algebraMap (q : StepPoly R S) :
    IsLaurent R S (algebraMap (StepPoly R S) (StepFrac R S) q) :=
  ⟨0, q, by rw [monGen_zero, mul_one]⟩

omit [IsDomain R] in
theorem IsLaurent.add {w₁ w₂ : StepFrac R S} (h₁ : IsLaurent R S w₁) (h₂ : IsLaurent R S w₂) :
    IsLaurent R S (w₁ + w₂) := by
  obtain ⟨d₁, q₁, e₁⟩ := h₁
  obtain ⟨d₂, q₂, e₂⟩ := h₂
  refine ⟨d₁ + d₂, q₁ * monomial d₂ 1 + q₂ * monomial d₁ 1, ?_⟩
  rw [map_add, map_mul, map_mul, ← monGen, ← monGen, ← e₁, ← e₂, monGen_add]
  ring

omit [IsDomain R] in
theorem IsLaurent.mul {w₁ w₂ : StepFrac R S} (h₁ : IsLaurent R S w₁) (h₂ : IsLaurent R S w₂) :
    IsLaurent R S (w₁ * w₂) := by
  obtain ⟨d₁, q₁, e₁⟩ := h₁
  obtain ⟨d₂, q₂, e₂⟩ := h₂
  refine ⟨d₁ + d₂, q₁ * q₂, ?_⟩
  rw [map_mul, ← e₁, ← e₂, monGen_add]
  ring

omit [IsDomain R] in
theorem IsLaurent.neg {w : StepFrac R S} (h : IsLaurent R S w) : IsLaurent R S (-w) := by
  obtain ⟨d, q, e⟩ := h
  exact ⟨d, -q, by rw [map_neg, ← e, neg_mul]⟩

theorem isLaurent_of_mem {w : StepFrac R S} (hw : w ∈ stepSubring R S) : IsLaurent R S w := by
  obtain ⟨d, g, h, -⟩ := isStepNF_of_mem hw
  exact ⟨d, g, h⟩

/-- `θ_U` maps `𝒜(R; S)` into the Laurent ring. -/
theorem isLaurent_scaleFrac (hS : ∀ s : S, (s : R) ≠ 0) (U : Finset S) {w : StepFrac R S}
    (hw : w ∈ stepSubring R S) : IsLaurent R S (scaleFrac hS U w) := by
  classical
  induction hw using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [scaleFrac_baseHom]
      exact isLaurent_algebraMap _
    · rw [scaleFrac_xGen, baseHom, xGen, RingHom.comp_apply, ← map_mul]
      exact isLaurent_algebraMap _
    · have hx0 := xGen_ne_zero R S s
      have hs0 : baseHom R S (s : R) ≠ 0 :=
        (map_ne_zero_iff _ (baseHom_injective R S)).mpr (hS s)
      rw [divGen, map_div₀, scaleFrac_baseHom, scaleFrac_xGen]
      refine ⟨Finsupp.single s 1, ?_⟩
      rw [monGen_single_one]
      split_ifs with hsU
      · refine ⟨1, ?_⟩
        rw [map_one, div_mul_eq_mul_div, div_eq_one_iff_eq (mul_ne_zero hs0 hx0), mul_comm]
      · refine ⟨C (s : R), ?_⟩
        rw [map_one, one_mul, div_mul_cancel₀ _ hx0]
        rfl
  | one => rw [map_one]; exact ⟨0, 1, by simp⟩
  | zero => rw [map_zero]; exact ⟨0, 0, by simp⟩
  | neg x _ ih => rw [map_neg]; exact ih.neg
  | add x y _ _ ihx ihy => rw [map_add]; exact ihx.add ihy
  | mul x y _ _ ihx ihy => rw [map_mul]; exact ihx.mul ihy

/-- **Reverse of Roitman's Remark 2.1 for `𝒜(R; S)`**: if `z · X^d = g` and every coefficient
`g_e` is divisible by `∏_t t^{(d-e)_t}`, then `z ∈ 𝒜(R; S)`. -/
theorem mem_stepSubring_of_dvd {z : StepFrac R S} {d : S →₀ ℕ} {g : StepPoly R S}
    (hz : z * monGen R S d = algebraMap (StepPoly R S) (StepFrac R S) g)
    (hdvd : ∀ e, shiftCoef R S e d ∣ g.coeff e) : z ∈ stepSubring R S := by
  classical
  choose r hr using hdvd
  set term : (S →₀ ℕ) → StepFrac R S :=
    fun e ↦ baseHom R S (r e) * (divMon R S (d - e) * monGen R S (e - d)) with hterm_def
  have hterm : ∀ e, term e * monGen R S d
      = algebraMap (StepPoly R S) (StepFrac R S) (monomial e (g.coeff e)) := by
    intro e
    have hαβ : (e - d) + d = (d - e) + e := by
      refine Finsupp.ext fun t ↦ ?_
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    calc term e * monGen R S d
        = baseHom R S (r e) * (divMon R S (d - e) * monGen R S ((e - d) + d)) := by
          rw [hterm_def, monGen_add]; ring
      _ = baseHom R S (r e) * ((divMon R S (d - e) * monGen R S (d - e)) * monGen R S e) := by
          rw [hαβ, monGen_add]; ring
      _ = baseHom R S (g.coeff e) * monGen R S e := by
          rw [divMon_mul_monGen, ← shiftCoef_eq_prod, ← mul_assoc, ← map_mul, hr e, mul_comm (r e)]
      _ = algebraMap (StepPoly R S) (StepFrac R S) (monomial e (g.coeff e)) := by
          rw [baseHom, RingHom.comp_apply, monGen, ← map_mul, C_mul_monomial, mul_one]
  have hsum : z = ∑ e ∈ g.support, term e := by
    refine mul_right_cancel₀ (monGen_ne_zero R S d) ?_
    rw [hz, Finset.sum_mul]
    conv_lhs => rw [← support_sum_monomial_coeff g]
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ (hterm e).symm
  rw [hsum]
  exact Subring.sum_mem _ fun e _ ↦ Subring.mul_mem _ (baseHom_mem R S _)
    (Subring.mul_mem _ (divMon_mem _) (monGen_mem _))

/-- Clearing monomial denominators: a root of a monic polynomial with Laurent coefficients is
Laurent (because `R[X_s : s ∈ S]` is integrally closed). -/
theorem isLaurent_of_monic [IsIntegrallyClosed R] {p : Polynomial (StepFrac R S)}
    (hp : p.Monic) (hc : ∀ i, IsLaurent R S (p.coeff i)) {w : StepFrac R S}
    (hw : p.eval w = 0) : IsLaurent R S w := by
  have := TauCeti.MvPolynomial.isIntegrallyClosed (σ := ↥S) (R := R)
  obtain ⟨m, ⟨d, rfl⟩, q, hq⟩ := exists_mul_eq_algebraMap_of_monic
    (MonoidHom.mrange (monomialOneHom R S)) hp hw (fun i ↦ by
      obtain ⟨d, q, hq⟩ := hc i
      exact ⟨monomialOneHom R S (Multiplicative.ofAdd d), ⟨_, rfl⟩, q, by
        rw [← hq, mul_comm]; rfl⟩)
  exact ⟨Multiplicative.toAdd d, q, by rw [← hq, mul_comm]; rfl⟩

omit [IsDomain R] in
theorem scaleWeight_eq_mul_shiftCoef (d e : S →₀ ℕ) :
    scaleWeight (d.support.filter fun s ↦ e s < d s) d
      = scaleWeight (d.support.filter fun s ↦ e s < d s) e * shiftCoef R S e d := by
  classical
  have h1 : ∏ t ∈ d.support, (t : R) ^ (d t - e t)
      = ∏ t ∈ d.support.filter (fun s ↦ e s < d s), (t : R) ^ (d t - e t) :=
    (Finset.prod_filter_of_ne fun x _ hx ↦ by
      by_contra h
      exact hx (by rw [show d x - e x = 0 by omega, pow_zero])).symm
  rw [scaleWeight, scaleWeight, shiftCoef, h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have := (Finset.mem_filter.mp hs).2
  rw [← pow_add]
  congr 1
  omega

/-- **The heart of Roitman's Lemma 2.12 / 3.2(7)**: an element of `K` that is a root of a monic
polynomial with coefficients in `𝒜(R; S)` lies in `𝒜(R; S)`, when `R` is integrally closed and
`0 ∉ S`.

Proof: `z · X^d = g` for a polynomial `g` (clearing monomial denominators, `isLaurent_of_monic`).
For a multidegree `e`, apply the field endomorphism `θ_U` (`X_s ↦ s X_s` for
`s ∈ U = {s : e_s < d_s}`), which maps `𝒜(R; S)` into the Laurent ring; so `θ_U(z)` is Laurent,
and comparing the `e`-th coefficients gives `∏_t t^{(d-e)_t} ∣ g_e`. -/
theorem mem_stepSubring_of_monic [IsIntegrallyClosed R] (hS : ∀ s : S, (s : R) ≠ 0)
    {p : Polynomial (StepFrac R S)} (hp : p.Monic) (hcoeff : ∀ i, p.coeff i ∈ stepSubring R S)
    {z : StepFrac R S} (hz : p.eval z = 0) : z ∈ stepSubring R S := by
  classical
  obtain ⟨d, g, hzg⟩ := isLaurent_of_monic hp (fun i ↦ isLaurent_of_mem (hcoeff i)) hz
  refine mem_stepSubring_of_dvd hzg fun e ↦ ?_
  set U : Finset S := d.support.filter fun s ↦ e s < d s with hU
  obtain ⟨d', h, hh⟩ := isLaurent_of_monic (p := p.map (scaleFrac hS U)) (hp.map _)
    (fun i ↦ by rw [Polynomial.coeff_map]; exact isLaurent_scaleFrac hS U (hcoeff i))
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero])
  have hmon : scaleFrac hS U (monGen R S d)
      = algebraMap (StepPoly R S) (StepFrac R S) (monomial d (scaleWeight U d)) := by
    rw [monGen, scaleFrac_algebraMap, scaleVars_monomial, one_mul]
  have key : h * monomial d (scaleWeight U d) = scaleVars U g * monomial d' 1 := by
    refine IsFractionRing.injective (StepPoly R S) (StepFrac R S) ?_
    rw [map_mul, map_mul, ← hh, ← hmon, ← monGen, ← scaleFrac_algebraMap hS U, ← hzg, map_mul]
    ring
  have hc := congrArg (fun q : StepPoly R S ↦ q.coeff (e + d')) key
  simp only [coeff_mul_monomial', le_add_self, ↓reduceIte, add_tsub_cancel_right, mul_one,
    coeff_scaleVars] at hc
  have hdvd1 : scaleWeight U d ∣ g.coeff e * scaleWeight U e := by
    rw [← hc]
    split_ifs
    · exact dvd_mul_left _ _
    · exact dvd_zero _
  rw [hU, scaleWeight_eq_mul_shiftCoef, ← hU, mul_comm (g.coeff e)] at hdvd1
  exact (mul_dvd_mul_iff_left (scaleWeight_ne_zero hS U e)).mp hdvd1

/-- **Roitman, Lemma 3.2(7)** (p. 193): if `R` is integrally closed (and `0 ∉ S`), then so is
`𝒜(R; S)`. -/
theorem isIntegrallyClosed_step [IsIntegrallyClosed R] (hS : ∀ s : S, (s : R) ≠ 0) :
    IsIntegrallyClosed (Step R S) :=
  isIntegrallyClosed_subring_of_monic _ fun _ hp hc _ hz ↦ mem_stepSubring_of_monic hS hp hc hz

end StepNormal

/-! ## `𝒜ⁿ(R)` and `𝒜^∞(R)` are normal when `R` is -/

section Limit

variable (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

/-- Every stage `𝒜ⁿ(R)` of Roitman's tower over an integrally closed domain is integrally
closed. -/
theorem isIntegrallyClosed_stage : ∀ n, IsIntegrallyClosed (Stage R n)
  | 0 => IsIntegrallyClosed.of_equiv (stageZeroEquiv R).symm
  | n + 1 => by
    have := isIntegrallyClosed_stage n
    exact isIntegrallyClosed_step (R := Stage R n) (S := Red (Stage R n)) fun s ↦ s.property.1

/-- **Roitman, Theorem 3.3(8)** (p. 194): if `R` is integrally closed, so is `𝒜^∞(R)`. -/
theorem isIntegrallyClosed_atomicClosure : IsIntegrallyClosed (AtomicClosure R) :=
  isIntegrallyClosed_of_increasing_union (A := Stage R) (isIntegrallyClosed_stage R)
    (ofStage R) (ofStage_injective R)
    (fun n m h ↦ by
      rintro _ ⟨x, rfl⟩
      exact ⟨stageMap R n m h x, ofStage_stageMap R n m h x⟩)
    (fun y ↦ by
      obtain ⟨n, x, hx⟩ := exists_of R y
      exact ⟨n, x, hx⟩)

end Limit

end Roitman
end DartLean
