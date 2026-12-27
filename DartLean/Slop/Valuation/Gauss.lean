module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The Gauss valuation ring `V(x₁,…,xₙ)`

`gaussIdeal σ P` is the extension `P·R[σ]` of an ideal `P ⊆ R` (prime when `P` is), and
`GaussLoc R n = R[x₁,…,xₙ]_{𝔪R[x]}` (Lyu's `R(x₁,…,xₙ)`, the localization at the polynomials with a
unit coefficient). For a valuation ring this is the Gauss valuation ring.
-/

universe u v

namespace DartLean

open IsLocalRing

/-- The extension of an ideal `P` of `R` to the polynomial ring `R[σ]`. -/
noncomputable def gaussIdeal {R : Type u} [CommRing R] (σ : Type v) (P : Ideal R) :
    Ideal (MvPolynomial σ R) :=
  Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P

instance isPrime_gaussIdeal {R : Type u} [CommRing R] (σ : Type v) (P : Ideal R) [P.IsPrime] :
    (gaussIdeal σ P).IsPrime := by
  have h : gaussIdeal σ P = RingHom.ker
      (MvPolynomial.map (Ideal.Quotient.mk P) : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]; rfl
  rw [h]
  exact RingHom.ker_isPrime _

/-- Lyu's `R(x₁,…,xₙ)` for a local ring `R`: the localization of `R[x₁,…,xₙ]` at the prime
`𝔪·R[x]`, i.e. at the polynomials with a unit coefficient. -/
abbrev GaussLoc (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) : Type u :=
  Localization.AtPrime (gaussIdeal (Fin n) (maximalIdeal R))

/-!
## Valuation-theoretic properties


For a valuation ring `V`, `GaussLoc V n = V[x₁,…,xₙ]_{𝔪V[x]}` is a valuation ring (the Gauss
valuation `v(Σ aₐ xᵅ) = min v(aₐ)`), with the same value group as `V` and residue field
`κ(x₁,…,xₙ)`.  Exported:

* `isDomain_gaussLoc`, `valuationRing_gaussLoc` (instances);
* `gaussLoc_eq_algebraMap_mul_unit` — same value group: every nonzero element of `V(x)` is a
  constant times a unit;
* `nonempty_ringEquiv_gaussLoc_succ` — `V(x₁,…,xₙ₊₁) ≅ (V(x₁,…,xₙ))(y)`;
* `nonempty_ringEquiv_gaussLoc_localization` — for a prime `𝔭` of any domain `D`,
  `D[x]_{𝔭D[x]} ≅ (D_𝔭)(x)`;
* `nonempty_ringEquiv_residueField_gaussLoc` — residue field is `Frac(κ[x])`;
* `nonempty_ringEquiv_localization_map_gaussLoc` — `V(x)_{𝔭V(x)} ≅ (V_𝔭)(x)`;
* `gaussLocQuotientMap`, `ker_gaussLocQuotientMap`, `nonempty_ringEquiv_quotient_map_gaussLoc` —
  `V(x)/𝔭V(x) ≅ (V/𝔭)(x)`.
-/

variable (V : Type u) [CommRing V] [IsDomain V]

instance isDomain_gaussLoc [IsLocalRing V] (n : ℕ) : IsDomain (GaussLoc V n) :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)

/-- A polynomial lies in `gaussIdeal σ P` iff all its coefficients lie in `P`. -/
theorem mem_gaussIdeal_iff {R : Type u} [CommRing R] {σ : Type*} (P : Ideal R)
    (f : MvPolynomial σ R) : f ∈ gaussIdeal σ P ↔ ∀ d, f.coeff d ∈ P := by
  have h : gaussIdeal σ P = RingHom.ker
      (MvPolynomial.map (Ideal.Quotient.mk P) : MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]; rfl
  rw [h, RingHom.mem_ker, MvPolynomial.ext_iff]
  simp [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]

/-- In a valuation ring, among finitely many elements one divides all the others. -/
theorem exists_dvd_forall_finset [ValuationRing V] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (h : ι → V) : ∃ i ∈ s, ∀ j ∈ s, h i ∣ h j := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨i, hi, H⟩ := ih
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (h a) (h i)
    · refine ⟨a, by simp, fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · exact dvd_rfl
      · exact (Dvd.intro c hc).trans (H j hj)
    · refine ⟨i, by simp [hi], fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · exact Dvd.intro c hc
      · exact H j hj

/-- **Content factorization.** A nonzero polynomial over a valuation ring is a nonzero constant
times a polynomial with a unit coefficient (i.e. not in `𝔪V[x]`): divide by a coefficient of
minimal valuation. -/
theorem exists_C_mul_notMem_gaussIdeal [ValuationRing V] {σ : Type*}
    (f : MvPolynomial σ V) (hf : f ≠ 0) :
    ∃ (a : V) (g : MvPolynomial σ V), a ≠ 0 ∧ f = MvPolynomial.C a * g ∧
      g ∉ gaussIdeal σ (maximalIdeal V) := by
  classical
  obtain ⟨d0, hd0, H⟩ := exists_dvd_forall_finset V f.support (by simpa using hf)
    (fun d => f.coeff d)
  have hall : ∀ d, f.coeff d0 ∣ f.coeff d := fun d => by
    by_cases hd : d ∈ f.support
    · exact H d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd]; exact dvd_zero _
  have ha : f.coeff d0 ≠ 0 := MvPolynomial.mem_support_iff.1 hd0
  choose c hc using hall
  refine ⟨f.coeff d0, ∑ d ∈ f.support, MvPolynomial.monomial d (c d), ha, ?_, ?_⟩
  · conv_lhs => rw [MvPolynomial.as_sum f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.C_mul_monomial, ← hc d]
  · rw [mem_gaussIdeal_iff]
    intro H'
    have := H' d0
    rw [MvPolynomial.coeff_sum] at this
    simp only [MvPolynomial.coeff_monomial] at this
    rw [Finset.sum_eq_single d0 (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hd0 h)] at this
    simp only [ite_true] at this
    have h1 : c d0 = 1 := by
      have := hc d0
      exact (mul_eq_left₀ ha |>.1 this.symm)
    rw [h1] at this
    exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).2 this)

omit [IsDomain V] in
theorem algebraMap_gaussLoc_C (n : ℕ) [IsLocalRing V] (a : V) :
    algebraMap V (GaussLoc V n) a =
      algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n) (MvPolynomial.C a) := by
  rw [IsScalarTower.algebraMap_apply V (MvPolynomial (Fin n) V) (GaussLoc V n)]
  rfl

/-- **Same value group.** Every nonzero element of `V(x₁,…,xₙ)` is a constant of `V`
times a unit (divide by a coefficient of minimal valuation). -/
theorem gaussLoc_eq_algebraMap_mul_unit [ValuationRing V] (n : ℕ) (z : GaussLoc V n)
    (hz : z ≠ 0) : ∃ (a : V) (w : (GaussLoc V n)ˣ), z = algebraMap V (GaussLoc V n) a * w := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl z
  have hf : f ≠ 0 := by rintro rfl; exact hz (by simp)
  obtain ⟨a, g, -, rfl, hg⟩ := exists_C_mul_notMem_gaussIdeal V f hf
  have hgu : IsUnit (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n) g) :=
    IsLocalization.map_units (GaussLoc V n) (⟨g, hg⟩ : (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl)
  have hsu : IsUnit (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n) s) :=
    IsLocalization.map_units (GaussLoc V n) s
  refine ⟨a, hgu.unit * hsu.unit⁻¹, ?_⟩
  rw [IsLocalization.mk'_eq_iff_eq_mul, algebraMap_gaussLoc_C, map_mul]
  simp only [Units.val_mul, IsUnit.unit_spec]
  have h1 : ((hsu.unit⁻¹ : (GaussLoc V n)ˣ) : GaussLoc V n) *
      algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n) s = 1 := hsu.unit.inv_mul
  rw [mul_assoc, mul_assoc, h1, mul_one]

/-- `V(x₁,…,xₙ)` is a valuation ring when `V` is.  (Gauss's lemma for valuations:
`v(fg) = v(f) + v(g)` for the content valuation; any `f/g` has `f/g` or `g/f` in `V(x)` after
dividing by a coefficient of minimal valuation.) -/
instance valuationRing_gaussLoc [ValuationRing V] (n : ℕ) : ValuationRing (GaussLoc V n) := by
  refine { cond' := fun x y => ?_ }
  by_cases hx : x = 0
  · exact ⟨0, Or.inr (by simp [hx])⟩
  by_cases hy : y = 0
  · exact ⟨0, Or.inl (by simp [hy])⟩
  obtain ⟨a, u, rfl⟩ := gaussLoc_eq_algebraMap_mul_unit V n x hx
  obtain ⟨b, w, rfl⟩ := gaussLoc_eq_algebraMap_mul_unit V n y hy
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond a b
  · refine ⟨↑u⁻¹ * algebraMap V (GaussLoc V n) c * w, Or.inl ?_⟩
    rw [← hc, map_mul]
    calc _ = algebraMap V (GaussLoc V n) a * algebraMap V (GaussLoc V n) c * w *
          (↑u * ↑u⁻¹ : GaussLoc V n) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]
  · refine ⟨↑w⁻¹ * algebraMap V (GaussLoc V n) c * u, Or.inr ?_⟩
    rw [← hc, map_mul]
    calc _ = algebraMap V (GaussLoc V n) b * algebraMap V (GaussLoc V n) c * u *
          (↑w * ↑w⁻¹ : GaussLoc V n) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]

/-- For any ring `D`, prime `𝔭` and index type `σ`: `D[x_σ]_{𝔭D[x_σ]} ≅ (D_𝔭)[x_σ]_{𝔪D_𝔭[x_σ]}`
(general form of `nonempty_ringEquiv_gaussLoc_localization`). -/
theorem nonempty_ringEquiv_localization_gaussIdeal {D : Type u} [CommRing D] (σ : Type)
    (𝔭 : Ideal D) [𝔭.IsPrime] :
    Nonempty (Localization.AtPrime (gaussIdeal σ 𝔭) ≃+*
      Localization.AtPrime (gaussIdeal σ (maximalIdeal (Localization.AtPrime 𝔭)))) := by
  classical
  let S := Localization.AtPrime 𝔭
  let q : Ideal (MvPolynomial σ S) := gaussIdeal σ (maximalIdeal S)
  let T := Localization.AtPrime q
  let _ : Algebra (MvPolynomial σ D) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
  have : IsLocalization (𝔭.primeCompl.map (MvPolynomial.C (σ := σ))) (MvPolynomial σ S) :=
    MvPolynomial.isLocalization 𝔭.primeCompl S
  have : IsLocalization.AtPrime T
      (q.comap (algebraMap (MvPolynomial σ D) (MvPolynomial σ S))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (𝔭.primeCompl.map (MvPolynomial.C (σ := σ))) T q
  have hq : q.comap (algebraMap (MvPolynomial σ D) (MvPolynomial σ S)) = gaussIdeal σ 𝔭 := by
    ext f
    rw [Ideal.mem_comap, mem_gaussIdeal_iff, mem_gaussIdeal_iff]
    refine forall_congr' fun d => ?_
    have : (algebraMap (MvPolynomial σ D) (MvPolynomial σ S) f).coeff d =
        algebraMap D S (f.coeff d) := by
      simp [MvPolynomial.coeff_map]
    rw [this]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff S 𝔭 _
  have key : ∀ (I : Ideal (MvPolynomial σ D)) [I.IsPrime], I = gaussIdeal σ 𝔭 →
      IsLocalization.AtPrime T I → IsLocalization.AtPrime T (gaussIdeal σ 𝔭) := by
    rintro I _ rfl h; exact h
  have hloc := key _ hq this
  exact ⟨(IsLocalization.algEquiv (gaussIdeal σ 𝔭).primeCompl _ T).toRingEquiv⟩

/-- Localizations at primes corresponding under a ring isomorphism are isomorphic. -/
theorem nonempty_ringEquiv_localization_atPrime_of_ringEquiv {A B : Type*} [CommRing A]
    [CommRing B] (e : A ≃+* B) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (h : q = p.map (e : A →+* B)) :
    Nonempty (Localization.AtPrime p ≃+* Localization.AtPrime q) := by
  replace h : q = p.map e := h
  refine ⟨IsLocalization.ringEquivOfRingEquiv (M := p.primeCompl) (T := q.primeCompl)
    (Localization.AtPrime p) (Localization.AtPrime q) e ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e y ∉ q
    rw [h, Ideal.apply_mem_of_equiv_iff]
    exact hy
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    change e.symm x ∉ p
    rw [Ideal.symm_apply_mem_of_equiv_iff, ← h]
    exact hx

omit [IsDomain V] in
/-- **Iterated Gauss localization.** `V(x₁,…,xₙ₊₁) ≅ (V(x₁,…,xₙ))(y)` as rings
(`MvPolynomial (Fin (n+1)) V ≅ (MvPolynomial (Fin n) V)[y]`, and the two localizations invert the
same elements). -/
theorem nonempty_ringEquiv_gaussLoc_succ [IsLocalRing V] (n : ℕ) :
    Nonempty (GaussLoc V (n + 1) ≃+* GaussLoc (GaussLoc V n) 1) := by
  let σ : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (by omega))
  let e : MvPolynomial (Fin (n + 1)) V ≃ₐ[V] MvPolynomial (Fin 1) (MvPolynomial (Fin n) V) :=
    (MvPolynomial.renameEquiv V σ.symm).trans (MvPolynomial.sumAlgEquiv V (Fin 1) (Fin n))
  have hmap : gaussIdeal (Fin 1) (gaussIdeal (Fin n) (maximalIdeal V)) =
      (gaussIdeal (Fin (n + 1)) (maximalIdeal V)).map (e.toRingEquiv : _ →+* _) := by
    unfold gaussIdeal
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    refine RingHom.ext fun r => ?_
    exact (e.commutes r).symm
  obtain ⟨e₁⟩ := nonempty_ringEquiv_localization_atPrime_of_ringEquiv e.toRingEquiv _ _ hmap
  obtain ⟨e₂⟩ := nonempty_ringEquiv_localization_gaussIdeal (D := MvPolynomial (Fin n) V)
    (Fin 1) (gaussIdeal (Fin n) (maximalIdeal V))
  exact ⟨e₁.trans e₂⟩

/-- **Localizing the base.** For a prime `𝔭` of a domain `D`,
`D[x₁,…,xₙ]_{𝔭D[x]} ≅ (D_𝔭)(x₁,…,xₙ)`. -/
theorem nonempty_ringEquiv_gaussLoc_localization (D : Type u) [CommRing D] [IsDomain D]
    (𝔭 : Ideal D) [𝔭.IsPrime] (n : ℕ) :
    Nonempty (Localization.AtPrime (gaussIdeal (Fin n) 𝔭) ≃+*
      GaussLoc (Localization.AtPrime 𝔭) n) :=
  nonempty_ringEquiv_localization_gaussIdeal (Fin n) 𝔭

omit [IsDomain V] in
/-- **Residue field of `V(x)`.** The residue field of `V(x₁,…,xₙ)` is `Frac(κ[x₁,…,xₙ])`, where
`κ` is the residue field of `V`. -/
theorem nonempty_ringEquiv_residueField_gaussLoc [IsLocalRing V] (n : ℕ) :
    Nonempty (ResidueField (GaussLoc V n) ≃+*
      FractionRing (MvPolynomial (Fin n) (ResidueField V))) := by
  let e : MvPolynomial (Fin n) V ⧸ gaussIdeal (Fin n) (maximalIdeal V) ≃+*
      MvPolynomial (Fin n) (ResidueField V) :=
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin n) (maximalIdeal V)).symm.toRingEquiv
  exact ⟨IsFractionRing.ringEquivOfRingEquiv e⟩

omit [IsDomain V] in
theorem map_gaussIdeal_eq_map [IsLocalRing V] (𝔭 : Ideal V) (n : ℕ) :
    Ideal.map (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n)) (gaussIdeal (Fin n) 𝔭) =
      Ideal.map (algebraMap V (GaussLoc V n)) 𝔭 := by
  exact Ideal.map_map (MvPolynomial.C : V →+* MvPolynomial (Fin n) V)
    (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n))

omit [IsDomain V] in
theorem disjoint_gaussIdeal_primeCompl [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    Disjoint ((gaussIdeal (Fin n) (maximalIdeal V)).primeCompl : Set (MvPolynomial (Fin n) V))
      (gaussIdeal (Fin n) 𝔭 : Set (MvPolynomial (Fin n) V)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hx (Ideal.map_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hx')

omit [IsDomain V] in
/-- `𝔭V(x)` is prime in `V(x₁,…,xₙ)` for a prime `𝔭` of `V`. -/
instance isPrime_map_algebraMap_gaussLoc [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    (Ideal.map (algebraMap V (GaussLoc V n)) 𝔭).IsPrime := by
  rw [← map_gaussIdeal_eq_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint
    (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl _ _ inferInstance
    (disjoint_gaussIdeal_primeCompl V 𝔭 n)

omit [IsDomain V] in
theorem comap_map_algebraMap_gaussLoc [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    Ideal.comap (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n))
      (Ideal.map (algebraMap V (GaussLoc V n)) 𝔭) = gaussIdeal (Fin n) 𝔭 := by
  rw [← map_gaussIdeal_eq_map]
  exact IsLocalization.under_map_of_isPrime_disjoint
    (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl _ inferInstance
    (disjoint_gaussIdeal_primeCompl V 𝔭 n)

/-- **`V(x)_{𝔭V(x)} ≅ V_𝔭(x)`.** For a prime `𝔭` of the local domain `V`, localizing `V(x₁,…,xₙ)`
at the prime `𝔭V(x)` gives `(V_𝔭)(x₁,…,xₙ)` (composite of localizations,
`D[x]_{𝔭D[x]} ≅ (D_𝔭)(x)` of `nonempty_ringEquiv_gaussLoc_localization`). -/
theorem nonempty_ringEquiv_localization_map_gaussLoc [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime]
    (n : ℕ) :
    Nonempty (Localization.AtPrime (Ideal.map (algebraMap V (GaussLoc V n)) 𝔭) ≃+*
      GaussLoc (Localization.AtPrime 𝔭) n) := by
  obtain ⟨e₂⟩ := nonempty_ringEquiv_gaussLoc_localization V 𝔭 n
  let e₁ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl
    (Ideal.map (algebraMap V (GaussLoc V n)) 𝔭)
  have hc := comap_map_algebraMap_gaussLoc V 𝔭 n
  obtain ⟨e₃⟩ := nonempty_ringEquiv_localization_atPrime_of_ringEquiv (RingEquiv.refl _)
    (gaussIdeal (Fin n) 𝔭)
    (Ideal.comap (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n))
      (Ideal.map (algebraMap V (GaussLoc V n)) 𝔭))
    (by rw [hc]; exact (Ideal.map_id _).symm)
  exact ⟨e₁.symm.toRingEquiv.trans (e₃.symm.trans e₂)⟩

omit [IsDomain V] in
/-- The quotient of a local ring by a prime ideal is local. -/
instance isLocalRing_quotient [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] : IsLocalRing (V ⧸ 𝔭) :=
  .of_surjective' _ Ideal.Quotient.mk_surjective

omit [IsDomain V] in
theorem quotient_mk_mem_maximalIdeal_iff [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (x : V) :
    Ideal.Quotient.mk 𝔭 x ∈ maximalIdeal (V ⧸ 𝔭) ↔ x ∈ maximalIdeal V := by
  have hle : 𝔭 ≤ maximalIdeal V := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  constructor
  · intro h
    by_contra hx
    exact (IsLocalRing.mem_maximalIdeal _).1 h
      ((IsLocalRing.notMem_maximalIdeal.1 hx).map _)
  · intro hx
    by_contra h
    obtain ⟨y, hy⟩ := (IsLocalRing.notMem_maximalIdeal.1 h).exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq] at hy
    have h1 : (1 : V) = x * y - (x * y - 1) :=
      by ring
    exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).2
      (h1 ▸ sub_mem (Ideal.mul_mem_right _ _ hx) (hle hy)))

omit [IsDomain V] in
theorem gaussIdeal_eq_comap_map_quotient [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    gaussIdeal (Fin n) (maximalIdeal V) = (gaussIdeal (Fin n) (maximalIdeal (V ⧸ 𝔭))).comap
      (MvPolynomial.map (Ideal.Quotient.mk 𝔭) : MvPolynomial (Fin n) V →+* _) := by
  ext f
  rw [Ideal.mem_comap, mem_gaussIdeal_iff, mem_gaussIdeal_iff]
  refine forall_congr' fun d => ?_
  rw [MvPolynomial.coeff_map, quotient_mk_mem_maximalIdeal_iff]

omit [IsDomain V] in
/-- **Reduction mod `𝔭`.** The ring map `V(x) → (V/𝔭)(x)` induced by `V[x] → (V/𝔭)[x]`. -/
noncomputable def gaussLocQuotientMap [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    GaussLoc V n →+* GaussLoc (V ⧸ 𝔭) n :=
  Localization.localRingHom _ _ (MvPolynomial.map (Ideal.Quotient.mk 𝔭))
    (gaussIdeal_eq_comap_map_quotient V 𝔭 n)

omit [IsDomain V] in
theorem gaussLocQuotientMap_surjective [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    Function.Surjective (gaussLocQuotientMap V 𝔭 n) := by
  intro z
  obtain ⟨⟨g, t⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin n) (maximalIdeal (V ⧸ 𝔭))).primeCompl z
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk 𝔭)
    Ideal.Quotient.mk_surjective g
  obtain ⟨s, hs⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk 𝔭)
    Ideal.Quotient.mk_surjective (t : MvPolynomial (Fin n) (V ⧸ 𝔭))
  have hs' : s ∈ (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl := by
    intro h
    rw [gaussIdeal_eq_comap_map_quotient V 𝔭 n, SetLike.mem_coe, Ideal.mem_comap] at h
    exact t.property (by simpa [hs] using h)
  refine ⟨IsLocalization.mk' _ f ⟨s, hs'⟩, ?_⟩
  simp only [gaussLocQuotientMap, Localization.localRingHom_mk']
  congr 2

omit [IsDomain V] in
/-- The kernel of reduction mod `𝔭` is `𝔭V(x)`. -/
theorem ker_gaussLocQuotientMap [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime] (n : ℕ) :
    RingHom.ker (gaussLocQuotientMap V 𝔭 n) = Ideal.map (algebraMap V (GaussLoc V n)) 𝔭 := by
  ext z
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin n) (maximalIdeal V)).primeCompl z
  have h1 : IsLocalization.mk' (GaussLoc V n) f s ∈ Ideal.map (algebraMap V (GaussLoc V n)) 𝔭 ↔
      f ∈ gaussIdeal (Fin n) 𝔭 := by
    rw [← comap_map_algebraMap_gaussLoc V 𝔭 n, Ideal.mem_comap]
    constructor
    · intro h
      have := Ideal.mul_mem_right (algebraMap (MvPolynomial (Fin n) V) (GaussLoc V n) s) _ h
      rwa [IsLocalization.mk'_spec] at this
    · intro h
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ h
  have h2 : RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk 𝔭) :
      MvPolynomial (Fin n) V →+* _) = gaussIdeal (Fin n) 𝔭 := by
    ext g
    rw [RingHom.mem_ker, mem_gaussIdeal_iff, MvPolynomial.ext_iff]
    simp [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  rw [h1, RingHom.mem_ker, gaussLocQuotientMap, Localization.localRingHom_mk',
    IsLocalization.mk'_eq_zero_iff, ← h2, RingHom.mem_ker]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    have hm0 : m ≠ 0 := fun h0 => by
      rw [h0] at hm
      exact hm (zero_mem _)
    exact (mul_eq_zero.1 h).resolve_left hm0
  · intro h
    exact ⟨1, by simp [h]⟩

omit [IsDomain V] in
/-- **`V(x)/𝔭V(x) ≅ (V/𝔭)(x)`** (in particular `V(x)/𝔭V(x)` embeds in `(V/𝔭)(x)`; every element
of `(V/𝔭)(x)` lifts because a unit coefficient of `V/𝔭` lifts to a unit of the local ring `V`). -/
theorem nonempty_ringEquiv_quotient_map_gaussLoc [IsLocalRing V] (𝔭 : Ideal V) [𝔭.IsPrime]
    (n : ℕ) :
    Nonempty (GaussLoc V n ⧸ Ideal.map (algebraMap V (GaussLoc V n)) 𝔭 ≃+*
      GaussLoc (V ⧸ 𝔭) n) :=
  ⟨(Ideal.quotEquivOfEq (ker_gaussLocQuotientMap V 𝔭 n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (gaussLocQuotientMap_surjective V 𝔭 n))⟩

end DartLean
