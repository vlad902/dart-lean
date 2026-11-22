module

public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.Completion.CohenFiniteSubring
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Exponent

@[expose] public section

universe u

namespace DartLean

open scoped nonZeroDivisors

/-!
# The core of Tate's theorem

The purely inseparable heart of Stacks [032P](https://stacks.math.columbia.edu/tag/032P)
(Algebra, Lemma 10.161.16).
-/

section TateGeneric

/-- Lifting generators: if `S ⧸ I` is a finite `R`-module, finitely many elements of `S` span `S`
over `R` modulo `I`. -/
private theorem exists_finset_span_sup_eq_top_of_finite_quotient {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (I : Ideal S) [hfin : Module.Finite R (S ⧸ I)] :
    ∃ G : Finset S, Submodule.span R (G : Set S) ⊔ Submodule.restrictScalars R I = ⊤ := by
  classical
  obtain ⟨Gq, hGq⟩ := Module.finite_def.mp hfin
  choose g hg using fun z : S ⧸ I => Ideal.Quotient.mk_surjective (I := I) z
  refine ⟨Gq.image g, le_antisymm le_top fun s _ => ?_⟩
  have hmks : Ideal.Quotient.mk I s ∈ Submodule.span R (Gq : Set (S ⧸ I)) :=
    hGq ▸ Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hmks
  set t : S := ∑ z ∈ Gq, f z • g z with ht
  have hmkt : Ideal.Quotient.mk I t = Ideal.Quotient.mk I s := by
    rw [ht, map_sum, ← hf]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Algebra.smul_def (f z) (g z), map_mul, hg z]
    exact (Algebra.smul_def (f z) z).symm
  refine Submodule.mem_sup.mpr ⟨t, ?_, s - t, ?_, by ring⟩
  · refine Submodule.sum_mem _ fun z hz => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by
      simpa using Finset.mem_image_of_mem g hz))
  · change s - t ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmkt, sub_self]

/-- The `y`-adic expansion: generators of `S` over `R` modulo `y` give generators modulo `x = y^Q`,
so `S ⧸ x S` is a finite `R`-module. -/
private theorem finite_quotient_of_span_sup_eq_top {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (x : R) (y' : S) (Q : ℕ) (hxy : algebraMap R S x = y' ^ Q) (G : Finset S)
    (hG : Submodule.span R (G : Set S) ⊔ Submodule.restrictScalars R (Ideal.span {y'}) = ⊤) :
    Module.Finite R (S ⧸ (Ideal.span {x} • ⊤ : Submodule R S)) := by
  classical
  have hstep : ∀ n : ℕ, ∃ T : Finset S, Submodule.span R (T : Set S) ⊔
      Submodule.restrictScalars R (Ideal.span {y' ^ n}) = ⊤ := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
        obtain ⟨T, hT⟩ := ih
        refine ⟨T ∪ G.image (fun g => y' ^ n * g), le_antisymm le_top ?_⟩
        have hmul : Submodule.restrictScalars R (Ideal.span {y' ^ n}) ≤
            Submodule.span R ((G.image (fun g => y' ^ n * g) : Finset S) : Set S) ⊔
              Submodule.restrictScalars R (Ideal.span {y' ^ (n + 1)}) := by
          intro z hz
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
            (show z ∈ Ideal.span {y' ^ n} from hz)
          have htmem : t ∈ Submodule.span R (G : Set S) ⊔
              Submodule.restrictScalars R (Ideal.span {y'}) := hG ▸ Submodule.mem_top
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htmem
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (show b ∈ Ideal.span {y'} from hb)
          refine Submodule.mem_sup.mpr ⟨y' ^ n * a, ?_, y' ^ n * b, ?_, by rw [ht, ← hab]; ring⟩
          · rw [Finset.coe_image]
            have hmem : y' ^ n * a ∈ Submodule.map (LinearMap.mulLeft R (y' ^ n))
                (Submodule.span R (G : Set S)) := ⟨a, ha, rfl⟩
            rw [Submodule.map_span] at hmem
            exact hmem
          · change y' ^ n * b ∈ Ideal.span {y' ^ (n + 1)}
            exact Ideal.mem_span_singleton.mpr ⟨c, by rw [hc]; ring⟩
        calc (⊤ : Submodule R S)
            = Submodule.span R (T : Set S) ⊔
              Submodule.restrictScalars R (Ideal.span {y' ^ n}) := hT.symm
          _ ≤ Submodule.span R (T : Set S) ⊔
              (Submodule.span R ((G.image (fun g => y' ^ n * g) : Finset S) : Set S) ⊔
                Submodule.restrictScalars R (Ideal.span {y' ^ (n + 1)})) := sup_le_sup_left hmul _
          _ = Submodule.span R ((T ∪ G.image (fun g => y' ^ n * g) : Finset S) : Set S) ⊔
              Submodule.restrictScalars R (Ideal.span {y' ^ (n + 1)}) := by
                rw [Finset.coe_union, Submodule.span_union, sup_assoc]
  obtain ⟨T, hT⟩ := hstep Q
  have hxN : (Ideal.span {x} • (⊤ : Submodule R S)) =
      Submodule.restrictScalars R (Ideal.span {(y' ^ Q : S)}) := by
    rw [Ideal.smul_top_eq_map, Ideal.map_span, Set.image_singleton, hxy]
  refine Module.finite_def.mpr ⟨T.image (Ideal.span {x} • (⊤ : Submodule R S)).mkQ, ?_⟩
  rw [Finset.coe_image, ← Submodule.map_span, Submodule.map_mkQ_eq_top, hxN, sup_comm, hT]

/-- Steps (1)–(2) of Tate's lemma over an abstract `R`-algebra `S ↪ L`: the residue extension
`S ⧸ y'S` of `R ⧸ xR` has rank at most `[L : K]`, so it is finite by N-2, and lifting its
generators spans `S` over `R` modulo `y'`. -/
private theorem exists_finset_span_sup_span_eq_top {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {K L : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Finite K L]
    {x : R} [IsHausdorff (Ideal.span {x}) R] (hxp : (Ideal.span {x}).IsPrime)
    (hN2 : IsN2 (R ⧸ Ideal.span {x})) (hxL : algebraMap R L x ≠ 0)
    {S : Type u} [CommRing S] [Algebra R S] (ι : S →ₐ[R] L) (hι : Function.Injective ι)
    {y' : S} (hyprime : Prime y') (hcomap : ∀ r : R, y' ∣ algebraMap R S r ↔ x ∣ r)
    {Q : ℕ} (hQ : 0 < Q) (φ : S → R) (hφS : ∀ t : S, algebraMap R S (φ t) = t ^ Q) :
    ∃ G : Finset S, Submodule.span R (G : Set S) ⊔
      Submodule.restrictScalars R (Ideal.span {y'}) = ⊤ := by
  classical
  have hspany : (Ideal.span {y'} : Ideal S).IsPrime :=
    (Ideal.span_singleton_prime hyprime.ne_zero).mpr hyprime
  have hRbdom : IsDomain (R ⧸ Ideal.span {x}) := Ideal.Quotient.isDomain _
  have hSbdom : IsDomain (S ⧸ (Ideal.span {y'} : Ideal S)) := Ideal.Quotient.isDomain _
  have hRbnoeth : IsNoetherianRing (R ⧸ Ideal.span {x}) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hkerψ : ∀ r ∈ Ideal.span {x},
      (Ideal.Quotient.mk (Ideal.span {y'})) (algebraMap R S r) = 0 := by
    intro r hr
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (hcomap r).2 (Ideal.mem_span_singleton.mp hr)
  let ψ : (R ⧸ Ideal.span {x}) →+* (S ⧸ (Ideal.span {y'} : Ideal S)) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap R S)) hkerψ
  let _ : Algebra (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {y'} : Ideal S)) := ψ.toAlgebra
  have hψinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr ?_
    intro r hr
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    have : algebraMap R S r ∈ Ideal.span {y'} := Ideal.Quotient.eq_zero_iff_mem.mp hr
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (hcomap r).1 (Ideal.mem_span_singleton.mp this)
  have _ : FaithfulSMul (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {y'} : Ideal S)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hψinj
  have _ : IsScalarTower R (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {y'} : Ideal S)) :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  have _ : Algebra.IsIntegral (R ⧸ Ideal.span {x})
      (S ⧸ (Ideal.span {y'} : Ideal S)) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Polynomial.X ^ Q - Polynomial.C (Ideal.Quotient.mk (Ideal.span {x}) (φ t)),
      Polynomial.monic_X_pow_sub_C _ hQ.ne', ?_⟩
    have : (algebraMap (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {y'} : Ideal S)))
        (Ideal.Quotient.mk (Ideal.span {x}) (φ t)) =
        Ideal.Quotient.mk (Ideal.span {y'}) (algebraMap R S (φ t)) := rfl
    simp [this, hφS t, ← map_pow]
  -- the rank bound
  have hrk : ∀ (n : ℕ) (v : Fin n → (S ⧸ (Ideal.span {y'} : Ideal S))),
      LinearIndependent (R ⧸ Ideal.span {x}) v → n ≤ Module.finrank K L := by
    intro n v hv
    choose w hw using fun i : Fin n => Ideal.Quotient.mk_surjective (I := (Ideal.span {y'} : Ideal S)) (v i)
    have hindep : LinearIndependent K fun i : Fin n => ι (w i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      obtain ⟨i₀, hi₀⟩ := hne
      -- clear denominators
      obtain ⟨e, he⟩ := IsLocalization.exist_integer_multiples_of_finite (S := K) (R⁰) c
      simp only [IsLocalization.IsInteger] at he
      choose c' hc' using he
      have hcL : ∀ i, algebraMap R L (c' i) = algebraMap K L ((e : R) • c i) := by
        intro i
        rw [← hc' i, ← IsScalarTower.algebraMap_apply]
      have hsum : ∑ i, algebraMap R L (c' i) * ι (w i) = 0 := by
        have : ∑ i, algebraMap K L ((e : R) • c i) * ι (w i) =
            algebraMap K L (algebraMap R K (e : R)) * ∑ i, algebraMap K L (c i) *
              ι (w i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, map_mul]
          ring
        simp only [hcL, this]
        have hc2 : ∑ i, algebraMap K L (c i) * ι (w i) = 0 := by
          rw [← hc]
          exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm
        rw [hc2, mul_zero]
      have hc'ne : ∃ i, c' i ≠ 0 := by
        refine ⟨i₀, fun h => hi₀ ?_⟩
        have := hc' i₀
        rw [h, map_zero] at this
        have he0 : algebraMap R K (e : R) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.coe_ne_zero e)
        rw [Algebra.smul_def] at this
        exact (mul_eq_zero.mp this.symm).resolve_left he0
      -- divide out the largest power of `x`
      have hbdd : ∃ k : ℕ, ¬ ∀ i, x ^ k ∣ c' i := by
        obtain ⟨i₁, hi₁⟩ := hc'ne
        by_contra hall
        push Not at hall
        refine hi₁ (IsHausdorff.haus' (I := Ideal.span {x}) (M := R) (c' i₁) fun k => ?_)
        rw [SModEq.zero, Ideal.smul_top_eq_map]
        change c' i₁ ∈ Ideal.map (algebraMap R R) ((Ideal.span {x}) ^ k)
        rw [Algebra.algebraMap_self, Ideal.map_id, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr (hall k i₁)
      classical
      set N := Nat.find hbdd with hN
      have hN0 : N ≠ 0 := by
        intro h
        have hspec := Nat.find_spec hbdd
        rw [← hN, h] at hspec
        exact hspec (fun i => by simp)
      obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_ne_zero hN0).symm⟩
      have hPm : ∀ i, x ^ m ∣ c' i := by
        by_contra hcon
        exact absurd (Nat.find_min hbdd (m := m) (by rw [← hN, hm]; exact Nat.lt_succ_self m)) (by simpa using hcon)
      have hPN : ¬ ∀ i, x ^ (m + 1) ∣ c' i := by rw [← hm, hN]; exact Nat.find_spec hbdd
      choose ee hee using hPm
      have hnotall : ∃ i, ¬ x ∣ ee i := by
        by_contra hcon
        push Not at hcon
        refine hPN fun i => ?_
        obtain ⟨u, hu⟩ := hcon i
        exact ⟨u, by rw [hee i, hu]; ring⟩
      -- cancel `x^m`
      have hsum2 : ∑ i, algebraMap R S (ee i) * w i = 0 := by
        have hxm : algebraMap R L (x ^ m) ≠ 0 := by
          simpa [map_pow] using pow_ne_zero m hxL
        have : algebraMap R L (x ^ m) * ∑ i, algebraMap R L (ee i) * ι (w i) = 0 := by
          rw [Finset.mul_sum, ← hsum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hee i, map_mul]
          ring
        have hz : ∑ i, algebraMap R L (ee i) * ι (w i) = 0 :=
          (mul_eq_zero.mp this).resolve_left hxm
        apply hι
        rw [map_sum, map_zero]
        simpa only [map_mul, AlgHom.commutes] using hz
      -- reduce mod `y'`
      have hred : ∑ i, (Ideal.Quotient.mk (Ideal.span {x}) (ee i)) • v i = 0 := by
        have hq := congrArg (Ideal.Quotient.mk (Ideal.span {y'})) hsum2
        rw [map_sum, map_zero] at hq
        rw [← hq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, hw i]
        rfl
      obtain ⟨i₂, hi₂⟩ := hnotall
      exact hi₂ (Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp ((Fintype.linearIndependent_iff.mp hv) _ hred i₂)))
    simpa using hindep.fintype_card_le_finrank
  have hfinRb : Module.Finite (R ⧸ Ideal.span {x})
      (S ⧸ (Ideal.span {y'} : Ideal S)) :=
    finite_of_isN2_of_rank_le hN2 (Module.finrank K L) hrk
  have hfinRq : Module.Finite R (R ⧸ Ideal.span {x}) :=
    Module.Finite.of_surjective (Algebra.linearMap R (R ⧸ Ideal.span {x}))
      Ideal.Quotient.mk_surjective
  have hfinR : Module.Finite R (S ⧸ (Ideal.span {y'} : Ideal S)) :=
    Module.Finite.trans (R ⧸ Ideal.span {x}) _
  exact exists_finset_span_sup_eq_top_of_finite_quotient _

end TateGeneric

section TateCore

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
variable {x : R} {K L : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

omit [IsDomain R] [IsNoetherianRing R] in
/-- Under the hypotheses of Tate's lemma, every element of the integral closure `S` of `R` in `L`
has its `Q`-th power in `R`: it lies in `K` because `L^Q ⊆ K`, and it is integral over the
integrally closed ring `R`. -/
theorem exists_pow_eq_algebraMap (Q : ℕ) (hLQ : ∀ z : L, ∃ c : K, z ^ Q = algebraMap K L c)
    (s : ↥(integralClosure R L)) : ∃ r : R, algebraMap R L r = (s : L) ^ Q := by
  obtain ⟨c, hc⟩ := hLQ (s : L)
  have hsint : IsIntegral R ((s : L) ^ Q) := s.property.pow Q
  rw [hc] at hsint
  have hcint : IsIntegral R c :=
    hsint.tower_bot (algebraMap K L).injective
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hcint
  exact ⟨r, by rw [IsScalarTower.algebraMap_apply R K L, hr, ← hc]⟩

variable (x) in
/-- **The core of Tate's theorem** (Stacks [032P](https://stacks.math.columbia.edu/tag/032P)).
Under the hypotheses of Lemma 10.161.16, with `L / K` finite and *purely inseparable* of exponent
dividing `Q` and containing a `Q`-th root `y` of `x`, the integral closure of `R` in `L` is a
finite `R`-module. -/
theorem finite_integralClosure_of_exists_pow (hx0 : x ≠ 0)
    [IsAdicComplete (Ideal.span {x}) R] (hxp : (Ideal.span {x}).IsPrime)
    (hN2 : IsN2 (R ⧸ Ideal.span {x})) [Module.Finite K L]
    (Q : ℕ) (hQ : 0 < Q) (hLQ : ∀ z : L, ∃ c : K, z ^ Q = algebraMap K L c)
    (y : L) (hy : y ^ Q = algebraMap R L x) :
    Module.Finite R ↥(integralClosure R L) := by
  classical
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hxL : algebraMap R L x ≠ 0 := fun h => hx0 (hRL (by simpa using h))
  set S : Subalgebra R L := integralClosure R L with hSdef
  choose φ hφ using exists_pow_eq_algebraMap (R := R) (L := L) Q hLQ
  have hφmul : ∀ s t : ↥S, φ (s * t) = φ s * φ t := by
    intro s t
    apply hRL
    rw [hφ, map_mul, hφ, hφ]
    push_cast
    ring
  have hφone : φ 1 = 1 := by apply hRL; rw [hφ]; simp
  -- `y` is integral over `R`
  have hyS : y ∈ S := by
    refine ⟨Polynomial.X ^ Q - Polynomial.C x, Polynomial.monic_X_pow_sub_C x hQ.ne', ?_⟩
    simp [hy]
  set y' : ↥S := ⟨y, hyS⟩ with hy'def
  have hyL : ((y' : ↥S) : L) = y := rfl
  have hφy : φ y' = x := hRL (by rw [hφ, hyL, hy])
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hQ.ne'] at hy
    exact hxL hy.symm
  have hdvd : ∀ s : ↥S, y' ∣ s ↔ x ∣ φ s := by
    intro s
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨φ t, by rw [hφmul, hφy]⟩
    · rintro ⟨r, hr⟩
      have htQ : ((s : L) / y) ^ Q = algebraMap R L r := by
        rw [div_pow, hy, ← hφ s, hr, map_mul]
        field_simp
      have htS : ((s : L) / y) ∈ S := by
        refine ⟨Polynomial.X ^ Q - Polynomial.C r, Polynomial.monic_X_pow_sub_C r hQ.ne', ?_⟩
        simp [htQ]
      refine ⟨⟨(s : L) / y, htS⟩, ?_⟩
      ext
      change (s : L) = y * ((s : L) / y)
      field_simp
  -- `φ` of an element of `R` is its `Q`-th power, so `y' S ∩ R = x R`
  have hφalg : ∀ r : R, φ (algebraMap R ↥S r) = r ^ Q := by
    intro r
    apply hRL
    rw [hφ, map_pow]
    rfl
  have hxprime : Prime x := by
    rw [← Ideal.span_singleton_prime hx0]; exact hxp
  have hcomap : ∀ r : R, y' ∣ (algebraMap R ↥S r) ↔ x ∣ r := by
    intro r
    rw [hdvd, hφalg]
    exact ⟨fun h => hxprime.dvd_of_dvd_pow h, fun h => h.trans (dvd_pow_self r hQ.ne')⟩
  -- `y'` is a prime element of `S`
  have hy'0 : y' ≠ 0 := fun h => hy0 (by simpa [hy'def, Subtype.ext_iff] using h)
  have hy'unit : ¬ IsUnit y' := by
    intro h
    have : x ∣ φ 1 := (hdvd 1).1 (isUnit_iff_forall_dvd.mp h 1)
    rw [hφone] at this
    exact hxp.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self x)
      (isUnit_of_dvd_one this))
  have hyprime : Prime y' := by
    refine ⟨hy'0, hy'unit, fun a b hab => ?_⟩
    have := (hdvd _).1 hab
    rw [hφmul] at this
    rcases hxprime.2.2 _ _ this with h | h
    · exact Or.inl ((hdvd a).2 h)
    · exact Or.inr ((hdvd b).2 h)
  -- `x` becomes `y'^Q` in `S`
  have hxy : algebraMap R ↥S x = y' ^ Q := by
    ext
    change algebraMap R L x = y ^ Q
    exact hy.symm
  -- the `x`-adic topology on `S` is Hausdorff
  have hhaus : IsHausdorff (Ideal.span {x}) ↥S := by
    refine ⟨fun z hz => ?_⟩
    have hdvdn : ∀ n : ℕ, x ^ n ∣ φ z := by
      intro n
      have hzn := hz n
      rw [SModEq.zero, Ideal.smul_top_eq_map] at hzn
      have hzn' : z ∈ Ideal.map (algebraMap R ↥S) ((Ideal.span {x}) ^ n) := hzn
      rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
        Ideal.mem_span_singleton] at hzn'
      obtain ⟨t, ht⟩ := hzn'
      exact dvd_trans (dvd_pow_self (x ^ n) hQ.ne') ⟨φ t, by rw [ht, hφmul, hφalg]⟩
    have hφz : φ z = 0 := by
      refine (IsHausdorff.haus' (I := Ideal.span {x}) (M := R) (φ z) fun n => ?_)
      rw [SModEq.zero, Ideal.smul_top_eq_map]
      change φ z ∈ Ideal.map (algebraMap R R) ((Ideal.span {x}) ^ n)
      rw [Algebra.algebraMap_self, Ideal.map_id, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr (hdvdn n)
    have : (z : L) ^ Q = 0 := by rw [← hφ z, hφz, map_zero]
    have : (z : L) = 0 := pow_eq_zero_iff hQ.ne' |>.mp this
    exact Subtype.ext this
  -- (2) generators of `S` over `R` modulo `y' S`
  have hφS : ∀ t : ↥S, algebraMap R ↥S (φ t) = t ^ Q := by
    intro t
    apply Subtype.ext
    change algebraMap R L (φ t) = ((t : L) ^ Q)
    exact hφ t
  obtain ⟨G, hG⟩ := exists_finset_span_sup_span_eq_top (K := K) hxp hN2 hxL S.val
    Subtype.val_injective hyprime hcomap hQ φ hφS
  -- (3) the `y'`-adic expansion and (4) the complete Nakayama lemma (Stacks 031D)
  have hfinq : Module.Finite R (↥S ⧸ (Ideal.span {x} • ⊤ : Submodule R ↥S)) :=
    finite_quotient_of_span_sup_eq_top x y' Q hxy G hG
  exact finite_of_isPrecomplete_of_isHausdorff (Ideal.span {x}) hfinq

/-! ### Enlarging `L` so that `x` acquires a `Q`-th root -/

variable (x) in
/-- **Tate's lemma for a purely inseparable extension.**  Stacks' "by enlarging `L` if necessary we
may assume there exists an element `y ∈ L` such that `y^q = x`" step, carried out inside an
algebraic closure of `L`: with `n` the exponent of `L / K` and `Q = p^(n+n)`, the field
`L' = L(x^{1/Q})` is still finite and purely inseparable over `K` *and* has `(L')^Q ⊆ K`, because
`{z | z^Q ∈ K}` is an intermediate field of `Ω / L` containing `x^{1/Q}`. -/
theorem finite_integralClosure_of_isPurelyInseparable (hx0 : x ≠ 0)
    [IsAdicComplete (Ideal.span {x}) R] (hxp : (Ideal.span {x}).IsPrime)
    (hN2 : IsN2 (R ⧸ Ideal.span {x})) (p : ℕ) [Fact p.Prime] [CharP K p]
    [Module.Finite K L] [IsPurelyInseparable K L] :
    Module.Finite R ↥(integralClosure R L) := by
  classical
  have hpprime : Nat.Prime p := Fact.out
  have _ : FiniteDimensional K L := inferInstance
  have _ : ExpChar K p := ExpChar.prime hpprime
  set Ω := AlgebraicClosure L with hΩ
  have _ : CharP Ω p :=
    charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have _ : IsScalarTower R K Ω := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R L Ω, IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply K L Ω]
  set n := IsPurelyInseparable.exponent K L with hndef
  set Q := p ^ (n + n) with hQdef
  have hQ : 0 < Q := pow_pos hpprime.pos _
  have hpowsplit : ∀ {M : Type u} [CommRing M] (z : M), z ^ Q = (z ^ p ^ n) ^ p ^ n := by
    intro M _ z
    rw [hQdef, pow_add, pow_mul]
  -- the `Q`-th root of `x` in `Ω`
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R Ω x) hQ
  -- `{z : Ω | z ^ Q ∈ K}` is an intermediate field of `Ω / L`
  set E : IntermediateField L Ω :=
    { carrier := {z : Ω | z ^ Q ∈ (algebraMap K Ω).range}
      mul_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c * d, by rw [map_mul, hc, hd, mul_pow]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, by rw [map_add, hc, hd, ← add_pow_char_pow a b p (n + n)]⟩
      zero_mem' := ⟨0, by simp [zero_pow hQ.ne']⟩
      algebraMap_mem' := by
        intro l
        change (algebraMap L Ω l) ^ Q ∈ (algebraMap K Ω).range
        obtain ⟨c, hc⟩ := IsPurelyInseparable.exponent_def' K p l
        refine ⟨c ^ p ^ n, ?_⟩
        rw [← map_pow, hpowsplit l, ← hc, ← map_pow, ← IsScalarTower.algebraMap_apply K L Ω]
      inv_mem' := by
        rintro a ⟨c, hc⟩
        exact ⟨c⁻¹, by rw [map_inv₀, hc, ← inv_pow]⟩ } with hEdef
  have hyE : y ∈ E := by
    change y ^ Q ∈ (algebraMap K Ω).range
    rw [hy]
    exact ⟨algebraMap R K x, by rw [← IsScalarTower.algebraMap_apply]⟩
  -- `L' = L(y)` sits inside `E`, is finite over `K`, and has `(L')^Q ⊆ K`
  set L' := IntermediateField.adjoin L ({y} : Set Ω) with hL'def
  have hle : L' ≤ E := IntermediateField.adjoin_le_iff.mpr (by simpa using hyE)
  have hyint : IsIntegral L y := by
    refine ⟨Polynomial.X ^ Q - Polynomial.C (algebraMap R L x),
      Polynomial.monic_X_pow_sub_C _ hQ.ne', ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hy,
      ← IsScalarTower.algebraMap_apply R L Ω, sub_self]
  have _ : IsScalarTower R K ↥L' := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R L ↥L', IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply K L ↥L']
  have _ : FiniteDimensional L ↥L' := IntermediateField.adjoin.finiteDimensional hyint
  have _ : Module.Finite K ↥L' := Module.Finite.trans L ↥L'
  have hyL' : y ∈ L' := IntermediateField.subset_adjoin L {y} rfl
  have hLQ' : ∀ z : ↥L', ∃ c : K, z ^ Q = algebraMap K ↥L' c := by
    intro z
    obtain ⟨c, hc⟩ := hle z.property
    refine ⟨c, Subtype.ext ?_⟩
    push_cast
    rw [← hc]
    rfl
  have hyroot : (⟨y, hyL'⟩ : ↥L') ^ Q = algebraMap R ↥L' x := by
    refine Subtype.ext ?_
    push_cast
    rw [hy]
    rfl
  have hcore : Module.Finite R ↥(integralClosure R ↥L') :=
    finite_integralClosure_of_exists_pow (R := R) (K := K) (L := ↥L') x hx0 hxp hN2
      Q hQ hLQ' ⟨y, hyL'⟩ hyroot
  -- descend from `L'` to `L`
  have _ : IsNoetherian R ↥(integralClosure R ↥L') := inferInstance
  have hmem : ∀ z : ↥(integralClosure R L),
      algebraMap L ↥L' (z : L) ∈ integralClosure R ↥L' :=
    fun z => (z.property : IsIntegral R (z : L)).map (IsScalarTower.toAlgHom R L ↥L')
  have hnoeth : IsNoetherian R ↥(integralClosure R L) := by
    refine isNoetherian_of_injective
      (LinearMap.codRestrict (Subalgebra.toSubmodule (integralClosure R ↥L'))
        (((IsScalarTower.toAlgHom R L ↥L').toLinearMap).comp
          ((Subalgebra.toSubmodule (integralClosure R L)).subtype)) hmem) ?_
    intro a b hab
    exact Subtype.ext ((algebraMap L ↥L').injective (congrArg Subtype.val hab))
  exact Module.IsNoetherian.finite R _

end TateCore

end DartLean
