module

public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

universe u

namespace DartLean

/-! # A countable one-sided V ring is stably finite

**Proof** (`mul_comm_eq_one_of_countable_of_P_75_left`, mirrored to the left).  Let `R` be a left V
ring with `x y = 1 ≠ y x`, `e = 1 - y x`, and `eₙ = yⁿ e xⁿ` (`FPFRegular.shiftIdem`, pairwise
orthogonal idempotents).  For a simple left module `X` with `e X ≠ 0`, every family `(ξₙ)` with `ξₙ
∈ eₙ X` is realised as `(eₙ ξ)` for a single `ξ ∈ X`: the map `z ↦ ∑ᶠ (z eₙ) ξₙ` is `R`-linear on
the left ideal of `z` with `z eₙ = 0` for almost all `n`, and `X` is injective (Villamayor,
`P75.baer_of_simple`).  Since `eₙ X ≅ e X ≠ 0`, this embeds `Set ℕ` into `X`, which is a quotient of
`R`; so `R` is uncountable (Cantor).

* `exists_smul_eq_of_baer`: the realisation step, for any Baer module and any orthogonal family.
* `mul_comm_eq_one_of_countable_of_P_75_left`: a countable left V ring is Dedekind finite.
* `isStablyFiniteRing_of_countable_of_P_75_left`: the same for `Mₙ(R)` (`MP_2_P_75`).
* `not_P_75_left_of_countable`: a countable domain with `R a ∩ R b = 0` (`a, b ≠ 0`) is not a
  left V ring (Lawrence's cardinality argument; see the section below). -/

namespace VRingCountable

open FPFRegular

variable {R : Type u} [Ring R]

/-- **Realising a family along orthogonal idempotents.**  If `X` satisfies Baer's criterion and
`E` is a family of pairwise orthogonal elements, then for any `v : ℕ → X` there is `ξ` with
`E n • ξ = (E n * E n) • v n` for every `n`.  The map `z ↦ ∑ᶠ i, (z * E i) • v i` is `R`-linear on
the left ideal of all `z` with `z * E i = 0` for almost all `i`, which contains every `E n`. -/
theorem exists_smul_eq_of_baer {X : Type*} [AddCommGroup X] [Module R X] (hB : Module.Baer R X)
    (E : ℕ → R) (horth : ∀ i j, i ≠ j → E i * E j = 0) (v : ℕ → X) :
    ∃ ξ : X, ∀ n, E n • ξ = (E n * E n) • v n := by
  classical
  let L : Ideal R :=
    { carrier := {z | (Function.support fun i => z * E i).Finite}
      add_mem' := fun {a b} ha hb => by
        refine (ha.union hb).subset fun i hi => ?_
        by_contra hc
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
        exact hi (by simp [add_mul, hc.1, hc.2])
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        refine hz.subset fun i hi => ?_
        simp only [Function.mem_support, smul_eq_mul] at hi ⊢
        intro h0
        exact hi (by rw [mul_assoc, h0, mul_zero]) }
  have hsupp : ∀ z ∈ L, (Function.support fun i => (z * E i) • v i).Finite := fun z hz =>
    (show (Function.support fun i => z * E i).Finite from hz).subset fun i hi => by
      simp only [Function.mem_support] at hi ⊢
      intro h0
      exact hi (by rw [h0, zero_smul])
  let g : L →ₗ[R] X :=
    { toFun := fun z => ∑ᶠ i, ((z : R) * E i) • v i
      map_add' := fun a b => by
        simp only [Submodule.coe_add, add_mul, add_smul]
        exact finsum_add_distrib (hsupp a a.property) (hsupp b b.property)
      map_smul' := fun c z => by
        change ∑ᶠ i, ((c * z) * E i) • v i = c • ∑ᶠ i, ((z : R) * E i) • v i
        rw [← smulAddHom_apply, (smulAddHom R X c).map_finsum (hsupp z z.property)]
        simp only [smulAddHom_apply, mul_assoc, mul_smul] }
  obtain ⟨G, hG⟩ := hB L g
  refine ⟨G 1, fun n => ?_⟩
  have hEn : E n ∈ L := by
    refine (Set.finite_singleton n).subset fun i hi => ?_
    by_contra hc
    exact hi (horth n i (Ne.symm hc))
  have h1 : E n • G 1 = G (E n) := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h1, hG _ hEn]
  change ∑ᶠ i, (E n * E i) • v i = _
  rw [finsum_eq_single _ n fun i hi => by rw [horth n i (Ne.symm hi), zero_smul]]

/-- **A countable left V ring is Dedekind finite.** -/
theorem mul_comm_eq_one_of_countable_of_P_75_left [Countable R] (hV : P_75.left R) {x y : R}
    (hxy : x * y = 1) : y * x = 1 := by
  classical
  by_contra hne
  set e : R := 1 - y * x with he
  have hee : e * e = e := (one_sub_mul_idem hxy).eq
  have hyxe : y * x * e = 0 := by
    rw [he, mul_sub, mul_one, show y * x * (y * x) = y * (x * y) * x by noncomm_ring, hxy,
      mul_one, sub_self]
  -- a maximal left ideal containing `R (y x)` and missing `e`
  have heI : e ∉ Ideal.span {y * x} := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hr
    have : e = 0 := by
      rw [← hee]
      nth_rewrite 1 [← hr]
      rw [mul_assoc, hyxe, mul_zero]
    exact hne (sub_eq_zero.mp this).symm
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal (Ideal.span {y * x})
    (fun h => heI (by rw [h]; exact Submodule.mem_top))
  have heM : e ∉ M := by
    intro hm
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : R) = e + y * x := by rw [he]; abel
    rw [this]
    exact M.add_mem hm (hIM (Ideal.subset_span rfl))
  let X := R ⧸ M
  have : IsSimpleModule R X := isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp hM)
  have hB : Module.Baer R X := P75.baer_of_simple hV
  set ζ₀ : X := Submodule.Quotient.mk e with hζ₀
  have hζ₀ne : ζ₀ ≠ 0 := by
    rw [hζ₀, Ne, Submodule.Quotient.mk_eq_zero]; exact heM
  have heζ : e • ζ₀ = ζ₀ := by
    rw [hζ₀, ← Submodule.Quotient.mk_smul, smul_eq_mul, hee]
  let ζ : ℕ → X := fun n => y ^ n • ζ₀
  have hEζ : ∀ n, shiftIdem x y n • ζ n = ζ n := by
    intro n
    simp only [ζ, shiftIdem, smul_smul]
    rw [show y ^ n * (1 - y * x) * x ^ n * y ^ n = y ^ n * (1 - y * x) * (x ^ n * y ^ n) by
      noncomm_ring, _root_.pow_mul_pow_eq_one n hxy, mul_one, ← smul_smul, ← he, heζ]
  have hζne : ∀ n, ζ n ≠ 0 := by
    intro n h
    have : x ^ n • ζ n = ζ₀ := by simp only [ζ, smul_smul, _root_.pow_mul_pow_eq_one n hxy, one_smul]
    rw [h, smul_zero] at this
    exact hζ₀ne this.symm
  have horth : ∀ i j, i ≠ j → shiftIdem x y i * shiftIdem x y j = 0 :=
    fun i j hij => shiftIdem_mul_shiftIdem hxy hij
  -- every subset of `ℕ` is realised by an element of `X`
  have hreal : ∀ T : Set ℕ, ∃ ξ : X, ∀ n, shiftIdem x y n • ξ = if n ∈ T then ζ n else 0 := by
    intro T
    obtain ⟨ξ, hξ⟩ := exists_smul_eq_of_baer hB (shiftIdem x y) horth
      (fun n => if n ∈ T then ζ n else 0)
    refine ⟨ξ, fun n => ?_⟩
    rw [hξ n, (shiftIdem_idem hxy n).eq]
    split_ifs
    · exact hEζ n
    · exact smul_zero _
  choose F hF using hreal
  have hFinj : Function.Injective F := by
    intro S T hST
    ext n
    have h := hF S n
    rw [hST, hF T n] at h
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T
    · simp [hS, hT]
    · simp only [hS, hT, ite_true, ite_false] at h; exact (hζne n h.symm).elim
    · simp only [hS, hT, ite_true, ite_false] at h; exact (hζne n h).elim
    · simp [hS, hT]
  have : Countable X := Function.Surjective.countable (Submodule.Quotient.mk_surjective M)
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat X
  exact Function.cantor_injective (c ∘ F) (hc.comp hFinj)

/-- A countable left V ring is Dedekind finite. -/
theorem isDedekindFiniteMonoid_of_countable_of_P_75_left [Countable R] (hV : P_75.left R) :
    IsDedekindFiniteMonoid R :=
  ⟨fun hxy => mul_comm_eq_one_of_countable_of_P_75_left hV hxy⟩

/-- **A countable left V ring is stably finite**: `Mₙ(R)` is again countable and a left V ring
(`MP_2_P_75`). -/
theorem isStablyFiniteRing_of_countable_of_P_75_left [Countable R] (hV : P_75.left R) :
    IsStablyFiniteRing R := by
  refine ⟨fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun {a b} _ => Subsingleton.elim _ _⟩
  · have : Countable (Matrix (Fin n) (Fin n) R) :=
      inferInstanceAs (Countable (Fin n → Fin n → R))
    exact isDedekindFiniteMonoid_of_countable_of_P_75_left (MP_2_P_75 n hn hV)

/-! ## A countable non-Ore domain has no nonzero countable injective modules

Stated on the **left**.  This is the cardinality argument of J. Lawrence, *A countable
self-injective ring is quasi-Frobenius*, Proc. Amer. Math. Soc. **65** (1977) 217–220.

Let `R` be a domain and `a, b ∈ R` with `R a ∩ R b = 0` (`LeftIndep a b`: `r a = s b ⟹ r = 0`).
Then the left ideals `R a bⁱ` (`i ∈ ℕ`) are independent (`linearIndependent_mul_pow`): from
`Σ rᵢ a bⁱ = 0` one gets `r₀ a = −(Σ_{i ≥ 1} rᵢ a bⁱ⁻¹) b ∈ R a ∩ R b = 0`, so `r₀ = 0`, and then
`b` cancels on the right.  So `I := ⊕ᵢ R a bⁱ` is a free left ideal of countably infinite rank.

If `S` is an injective left module, every `R`-linear map `I → S` extends to `R`, so it is
`x ↦ x • s` for some `s ∈ S`; since a map on the free module `I` may send the basis element `a bⁱ`
to an arbitrary `sᵢ`, the map `S → (ℕ → S)`, `s ↦ (a bⁱ • s)ᵢ`, is **surjective**
(`surjective_smul_family_of_injective`).  For countable nontrivial `S` this is impossible, as
`ℕ → S` has cardinality `≥ 2^ℵ₀` (`not_injective_of_countable`).

Consequently a countable domain with `R a ∩ R b = 0` for some nonzero `a, b` is not a left
V-ring (`not_P_75_left_of_countable`): a simple module `R ⧸ M` is countable and nontrivial, and
over a left V-ring it would be injective (`P75.baer_of_simple`).
-/

/-- `R a ∩ R b = 0`, in elementary form: `r * a = s * b` forces `r = 0`. -/
def LeftIndep (a b : R) : Prop := ∀ r s : R, r * a = s * b → r = 0

/-- `LeftIndep` is symmetric for `b ≠ 0`.  (The hypothesis `b ≠ 0` is needed: `LeftIndep a 0`
just says `a` is not a left zero-divisor, while `LeftIndep 0 a` fails for `r = 1`, `s = 0` in any
nontrivial ring.) -/
theorem LeftIndep.symm [IsDomain R] {a b : R} (hb : b ≠ 0) (h : LeftIndep a b) :
    LeftIndep b a := by
  intro r s hrs
  have hs : s = 0 := h s r hrs.symm
  subst hs
  rw [zero_mul, mul_eq_zero] at hrs
  exact hrs.resolve_right hb

/-- The key computation behind `linearIndependent_mul_pow`: a vanishing combination of
`a, a b, …, a b ^ (n - 1)` has all coefficients zero. -/
theorem coeff_eq_zero_of_sum_mul_pow [IsDomain R] {a b : R} (hb : b ≠ 0) (h : LeftIndep a b) :
    ∀ (n : ℕ) (g : ℕ → R), (∑ i ∈ Finset.range n, g i * (a * b ^ i)) = 0 →
      ∀ i < n, g i = 0 := by
  intro n
  induction n with
  | zero => intro g _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro g hg i hi
    rw [Finset.sum_range_succ'] at hg
    have hT : ∑ i ∈ Finset.range n, g (i + 1) * (a * b ^ (i + 1)) =
        (∑ i ∈ Finset.range n, g (i + 1) * (a * b ^ i)) * b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, mul_assoc, mul_assoc]
    rw [hT, pow_zero, mul_one] at hg
    set T := ∑ i ∈ Finset.range n, g (i + 1) * (a * b ^ i) with hTdef
    have hg0 : g 0 = 0 := by
      apply h (g 0) (-T)
      rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
      exact hg
    have hT0 : T = 0 := by
      rw [hg0, zero_mul, add_zero, mul_eq_zero] at hg
      exact hg.resolve_right hb
    rcases i with _ | i
    · exact hg0
    · exact ih (fun i => g (i + 1)) hT0 i (Nat.lt_of_succ_lt_succ hi)

/-- The family `a, a b, a b², …` is left linearly independent over `R` when `R a ∩ R b = 0`. -/
theorem linearIndependent_mul_pow [IsDomain R] {a b : R} (hb : b ≠ 0) (h : LeftIndep a b) :
    LinearIndependent R (fun i : ℕ => a * b ^ i) := by
  rw [linearIndependent_iff'']
  intro s g hgs hsum i
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
  have hsum' : (∑ j ∈ Finset.range n, g j * (a * b ^ j)) = 0 := by
    rw [← hsum]
    simp_rw [smul_eq_mul]
    refine (Finset.sum_subset hn fun j _ hj => ?_).symm
    rw [hgs j hj, zero_mul]
  by_cases hi : i ∈ s
  · exact coeff_eq_zero_of_sum_mul_pow hb h n g hsum' i (Finset.mem_range.mp (hn hi))
  · exact hgs i hi

/-- Over an injective module `S`, the map `s ↦ (a bⁱ • s)ᵢ` is onto `ℕ → S`. -/
theorem surjective_smul_family_of_injective [IsDomain R] {a b : R} (hb : b ≠ 0)
    (h : LeftIndep a b) (S : Type u) [AddCommGroup S] [Module R S] [Module.Injective R S] :
    Function.Surjective (fun (s : S) (i : ℕ) => (a * b ^ i) • s) := by
  intro t
  let v : ℕ → R := fun i => a * b ^ i
  have hli : Function.Injective (Finsupp.linearCombination R v) := linearIndependent_mul_pow hb h
  let ι : (ℕ →₀ R) →ₗ[R] R := Finsupp.linearCombination R v
  let I : Ideal R := LinearMap.range ι
  let e : (ℕ →₀ R) ≃ₗ[R] LinearMap.range ι := LinearEquiv.ofInjective ι hli
  let g : I →ₗ[R] S := (Finsupp.linearCombination R t) ∘ₗ e.symm.toLinearMap
  obtain ⟨g', hg'⟩ := Module.Baer.of_injective ‹Module.Injective R S› I g
  refine ⟨g' 1, ?_⟩
  funext i
  have hmem : a * b ^ i ∈ I := ⟨Finsupp.single i 1, by simp [ι, v]⟩
  have he : e.symm ⟨a * b ^ i, hmem⟩ = Finsupp.single i 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    simp [e, ι, v]
  calc (a * b ^ i) • g' 1 = g' ((a * b ^ i) • (1 : R)) := (g'.map_smul _ _).symm
    _ = g' (a * b ^ i) := by rw [smul_eq_mul, mul_one]
    _ = g ⟨a * b ^ i, hmem⟩ := hg' _ hmem
    _ = t i := by
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,
        Finsupp.linearCombination_single, one_smul]

/-- Over a countable domain with `R a ∩ R b = 0` (`b ≠ 0`), no nontrivial countable
module is injective. -/
theorem not_injective_of_countable [IsDomain R] [Countable R] {a b : R} (hb : b ≠ 0)
    (h : LeftIndep a b) (S : Type u) [AddCommGroup S] [Module R S] [Nontrivial S] [Countable S] :
    ¬ Module.Injective R S := by
  classical
  intro hinj
  have hsurj := surjective_smul_family_of_injective hb h S
  have hc : Countable (ℕ → S) := hsurj.countable
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  have hinj' : Function.Injective (fun A : Set ℕ => fun i => if i ∈ A then x else y) := by
    intro A B hAB
    ext i
    have := congrFun hAB i
    simp only at this
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all
  have hcs : Countable (Set ℕ) := hinj'.countable
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcs
  have h2 : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact absurd h1 (not_le.mpr h2)

/-- A countable domain with `R a ∩ R b = 0` for some `b ≠ 0` is not a left V-ring. -/
theorem not_P_75_left_of_countable [IsDomain R] [Countable R] {a b : R} (hb : b ≠ 0)
    (h : LeftIndep a b) : ¬ P_75.left R := by
  intro hV
  have hV' : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥ := hV
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  have : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  have : Nontrivial (R ⧸ M) := Submodule.Quotient.nontrivial_iff.mpr hM.ne_top
  have : Countable (R ⧸ M) := Quotient.countable
  have hB : Module.Baer R (R ⧸ M) := P75.baer_of_simple hV'
  exact not_injective_of_countable hb h (R ⧸ M) hB.injective

end VRingCountable

end DartLean
