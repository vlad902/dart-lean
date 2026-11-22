module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.PI.PISemiprimeNil
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_100262

@[expose] public section

universe u

namespace DartLean

/-! # `T_100852` — right Noetherian ∧ Armendariz ⟹ 2-primal

**Proof.**  Write `B` for the prime radical of `R` and `R̄ = R ⧸ B`.

1. *Armendariz descends to `R̄` modulo nil sets* (`ArmendarizPrimeRadical.isNilpotent_coeff_mul`):
   if `f g ∈ B[X]`, then `aᵢ bⱼ r` is nilpotent for all coefficients `aᵢ` of `f`, `bⱼ` of `g` and
   all `r`.  The finitely many coefficients of `h = f · (g r)` lie in `B`, which is locally
   nilpotent (Levitzki, `MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical`), so
   `h^q = 0`; Armendariz for products of several polynomials (Anderson–Camillo) gives
   `(aᵢ bⱼ r)^q = 0`.  This replaces R. Antoine, *Nilpotent elements and Armendariz rings*,
   J. Algebra 319 (2008), Lemma 2.6 / Prop. 2.7, by local nilpotence of `B`.
2. Hence the right ideal `{āᵢ b̄ⱼ r̄}` of `R̄` is nil.  `R̄` is semiprime and left Noetherian, so it
   has ACC on left annihilators and no nonzero nil right ideals (Levitzki–Herstein,
   `PISemiprimeNil.eq_zero_of_mul_right_closed_of_acc`): `R̄` is Armendariz, hence left McCoy.
3. `R̄` is semiprime left Goldie (`T_10`), and a semiprime left Goldie left McCoy ring is reduced
   (`isReduced_of_semiprime_of_goldie_of_mcCoy`, the left form of C. Huh, Y. Lee,
   A. Smoktunowicz, *Armendariz rings and semicommutative rings*, Comm. Algebra 30 (2002)
   751–761, Corollary 13).  So every nilpotent of `R` lies in `B`; then the nilpotents form an
   ideal and `R` is 2-primal (`NITwoPrimal.P_34_of_P_33`).

DaRT states the rule with right Noetherian; Armendariz and 2-primal are symmetric, so the left
version (`T_100852_left`) is the same theorem for `Rᵐᵒᵖ`.

**Citation.**  The rule is not stated in Antoine 2008 or Huh–Lee–Smoktunowicz 2002; it combines their results as above, so the entry is
uncited.
-/

namespace ArmendarizPrimeRadical

open Polynomial
open scoped Pointwise

variable {R : Type*} [Ring R]

/-- **Armendariz for several factors** (Anderson–Camillo 1998, Prop. 1): if `f₁ ⋯ fₙ = 0`, every
product of one coefficient from each factor vanishes.  Here the factors are `f :: t.map fst` and
the chosen coefficient indices are `i` and `t.map snd`. -/
theorem prod_coeff_eq_zero (h : P_155 R) :
    ∀ (t : List (R[X] × ℕ)) (f : R[X]) (i : ℕ), f * (t.map Prod.fst).prod = 0 →
      f.coeff i * (t.map fun x => x.1.coeff x.2).prod = 0
  | [], f, i, hf => by
    rw [List.map_nil, List.prod_nil, mul_one] at hf
    simp [hf]
  | (g, j) :: t, f, i, hf => by
    rw [List.map_cons, List.prod_cons] at hf
    have hC : C (f.coeff i) * (g * (t.map Prod.fst).prod) = 0 := by
      ext k
      rw [coeff_C_mul, coeff_zero]
      exact h _ _ hf i k
    rw [← mul_assoc] at hC
    have := prod_coeff_eq_zero h t (C (f.coeff i) * g) j hC
    rw [coeff_C_mul] at this
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact this

/-- `x ∈ closure T`, `y ∈ S` ⟹ `x y ∈ closure (T * S)`. -/
theorem mul_mem_closure_mul {T S : Set R} {x y : R} (hx : x ∈ AddSubgroup.closure T)
    (hy : y ∈ S) : x * y ∈ AddSubgroup.closure (T * S) := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz => exact AddSubgroup.subset_closure (Set.mul_mem_mul hz hy)
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [neg_mul]; exact neg_mem ha

/-- A polynomial whose coefficients lie in the prime radical is nilpotent (the prime radical is
locally nilpotent). -/
theorem pow_eq_zero_of_coeff_mem (p : R[X]) (hp : ∀ n, p.coeff n ∈ primeRadical R) :
    ∃ q : ℕ, p ^ q = 0 := by
  classical
  set S : Set R := ↑(p.support.image p.coeff) with hS
  obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical (S := S)
    (by rw [hS]; exact Finset.finite_toSet _) (fun x hx => by
      rw [hS] at hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx
      exact hp n)
  have hmem : ∀ k n, (p ^ k).coeff n ∈ AddSubgroup.closure (S ^ k) := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [pow_zero p, coeff_one]
      split_ifs
      · exact AddSubgroup.subset_closure (by rw [pow_zero]; exact Set.mem_one.mpr rfl)
      · exact zero_mem _
    | succ k ih =>
      intro n
      rw [pow_succ p k, coeff_mul, pow_succ S k]
      refine sum_mem fun x _ => ?_
      by_cases hx : x.2 ∈ p.support
      · exact mul_mem_closure_mul (ih x.1) (by rw [hS]; exact Finset.mem_image_of_mem _ hx)
      · rw [notMem_support_iff.mp hx, mul_zero]
        exact zero_mem _
  refine ⟨q, AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_⟩
  have hle : AddSubgroup.closure (S ^ q) ≤ ⊥ :=
    (AddSubgroup.closure_le _).mpr fun x hx => by simp [hq x hx]
  simpa using hle (hmem q n)

/-- **Armendariz modulo the prime radical** (the role of Antoine 2008, Prop. 2.7): if every
coefficient of `f g` lies in the prime radical, then `aᵢ bⱼ r` is nilpotent. -/
theorem isNilpotent_coeff_mul (h : P_155 R) (f g : R[X])
    (hfg : ∀ n, (f * g).coeff n ∈ primeRadical R) (i j : ℕ) (r : R) :
    IsNilpotent (f.coeff i * g.coeff j * r) := by
  obtain ⟨q, hq⟩ := pow_eq_zero_of_coeff_mem (f * (g * C r)) fun n => by
    rw [← mul_assoc, coeff_mul_C]
    exact (primeRadical R).mul_mem_right _ _ (hfg n)
  let L : ℕ → List (R[X] × ℕ) := fun k => Nat.rec [] (fun _ l => (f, i) :: (g * C r, j) :: l) k
  have hL1 : ∀ k, ((L k).map Prod.fst).prod = (f * (g * C r)) ^ k := by
    intro k
    induction k with
    | zero => simp [L]
    | succ k ih =>
      change (List.map Prod.fst ((f, i) :: (g * C r, j) :: L k)).prod = _
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, pow_succ']
      simp only [mul_assoc]
  have hL2 : ∀ k, ((L k).map fun x => x.1.coeff x.2).prod =
      (f.coeff i * (g.coeff j * r)) ^ k := by
    intro k
    induction k with
    | zero => simp [L]
    | succ k ih =>
      change (List.map (fun x : R[X] × ℕ => x.1.coeff x.2) ((f, i) :: (g * C r, j) :: L k)).prod = _
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, pow_succ']
      simp only [coeff_mul_C, mul_assoc]
  refine ⟨q, ?_⟩
  cases q with
  | zero =>
    rw [pow_zero] at hq ⊢
    have : (1 : R) = 0 := by simpa using congrArg (·.coeff 0) hq
    exact this
  | succ q =>
    have hz := prod_coeff_eq_zero h ((g * C r, j) :: L q) f i (by
      rw [← hq, pow_succ', ← hL1 q, List.map_cons, List.prod_cons]
      simp only [mul_assoc])
    rw [List.map_cons, List.prod_cons, hL2 q, coeff_mul_C, ← mul_assoc, ← pow_succ'] at hz
    rwa [mul_assoc]

/-- `R ⧸ B` is Armendariz as soon as it has no nonzero nil right ideals (elementwise form). -/
theorem P_155_quotient (h : P_155 R)
    (hzero : ∀ S : Set (R ⧸ (primeRadical R).asIdeal), (∀ a ∈ S, ∀ x, a * x ∈ S) →
      (∀ a ∈ S, IsNilpotent a) → ∀ a ∈ S, a = 0) :
    P_155 (R ⧸ (primeRadical R).asIdeal) := by
  intro F G hFG i j
  set π := Ideal.Quotient.mk (primeRadical R).asIdeal with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective π hπs F
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective π hπs G
  have hfg : ∀ n, (f * g).coeff n ∈ primeRadical R := by
    intro n
    have := congrArg (·.coeff n) hFG
    simp only [← Polynomial.map_mul, coeff_map, coeff_zero] at this
    rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at this
  refine hzero {z | ∃ r, z = (f.map π).coeff i * (g.map π).coeff j * r} ?_ ?_ _ ⟨1, by simp⟩
  · rintro _ ⟨r, rfl⟩ x
    exact ⟨r * x, by rw [mul_assoc]⟩
  · rintro _ ⟨r, rfl⟩
    obtain ⟨r, rfl⟩ := hπs r
    rw [coeff_map, coeff_map, ← map_mul, ← map_mul]
    exact (isNilpotent_coeff_mul h f g hfg i j r).map π

/-- Armendariz ⟹ left McCoy. -/
theorem P_156_left_of_P_155 {S : Type*} [Ring S] (h : P_155 S) : P_156.left S := by
  intro F G hF _ hFG
  obtain ⟨i, hi⟩ : ∃ i, F.coeff i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hF (AddMonoidAlgebra.ext <| Finsupp.ext fun n => by rw [hc n, coeff_zero])
  exact ⟨F.coeff i, hi, AddMonoidAlgebra.ext <| Finsupp.ext fun n => by rw [coeff_C_mul, coeff_zero]; exact h F G hFG i n⟩

/-- If every nilpotent lies in the prime radical, the ring is 2-primal. -/
theorem P_34_of_isNilpotent_mem (hmem : ∀ x : R, IsNilpotent x → x ∈ primeRadical R) :
    P_34 R := by
  have hNI : P_33 R := by
    refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
    · exact isNilpotent_of_mem_primeRadical
        ((primeRadical R).add_mem (hmem a ha) (hmem b hb))
    · exact isNilpotent_of_mem_primeRadical ((primeRadical R).mul_mem_left r a (hmem a ha))
    · exact isNilpotent_of_mem_primeRadical ((primeRadical R).mul_mem_right a r (hmem a ha))
  exact NITwoPrimal.P_34_of_P_33 hNI fun P hP x hx => mem_primeRadical.mp (hmem x hx) P hP

/-- **Left Noetherian ∧ Armendariz ⟹ every nilpotent lies in the prime radical.** -/
theorem isNilpotent_mem_of_isNoetherianRing [IsNoetherianRing R] (h : P_155 R) (x : R)
    (hx : IsNilpotent x) : x ∈ primeRadical R := by
  set π := Ideal.Quotient.mk (primeRadical R).asIdeal with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hsemi := MarkovMaxPICore.P_11_quotient_primeRadical (R := R)
  have : IsNoetherianRing (R ⧸ (primeRadical R).asIdeal) :=
    isNoetherianRing_of_surjective R _ π hπs
  have hgold : P_86.left (R ⧸ (primeRadical R).asIdeal) := T_10 (by assumption)
  have h155 := P_155_quotient h fun S hS hnil =>
    PISemiprimeNil.eq_zero_of_mul_right_closed_of_acc hsemi hgold.2 hS hnil
  have hred := isReduced_of_semiprime_of_goldie_of_mcCoy hsemi hgold (P_156_left_of_P_155 h155)
  have h0 : π x = 0 := (hx.map π).eq_zero
  rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at h0

end ArmendarizPrimeRadical

open ArmendarizPrimeRadical

/-- Left-Noetherian form of `T_100852`. -/
theorem T_100852_left {R : Type u} [Ring R] : P_64.left R ∧ P_155 R → P_34 R :=
  fun ⟨hN, h⟩ =>
    have : IsNoetherianRing R := hN
    P_34_of_isNilpotent_mem (isNilpotent_mem_of_isNoetherianRing h)

/-- **T_100852**: right Noetherian ∧ Armendariz ⟹ 2-primal. -/
@[dart_ring_theorem]
theorem T_100852 {R : Type u} [Ring R] : P_64.right R ∧ P_155 R → P_34 R :=
  fun ⟨hN, h⟩ => (SymmetricRingProperty.symmetric_iff R P_34).mpr
    (T_100852_left ⟨hN, P_155.symmetric h⟩)

end DartLean
