module

public import DartLean.Slop.CommutativeAlgebra.PDescentFamily

@[expose] public section

universe u v

namespace DartLean

open Polynomial

/-! # `p`-descent families survive adjoining a polynomial variable

Stacks' Lemma `more-algebra-lemma-power-series-ring-subfields`
([07P5](https://stacks.math.columbia.edu/tag/07P5)'s companion, used in the proof of
[07PH](https://stacks.math.columbia.edu/tag/07PH)) produces, for
`A = k⟦x₁, …, x_n⟧[y₁, …, y_m]`, the family of subrings
`A_J = k_J⟦x₁ ^ p, …, x_n ^ p⟧[y₁ ^ p, …, y_m ^ p]`.

This file builds the polynomial-variable half: given a `PDescentFamily` for `A`, it constructs one
for `A[X]`, with `sub' J = (sub J)[X ^ p]`.  Iterating gives the family for
`k⟦x⟧[y₁, …, y_m]`, hence Stacks 07PH — and therefore Stacks
[07PR](https://stacks.math.columbia.edu/tag/07PR) — over that ring.

The two nontrivial verifications are:

* **module-finiteness** of `A[X]` over `(sub J)[X ^ p]`: a monomial `a X ^ n` is
  `X ^ (p ⌊n/p⌋) · (a_i X ^ (n mod p))` up to `sub J`-coefficients, so the products of a
  `sub J`-module generating set of `A` with `X ^ 0, …, X ^ (p-1)` generate;
* the **division property** `Frac((sub J)[X^p]) ∩ A[X] = (sub J)[X^p]`, which splits into a
  *support* half — `f v = u` with `v, u` in `A[X ^ p]` forces `f' = 0`, hence `f ∈ A[X ^ p]` by
  `Polynomial.expand_contract` — and a *coefficient* half, proved by downward induction on the
  coefficient index using the division property of `sub J` on the leading coefficient of `v`.
-/

namespace PolySub

variable {A : Type u} [CommRing A]

/-- The subring `S[X ^ p] ⊆ A[X]`: polynomials whose coefficients lie in `S` and which are
supported in degrees divisible by `p`. -/
def polySubring (S : Subring A) (p : ℕ) : Subring A[X] where
  carrier := {f | (∀ i, f.coeff i ∈ S) ∧ ∀ i, ¬ p ∣ i → f.coeff i = 0}
  zero_mem' := ⟨fun i => by simp, fun i _ => by simp⟩
  one_mem' := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [Polynomial.coeff_one]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [Polynomial.coeff_one, ite_eq_right]
      exact fun h => absurd (h ▸ dvd_zero p) hi
  add_mem' := fun {a b} ha hb =>
    ⟨fun i => by simpa using S.add_mem (ha.1 i) (hb.1 i),
     fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  neg_mem' := fun {a} ha =>
    ⟨fun i => by simpa using S.neg_mem (ha.1 i), fun i hi => by simp [ha.2 i hi]⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [Polynomial.coeff_mul]
      exact sum_mem fun x _ => S.mul_mem (ha.1 _) (hb.1 _)
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : p ∣ x.1
      · have h2 : ¬ p ∣ x.2 := fun h2 => hi (hx ▸ Nat.dvd_add h1 h2)
        rw [hb.2 _ h2, mul_zero]
      · rw [ha.2 _ h1, zero_mul]

theorem mem_polySubring_iff {S : Subring A} {p : ℕ} {f : A[X]} :
    f ∈ polySubring S p ↔ (∀ i, f.coeff i ∈ S) ∧ ∀ i, ¬ p ∣ i → f.coeff i = 0 := Iff.rfl

theorem polySubring_mono {S T : Subring A} (h : S ≤ T) (p : ℕ) :
    polySubring S p ≤ polySubring T p := fun _ hf => ⟨fun i => h (hf.1 i), hf.2⟩

/-! ## `p`-th powers -/

section CharP

variable {p : ℕ} [hp : Fact p.Prime] [CharP A p]

theorem coeff_pow_char (f : A[X]) (i : ℕ) :
    (f ^ p).coeff i = if p ∣ i then (f.coeff (i / p)) ^ p else 0 := by
  have : ExpChar A p := ExpChar.prime hp.out
  rw [← Polynomial.map_frobenius_expand p f, Polynomial.coeff_map,
    Polynomial.coeff_expand hp.out.pos]
  split_ifs with h
  · rfl
  · exact map_zero _

/-- `f ^ p` lies in `S[X ^ p]` whenever every `p`-th power of `A` lies in `S`. -/
theorem pow_mem_polySubring {S : Subring A} (hS : ∀ a : A, a ^ p ∈ S) (f : A[X]) :
    f ^ p ∈ polySubring S p := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_pow_char]
    split_ifs
    · exact hS _
    · exact S.zero_mem
  · rw [coeff_pow_char, ite_eq_right]
    exact fun h => absurd h hi

/-- Every element of `S[X ^ p]` is a `p`-th power whenever every element of `S` is. -/
theorem exists_pow_of_mem_polySubring {S : Subring A} (hS : ∀ a ∈ S, ∃ b : A, b ^ p = a)
    {f : A[X]} (hf : f ∈ polySubring S p) : ∃ g : A[X], g ^ p = f := by
  classical
  have : ExpChar A p := ExpChar.prime hp.out
  have : ExpChar A[X] p := ExpChar.prime hp.out
  choose c hc using fun i : ℕ => hS (f.coeff i) (hf.1 i)
  refine ⟨∑ i ∈ f.support, Polynomial.monomial (i / p) (c i), ?_⟩
  rw [sum_pow_char]
  have hterm : ∀ i ∈ f.support,
      (Polynomial.monomial (i / p) (c i)) ^ p = Polynomial.monomial i (f.coeff i) := by
    intro i hi
    have hdvd : p ∣ i := by
      by_contra hcon
      exact (Polynomial.mem_support_iff.mp hi) (hf.2 i hcon)
    rw [Polynomial.monomial_pow, hc i, Nat.div_mul_cancel hdvd]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_support f).symm

end CharP

/-! ## Module finiteness -/

/-- If `A` is module-finite over the subring `S`, then `A[X]` is module-finite over `S[X ^ p]`. -/
theorem finite_polySubring (S : Subring A) {p : ℕ} (hp : 0 < p) [Module.Finite ↥S A] :
    Module.Finite ↥(polySubring S p) A[X] := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ↥S A).FG)
  refine Module.Finite.of_fg_top
    ⟨(s ×ˢ Finset.range p).image (fun x : A × ℕ => Polynomial.C x.1 * X ^ x.2), ?_⟩
  rw [eq_top_iff]
  rintro f -
  set N : Submodule ↥(polySubring S p) A[X] :=
    Submodule.span ↥(polySubring S p)
      (((s ×ˢ Finset.range p).image
        (fun x : A × ℕ => Polynomial.C x.1 * X ^ x.2) : Finset A[X]) : Set A[X]) with hN
  have hgen : ∀ (a : A) (j : ℕ), a ∈ s → j < p → Polynomial.C a * X ^ j ∈ N := by
    intro a j ha hj
    refine Submodule.subset_span ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(a, j), ⟨ha, hj⟩, rfl⟩
  have hsmul : ∀ (u : A[X]) (z : A[X]), u ∈ polySubring S p → z ∈ N → u * z ∈ N := by
    intro u z hu hz
    exact N.smul_mem ⟨u, hu⟩ hz
  have hmono : ∀ (n : ℕ) (a : A), Polynomial.monomial n a ∈ N := by
    intro n a
    have hmem : a ∈ (⊤ : Submodule ↥S A) := trivial
    rw [← hs] at hmem
    induction hmem using Submodule.span_induction with
    | mem b hb =>
        have hXp : (X : A[X]) ^ (p * (n / p)) ∈ polySubring S p := by
          refine ⟨fun i => ?_, fun i hi => ?_⟩
          · rw [Polynomial.coeff_X_pow]
            split_ifs
            · exact S.one_mem
            · exact S.zero_mem
          · rw [Polynomial.coeff_X_pow, ite_eq_right]
            exact fun h => absurd (h ▸ Dvd.intro _ rfl) hi
        have hprod := hsmul _ _ hXp (hgen b (n % p) hb (Nat.mod_lt _ hp))
        have heq : (X : A[X]) ^ (p * (n / p)) * (Polynomial.C b * X ^ (n % p)) =
            Polynomial.monomial n b := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
            mul_comm ((X : A[X]) ^ (p * (n / p))) (Polynomial.C b), mul_assoc, ← pow_add,
            Nat.div_add_mod n p]
        rwa [heq] at hprod
    | zero => simp
    | add b b' _ _ ihb ihb' => rw [map_add]; exact N.add_mem ihb ihb'
    | smul c b _ ih =>
        have hCc : Polynomial.C (c : A) ∈ polySubring S p := by
          refine ⟨fun i => ?_, fun i hi => ?_⟩
          · rw [Polynomial.coeff_C]
            split_ifs
            · exact c.property
            · exact S.zero_mem
          · rw [Polynomial.coeff_C, ite_eq_right]
            exact fun h => absurd (h ▸ dvd_zero p) hi
        have := hsmul _ _ hCc ih
        rw [Polynomial.C_mul_monomial] at this
        exact this
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => exact N.add_mem ihg ihh
  | monomial n a => exact hmono n a

/-! ## The division property -/

section Div

variable [IsDomain A]

omit [IsDomain A] in
/-- The **coefficient half of the division property**: if `S ⊆ A` is divisor-closed then so is the
set of polynomials with coefficients in `S`.  Downward induction on the coefficient index, using
the leading coefficient of `v`. -/
theorem coeff_mem_of_mul_eq {S : Subring A}
    (hdiv : ∀ f v u : A, v ∈ S → u ∈ S → v ≠ 0 → f * v = u → f ∈ S)
    {f v u : A[X]} (hv : ∀ i, v.coeff i ∈ S) (hu : ∀ i, u.coeff i ∈ S) (hv0 : v ≠ 0)
    (heq : f * v = u) (i : ℕ) : f.coeff i ∈ S := by
  classical
  set N := v.natDegree with hNdef
  have hcN : v.coeff N ≠ 0 := by
    rw [hNdef, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv0
  suffices H : ∀ k n, f.natDegree < n + k → f.coeff n ∈ S by
    exact H (f.natDegree + 1) i (by omega)
  intro k
  induction k with
  | zero =>
      intro n hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact S.zero_mem
  | succ k ih =>
      intro n hn
      have key : ∀ m, n < m → f.coeff m ∈ S := fun m hm => ih m (by omega)
      have hmem : (n, N) ∈ Finset.antidiagonal (n + N) := by
        rw [Finset.mem_antidiagonal]
      have h1 : f.coeff n * v.coeff N +
            ∑ x ∈ (Finset.antidiagonal (n + N)).erase (n, N), f.coeff x.1 * v.coeff x.2
          = u.coeff (n + N) := by
        rw [Finset.add_sum_erase _ (fun x : ℕ × ℕ => f.coeff x.1 * v.coeff x.2) hmem, ← heq,
          Polynomial.coeff_mul]
      have hrest : ∑ x ∈ (Finset.antidiagonal (n + N)).erase (n, N),
          f.coeff x.1 * v.coeff x.2 ∈ S := by
        refine sum_mem fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hx
        rcases lt_trichotomy x.2 N with hlt | heq2 | hgt
        · exact S.mul_mem (key x.1 (by omega)) (hv x.2)
        · exact absurd (Prod.ext (by omega) heq2) hx.1
        · rw [show v.coeff x.2 = 0 from
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← hNdef]; exact hgt), mul_zero]
          exact S.zero_mem
      refine hdiv (f.coeff n) (v.coeff N) (u.coeff (n + N) -
        ∑ x ∈ (Finset.antidiagonal (n + N)).erase (n, N), f.coeff x.1 * v.coeff x.2)
        (hv N) (S.sub_mem (hu _) hrest) hcN ?_
      rw [← h1]
      ring

variable {p : ℕ} [hp : Fact p.Prime] [CharP A p]

/-- The **support half of the division property**: if `v` and `u` are supported in degrees
divisible by `p` and `f v = u` with `v ≠ 0`, then `f` is supported in degrees divisible by `p`.
`v' = u' = 0`, so `f' v = 0`, so `f' = 0`, so `f = expand p (contract p f)`. -/
theorem support_of_mul_eq {f v u : A[X]}
    (hv : ∀ i, ¬ p ∣ i → v.coeff i = 0) (hu : ∀ i, ¬ p ∣ i → u.coeff i = 0) (hv0 : v ≠ 0)
    (heq : f * v = u) (i : ℕ) (hi : ¬ p ∣ i) : f.coeff i = 0 := by
  have hderiv : ∀ w : A[X], (∀ j, ¬ p ∣ j → w.coeff j = 0) → Polynomial.derivative w = 0 := by
    intro w hw
    ext j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
    by_cases h : p ∣ (j + 1)
    · obtain ⟨t, ht⟩ := h
      have : ((j : A) + 1) = 0 := by
        have : ((j + 1 : ℕ) : A) = 0 := by
          rw [ht, Nat.cast_mul, CharP.cast_eq_zero A p, zero_mul]
        simpa using this
      rw [this, mul_zero]
    · rw [hw _ h, zero_mul]
  have hfv : Polynomial.derivative f * v = 0 := by
    have := congrArg Polynomial.derivative heq
    rw [Polynomial.derivative_mul, hderiv v hv, hderiv u hu, mul_zero, add_zero] at this
    exact this
  have hf' : Polynomial.derivative f = 0 := by
    rcases mul_eq_zero.mp hfv with h | h
    · exact h
    · exact absurd h hv0
  have hexp := Polynomial.expand_contract (R := A) p hf' hp.out.ne_zero
  rw [← hexp, Polynomial.coeff_expand hp.out.pos, ite_eq_right]
  exact fun h => absurd h hi

end Div

end PolySub

open PolySub

/-- **A `p`-descent family for `A` induces one for `A[X]`.**  This is the polynomial-variable
half of Stacks' Lemma `more-algebra-lemma-power-series-ring-subfields`, the input to
[07PH](https://stacks.math.columbia.edu/tag/07PH) for
`A = k⟦x₁, …, x_n⟧[y₁, …, y_m]`. -/
noncomputable def PDescentFamily.polynomial {A : Type u} [CommRing A] [IsDomain A] {p : ℕ}
    [hp : Fact p.Prime] [CharP A p] {ι : Type v} (F : PDescentFamily A p ι) :
    PDescentFamily A[X] p ι where
  sub := fun J => polySubring (F.sub J) p
  zero := polySubring F.zero p
  nonempty := F.nonempty
  zero_le := fun J => polySubring_mono (F.zero_le J) p
  directed := fun J J' => by
    obtain ⟨J'', h1, h2⟩ := F.directed J J'
    exact ⟨J'', polySubring_mono h1 p, polySubring_mono h2 p⟩
  pow_mem := fun f => pow_mem_polySubring F.pow_mem f
  exists_pow := fun f hf => exists_pow_of_mem_polySubring F.exists_pow hf
  finite := fun J => by
    have := F.finite J
    exact finite_polySubring (F.sub J) hp.out.pos
  div := fun J f v u hv hu hv0 heq =>
    ⟨coeff_mem_of_mul_eq (F.div J) hv.1 hu.1 hv0 heq,
      support_of_mul_eq hv.2 hu.2 hv0 heq⟩
  inter := fun f hf =>
    ⟨fun i => F.inter _ fun J => (hf J).1 i,
      fun i hi => (hf F.nonempty.some).2 i hi⟩

/-! ## Transport along a ring isomorphism -/

/-- **A `p`-descent family transports along a ring isomorphism.** -/
noncomputable def PDescentFamily.ofRingEquiv {A : Type u} [CommRing A] {B : Type u} [CommRing B]
    {p : ℕ} {ι : Type v} (e : A ≃+* B) (F : PDescentFamily A p ι) : PDescentFamily B p ι where
  sub := fun J => (F.sub J).map (e : A →+* B)
  zero := F.zero.map (e : A →+* B)
  nonempty := F.nonempty
  zero_le := by
    rintro J _ ⟨a, ha, rfl⟩
    exact ⟨a, F.zero_le J ha, rfl⟩
  directed := fun J J' => by
    obtain ⟨J'', h1, h2⟩ := F.directed J J'
    exact ⟨J'', by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, h1 ha, rfl⟩,
      by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, h2 ha, rfl⟩⟩
  pow_mem := fun b => ⟨(e.symm b) ^ p, F.pow_mem _, by simp⟩
  exists_pow := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ := F.exists_pow a ha
    exact ⟨e c, by simp [← map_pow, hc]⟩
  finite := fun J => by
    classical
    have := F.finite J
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ↥(F.sub J) A).FG)
    refine Module.Finite.of_fg_top ⟨s.image e, ?_⟩
    rw [eq_top_iff]
    rintro b -
    obtain ⟨a, rfl⟩ := e.surjective b
    have hmem : a ∈ (⊤ : Submodule ↥(F.sub J) A) := trivial
    rw [← hs] at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
        refine Submodule.subset_span ?_
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ih =>
        have hc : e ((c : A) * x) = (⟨e (c : A), ⟨(c : A), c.property, rfl⟩⟩ :
            ↥((F.sub J).map (e : A →+* B))) • e x := by
          rw [map_mul]; rfl
        exact hc ▸ Submodule.smul_mem _ _ ih
  div := by
    rintro J f v u ⟨v₀, hv₀, rfl⟩ ⟨u₀, hu₀, rfl⟩ hv0 heq
    simp only [RingHom.coe_coe] at heq hv0 ⊢
    refine ⟨e.symm f, F.div J (e.symm f) v₀ u₀ hv₀ hu₀ ?_ ?_, e.apply_symm_apply f⟩
    · exact fun h => hv0 (by rw [h, map_zero])
    · apply e.injective
      rw [map_mul, e.apply_symm_apply, heq]
  inter := by
    intro b hb
    refine ⟨e.symm b, F.inter _ fun J => ?_, e.apply_symm_apply b⟩
    obtain ⟨a, ha, hab⟩ := hb J
    rwa [show e.symm b = a from by rw [← hab]; simp]

/-! ## Multivariate polynomials -/

open MvPolynomial in
/-- **A `p`-descent family for `A` induces one for `A[y₁, …, y_m]`.**  Together with
`exists_pDescentFamily_mvPowerSeries` this is Stacks' Lemma
`more-algebra-lemma-power-series-ring-subfields` in full: the family for
`k⟦x₁, …, x_n⟧[y₁, …, y_m]`. -/
theorem exists_pDescentFamily_mvPolynomial {A : Type u} [CommRing A] [IsDomain A] {p : ℕ}
    [Fact p.Prime] [CharP A p] {ι : Type v} (F : PDescentFamily A p ι) (m : ℕ) :
    Nonempty (PDescentFamily (MvPolynomial (Fin m) A) p ι) := by
  induction m with
  | zero =>
      exact ⟨F.ofRingEquiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv⟩
  | succ m ih =>
      obtain ⟨G⟩ := ih
      exact ⟨G.polynomial.ofRingEquiv (MvPolynomial.finSuccEquiv A m).symm.toRingEquiv⟩

end DartLean
