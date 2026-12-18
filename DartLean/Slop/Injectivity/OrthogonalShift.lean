module

public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

universe u

namespace DartLean

/-! # An infinite orthogonal family of isomorphic summands forces direct infiniteness

Goodearl, *Von Neumann Regular Rings*, **5.7 (b) ⟹ (a)** *(p. 51)*: an injective module
containing an infinite direct sum of nonzero pairwise isomorphic submodules is directly infinite.
Specialised to `R` acting on itself on the left, and stated elementwise.

## The argument

Goodearl's proof builds `E(⨁ Dᵢ)` and splits it as `B ≅ 2B`, which needs injective hulls of
infinite direct sums.  Self-injectivity makes a shorter route available: a *single* ring element
realises the whole infinite shift.

* `exists_mul_eq_of_orthogonal` — **the shift element.**  Given pairwise orthogonal `h i` and
  targets `c i` with `h i * c i = c i`, Baer's criterion produces one `m : R` with `h i * m = c i`
  for **every** `i`.  The left ideal is `C = ∑ᵢ R (h i)`, presented as the range of
  `α = Finsupp.linearCombination R h`; the prescription `a ↦ ∑ aᵢ cᵢ` kills `ker α`, because
  `∑ aᵢ cᵢ = (∑ aᵢ hᵢ) (∑_{j ∈ supp a} c j)`, so it factors through `C` and Baer extends it.
* `not_isDedekindFiniteMonoid_of_orthogonal_iso_family` — **the contradiction.**  Take `c i` to be
  the forward shift `qᵢ p_{i+1}` and, separately, the backward shift; the two elements `m`, `m'`
  they produce satisfy `h i * m * m' = h i`.  Cutting both down to the essential closure `R g` of
  `C` (`a = g m g`, `b = g m' g`), left nonsingularity upgrades "`a b` and `g` agree on `C`" to
  `a b = g`, while `h 0 * b = 0` forbids `b a = g`.  Adding `1 - g` to both transports the pair to
  `a' b' = 1`, `b' a' ≠ 1`.
* `shift_products` — conversely, `u v = 1` and an idempotent `f` with `u f = f v = 0` give the
  matrix-unit relations `(f uⁱ) (vʲ f) = δᵢⱼ f`.
-/

variable {R : Type u} [Ring R]

/-- **One ring element realises infinitely many prescribed values at once.**

If the `h i` are pairwise orthogonal and `c i` lies in `h i * R` (spelled `h i * c i = c i`), then
over a left self-injective ring there is a single `m` with `h i * m = c i` for all `i`.

This is Baer's criterion applied to the left ideal `C = ∑ᵢ R (h i)`; the map `C → R` extending the
prescription exists because `∑ᵢ aᵢ hᵢ = 0` forces `∑ᵢ aᵢ cᵢ = 0`, seen by right-multiplying the
first sum by `∑_{j ∈ supp a} c j`. -/
theorem exists_mul_eq_of_orthogonal (hbaer : Module.Baer R R) {h c : ℕ → R}
    (horth : ∀ i j, i ≠ j → h i * h j = 0) (hc : ∀ i, h i * c i = c i) :
    ∃ m : R, ∀ i, h i * m = c i := by
  classical
  have hcross : ∀ i j, i ≠ j → h i * c j = 0 := fun i j hij => by
    rw [← hc j, ← mul_assoc, horth i j hij, zero_mul]
  set α : (ℕ →₀ R) →ₗ[R] R := Finsupp.linearCombination R h with hαdef
  set β : (ℕ →₀ R) →ₗ[R] R := Finsupp.linearCombination R c with hβdef
  -- `ker α ≤ ker β`, so the prescription factors through `C = range α`
  have hker : LinearMap.ker α ≤ LinearMap.ker β := by
    intro a ha
    rw [LinearMap.mem_ker, hαdef, Finsupp.linearCombination_apply, Finsupp.sum] at ha
    rw [LinearMap.mem_ker, hβdef, Finsupp.linearCombination_apply, Finsupp.sum]
    have key : ∀ i ∈ a.support, a i • c i = (a i • h i) * ∑ j ∈ a.support, c j := by
      intro i hi
      rw [smul_eq_mul, smul_eq_mul, mul_assoc, Finset.mul_sum,
        Finset.sum_eq_single i (fun j _ hji => hcross i j (Ne.symm hji))
          (fun hni => absurd hi hni), hc i]
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ha, zero_mul]
  set φ : ↥(LinearMap.range α) →ₗ[R] R :=
    (Submodule.liftQ _ β hker).comp α.quotKerEquivRange.symm.toLinearMap with hφdef
  have hφ : ∀ (x : ℕ →₀ R) (hx : α x ∈ LinearMap.range α), φ ⟨α x, hx⟩ = β x := by
    intro x hx
    simp [hφdef]
  obtain ⟨g', hg'⟩ := hbaer (LinearMap.range α) φ
  refine ⟨g' 1, fun i => ?_⟩
  have hsingle : α (Finsupp.single i 1) = h i := by simp [hαdef]
  have hmem : h i ∈ LinearMap.range α := ⟨Finsupp.single i 1, hsingle⟩
  have hlin : g' (h i) = h i * g' 1 := by
    conv_lhs => rw [← mul_one (h i), ← smul_eq_mul]
    rw [map_smul, smul_eq_mul]
  have hsub : (⟨h i, hmem⟩ : ↥(LinearMap.range α)) = ⟨α (Finsupp.single i 1), hsingle ▸ hmem⟩ :=
    Subtype.ext hsingle.symm
  rw [← hlin, hg' (h i) hmem, hsub, hφ, hβdef]
  simp

/-- **Goodearl `VNRR` 5.7 (b) ⟹ (a), elementwise.**

A left self-injective, left CS, left nonsingular ring carrying an infinite family of nonzero
pairwise orthogonal idempotents `h i`, all of whose left ideals `R (h i)` are isomorphic to one
fixed `R e`, is **not** Dedekind finite.

The isomorphism data is elementwise: `p i`, `q i` with `e (p i) = p i`, `(p i) (h i) = p i`,
`(h i) (q i) = q i`, `(q i) e = q i`, `(p i) (q i) = e` and `(q i) (p i) = h i`, i.e. right
multiplication by `p i` and by `q i` are mutually inverse isomorphisms `R e ≅ R (h i)`. -/
theorem not_isDedekindFiniteMonoid_of_orthogonal_iso_family (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R) (hbaer : Module.Baer R R) {h : ℕ → R} {e : R} (hne : h 0 ≠ 0)
    (horth : ∀ i j, i ≠ j → h i * h j = 0)
    (hiso : ∀ i, ∃ p q : R, e * p = p ∧ p * h i = p ∧ h i * q = q ∧ q * e = q ∧
      p * q = e ∧ q * p = h i) :
    ¬ IsDedekindFiniteMonoid R := by
  classical
  intro hdf
  choose p q _ hph hhq hqe hpq hqp using hiso
  -- the forward and backward shifts
  set c : ℕ → R := fun i => q i * p (i + 1) with hcdef
  set c' : ℕ → R := fun i => if i = 0 then 0 else q i * p (i - 1) with hc'def
  have hcmul : ∀ i, h i * c i = c i := fun i => by
    rw [hcdef]; simp only; rw [← mul_assoc, hhq i]
  have hc'succ : ∀ j, c' (j + 1) = q (j + 1) * p j := fun j => by simp [hc'def]
  have hc'mul : ∀ i, h i * c' i = c' i := by
    intro i
    match i with
    | 0 => simp [hc'def]
    | j + 1 => rw [hc'succ j, ← mul_assoc, hhq (j + 1)]
  obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal hbaer horth hcmul
  obtain ⟨m', hm'⟩ := exists_mul_eq_of_orthogonal hbaer horth hc'mul
  -- `m` followed by `m'` is the identity on each `R (h i)`
  have hcnext : ∀ i, c i * h (i + 1) = c i := fun i => by
    rw [hcdef]; simp only; rw [mul_assoc, hph (i + 1)]
  have hback : ∀ i, c i * c' (i + 1) = h i := by
    intro i
    rw [hcdef, hc'succ i]
    simp only
    rw [show q i * p (i + 1) * (q (i + 1) * p i) = q i * (p (i + 1) * q (i + 1)) * p i by
      noncomm_ring, hpq (i + 1), hqe i, hqp i]
  have hmm' : ∀ i, h i * m * m' = h i := by
    intro i
    rw [hm i, ← hcnext i, mul_assoc, hm' (i + 1), hback i]
  -- the left ideal generated by the family, and its essential closure `R g`
  set C : Ideal R := Ideal.span (Set.range h) with hCdef
  have hhC : ∀ i, h i ∈ C := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hcC : ∀ i, c i ∈ C := fun i => by
    rw [← hcnext i]
    exact C.smul_mem (c i) (hhC (i + 1))
  obtain ⟨g, hg, hess⟩ := exists_idem_isEssentialIn hcs C
  have hCg : ∀ x ∈ C, x * g = x := fun x hx => (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hess.le hx)
  set a : R := g * m * g with hadef
  set b : R := g * m' * g with hbdef
  -- `a` and `b` are mutually inverse on `C`, hence (nonsingularity) on `R g`
  have hab : a * b = g := by
    have hzero : ∀ i, h i * (a * b - g) = 0 := by
      intro i
      have hmC : h i * m ∈ C := by rw [hm i]; exact hcC i
      have h1 : h i * a = h i * m := by
        have e0 : h i * a = h i * g * m * g := by rw [hadef]; noncomm_ring
        rw [e0, hCg _ (hhC i), hCg _ hmC]
      have h2 : h i * a * b = h i := by
        have e1 : h i * a * b = h i * g * m * (g * g) * m' * g := by
          rw [hadef, hbdef]; noncomm_ring
        rw [e1, hg.eq, hCg _ (hhC i), hCg _ hmC, hmm' i, hCg _ (hhC i)]
      rw [mul_sub, ← mul_assoc, h2, hCg _ (hhC i), sub_self]
    have hone : IsIdempotentElem (1 - g) := hg.one_sub
    have hle : C ⊔ Ideal.span {1 - g} ≤ leftAnnihilator {a * b - g} := by
      refine sup_le ?_ (fun z hz => mem_leftAnnihilator_singleton.mpr ?_)
      · -- the generators of `C` annihilate, and the annihilator is a left ideal
        rw [hCdef, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact mem_leftAnnihilator_singleton.mpr (hzero i)
      · have hz' : z * (1 - g) = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hone).mp hz
        have hga : (1 - g) * a = 0 := by
          rw [hadef, show (1 - g) * (g * m * g) = ((1 - g) * g) * m * g by noncomm_ring,
            show (1 - g) * g = 0 by rw [sub_mul, one_mul, hg.eq, sub_self], zero_mul, zero_mul]
        rw [← hz', mul_sub, show z * (1 - g) * (a * b) = (z * ((1 - g) * a)) * b by noncomm_ring,
          hga, mul_zero, zero_mul, show z * (1 - g) * g = z * ((1 - g) * g) by noncomm_ring,
          show (1 - g) * g = 0 by rw [sub_mul, one_mul, hg.eq, sub_self], mul_zero, sub_self]
    have hessC : IsEssential (C ⊔ Ideal.span {1 - g}) := by
      have h2 : IsEssentialIn (C ⊔ Ideal.span {1 - g})
          ((Ideal.span {g} : Ideal R) ⊔ Ideal.span {1 - g}) :=
        hess.sup_disjoint (isEssentialIn_self _) (IsIdempotentElem.isCompl_span_singleton_one_sub hg).disjoint
      rw [(IsIdempotentElem.isCompl_span_singleton_one_sub hg).sup_eq_top] at h2
      exact isEssentialIn_top_iff.mp h2
    have := hns _ (IsEssential.mono hle hessC)
    rwa [sub_eq_zero] at this
  -- but `b a ≠ g`, because `b` kills `h 0`
  have hb0 : h 0 * b = 0 := by
    rw [hbdef, show h 0 * (g * m' * g) = h 0 * g * m' * g by noncomm_ring, hCg _ (hhC 0),
      hm' 0, hc'def]
    simp
  have hba : b * a ≠ g := by
    intro hcon
    refine hne ?_
    rw [← hCg _ (hhC 0), ← hcon, ← mul_assoc, hb0, zero_mul]
  -- transport the pair to `R` by adding `1 - g`
  have hag : a * (1 - g) = 0 := by
    rw [hadef, show g * m * g * (1 - g) = g * m * (g * (1 - g)) by noncomm_ring,
      show g * (1 - g) = 0 by rw [mul_sub, mul_one, hg.eq, sub_self], mul_zero]
  have hbgz : b * (1 - g) = 0 := by
    rw [hbdef, show g * m' * g * (1 - g) = g * m' * (g * (1 - g)) by noncomm_ring,
      show g * (1 - g) = 0 by rw [mul_sub, mul_one, hg.eq, sub_self], mul_zero]
  have hga : (1 - g) * a = 0 := by
    rw [hadef, show (1 - g) * (g * m * g) = ((1 - g) * g) * m * g by noncomm_ring,
      show (1 - g) * g = 0 by rw [sub_mul, one_mul, hg.eq, sub_self], zero_mul, zero_mul]
  have hgb : (1 - g) * b = 0 := by
    rw [hbdef, show (1 - g) * (g * m' * g) = ((1 - g) * g) * m' * g by noncomm_ring,
      show (1 - g) * g = 0 by rw [sub_mul, one_mul, hg.eq, sub_self], zero_mul, zero_mul]
  have hsq : (1 - g) * (1 - g) = 1 - g := hg.one_sub
  have hprod : (a + (1 - g)) * (b + (1 - g)) = 1 := by
    rw [show (a + (1 - g)) * (b + (1 - g))
        = a * b + a * (1 - g) + ((1 - g) * b + (1 - g) * (1 - g)) by noncomm_ring,
      hab, hag, hgb, hsq]
    abel
  refine hba ?_
  have := hdf.mul_eq_one_symm hprod
  rw [show (b + (1 - g)) * (a + (1 - g))
      = b * a + b * (1 - g) + ((1 - g) * a + (1 - g) * (1 - g)) by noncomm_ring,
    hbgz, hga, hsq] at this
  have h3 : b * a + (1 - g) = 1 := by simpa using this
  have h4 : b * a = 1 - (1 - g) := eq_sub_of_add_eq h3
  rw [h4, sub_sub_cancel]

/-! ### Powers of a split monomorphism -/

/-- An idempotent orthogonal to the split monomorphism and its left inverse gives
a family of left and right factors whose products are diagonal. -/
theorem shift_products {B : Type*} [Ring B] {u v f : B} (huv : u * v = 1) (hf : IsIdempotentElem f)
    (huf : u * f = 0) (hfv : f * v = 0) (i j : ℕ) :
    (f * u ^ i) * (v ^ j * f) = if i = j then f else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [hf.eq]
    | succ j => simp [pow_succ' v j, ← mul_assoc, hfv]
  | succ i ih =>
    cases j with
    | zero => simp [pow_succ u i, mul_assoc, huf]
    | succ j =>
      have hcancel : u ^ (i + 1) * v ^ (j + 1) = u ^ i * v ^ j := by
        calc
          u ^ (i + 1) * v ^ (j + 1) = u ^ i * ((u * v) * v ^ j) := by
            simp only [pow_succ u i, pow_succ' v j, mul_assoc]
          _ = u ^ i * v ^ j := by rw [huv, one_mul]
      calc
        (f * u ^ (i + 1)) * (v ^ (j + 1) * f) =
            f * ((u ^ (i + 1) * v ^ (j + 1)) * f) := by simp only [mul_assoc]
        _ = (f * u ^ i) * (v ^ j * f) := by simp only [hcancel, mul_assoc]
        _ = _ := by simpa only [Nat.succ.injEq] using ih j

end DartLean
