module

public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.Regular.Comparability
public import DartLean.Slop.Injectivity.OrthogonalShift
public import DartLean.Slop.Injectivity.DirectlyIrreduciblePrime

@[expose] public section

universe u

namespace DartLean

/-! # A directly finite regular self-injective ring with trivial centre is simple

Goodearl, *Von Neumann Regular Rings*, **9.25** *(p. 105)*: a directly finite regular right
self-injective ring has a nonzero central idempotent inside every nonzero two-sided ideal.  Under
DART's `PROP_000038` ("directly irreducible": the only central idempotents are `0` and `1`) that
idempotent is `1`, so every nonzero two-sided ideal is the whole ring — i.e. the ring is
**simple**.  Goodearl routes through 9.26 and primeness; with direct irreducibility in hand 9.25
alone suffices.

## The argument

* `exists_orthogonal_step` — **`VNRR` 8.18 (a) ⟹ (c)**, one induction step, specialised.  Let `J`
  be a two-sided ideal with `1 ∉ J`, let `e ∈ J` be a nonzero idempotent, and let `f ∈ J` be an
  idempotent above `e` (`f e = e`).  Comparability (`comparable_one_sub`, `VNRR` 9.15) applied to
  `f` has only one admissible branch: `R (1 - f) ≲ R f` would give `1 - f = a (b a) b ∈ J` and
  hence `1 ∈ J`.  So `R f ≲ R (1 - f)`, say `a b = f`, `a (1 - f) = a`, and then

  `p := e a`,   `q := (1 - f) b e`,   `k := q p`

  is a nonzero idempotent in `J`, orthogonal to `f` on **both** sides (that is what the `1 - f`
  prefix in `q` buys), with `R e ≅ R k` witnessed by `p`, `q`.
* `exists_orthogonal_iso_family` — iterating the step along the partial sums
  `f₀ = e`, `f_{n+1} = f_n + k_n` produces an infinite family of nonzero pairwise orthogonal
  idempotents, each with `R e ≅ R (k n)`.
* `isSimpleRing_of_isCSRing_of_directlyIrreducible` — such a family contradicts Dedekind
  finiteness (`not_isDedekindFiniteMonoid_of_orthogonal_iso_family`, `VNRR` 5.7), so no two-sided
  ideal is proper and nonzero.
-/

variable {R : Type u} [Ring R]

/-- **One step of `VNRR` 8.18 (a) ⟹ (c).**

`J` is a two-sided ideal missing `1`, `e ∈ J` a nonzero idempotent, `f ∈ J` an idempotent with
`f e = e`.  Then `J` contains a nonzero idempotent `k`, orthogonal to `f` on both sides, with
`R e ≅ R k` (elementwise: `p`, `q` with `e p = p`, `p k = p`, `k q = q`, `q e = q`, `p q = e`,
`q p = k`).

Comparability is applied to the complementary pair `R f`, `R (1 - f)`; the branch
`R (1 - f) ≲ R f` is impossible because it would put `1` into `J`. -/
theorem exists_orthogonal_step (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {J : Ideal R} (hJ : ∀ x ∈ J, ∀ r : R, x * r ∈ J) (hJ1 : (1 : R) ∉ J)
    {e f : R} (he : IsIdempotentElem e) (hene : e ≠ 0) (heJ : e ∈ J)
    (hf : IsIdempotentElem f) (hfJ : f ∈ J) (hfe : f * e = e) :
    ∃ k : R, k ≠ 0 ∧ k ∈ J ∧ IsIdempotentElem k ∧ f * k = 0 ∧ k * f = 0 ∧
      (∃ p q : R, e * p = p ∧ p * k = p ∧ k * q = q ∧ q * e = q ∧ p * q = e ∧ q * p = k) := by
  rcases comparable_one_sub hreg hcs hns hprime hf with
    ⟨a, b, hfa, ha1f, hbf, hab⟩ | ⟨a, b, h1fa, haf, hb1f, hab⟩
  · -- `R f ≲ R (1 - f)`: this is the branch that produces the next idempotent
    have haf0 : a * f = 0 := by
      have h := ha1f
      rw [mul_sub, mul_one, sub_eq_self] at h
      exact h
    obtain ⟨p, hpdef⟩ : ∃ p : R, p = e * a := ⟨_, rfl⟩
    obtain ⟨q, hqdef⟩ : ∃ q : R, q = (1 - f) * b * e := ⟨_, rfl⟩
    have hpq : p * q = e := by
      rw [hpdef, hqdef,
        show e * a * ((1 - f) * b * e) = e * (a * (1 - f)) * b * e by noncomm_ring, ha1f,
        show e * a * b * e = e * (a * b) * e by noncomm_ring, hab,
        show e * f * e = e * (f * e) by noncomm_ring, hfe, he.eq]
    have hep : e * p = p := by rw [hpdef, ← mul_assoc, he.eq]
    have hqe : q * e = q := by rw [hqdef, mul_assoc, he.eq]
    have hkidem : IsIdempotentElem (q * p) := by
      change q * p * (q * p) = q * p
      rw [show q * p * (q * p) = q * (p * q) * p by noncomm_ring, hpq, hqe]
    have hpk : p * (q * p) = p := by rw [← mul_assoc, hpq, hep]
    have hkq : q * p * q = q := by rw [mul_assoc, hpq, hqe]
    have hk0 : q * p ≠ 0 := by
      intro h0
      refine hene ?_
      have hp0 : p = 0 := by rw [← hpk, h0, mul_zero]
      rw [← hpq, hp0, zero_mul]
    have hfq : f * q = 0 := by
      rw [hqdef, show f * ((1 - f) * b * e) = f * (1 - f) * b * e by noncomm_ring,
        show f * (1 - f) = 0 by rw [mul_sub, mul_one, hf.eq, sub_self], zero_mul, zero_mul]
    have hpf : p * f = 0 := by rw [hpdef, mul_assoc, haf0, mul_zero]
    refine ⟨q * p, hk0, ?_, hkidem, ?_, ?_, ⟨p, q, hep, hpk, hkq, hqe, hpq, rfl⟩⟩
    · -- `k ∈ J`, because `e ∈ J` and `J` is two-sided
      rw [hqdef]
      exact hJ _ (Ideal.mul_mem_left J ((1 - f) * b) heJ) _
    · -- `f k = 0`
      rw [← mul_assoc, hfq, zero_mul]
    · -- `k f = 0`
      rw [mul_assoc, hpf, mul_zero]
  · -- `R (1 - f) ≲ R f`: impossible, it forces `1 ∈ J`
    exfalso
    have hgf : b * a * f = b * a := by rw [mul_assoc, haf]
    have hgJ : b * a ∈ J := by
      rw [← hgf]
      exact Ideal.mul_mem_left J _ hfJ
    have hag : a * (b * a) = a := by rw [← mul_assoc, hab, h1fa]
    have h1f : 1 - f ∈ J := by
      rw [← hab, show a * b = a * (b * a) * b by rw [hag]]
      exact hJ _ (Ideal.mul_mem_left J _ hgJ) _
    exact hJ1 (by simpa using J.add_mem hfJ h1f)

/-- **`VNRR` 8.18 (a) ⟹ (c), iterated.**

A proper nonzero two-sided ideal `J` of a regular, left CS, left nonsingular, prime ring contains
an infinite family of nonzero pairwise orthogonal idempotents `k n`, all with `R e ≅ R (k n)` for
one fixed idempotent `e`.

The partial sums `f₀ = e`, `f_{n+1} = f_n + k n` stay inside `J`, stay idempotent and stay above
`e`, which is exactly the hypothesis `exists_orthogonal_step` consumes; orthogonality of `k i` and
`k j` for `i < j` comes from `k i * f j = k i = f j * k i` and `f j * k j = 0 = k j * f j`. -/
theorem exists_orthogonal_iso_family (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {J : Ideal R} (hJ : ∀ x ∈ J, ∀ r : R, x * r ∈ J) (hJ0 : J ≠ ⊥) (hJ1 : (1 : R) ∉ J) :
    ∃ (k : ℕ → R) (e : R), k 0 ≠ 0 ∧ (∀ i j, i ≠ j → k i * k j = 0) ∧
      ∀ i, ∃ p q : R, e * p = p ∧ p * k i = p ∧ k i * q = q ∧ q * e = q ∧
        p * q = e ∧ q * p = k i := by
  classical
  -- a nonzero idempotent inside `J`
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨y, hy⟩ := hreg x
  have he : IsIdempotentElem (x * y) := by
    change x * y * (x * y) = x * y
    rw [show x * y * (x * y) = x * y * x * y by noncomm_ring, ← hy]
  have heJ : x * y ∈ J := hJ x hxJ y
  have hene : x * y ≠ 0 := fun h0 => hx0 (by rw [hy, h0, zero_mul])
  -- the step, packaged as a function on partial sums
  have hstep : ∀ s : {f : R // IsIdempotentElem f ∧ f ∈ J ∧ f * (x * y) = x * y ∧
      (x * y) * f = x * y},
      ∃ k : R, k ≠ 0 ∧ IsIdempotentElem k ∧ s.val * k = 0 ∧ k * s.val = 0 ∧
        (∃ p q : R, (x * y) * p = p ∧ p * k = p ∧ k * q = q ∧ q * (x * y) = q ∧
          p * q = x * y ∧ q * p = k) ∧
        (IsIdempotentElem (s.val + k) ∧ (s.val + k) ∈ J ∧ (s.val + k) * (x * y) = x * y ∧
          (x * y) * (s.val + k) = x * y) := by
    rintro ⟨f, hf, hfJ, hfe, hef⟩
    obtain ⟨k, hk0, hkJ, hkidem, hfk, hkf, hiso⟩ :=
      exists_orthogonal_step hreg hcs hns hprime hJ hJ1 he hene heJ hf hfJ hfe
    refine ⟨k, hk0, hkidem, hfk, hkf, hiso,
      IsIdempotentElem.add hf hkidem (by rw [hfk, hkf, add_zero]), J.add_mem hfJ hkJ, ?_, ?_⟩
    · rw [add_mul, hfe, show k * (x * y) = k * (f * (x * y)) by rw [hfe], ← mul_assoc, hkf,
        zero_mul, add_zero]
    · rw [mul_add, hef, show (x * y) * k = ((x * y) * f) * k by rw [hef], mul_assoc, hfk,
        mul_zero, add_zero]
  choose K hK0 hKidem hKl hKr hKiso hKinv using hstep
  -- the partial sums
  set F : ℕ → {f : R // IsIdempotentElem f ∧ f ∈ J ∧ f * (x * y) = x * y ∧
      (x * y) * f = x * y} :=
    fun n => Nat.rec ⟨x * y, he, heJ, he.eq, he.eq⟩ (fun _ s => ⟨s.val + K s, hKinv s⟩) n with hFdef
  have hFsucc : ∀ n, (F (n + 1)).val = (F n).val + K (F n) := fun _ => rfl
  -- each new idempotent is absorbed by every later partial sum
  have hchain : ∀ i j, i < j → K (F i) * (F j).val = K (F i) ∧ (F j).val * K (F i) = K (F i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      exact ⟨by rw [hFsucc i, mul_add, hKr (F i), (hKidem (F i)).eq, zero_add],
        by rw [hFsucc i, add_mul, hKl (F i), (hKidem (F i)).eq, zero_add]⟩
    | succ j _ ih =>
      have h1 : K (F i) * K (F j) = 0 := by rw [← ih.1, mul_assoc, hKl (F j), mul_zero]
      have h2 : K (F j) * K (F i) = 0 := by rw [← ih.2, ← mul_assoc, hKr (F j), zero_mul]
      exact ⟨by rw [hFsucc j, mul_add, ih.1, h1, add_zero],
        by rw [hFsucc j, add_mul, ih.2, h2, add_zero]⟩
  refine ⟨fun n => K (F n), x * y, hK0 (F 0), fun i j hij => ?_, fun i => hKiso (F i)⟩
  change K (F i) * K (F j) = 0
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [← (hchain i j hlt).1, mul_assoc, hKl (F j), mul_zero]
  · rw [← (hchain j i hgt).2, ← mul_assoc, hKr (F i), zero_mul]

/-- **Goodearl `VNRR` 9.25, under direct irreducibility.**

A von Neumann regular, left CS, left self-injective, Dedekind finite ring whose only central
idempotents are `0` and `1` is **simple**.

A proper nonzero two-sided ideal would carry an infinite orthogonal family of isomorphic
summands (`exists_orthogonal_iso_family`, `VNRR` 8.18), and that contradicts Dedekind finiteness
(`not_isDedekindFiniteMonoid_of_orthogonal_iso_family`, `VNRR` 5.7).  Primeness — the input to
the comparability theorem `VNRR` 9.15 — comes from `prime_of_directlyIrreducible`. -/
theorem isSimpleRing_of_isCSRing_of_directlyIrreducible [Nontrivial R]
    (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R) (hbaer : Module.Baer R R)
    (hirr : ∀ e : R, IsIdempotentElem e → (∀ x : R, e * x = x * e) → e = 0 ∨ e = 1)
    (hdf : IsDedekindFiniteMonoid R) : IsSimpleRing R := by
  have hns : IsLeftNonsingular R := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  have hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 :=
    fun _ _ hab => prime_of_directlyIrreducible hcs hns hsemi hirr hab
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases h1 : (1 : R) ∈ I
  · exact Or.inr ((TwoSidedIdeal.one_mem_iff I).mp h1)
  refine Or.inl ?_
  by_contra hbot
  obtain ⟨z, hzI, hz0⟩ : ∃ z, z ∈ I ∧ z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hbot (SetLike.ext fun w => ⟨fun hw => by simpa using hcon w hw, fun hw => ?_⟩)
    have hw0 : w = 0 := by simpa using hw
    rw [hw0]
    exact zero_mem I
  have hJ : ∀ w ∈ I.asIdeal, ∀ r : R, w * r ∈ I.asIdeal := fun w hw r =>
    TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hw))
  have hJ0 : I.asIdeal ≠ ⊥ := fun hc => hz0 (by
    simpa using (hc ▸ (TwoSidedIdeal.mem_asIdeal.mpr hzI) : z ∈ (⊥ : Ideal R)))
  have hJ1 : (1 : R) ∉ I.asIdeal := fun hc => h1 (TwoSidedIdeal.mem_asIdeal.mp hc)
  obtain ⟨k, e, hk0, horth, hiso⟩ :=
    exists_orthogonal_iso_family hreg hcs hns hprime hJ hJ0 hJ1
  exact not_isDedekindFiniteMonoid_of_orthogonal_iso_family hcs hns hbaer hk0 horth hiso hdf

end DartLean
