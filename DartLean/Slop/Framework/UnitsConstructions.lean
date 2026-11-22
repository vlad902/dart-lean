module

public import DartLean.Ring
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.OreExtension.SkewLaurent
public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.PowerSeries.SkewPowerSeries
public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraLengthGraded

@[expose] public section

namespace DartLean

/-! # Generic lemmas for stating `units` of the DaRT rings

Helpers for the SUB_2 (units) cells. -/

/-- In a (possibly noncommutative) local ring the units are exactly the elements outside the
Jacobson radical. -/
theorem isUnit_iff_notMem_jacobson_of_isLocalRing {R : Type*} [Ring R] [IsLocalRing R] {x : R} :
    IsUnit x ↔ x ∉ Ring.jacobson R := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal, not_not]

theorem mem_units_iff_notMem_jacobson_of_isLocalRing {R : Type*} [Ring R] [IsLocalRing R]
    {x : R} : x ∈ units R ↔ x ∉ Ring.jacobson R :=
  isUnit_iff_notMem_jacobson_of_isLocalRing

/-- In a local ring, a ring map `f` to a division ring that kills the Jacobson radical detects
units: `x` is a unit iff `f x ≠ 0`. -/
theorem isUnit_iff_ne_zero_of_jacobson_le_ker {R K : Type*} [Ring R] [IsLocalRing R]
    [DivisionRing K] (f : R →+* K) (h : ∀ x ∈ Ring.jacobson R, f x = 0) {x : R} :
    IsUnit x ↔ f x ≠ 0 := by
  constructor
  · intro hu
    exact (hu.map f).ne_zero
  · intro hx
    rw [isUnit_iff_notMem_jacobson_of_isLocalRing]
    exact fun hj => hx (h x hj)

/-! ## Units of monoid algebras graded by a two-unique-products monoid

Over a ring without zero divisors, a unit of `D[G]` with `G` having two unique products is a
monomial.  This generalizes `FreeField.R196.Units.exists_eq_single_of_isUnit` (`G = ℤ`). -/

section MonoidAlgebra

open MonoidAlgebra

theorem _root_.MonoidAlgebra.exists_eq_single_of_isUnit_of_twoUniqueProds {D G : Type*} [Semiring D]
    [Nontrivial D] [NoZeroDivisors D] [Monoid G] [TwoUniqueProds G] {p : MonoidAlgebra D G} (hp : IsUnit p) :
    ∃ (N : G) (w : D), p = single N w := by
  classical
  obtain ⟨q, hpq⟩ : ∃ q, p * q = 1 := ⟨↑hp.unit⁻¹, hp.mul_val_inv⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
  have hA : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hp0)
  have hB : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hq0)
  have key : ∀ a b, a ∈ p.coeff.support → b ∈ q.coeff.support →
      UniqueMul p.coeff.support q.coeff.support a b → a * b = 1 := by
    intro a b ha hb hu
    have h := coeff_mul_mul_of_uniqueMul hu
    rw [hpq] at h
    by_contra hne
    rw [one_def, coeff_single, Finsupp.single_eq_of_ne hne] at h
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h.symm
  have hcard : p.coeff.support.card = 1 := by
    by_contra hne
    have h1 : 1 < p.coeff.support.card * q.coeff.support.card := by
      have := hA.card_pos; have := hB.card_pos
      calc 1 < p.coeff.support.card := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ this
    obtain ⟨p1, hp1, p2, hp2, hne12, hu1, hu2⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card h1
    rw [Finset.mem_product] at hp1 hp2
    have e1 := key _ _ hp1.1 hp1.2 hu1
    have e2 := key _ _ hp2.1 hp2.2 hu2
    have := hu1 hp2.1 hp2.2 (by rw [e1, e2])
    exact hne12 (Prod.ext this.1 this.2).symm
  obtain ⟨N, hN⟩ := Finset.card_eq_one.1 hcard
  refine ⟨N, p.coeff N, ?_⟩
  rw [← coeff_inj, coeff_single]
  exact (Finsupp.support_eq_singleton.1 hN).2

/-- The units of `D[G]` (`D` without zero divisors, `G` with two unique products) are the
monomials `w • g` with `w` a unit of `D` and `g` a unit of `G`. -/
theorem _root_.MonoidAlgebra.isUnit_iff_of_twoUniqueProds {D G : Type*} [Semiring D]
    [Nontrivial D] [NoZeroDivisors D] [Monoid G] [TwoUniqueProds G] {p : MonoidAlgebra D G} :
    IsUnit p ↔ ∃ (g : G) (w : D), IsUnit g ∧ IsUnit w ∧ p = single g w := by
  classical
  constructor
  · intro hp
    obtain ⟨N, w, rfl⟩ := exists_eq_single_of_isUnit_of_twoUniqueProds hp
    obtain ⟨M, v, hv⟩ := exists_eq_single_of_isUnit_of_twoUniqueProds
      (hp.unit⁻¹).isUnit
    have h1 : single N w * single M v = 1 := by rw [← hv]; exact hp.mul_val_inv
    have h2 : single M v * single N w = 1 := by rw [← hv]; exact hp.val_inv_mul
    rw [single_mul_single, one_def] at h1 h2
    have e1 := congrArg (fun f => f.coeff 1) h1
    have e2 := congrArg (fun f => f.coeff 1) h2
    simp only [coeff_single] at e1 e2
    by_cases hNM : N * M = 1
    · by_cases hMN : M * N = 1
      · rw [hNM, Finsupp.single_eq_same, Finsupp.single_eq_same] at e1
        rw [hMN, Finsupp.single_eq_same, Finsupp.single_eq_same] at e2
        exact ⟨N, w, ⟨⟨N, M, hNM, hMN⟩, rfl⟩, ⟨⟨w, v, e1, e2⟩, rfl⟩, rfl⟩
      · rw [Finsupp.single_eq_of_ne (Ne.symm hMN), Finsupp.single_eq_same] at e2
        exact absurd e2 zero_ne_one
    · rw [Finsupp.single_eq_of_ne (Ne.symm hNM), Finsupp.single_eq_same] at e1
      exact absurd e1 zero_ne_one
  · rintro ⟨g, w, ⟨g, rfl⟩, ⟨w, rfl⟩, rfl⟩
    refine ⟨⟨single (g : G) (w : D), single ((g⁻¹ : Gˣ) : G) ((w⁻¹ : Dˣ) : D), ?_, ?_⟩, rfl⟩ <;>
      simp [single_mul_single, one_def]

end MonoidAlgebra

section AddMonoidAlgebra

open AddMonoidAlgebra

theorem _root_.AddMonoidAlgebra.exists_eq_single_of_isUnit_of_twoUniqueSums {D G : Type*} [Semiring D]
    [Nontrivial D] [NoZeroDivisors D] [AddMonoid G] [TwoUniqueSums G] {p : AddMonoidAlgebra D G} (hp : IsUnit p) :
    ∃ (N : G) (w : D), p = single N w := by
  classical
  obtain ⟨q, hpq⟩ : ∃ q, p * q = 1 := ⟨↑hp.unit⁻¹, hp.mul_val_inv⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
  have hA : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hp0)
  have hB : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hq0)
  have key : ∀ a b, a ∈ p.coeff.support → b ∈ q.coeff.support →
      UniqueAdd p.coeff.support q.coeff.support a b → a + b = 0 := by
    intro a b ha hb hu
    have h := coeff_mul_add_of_uniqueAdd hu
    rw [hpq] at h
    by_contra hne
    rw [one_def, coeff_single, Finsupp.single_eq_of_ne hne] at h
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h.symm
  have hcard : p.coeff.support.card = 1 := by
    by_contra hne
    have h1 : 1 < p.coeff.support.card * q.coeff.support.card := by
      have := hA.card_pos; have := hB.card_pos
      calc 1 < p.coeff.support.card := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ this
    obtain ⟨p1, hp1, p2, hp2, hne12, hu1, hu2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h1
    rw [Finset.mem_product] at hp1 hp2
    have e1 := key _ _ hp1.1 hp1.2 hu1
    have e2 := key _ _ hp2.1 hp2.2 hu2
    have := hu1 hp2.1 hp2.2 (by rw [e1, e2])
    exact hne12 (Prod.ext this.1 this.2).symm
  obtain ⟨N, hN⟩ := Finset.card_eq_one.1 hcard
  refine ⟨N, p.coeff N, ?_⟩
  rw [← coeff_inj, coeff_single]
  exact (Finsupp.support_eq_singleton.1 hN).2

/-- The units of `D[G]` (`D` without zero divisors, `G` with two unique products) are the
monomials. -/
theorem _root_.AddMonoidAlgebra.isUnit_iff_of_twoUniqueSums {D G : Type*} [Semiring D]
    [Nontrivial D] [NoZeroDivisors D] [AddMonoid G] [TwoUniqueSums G] {p : AddMonoidAlgebra D G} :
    IsUnit p ↔ ∃ (g : G) (w : D), IsAddUnit g ∧ IsUnit w ∧ p = single g w := by
  classical
  constructor
  · intro hp
    obtain ⟨N, w, rfl⟩ := exists_eq_single_of_isUnit_of_twoUniqueSums hp
    obtain ⟨M, v, hv⟩ := exists_eq_single_of_isUnit_of_twoUniqueSums
      (hp.unit⁻¹).isUnit
    have h1 : single N w * single M v = 1 := by rw [← hv]; exact hp.mul_val_inv
    have h2 : single M v * single N w = 1 := by rw [← hv]; exact hp.val_inv_mul
    rw [single_mul_single, one_def] at h1 h2
    have e1 := congrArg (fun f => f.coeff 0) h1
    have e2 := congrArg (fun f => f.coeff 0) h2
    simp only [coeff_single] at e1 e2
    by_cases hNM : N + M = 0
    · by_cases hMN : M + N = 0
      · rw [hNM, Finsupp.single_eq_same, Finsupp.single_eq_same] at e1
        rw [hMN, Finsupp.single_eq_same, Finsupp.single_eq_same] at e2
        exact ⟨N, w, ⟨⟨N, M, hNM, hMN⟩, rfl⟩, ⟨⟨w, v, e1, e2⟩, rfl⟩, rfl⟩
      · rw [Finsupp.single_eq_of_ne (Ne.symm hMN), Finsupp.single_eq_same] at e2
        exact absurd e2 zero_ne_one
    · rw [Finsupp.single_eq_of_ne (Ne.symm hNM), Finsupp.single_eq_same] at e1
      exact absurd e1 zero_ne_one
  · rintro ⟨g, w, ⟨g, rfl⟩, ⟨w, rfl⟩, rfl⟩
    refine ⟨⟨single (g : G) (w : D), single ((-g : AddUnits G) : G) ((w⁻¹ : Dˣ) : D), ?_, ?_⟩, rfl⟩ <;>
      simp [single_mul_single, one_def]

end AddMonoidAlgebra

/-- The units of a free algebra over a commutative ring without zero divisors are the units of
the base ring. -/
theorem _root_.FreeAlgebra.isUnit_iff_of_noZeroDivisors {R X : Type*} [CommRing R] [Nontrivial R]
    [NoZeroDivisors R] {x : FreeAlgebra R X} :
    IsUnit x ↔ ∃ c : R, IsUnit c ∧ x = algebraMap R (FreeAlgebra R X) c := by
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)
  rw [← MulEquiv.isUnit_map e.toMulEquiv]
  change IsUnit (e x) ↔ _
  rw [MonoidAlgebra.isUnit_iff_of_twoUniqueProds]
  constructor
  · rintro ⟨g, w, hg, hw, h⟩
    rw [isUnit_iff_eq_one] at hg
    subst hg
    refine ⟨w, hw, e.injective ?_⟩
    rw [h, AlgEquiv.commutes]
    rfl
  · rintro ⟨c, hc, rfl⟩
    refine ⟨1, c, isUnit_one, hc, ?_⟩
    rw [AlgEquiv.commutes]
    rfl

/-! ## Skew and differential polynomial rings over a division ring -/

/-- The units of a twisted Laurent ring `k[t, t⁻¹; σ]` are the monomials `a tᵐ`, `a ≠ 0`. -/
theorem SkewLaurent.isUnit_iff_exists_single {k : Type*} [Field k]
    [MulSemiringAction (Multiplicative ℤ) k] {f : SkewLaurent k} :
    IsUnit f ↔ ∃ (m : ℤ) (a : k), a ≠ 0 ∧ f = SkewMonoidAlgebra.single (Multiplicative.ofAdd m) a := by
  constructor
  · intro hf
    have hf0 : f ≠ 0 := hf.ne_zero
    exact ⟨_, _, SkewLaurent.cf_deg_ne_zero hf0,
      SkewLaurent.eq_single_of_width_eq_zero hf0 (SkewLaurent.width_eq_zero_of_isUnit hf)⟩
  · rintro ⟨m, a, ha, rfl⟩
    exact SkewLaurent.isUnit_single ha m

/-- The units of a skew polynomial ring `D[x; φ]` over a division ring (`φ` injective) are the
nonzero constants. -/
theorem SkewPolynomial.isUnit_iff_eq_C_of_divisionRing {D : Type*} [DivisionRing D]
    [MulSemiringAction (Multiplicative ℕ) D] {f : SkewPolynomial D} :
    IsUnit f ↔ ∃ c : D, c ≠ 0 ∧ f = SkewPolynomial.C c := by
  constructor
  · intro hf
    have hdeg := SkewPolynomial.natDegree_eq_zero_of_isUnit
      (SkewPolynomial.φ (R := D)).injective hf
    have hfC := SkewPolynomial.eq_C_of_natDegree_eq_zero hdeg
    refine ⟨_, fun h0 => hf.ne_zero ?_, hfC⟩
    rw [hfC, h0, map_zero]
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (SkewPolynomial.CRingHom : D →+* SkewPolynomial D)

/-- The units of a differential polynomial ring `k[x; d]` over a division ring are the nonzero
constants. -/
theorem DiffPoly.isUnit_iff_eq_C {k : Type*} [DivisionRing k] {d : RingDerivation k}
    {f : DiffPoly d} : IsUnit f ↔ ∃ c : k, c ≠ 0 ∧ f = DiffPoly.C d c := by
  constructor
  · intro hf
    obtain ⟨g, hfg⟩ : ∃ g, f * g = 1 := ⟨↑hf.unit⁻¹, hf.mul_val_inv⟩
    have hf0 : f ≠ 0 := hf.ne_zero
    have hg0 : g ≠ 0 := by rintro rfl; simp at hfg
    obtain ⟨M, hM, hcM⟩ := DiffPoly.exists_degLe_coeff_ne_zero hf0
    obtain ⟨m, hm, hcm⟩ := DiffPoly.exists_degLe_coeff_ne_zero hg0
    have htop := DiffPoly.coeff_mul_top hM hm
    rw [hfg, show (1 : DiffPoly d) = DiffPoly.C d 1 from rfl, DiffPoly.coeff_C] at htop
    have hM0 : M = 0 := by
      by_contra hne
      rw [ite_eq_right (by omega)] at htop
      exact mul_ne_zero hcM hcm htop.symm
    subst hM0
    have hc0 : DiffPoly.coeff d f 0 ≠ 0 := hcM
    refine ⟨_, hc0, ?_⟩
    have key : ∀ j, DiffPoly.coeff d f j = DiffPoly.coeff d (DiffPoly.C d (DiffPoly.coeff d f 0)) j := by
      intro j
      rw [DiffPoly.coeff_C]
      split_ifs with h
      · rw [← h]
      · exact (DiffPoly.degLe_iff.mp hM) j (by omega)
    exact Finsupp.ext key
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (DiffPoly.C d)

/-! ## Triangular rings -/

/-- A triangular matrix `[[a, n], [0, b]]` is a unit iff its diagonal entries `a`, `b` are. -/
theorem Triangular.isUnit_iff_diag {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N] [Module A N]
    [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] {x : Triangular A B N} :
    IsUnit x ↔ IsUnit x.fst.1 ∧ IsUnit x.fst.2 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, Prod.isUnit_iff]

/-! ## Units lift along surjections with kernel inside the Jacobson radical -/

/-- If `f : R → S` is surjective with `ker f ⊆ J(R)`, then `x` is a unit iff `f x` is. -/
theorem isUnit_iff_isUnit_map_of_ker_le_jacobson {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : ∀ x, f x = 0 → x ∈ Ring.jacobson R) {u : R} :
    IsUnit u ↔ IsUnit (f u) := by
  refine ⟨fun h => h.map f, fun h => ?_⟩
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := hf ↑w⁻¹
  have m1 : v * u - 1 ∈ Ring.jacobson R := hker _ (by
    rw [map_sub, map_mul, hv, ← hw, map_one, w.inv_mul, sub_self])
  have m2 : u * v - 1 ∈ Ring.jacobson R := hker _ (by
    rw [map_sub, map_mul, hv, ← hw, map_one, w.mul_inv, sub_self])
  have U1 : IsUnit (v * u) := by
    have h' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp m1 1
    rw [one_mul] at h'
    rwa [show (1 : R) + (v * u - 1) = v * u by abel] at h'
  have U2 : IsUnit (u * v) := by
    have h' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp m2 1
    rw [one_mul] at h'
    rwa [show (1 : R) + (u * v - 1) = u * v by abel] at h'
  obtain ⟨s, hs⟩ := U2.exists_right_inv
  obtain ⟨t, ht⟩ := U1.exists_left_inv
  have hR : u * (v * s) = 1 := by rw [← mul_assoc]; exact hs
  have hL : t * v * u = 1 := by rw [mul_assoc]; exact ht
  have hEq : t * v = v * s := by
    calc t * v = t * v * (u * (v * s)) := by rw [hR, mul_one]
      _ = t * v * u * (v * s) := by rw [← mul_assoc]
      _ = v * s := by rw [hL, one_mul]
  exact ⟨⟨u, v * s, hR, by rw [← hEq]; exact hL⟩, rfl⟩

/-- Matrix version: if `f : R ↠ K` (`K` commutative) and every matrix killed entrywise by `f` lies
in `J(Mₙ(R))`, then `M` is a unit iff `det (f M)` is a unit of `K`. -/
theorem _root_.Matrix.isUnit_iff_isUnit_det_map_of_ker_le_jacobson {n R K : Type*} [Fintype n]
    [DecidableEq n] [Ring R] [CommRing K] (f : R →+* K) (hf : Function.Surjective f)
    (hker : ∀ M : Matrix n n R, M.map f = 0 → M ∈ Ring.jacobson (Matrix n n R))
    {M : Matrix n n R} : IsUnit M ↔ IsUnit (M.map f).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_isUnit_map_of_ker_le_jacobson (f.mapMatrix (m := n)) (fun N => ?_) hker
  exact ⟨N.map fun a => (hf a).choose, by ext i j; simp [(hf _).choose_spec]⟩

/-- In a commutative ring whose Jacobson radical is the intersection of two maximal ideals
`M₁, M₂`, the units are the elements outside both. -/
theorem isUnit_iff_notMem_of_jacobson_eq_inf {R : Type*} [CommRing R] {M₁ M₂ : Ideal R}
    [M₁.IsMaximal] [M₂.IsMaximal] (hJ : Ring.jacobson R = M₁ ⊓ M₂) {x : R} :
    IsUnit x ↔ x ∉ M₁ ∧ x ∉ M₂ := by
  constructor
  · intro hu
    exact ⟨fun h => Ideal.IsMaximal.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h hu),
      fun h => Ideal.IsMaximal.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h hu)⟩
  · rintro ⟨h₁, h₂⟩
    by_contra hu
    obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {x})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hxM' : x ∈ M := hxM (Ideal.mem_span_singleton_self x)
    have hJM : M₁ ⊓ M₂ ≤ M := hJ ▸ Ring.jacobson_le_of_isMaximal M
    have hprod : M₁ * M₂ ≤ M := Ideal.mul_le_inf.trans hJM
    rcases hM.isPrime.mul_le.mp hprod with h | h
    · exact h₁ ((Ideal.IsMaximal.eq_of_le ‹M₁.IsMaximal› hM.ne_top h) ▸ hxM')
    · exact h₂ ((Ideal.IsMaximal.eq_of_le ‹M₂.IsMaximal› hM.ne_top h) ▸ hxM')

/-! ## Localizations at saturated submonoids -/

/-- In the localization at a saturated submonoid `M` (`xy ∈ M → x ∈ M`), a fraction `a / s` is a
unit iff its numerator lies in `M`. -/
theorem _root_.IsLocalization.isUnit_mk'_iff_of_saturated {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {M : Submonoid R} [IsLocalization M S] (hM : ∀ x y : R, x * y ∈ M → x ∈ M)
    (a : R) (s : M) : IsUnit (IsLocalization.mk' S a s) ↔ a ∈ M := by
  have hs : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  have hspec := IsLocalization.mk'_spec S a s
  constructor
  · intro h
    have ha : IsUnit (algebraMap R S a) := hspec ▸ h.mul hs
    obtain ⟨y, hy⟩ := ha.exists_right_inv
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    have h1 : algebraMap R S (a * b) = algebraMap R S t := by
      have := IsLocalization.mk'_spec S b t
      rw [map_mul, ← this, ← mul_assoc, hy, one_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp h1
    have hmem : a * (b * c) ∈ M := by
      have : (c : R) * (t : R) ∈ M := M.mul_mem c.property t.property
      rw [← hc] at this
      rwa [show (c : R) * (a * b) = a * (b * c) by ring] at this
    exact hM _ _ hmem
  · intro ha
    have hau : IsUnit (algebraMap R S a) := IsLocalization.map_units S ⟨a, ha⟩
    rw [← hspec] at hau
    exact isUnit_of_mul_isUnit_left hau

/-- Membership form of `IsLocalization.isUnit_mk'_iff_of_saturated`. -/
theorem _root_.IsLocalization.isUnit_iff_exists_mk'_of_saturated {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {M : Submonoid R} [IsLocalization M S] (hM : ∀ x y : R, x * y ∈ M → x ∈ M)
    (x : S) : IsUnit x ↔ ∃ (a : R) (s : M), IsLocalization.mk' S a s = x ∧ a ∈ M := by
  constructor
  · intro hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    exact ⟨a, s, rfl, (IsLocalization.isUnit_mk'_iff_of_saturated hM a s).mp hx⟩
  · rintro ⟨a, s, rfl, ha⟩
    exact (IsLocalization.isUnit_mk'_iff_of_saturated hM a s).mpr ha

/-! ## Skew power series -/

/-- A skew power series `f ∈ A[[x; σ]]` has a right inverse as soon as its constant term does. -/
theorem SkewPowerSeries.exists_mul_eq_one_of_constantCoeff {A : Type*} [Ring A] {σ : A →+* A}
    {f : SkewPowerSeries A σ} {β : A} (hβ : f.coeff 0 * β = 1) :
    ∃ g : SkewPowerSeries A σ, f * g = 1 ∧ g.coeff 0 = β := by
  obtain ⟨g, hg, hg0⟩ := SkewPowerSeries.exists_mul_eq_right 1 f 0 β hβ (fun q hq => absurd hq
    (Nat.not_lt_zero q)) (fun q hq => absurd hq (Nat.not_lt_zero q))
  refine ⟨g, hg, ?_⟩
  rw [hg0]
  simp

/-- **A skew power series is a unit iff its constant term is.** -/
theorem SkewPowerSeries.isUnit_iff_isUnit_constantCoeff {A : Type*} [Ring A] {σ : A →+* A}
    {f : SkewPowerSeries A σ} :
    IsUnit f ↔ IsUnit (SkewPowerSeries.constantCoeff f) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h
  rw [SkewPowerSeries.constantCoeff_apply] at hu
  obtain ⟨g, hfg, hg0⟩ := SkewPowerSeries.exists_mul_eq_one_of_constantCoeff
    (f := f) (β := ↑u⁻¹) (by rw [← hu, u.mul_inv])
  obtain ⟨k, hgk, -⟩ := SkewPowerSeries.exists_mul_eq_one_of_constantCoeff
    (f := g) (β := ↑u) (by rw [hg0, u.inv_mul])
  have hfk : f = k := by
    calc f = f * (g * k) := by rw [hgk, mul_one]
      _ = k := by rw [← mul_assoc, hfg, one_mul]
  subst hfk
  exact ⟨⟨f, g, hfg, hgk⟩, rfl⟩

/-! ## Units of monoid algebras over an `ℕ`-graded unique-products monoid -/

/-- **Units of `D[G]` for an `ℕ`-graded unique-products monoid** `G` (only `1` in degree `0`):
they are the scalars `w • 1` with `w` a unit of `D`. -/
theorem _root_.MonoidAlgebra.isUnit_iff_of_uniqueProds_of_grading {D G : Type*} [Semiring D]
    [NoZeroDivisors D] [Nontrivial D] [Monoid G] [UniqueProds G] (len : G → ℕ)
    (hlen : ∀ a b, len (a * b) = len a + len b) (hlen0 : ∀ a, len a = 0 → a = 1)
    {p : MonoidAlgebra D G} : IsUnit p ↔ ∃ w : D, IsUnit w ∧ p = MonoidAlgebra.single 1 w := by
  constructor
  · intro hp
    obtain ⟨q, h1, h2⟩ : ∃ q, p * q = 1 ∧ q * p = 1 := ⟨_, hp.mul_val_inv, hp.val_inv_mul⟩
    have ep := MonoidAlgebraLength.eq_single_one_of_isUnit len hlen hlen0 hp
    have eq := MonoidAlgebraLength.eq_single_one_of_isUnit len hlen hlen0
      (⟨⟨q, p, h2, h1⟩, rfl⟩ : IsUnit q)
    refine ⟨p.coeff 1, ⟨⟨p.coeff 1, q.coeff 1, ?_, ?_⟩, rfl⟩, ep⟩
    · have := congrArg (fun f : MonoidAlgebra D G => f.coeff 1) h1
      rw [ep, eq] at this
      simpa [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def] using this
    · have := congrArg (fun f : MonoidAlgebra D G => f.coeff 1) h2
      rw [ep, eq] at this
      simpa [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def] using this
  · rintro ⟨w, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨MonoidAlgebra.single 1 (w : D), MonoidAlgebra.single 1 ((w⁻¹ : Dˣ) : D), by
      simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def], by
      simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]⟩, rfl⟩

end DartLean
