module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! # Section algebras of quadratic covers -/

section

/-! ## The two-chart section map

The difference of compatible local representatives lies in the image of multiplication
by the section. Its unique preimage, modulo the two source charts, gives the connecting
map to the kernel of the row on the first Čech cohomology. The construction works with
submodules of the overlap, so it only uses Laurent coefficients on the two charts.
-/

namespace DartLean.J2JapaneseSection

section TwoChart

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Difference of two local representatives in their common overlap. -/
def difference (V W : Submodule A N) : (V × W) →ₗ[A] N :=
  V.subtype.comp (LinearMap.fst A V W) - W.subtype.comp (LinearMap.snd A V W)

/-- Pairs of local representatives which agree modulo the equation on the overlap. -/
def Compatible (f : M →ₗ[A] N) (V W : Submodule A N) : Submodule A (V × W) :=
  f.range.comap (difference V W)

/-- The unique quotient by the equation of the difference on the overlap. -/
noncomputable def preimage (f : M →ₗ[A] N) (hf : Function.Injective f) (V W : Submodule A N) :
    Compatible f V W →ₗ[A] M :=
  (LinearEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict f⟩).symm.toLinearMap.comp
      ((difference V W).comp (Compatible f V W).subtype |>.codRestrict f.range fun x => x.property)

private theorem preimage_spec (f : M →ₗ[A] N) (hf : Function.Injective f) (V W : Submodule A N)
    (x : Compatible f V W) : f (preimage f hf V W x) = difference V W x.val := by
  let e := LinearEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict f⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨difference V W x.val, x.property⟩)

/-- Changes of representatives given by the equation on each local chart. -/
def localChanges (f : M →ₗ[A] N) {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    (U₀ × U₁) →ₗ[A] Compatible f V₀ V₁ :=
  (((f.comp U₀.subtype).codRestrict V₀ fun x => h₀ x.property).prodMap
    ((f.comp U₁.subtype).codRestrict V₁ fun x => h₁ x.property)).codRestrict _
    fun x => ⟨x.1.val - x.2.val, map_sub f _ _⟩

/-- Global sections as compatible local representatives modulo changes by the local equation. -/
abbrev Sections (f : M →ₗ[A] N) {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :=
  Compatible f V₀ V₁ ⧸ (localChanges f h₀ h₁).range

/-- The linear map on the quotient of the overlap by both charts. -/
def quotientRow (f : M →ₗ[A] N) {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    (M ⧸ (U₀ ⊔ U₁)) →ₗ[A] (N ⧸ (V₀ ⊔ V₁)) :=
  (U₀ ⊔ U₁).mapQ (V₀ ⊔ V₁) f
    (sup_le (h₀.trans (Submodule.comap_mono le_sup_left))
      (h₁.trans (Submodule.comap_mono le_sup_right)))

/-- The section map sends a pair of local representatives to the class of the divided
difference. -/
noncomputable def boundary (f : M →ₗ[A] N) (hf : Function.Injective f)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    Sections f h₀ h₁ →ₗ[A] (M ⧸ (U₀ ⊔ U₁)) :=
  (localChanges f h₀ h₁).range.liftQ ((U₀ ⊔ U₁).mkQ.comp (preimage f hf V₀ V₁)) (by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have he : preimage f hf V₀ V₁ (localChanges f h₀ h₁ (x, y)) = x.val - y.val := by
      apply hf
      rw [preimage_spec, map_sub]
      rfl
    rw [he]
    exact sub_mem ((le_sup_left : U₀ ≤ U₀ ⊔ U₁) x.property)
      ((le_sup_right : U₁ ≤ U₀ ⊔ U₁) y.property))

theorem range_boundary (f : M →ₗ[A] N) (hf : Function.Injective f)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    (boundary f hf h₀ h₁).range = (quotientRow f h₀ h₁).ker := by
  ext m
  obtain ⟨m, rfl⟩ := (U₀ ⊔ U₁).mkQ_surjective m
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (localChanges f h₀ h₁).range.mkQ_surjective x
    have hm : (U₀ ⊔ U₁).mkQ (preimage f hf V₀ V₁ x) = (U₀ ⊔ U₁).mkQ m := hx
    rw [← hm, LinearMap.mem_ker]
    change (V₀ ⊔ V₁).mkQ (f (preimage f hf V₀ V₁ x)) = 0
    rw [preimage_spec, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact sub_mem ((le_sup_left : V₀ ≤ V₀ ⊔ V₁) x.val.1.property)
      ((le_sup_right : V₁ ≤ V₀ ⊔ V₁) x.val.2.property)
  · intro hm
    change (V₀ ⊔ V₁).mkQ (f m) = 0 at hm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hm
    let s : Compatible f V₀ V₁ :=
      ⟨(⟨x, hx⟩, ⟨-y, V₁.neg_mem hy⟩), ⟨m, by change f m = x - -y; simpa using he.symm⟩⟩
    refine ⟨(localChanges f h₀ h₁).range.mkQ s, ?_⟩
    change (U₀ ⊔ U₁).mkQ (preimage f hf V₀ V₁ s) = (U₀ ⊔ U₁).mkQ m
    congr 1
    exact hf ((preimage_spec f hf V₀ V₁ s).trans (by change x - -y = f m; simpa using he))

/-- The two representatives obtained by restricting one global section. -/
def diagonal (f : M →ₗ[A] N) (V₀ V₁ : Submodule A N) :
    (V₀ ⊓ V₁ : Submodule A N) →ₗ[A] Compatible f V₀ V₁ :=
  (((V₀ ⊓ V₁).inclusion inf_le_left).prod
    ((V₀ ⊓ V₁).inclusion inf_le_right)).codRestrict _ (fun x => by
      change difference V₀ V₁ (⟨x.val, x.property.1⟩, ⟨x.val, x.property.2⟩) ∈ f.range
      change x.val - x.val ∈ f.range
      rw [sub_self]
      exact f.range.zero_mem)

/-- A global section before imposing the equation gives compatible representatives. -/
def toSections (f : M →ₗ[A] N)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    (V₀ ⊓ V₁ : Submodule A N) →ₗ[A] Sections f h₀ h₁ :=
  (localChanges f h₀ h₁).range.mkQ.comp (diagonal f V₀ V₁)

private theorem preimage_localChanges (f : M →ₗ[A] N) (hf : Function.Injective f)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) (x : U₀ × U₁) :
    preimage f hf V₀ V₁ (localChanges f h₀ h₁ x) = x.1.val - x.2.val := by
  apply hf
  rw [preimage_spec, map_sub]
  rfl

theorem ker_boundary (f : M →ₗ[A] N) (hf : Function.Injective f)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    (boundary f hf h₀ h₁).ker = (toSections f h₀ h₁).range := by
  ext s
  obtain ⟨s, rfl⟩ := (localChanges f h₀ h₁).range.mkQ_surjective s
  constructor
  · intro hs
    change (U₀ ⊔ U₁).mkQ (preimage f hf V₀ V₁ s) = 0 at hs
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hs
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hs
    let Δ := localChanges f h₀ h₁ (⟨x, hx⟩, ⟨-y, U₁.neg_mem hy⟩)
    have hΔ : preimage f hf V₀ V₁ Δ = preimage f hf V₀ V₁ s := by
      rw [preimage_localChanges]
      change x - -y = _
      simpa using he
    let t := s - Δ
    have ht : preimage f hf V₀ V₁ t = 0 := by simp [t, hΔ]
    have ht' : difference V₀ V₁ t.val = 0 := by rw [← preimage_spec f hf, ht, map_zero]
    have heq : t.val.1.val = t.val.2.val := sub_eq_zero.mp ht'
    let z : (V₀ ⊓ V₁ : Submodule A N) := ⟨t.val.1.val, t.val.1.property, heq ▸ t.val.2.property⟩
    have hz : diagonal f V₀ V₁ z = t := by
      apply Subtype.ext
      exact Prod.ext rfl (Subtype.ext heq)
    refine ⟨z, ?_⟩
    change (localChanges f h₀ h₁).range.mkQ (diagonal f V₀ V₁ z) = _
    rw [hz, map_sub, show (localChanges f h₀ h₁).range.mkQ Δ = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz, LinearMap.mem_ker]
    change (U₀ ⊔ U₁).mkQ (preimage f hf V₀ V₁ (diagonal f V₀ V₁ z)) = 0
    suffices he : preimage f hf V₀ V₁ (diagonal f V₀ V₁ z) = 0 by rw [he, map_zero]
    apply hf
    rw [preimage_spec, map_zero]
    exact sub_self z.val

theorem toSections_injective (f : M →ₗ[A] N) (hf : Function.Injective f)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f)
    (hU : Disjoint U₀ U₁) : Function.Injective (toSections f h₀ h₁) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro z hz
  change (localChanges f h₀ h₁).range.mkQ (diagonal f V₀ V₁ z) = 0 at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨⟨x, y⟩, h⟩ := hz
  have hx : f x.val = z.val := congrArg (fun t : Compatible f V₀ V₁ => t.val.1.val) h
  have hy : f y.val = z.val := congrArg (fun t : Compatible f V₀ V₁ => t.val.2.val) h
  have hxy := hf (hx.trans hy.symm)
  have hx0 := Submodule.disjoint_def.mp hU x.val x.property (hxy ▸ y.property)
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change z.val = 0
  rw [← hx, hx0, map_zero]

/-- Multiplication by the equation with domain and codomain restricted to one chart. -/
def chartEquation (f : M →ₗ[A] N) {U : Submodule A M} {V : Submodule A N}
    (h : U ≤ V.comap f) : U →ₗ[A] V :=
  (f.comp U.subtype).codRestrict V fun x => h x.property

/-- The restriction from the local quotient by the equation to the overlap quotient. -/
def toOverlap (f : M →ₗ[A] N) {U : Submodule A M} {V : Submodule A N}
    (h : U ≤ V.comap f) :
    (V ⧸ (chartEquation f h).range) →ₗ[A] (N ⧸ f.range) :=
  (chartEquation f h).range.mapQ f.range V.subtype
    (by rintro _ ⟨x, rfl⟩; exact ⟨x.val, rfl⟩)

/-- The pullback of the two local quotients, in their module structures. -/
def GluedQuotients (f : M →ₗ[A] N) {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    Submodule A ((V₀ ⧸ (chartEquation f h₀).range) × (V₁ ⧸ (chartEquation f h₁).range)) :=
  ((toOverlap f h₀).comp (LinearMap.fst _ _ _) -
    (toOverlap f h₁).comp (LinearMap.snd _ _ _)).ker

/-- Send compatible representatives to their classes in the local quotients. -/
def toGluedQuotients (f : M →ₗ[A] N)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    Compatible f V₀ V₁ →ₗ[A] GluedQuotients f h₀ h₁ :=
  (((chartEquation f h₀).range.mkQ.prodMap (chartEquation f h₁).range.mkQ).comp
    (Compatible f V₀ V₁).subtype).codRestrict _ (fun x => by
      change f.range.mkQ x.val.1.val - f.range.mkQ x.val.2.val = 0
      rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact x.property)

theorem ker_toGluedQuotients (f : M →ₗ[A] N)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    (toGluedQuotients f h₀ h₁).ker = (localChanges f h₀ h₁).range := by
  ext x
  constructor
  · intro hx
    have h₀x : (chartEquation f h₀).range.mkQ x.val.1 = 0 :=
      congrArg (fun z : GluedQuotients f h₀ h₁ => z.val.1) hx
    have h₁x : (chartEquation f h₁).range.mkQ x.val.2 = 0 :=
      congrArg (fun z : GluedQuotients f h₀ h₁ => z.val.2) hx
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp h₀x
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp h₁x
    exact ⟨(a, b), Subtype.ext (Prod.ext ha hb)⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply Prod.ext
    · change (chartEquation f h₀).range.mkQ (chartEquation f h₀ a) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    · change (chartEquation f h₁).range.mkQ (chartEquation f h₁ b) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩

theorem toGluedQuotients_surjective (f : M →ₗ[A] N)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    Function.Surjective (toGluedQuotients f h₀ h₁) := by
  intro x
  obtain ⟨a, ha⟩ := (chartEquation f h₀).range.mkQ_surjective x.val.1
  obtain ⟨b, hb⟩ := (chartEquation f h₁).range.mkQ_surjective x.val.2
  have h : (toOverlap f h₀) x.val.1 - (toOverlap f h₁) x.val.2 = 0 := x.property
  rw [← ha, ← hb] at h
  change f.range.mkQ a.val - f.range.mkQ b.val = 0 at h
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact ⟨⟨(a, b), h⟩, Subtype.ext (Prod.ext ha hb)⟩

/-- Compatible representatives modulo local equations are the pullback of the two charts
after quotienting by the equation. -/
noncomputable def sectionsEquiv (f : M →ₗ[A] N)
    {U₀ U₁ : Submodule A M} {V₀ V₁ : Submodule A N}
    (h₀ : U₀ ≤ V₀.comap f) (h₁ : U₁ ≤ V₁.comap f) :
    Sections f h₀ h₁ ≃ₗ[A] GluedQuotients f h₀ h₁ :=
  (Submodule.quotEquivOfEq _ _ (ker_toGluedQuotients f h₀ h₁).symm).trans
    ((toGluedQuotients f h₀ h₁).quotKerEquivOfSurjective (toGluedQuotients_surjective f h₀ h₁))

end TwoChart
section LaurentCharts

variable (A : Type*) [CommRing A]

/-- Laurent polynomials supported on the specified set of exponents. -/
noncomputable abbrev supported (S : Set ℤ) : Submodule A (LaurentPolynomial A) :=
  AddMonoidAlgebra.supported A A S

variable {A}

theorem mem_supported {S : Set ℤ} {p : LaurentPolynomial A} :
    p ∈ supported A S ↔ ∀ k ∉ S, p.coeff k = 0 :=
  AddMonoidAlgebra.mem_supported'

theorem supported_mono {S T : Set ℤ} (h : S ⊆ T) : supported A S ≤ supported A T :=
  AddMonoidAlgebra.supported_mono h

/-- Keep exactly the coefficients whose exponents belong to the specified set. -/
noncomputable def cut (S : Set ℤ) : LaurentPolynomial A →ₗ[A] LaurentPolynomial A := by
  classical
  let e : LaurentPolynomial A ≃ₗ[A] (ℤ →₀ A) := AddMonoidAlgebra.coeffLinearEquiv A
  exact e.symm.toLinearMap.comp (((Finsupp.supported A A S).subtype.comp
    (Finsupp.restrictDom A A S)).comp e.toLinearMap)

open Classical in
theorem coeff_cut (S : Set ℤ) (p : LaurentPolynomial A) (k : ℤ) :
    (cut S p).coeff k = if k ∈ S then p.coeff k else 0 :=
  Finsupp.filter_apply (p := (· ∈ S)) p.coeff k

theorem cut_mem_supported (S : Set ℤ) (p : LaurentPolynomial A) : cut S p ∈ supported A S := by
  classical
  rw [mem_supported]
  intro k hk
  simp [coeff_cut, hk]

/-- The gap between the two chart bounds represents their overlap quotient. -/
theorem mem_sup_supported_iff (d : ℤ) (p : LaurentPolynomial A) :
    p ∈ supported A (Set.Ici 0) ⊔ supported A (Set.Iic d) ↔
      ∀ k, d < k → k < 0 → p.coeff k = 0 := by
  classical
  constructor
  · rintro hp k hd hk
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
    change x.coeff k + y.coeff k = 0
    rw [mem_supported.mp hx k (by simpa using hk), mem_supported.mp hy k (by simpa using hd),
      add_zero]
  · intro hp
    let x := cut (Set.Ici 0) p
    have hy : p - x ∈ supported A (Set.Iic d) := by
      rw [mem_supported]
      intro k hk
      have hd : d < k := lt_of_not_ge hk
      change p.coeff k - x.coeff k = 0
      dsimp only [x]
      rw [coeff_cut]
      split_ifs with h
      · exact sub_self _
      · rw [hp k hd (lt_of_not_ge h), sub_zero]
    exact Submodule.mem_sup.mpr ⟨x, cut_mem_supported _ _, p - x, hy, by abel⟩

private theorem coeff_mul_zero {p q : LaurentPolynomial A} {k : ℤ}
    (h : ∀ i j : ℤ, i + j = k → p.coeff i * q.coeff j = 0) :
    (p * q).coeff k = 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  dsimp only
  split_ifs with hij
  · exact h i j hij
  · rfl

theorem mul_mem_supported_Ici {p q : LaurentPolynomial A} {i j : ℤ}
    (hp : p ∈ supported A (Set.Ici i)) (hq : q ∈ supported A (Set.Ici j)) :
    p * q ∈ supported A (Set.Ici (i + j)) := by
  rw [mem_supported]
  intro k hk
  apply coeff_mul_zero
  intro u v huv
  by_cases hu : i ≤ u
  · have hv : ¬ j ≤ v := by
      have : ¬ i + j ≤ k := hk
      omega
    rw [mem_supported.mp hq v hv, mul_zero]
  · rw [mem_supported.mp hp u hu, zero_mul]

theorem mul_mem_supported_Iic {p q : LaurentPolynomial A} {i j : ℤ}
    (hp : p ∈ supported A (Set.Iic i)) (hq : q ∈ supported A (Set.Iic j)) :
    p * q ∈ supported A (Set.Iic (i + j)) := by
  rw [mem_supported]
  intro k hk
  apply coeff_mul_zero
  intro u v huv
  by_cases hu : u ≤ i
  · have hv : ¬ v ≤ j := by
      have : ¬ k ≤ i + j := hk
      omega
    rw [mem_supported.mp hq v hv, mul_zero]
  · rw [mem_supported.mp hp u hu, zero_mul]

variable (A)

/-- Both coefficients in the finite-coordinate chart are ordinary polynomials. -/
noncomputable def finiteChart : Submodule A (LaurentPolynomial A × LaurentPolynomial A) :=
  (supported A (Set.Ici 0)).prod (supported A (Set.Ici 0))

/-- The infinity chart is written in the finite-coordinate trivialization.
The factor `x⁻²` in the second coordinate comes from `z' = x⁻² z`. -/
noncomputable def infinityChart (n : ℤ) : Submodule A (LaurentPolynomial A × LaurentPolynomial A) :=
  (supported A (Set.Iic (-n))).prod (supported A (Set.Iic (-n - 2)))

/-- The finite Laurent windows representing the quotient by the two charts. -/
noncomputable def pairWindow (n : ℤ) : Submodule A (LaurentPolynomial A × LaurentPolynomial A) :=
  (supported A (Set.Ioo (-n) 0)).prod (supported A (Set.Ioo (-n - 2) 0))

variable {A}

theorem mem_chart_sum_iff {n : ℤ} {x : LaurentPolynomial A × LaurentPolynomial A} :
    x ∈ finiteChart A ⊔ infinityChart A n ↔
      (∀ k ∈ Set.Ioo (-n) 0, x.1.coeff k = 0) ∧
        ∀ k ∈ Set.Ioo (-n - 2) 0, x.2.coeff k = 0 := by
  rw [finiteChart, infinityChart, Submodule.prod_sup_prod, Submodule.mem_prod,
    mem_sup_supported_iff, mem_sup_supported_iff]
  simp only [Set.mem_Ioo, and_imp]

/-- Multiplication by `(h + εg) + gz` in the overlap algebra
`z² + εz = c`, written in the basis `1,z`. -/
noncomputable def mulSection (ε : A) (c g h : LaurentPolynomial A) :
    (LaurentPolynomial A × LaurentPolynomial A) →ₗ[A] (LaurentPolynomial A × LaurentPolynomial A) :=
  let fst := LinearMap.fst A (LaurentPolynomial A) (LaurentPolynomial A)
  let snd := LinearMap.snd A (LaurentPolynomial A) (LaurentPolynomial A)
  ((LinearMap.mulLeft A (h + ε • g)).comp fst + (LinearMap.mulLeft A (c * g)).comp snd).prod
    ((LinearMap.mulLeft A g).comp fst + (LinearMap.mulLeft A h).comp snd)

theorem mulSection_apply (ε : A) (c g h : LaurentPolynomial A)
    (x : LaurentPolynomial A × LaurentPolynomial A) :
    mulSection ε c g h x = ((h + ε • g) * x.1 + (c * g) * x.2, g * x.1 + h * x.2) :=
  rfl

theorem finiteChart_le_comap (ε : A) {c g h : LaurentPolynomial A}
    (hc : c ∈ supported A (Set.Ici 0)) (hg : g ∈ supported A (Set.Ici 0))
    (hh : h ∈ supported A (Set.Ici 0)) :
    finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h) := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hx
  change _ ∈ finiteChart A
  rw [mulSection_apply, finiteChart, Submodule.mem_prod]
  have hmul {u v : LaurentPolynomial A} (hu : u ∈ supported A (Set.Ici 0))
      (hv : v ∈ supported A (Set.Ici 0)) : u * v ∈ supported A (Set.Ici 0) := by
    simpa only [add_zero] using mul_mem_supported_Ici hu hv
  refine ⟨add_mem (hmul (add_mem hh (Submodule.smul_mem _ ε hg)) hx₁)
    (hmul (hmul hc hg) hx₂), add_mem (hmul hg hx₁) (hmul hh hx₂)⟩

theorem infinityChart_le_comap (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hc : c ∈ supported A (Set.Iic 3)) (hg : g ∈ supported A (Set.Iic (n - 2)))
    (hh : h ∈ supported A (Set.Iic n)) :
    infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h) := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hx
  change _ ∈ infinityChart A 0
  rw [mulSection_apply, infinityChart, Submodule.mem_prod]
  have grow {i j : ℤ} (hij : i ≤ j) :
      supported A (Set.Iic i) ≤ supported A (Set.Iic j) :=
    supported_mono (fun _ hw => (show _ ≤ i from hw).trans hij)
  have hg' := grow (show n - 2 ≤ n by omega) hg
  have hf := add_mem hh (Submodule.smul_mem _ ε hg')
  have hf' := grow (show n + -n ≤ -0 by omega) (mul_mem_supported_Iic hf hx₁)
  have hc' := grow (show 3 + (n - 2) + (-n - 2) ≤ -0 by omega)
    (mul_mem_supported_Iic (mul_mem_supported_Iic hc hg) hx₂)
  have hr := grow (show n - 2 + -n ≤ -0 - 2 by omega) (mul_mem_supported_Iic hg hx₁)
  have hs := grow (show n + (-n - 2) ≤ -0 - 2 by omega) (mul_mem_supported_Iic hh hx₂)
  exact ⟨add_mem hf' hc', add_mem hr hs⟩

/-- The norm of the equation, with its coefficients parametrized by the row. -/
theorem norm_section (ε : A) (c g h : LaurentPolynomial A) :
    (⟨h + ε • g, g⟩ : QuadraticAlgebra (LaurentPolynomial A) c (-algebraMap A _ ε)).norm =
      (h + ε • g) * h - c * g * g := by
  rw [QuadraticAlgebra.norm_def]
  change (h + ε • g) * (h + ε • g) + -(algebraMap A _ ε) * (h + ε • g) * g - c * g * g = _
  rw [Algebra.smul_def]
  ring

/-- Coordinate formula for multiplication by the section in the overlap quadratic algebra. -/
theorem mulSection_eq_quadratic (ε : A) (c g h : LaurentPolynomial A)
    (x : LaurentPolynomial A × LaurentPolynomial A) :
    mulSection ε c g h x =
      QuadraticAlgebra.equivProd c (-algebraMap A _ ε) (⟨h + ε • g, g⟩ * ⟨x.1, x.2⟩) := by
  rw [mulSection_apply]
  apply Prod.ext
  · rfl
  · simp only [QuadraticAlgebra.equivProd, Equiv.coe_fn_mk, QuadraticAlgebra.im_mul]
    rw [Algebra.smul_def]
    ring

/-- Injectivity of multiplication by the section follows from regularity of its norm. -/
theorem mulSection_injective (ε : A) {c g h : LaurentPolynomial A}
    (hreg : (h + ε • g) * h - c * g * g ∈ nonZeroDivisors (LaurentPolynomial A)) :
    Function.Injective (mulSection ε c g h) := by
  let e := QuadraticAlgebra.equivProd c (-algebraMap A _ ε)
  let s : QuadraticAlgebra (LaurentPolynomial A) c (-algebraMap A _ ε) := ⟨h + ε • g, g⟩
  have hs : s ∈ nonZeroDivisors _ := QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mp
    (by simpa only [s, norm_section] using hreg)
  intro x y he
  rw [mulSection_eq_quadratic, mulSection_eq_quadratic] at he
  have he' : s * e.symm x = s * e.symm y := e.injective he
  refine e.symm.injective (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 _ ?_))
  rw [mul_sub, he', sub_self]

/-- The single remaining coefficient in the untwisted overlap quotient. -/
noncomputable def coefficientRow (g h : LaurentPolynomial A) :
    (LaurentPolynomial A × LaurentPolynomial A) →ₗ[A] A where
  toFun x := (g * x.1 + h * x.2).coeff (-1)
  map_add' x y := by
    change (g * (x.1 + y.1) + h * (x.2 + y.2)).coeff (-1) = _
    rw [mul_add, mul_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    abel
  map_smul' a x := by
    change (g * (a • x.1) + h * (a • x.2)).coeff (-1) = _
    rw [mul_smul_comm, mul_smul_comm, ← smul_add]
    rfl

theorem coefficientRow_apply (g h : LaurentPolynomial A)
    (x : LaurentPolynomial A × LaurentPolynomial A) :
    coefficientRow g h x = (g * x.1 + h * x.2).coeff (-1) :=
  rfl

theorem coefficientRow_monomial_left (g h : LaurentPolynomial A) (k : ℤ) (r : A) :
    coefficientRow g h (AddMonoidAlgebra.single k r, 0) = g.coeff (-1 - k) * r := by
  rw [coefficientRow_apply, mul_zero, add_zero, AddMonoidAlgebra.coeff_mul_single_apply, sub_eq_add_neg]

theorem coefficientRow_monomial_right (g h : LaurentPolynomial A) (k : ℤ) (r : A) :
    coefficientRow g h (0, AddMonoidAlgebra.single k r) = h.coeff (-1 - k) * r := by
  rw [coefficientRow_apply, mul_zero, zero_add, AddMonoidAlgebra.coeff_mul_single_apply, sub_eq_add_neg]

private noncomputable def encodePolynomial (d : ℤ) (r : ℤ → A) : LaurentPolynomial A :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (Finset.Icc 0 d)
    (fun k => if k ∈ Finset.Icc (0 : ℤ) d then r (-1 - k) else 0)
    (fun k hk => by
      by_contra hm
      exact hk (by simp [hm])))

private theorem coeff_encodePolynomial (d : ℤ) (r : ℤ → A) (k : ℤ) :
    (encodePolynomial d r).coeff k =
      if k ∈ Finset.Icc (0 : ℤ) d then r (-1 - k) else 0 :=
  rfl

private theorem encodePolynomial_bounds (d : ℤ) (r : ℤ → A) :
    encodePolynomial d r ∈ supported A (Set.Ici 0) ∧
      encodePolynomial d r ∈ supported A (Set.Iic d) := by
  constructor <;> rw [mem_supported] <;> intro k hk
  · rw [coeff_encodePolynomial, ite_eq_right (fun h => hk ((Finset.mem_Icc.mp h).1))]
  · rw [coeff_encodePolynomial, ite_eq_right (fun h => hk ((Finset.mem_Icc.mp h).2))]

/-- Every pair of lists of row coefficients on the two Laurent windows can be realized by
`g,h` in the section, with the required support bounds on each chart. -/
theorem exists_coefficientRow (n : ℤ) (r s : ℤ → A) :
    ∃ g h : LaurentPolynomial A,
      g ∈ supported A (Set.Ici 0) ∧ g ∈ supported A (Set.Iic (n - 2)) ∧
      h ∈ supported A (Set.Ici 0) ∧ h ∈ supported A (Set.Iic n) ∧
      (∀ k ∈ Set.Ioo (-n) 0,
        coefficientRow g h (AddMonoidAlgebra.single k 1, 0) = r k) ∧
      (∀ k ∈ Set.Ioo (-n - 2) 0,
        coefficientRow g h (0, AddMonoidAlgebra.single k 1) = s k) := by
  obtain ⟨hg₀, hg₁⟩ := encodePolynomial_bounds (n - 2) r
  obtain ⟨hh₀, hh₁⟩ := encodePolynomial_bounds n s
  refine ⟨encodePolynomial (n - 2) r, encodePolynomial n s, hg₀, hg₁, hh₀, hh₁, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk₀, hk₁⟩ := Set.mem_Ioo.mp hk
    rw [coefficientRow_monomial_left, mul_one, coeff_encodePolynomial,
      ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), show -1 - (-1 - k) = k by omega]
  · intro k hk
    obtain ⟨hk₀, hk₁⟩ := Set.mem_Ioo.mp hk
    rw [coefficientRow_monomial_right, mul_one, coeff_encodePolynomial,
      ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), show -1 - (-1 - k) = k by omega]

/-- Recover the short Laurent representative of a class in the overlap quotient. -/
noncomputable def windowRepresentative (n : ℤ) :
    ((LaurentPolynomial A × LaurentPolynomial A) ⧸
        (finiteChart A ⊔ infinityChart A n)) →ₗ[A] pairWindow A n :=
  (finiteChart A ⊔ infinityChart A n).liftQ
    (((cut (Set.Ioo (-n) 0)).prodMap (cut (Set.Ioo (-n - 2) 0))).codRestrict _
      fun x => ⟨cut_mem_supported _ _, cut_mem_supported _ _⟩) (by
    classical
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_chart_sum_iff.mp hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply Prod.ext
    · change cut (Set.Ioo (-n) 0) x.1 = 0
      ext k
      rw [coeff_cut]
      split_ifs with hk
      · exact h₁ k hk
      · rfl
    · change cut (Set.Ioo (-n - 2) 0) x.2 = 0
      ext k
      rw [coeff_cut]
      split_ifs with hk
      · exact h₂ k hk
      · rfl)

theorem windowRepresentative_mkQ (n : ℤ)
    (x : pairWindow A n) :
    windowRepresentative n ((finiteChart A ⊔ infinityChart A n).mkQ x.val) = x := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · have hx : x.val.1 ∈ supported A (Set.Ioo (-n) 0) := x.property.1
    change cut (Set.Ioo (-n) 0) x.val.1 = x.val.1
    ext k
    rw [coeff_cut]
    split_ifs with hk
    · rfl
    · exact (mem_supported.mp hx k hk).symm
  · have hx : x.val.2 ∈ supported A (Set.Ioo (-n - 2) 0) := x.property.2
    change cut (Set.Ioo (-n - 2) 0) x.val.2 = x.val.2
    ext k
    rw [coeff_cut]
    split_ifs with hk
    · rfl
    · exact (mem_supported.mp hx k hk).symm

theorem mkQ_windowRepresentative (n : ℤ)
    (x : (LaurentPolynomial A × LaurentPolynomial A) ⧸
      (finiteChart A ⊔ infinityChart A n)) :
    (finiteChart A ⊔ infinityChart A n).mkQ (windowRepresentative n x).val = x := by
  classical
  obtain ⟨x, rfl⟩ := (finiteChart A ⊔ infinityChart A n).mkQ_surjective x
  change (finiteChart A ⊔ infinityChart A n).mkQ
    (cut (Set.Ioo (-n) 0) x.1, cut (Set.Ioo (-n - 2) 0) x.2) =
      (finiteChart A ⊔ infinityChart A n).mkQ x
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_chart_sum_iff]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · change (cut (Set.Ioo (-n) 0) x.1).coeff k - x.1.coeff k = 0
    rw [coeff_cut, ite_eq_left hk, sub_self]
  · change (cut (Set.Ioo (-n - 2) 0) x.2).coeff k - x.2.coeff k = 0
    rw [coeff_cut, ite_eq_left hk, sub_self]

/-- The Laurent coordinate map of a section. -/
noncomputable def sectionCoordinates (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hi : Function.Injective (mulSection ε c g h))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h)) :
    Sections (mulSection ε c g h) h₀ h₁ →ₗ[A] pairWindow A n :=
  (windowRepresentative n).comp (boundary _ hi h₀ h₁)

theorem sectionCoordinates_is_relation (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hi : Function.Injective (mulSection ε c g h))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h))
    (t : Sections (mulSection ε c g h) h₀ h₁) :
    coefficientRow g h (sectionCoordinates ε hi h₀ h₁ t).val = 0 := by
  let G := boundary (mulSection ε c g h) hi h₀ h₁
  have hm : G t ∈ G.range := ⟨t, rfl⟩
  rw [show G.range = (quotientRow (mulSection ε c g h) h₀ h₁).ker from range_boundary _ hi h₀ h₁,
    ← mkQ_windowRepresentative n (G t)] at hm
  change (finiteChart A ⊔ infinityChart A 0).mkQ
    (mulSection ε c g h (sectionCoordinates ε hi h₀ h₁ t).val) = 0 at hm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_chart_sum_iff] at hm
  exact hm.2 (-1) (by decide)

/-- Every relation on the coefficient row lifts to compatible sections of the two charts. -/
theorem exists_sections_for_row_relation (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hi : Function.Injective (mulSection ε c g h))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h))
    (x : pairWindow A n) (hx : coefficientRow g h x.val = 0) :
    ∃ t, sectionCoordinates ε hi h₀ h₁ t = x := by
  have hm : (finiteChart A ⊔ infinityChart A n).mkQ x.val ∈
      (quotientRow (mulSection ε c g h) h₀ h₁).ker := by
    change (finiteChart A ⊔ infinityChart A 0).mkQ (mulSection ε c g h x.val) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_chart_sum_iff]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp at hk
    · have hk' : k = -1 := by
        obtain ⟨hlo, hhi⟩ := Set.mem_Ioo.mp hk
        omega
      subst k
      exact hx
  rw [← range_boundary _ hi h₀ h₁] at hm
  obtain ⟨t, ht⟩ := hm
  refine ⟨t, ?_⟩
  change windowRepresentative n (boundary _ hi h₀ h₁ t) = x
  rw [ht, windowRepresentative_mkQ]

private theorem windowRepresentative_injective (n : ℤ) :
    Function.Injective (windowRepresentative (A := A) n) := by
  intro x y he
  rw [← mkQ_windowRepresentative n x, he, mkQ_windowRepresentative]

/-- The kernel of the coordinate map consists of sections coming from global sections of
the original double cover. -/
theorem ker_sectionCoordinates (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hi : Function.Injective (mulSection ε c g h))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h)) :
    (sectionCoordinates ε hi h₀ h₁).ker = (toSections (mulSection ε c g h) h₀ h₁).range := by
  rw [sectionCoordinates,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (windowRepresentative_injective n)),
    ker_boundary]

private theorem finite_supported {S : Set ℤ} (hS : S.Finite) :
    Module.Finite A (supported A S) := by
  let : Finite S := hS
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (R := A) (S := A) S).symm

theorem finite_pairWindow (n : ℤ) : Module.Finite A (pairWindow A n) := by
  let := finite_supported (A := A) (Set.finite_Ioo (-n) 0)
  let := finite_supported (A := A) (Set.finite_Ioo (-n - 2) 0)
  exact Module.Finite.equiv (Submodule.prodEquiv _ _).symm

private noncomputable def constants :
    A →ₗ[A] (finiteChart A ⊓ infinityChart A 0 : Submodule A _) :=
  ((Algebra.linearMap A (LaurentPolynomial A)).prod 0).codRestrict _ (fun a => by
    have hc (k : ℤ) :
        (Algebra.linearMap A (LaurentPolynomial A) a).coeff k = if k = 0 then a else 0 :=
      LaurentPolynomial.C_apply _ _
    have h₀ : Algebra.linearMap A (LaurentPolynomial A) a ∈ supported A (Set.Ici 0) := by
      rw [mem_supported]
      intro k hk
      have hk0 : k ≠ 0 := by
        intro he
        subst k
        exact hk (by simp)
      rw [hc, ite_eq_right hk0]
    have h₁ : Algebra.linearMap A (LaurentPolynomial A) a ∈ supported A (Set.Iic (-0)) := by
      rw [mem_supported]
      intro k hk
      have hk0 : k ≠ 0 := by
        intro he
        subst k
        exact hk (by simp)
      rw [hc, ite_eq_right hk0]
    exact ⟨⟨h₀, zero_mem _⟩, ⟨h₁, zero_mem _⟩⟩)

private theorem constants_surjective : Function.Surjective (constants (A := A)) := by
  intro x
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩ := x.property
  refine ⟨x.val.1.coeff 0, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change LaurentPolynomial.C (x.val.1.coeff 0) = x.val.1
    ext k
    rw [LaurentPolynomial.C_apply]
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right hk]
      rcases lt_or_gt_of_ne hk with hl | hl
      · exact (mem_supported.mp h₀ k (not_le_of_gt hl)).symm
      · exact (mem_supported.mp h₂ k (not_le_of_gt hl)).symm
  · change 0 = x.val.2
    ext k
    apply Eq.symm
    by_cases hk : k < 0
    · exact mem_supported.mp h₁ k (not_le_of_gt hk)
    · apply mem_supported.mp h₃ k
      simp only [Set.mem_Iic, neg_zero]
      omega

/-- Over a Noetherian base the glued section module is finite, by the finite Laurent window
and the submodule of constant sections. -/
theorem finite_sections [IsNoetherianRing A] (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hi : Function.Injective (mulSection ε c g h))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h)) :
    Module.Finite A (Sections (mulSection ε c g h) h₀ h₁) := by
  let G := sectionCoordinates ε hi h₀ h₁
  let := finite_pairWindow (A := A) n
  let := Module.Finite.of_surjective constants (constants_surjective (A := A))
  let : Module.Finite A G.ker := by
    rw [show G.ker = _ from ker_sectionCoordinates ε hi h₀ h₁]
    exact Module.Finite.of_surjective _ (LinearMap.surjective_rangeRestrict _)
  let : Module.Finite A (Sections (mulSection ε c g h) h₀ h₁ ⧸ G.ker) :=
    Module.Finite.equiv G.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient G.ker

/-- Positive twists have no sections common to both source charts. -/
theorem disjoint_charts (n : ℤ) (hn : 0 < n) :
    Disjoint (finiteChart A) (infinityChart A n) := by
  refine Submodule.disjoint_def.mpr fun x hx hy => ?_
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  apply Prod.ext
  · ext k
    change x.1.coeff k = 0
    by_cases hk : k < 0
    · exact mem_supported.mp hx₁ k (not_le_of_gt hk)
    · apply mem_supported.mp hy₁ k
      simp only [Set.mem_Iic]
      omega
  · ext k
    change x.2.coeff k = 0
    by_cases hk : k < 0
    · exact mem_supported.mp hx₂ k (not_le_of_gt hk)
    · apply mem_supported.mp hy₂ k
      simp only [Set.mem_Iic]
      omega

/-- The section module embeds into its generic localization over a domain because both
the constant submodule and the row-kernel quotient are torsion-free. -/
theorem torsionFree_sections [IsDomain A] (ε : A) {c g h : LaurentPolynomial A} {n : ℤ}
    (hn : 0 < n) (hi : Function.Injective (mulSection ε c g h))
    (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
    (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h)) :
    Module.IsTorsionFree A (Sections (mulSection ε c g h) h₀ h₁) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x hx
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  let G := sectionCoordinates ε hi h₀ h₁
  have hxG : G x ∈ (⊥ : Submodule A (pairWindow A n)) := by
    have hh : r • G x = 0 := by rw [← map_smul, hx, G.map_zero]
    exact (smul_eq_zero.mp hh).resolve_left hr
  have hK : x ∈ G.ker := hxG
  rw [show G.ker = _ from ker_sectionCoordinates ε hi h₀ h₁] at hK
  obtain ⟨y, rfl⟩ := hK
  let f := toSections (mulSection ε c g h) h₀ h₁
  have hf := toSections_injective (mulSection ε c g h) hi h₀ h₁ (disjoint_charts n hn)
  have hy : r • y = 0 := hf (by rw [map_smul, map_zero]; exact hx)
  rw [(smul_eq_zero.mp hy).resolve_left hr, map_zero]

end LaurentCharts

end DartLean.J2JapaneseSection

end

section

/-! ## The two chart rings of the quadratic cover

The Laurent chart submodules are subalgebras of the quadratic overlap. In the
infinity chart the second coordinate has the extra factor `x⁻²`.
-/

namespace DartLean.J2JapaneseSection

open LaurentPolynomial

variable {A : Type*} [CommRing A]

/-- Quadratic algebra of the overlap, in the coordinates `z² + ε z = c`. -/
abbrev Overlap (ε : A) (c : LaurentPolynomial A) :=
  QuadraticAlgebra (LaurentPolynomial A) c (-algebraMap A _ ε)

/-- Coordinates in the basis `1,z` of the overlap. -/
noncomputable def overlapCoordinates (ε : A) (c : LaurentPolynomial A) :
    Overlap ε c ≃ₗ[A] (LaurentPolynomial A × LaurentPolynomial A) where
  __ := QuadraticAlgebra.equivProd c (-algebraMap A _ ε)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem supported_algebraMap {U : Set ℤ} (hU : (0 : ℤ) ∈ U) (a : A) :
    algebraMap A (LaurentPolynomial A) a ∈ supported A U := by
  rw [mem_supported]
  intro k hk
  have hk0 : k ≠ 0 := fun h => hk (h ▸ hU)
  change (LaurentPolynomial.C a).coeff k = 0
  rw [LaurentPolynomial.C_apply, ite_eq_right hk0]

/-- The finite chart embedded into the overlap. -/
noncomputable def finiteChartAlgebra (ε : A) (c : LaurentPolynomial A)
    (hc : c ∈ supported A (Set.Ici 0)) : Subalgebra A (Overlap ε c) where
  carrier := {x | overlapCoordinates ε c x ∈ finiteChart A}
  algebraMap_mem' a := by
    change (algebraMap A (LaurentPolynomial A) a, 0) ∈ finiteChart A
    exact ⟨supported_algebraMap (by simp) a, zero_mem _⟩
  add_mem' {x y} hx hy :=
    (finiteChart A).add_mem (x := overlapCoordinates ε c x) (y := overlapCoordinates ε c y) hx hy
  zero_mem' := (finiteChart A).zero_mem
  one_mem' := by
    change (1, 0) ∈ finiteChart A
    refine ⟨?_, zero_mem _⟩
    simpa using supported_algebraMap (A := A) (U := Set.Ici 0) (by simp) (1 : A)
  mul_mem' {x y} hx hy := by
    change (x.re, x.im) ∈ finiteChart A at hx
    change (y.re, y.im) ∈ finiteChart A at hy
    have hh := sub_mem hx.1 (Submodule.smul_mem (supported A (Set.Ici 0)) ε hx.2)
    have hm := finiteChart_le_comap ε hc hx.2 hh hy
    change mulSection ε c x.im (x.re - ε • x.im) (y.re, y.im) ∈ finiteChart A at hm
    rw [mulSection_eq_quadratic, sub_add_cancel] at hm
    exact hm

/-- The chart at infinity embedded into the overlap via `z' = x⁻² z`. -/
noncomputable def infinityChartAlgebra (ε : A) (c : LaurentPolynomial A)
    (hc : c ∈ supported A (Set.Iic 3)) : Subalgebra A (Overlap ε c) where
  carrier := {x | overlapCoordinates ε c x ∈ infinityChart A 0}
  algebraMap_mem' a := by
    change (algebraMap A (LaurentPolynomial A) a, 0) ∈ infinityChart A 0
    exact ⟨supported_algebraMap (by simp) a, zero_mem _⟩
  add_mem' {x y} hx hy :=
    (infinityChart A 0).add_mem (x := overlapCoordinates ε c x) (y := overlapCoordinates ε c y) hx hy
  zero_mem' := (infinityChart A 0).zero_mem
  one_mem' := by
    change (1, 0) ∈ infinityChart A 0
    refine ⟨?_, zero_mem _⟩
    simpa using supported_algebraMap (A := A) (U := Set.Iic 0) (by simp) (1 : A)
  mul_mem' {x y} hx hy := by
    change (x.re, x.im) ∈ infinityChart A 0 at hx
    change (y.re, y.im) ∈ infinityChart A 0 at hy
    have hxim : x.im ∈ supported A (Set.Iic 0) :=
      supported_mono (fun _ hk => (show _ ≤ -0 - 2 from hk).trans (by decide)) hx.2
    have hh := sub_mem hx.1 (Submodule.smul_mem (supported A (Set.Iic 0)) ε hxim)
    have hm := infinityChart_le_comap ε hc hx.2 hh hy
    change mulSection ε c x.im (x.re - ε • x.im) (y.re, y.im) ∈ infinityChart A 0 at hm
    rw [mulSection_eq_quadratic, sub_add_cancel] at hm
    exact hm

/-- Multiplication of both coordinates by a Laurent monomial translates the infinity bounds. -/
theorem scale_infinityChart {n : ℤ} (m : ℤ) {x : LaurentPolynomial A × LaurentPolynomial A}
    (hx : x ∈ infinityChart A n) :
    (T m * x.1, T m * x.2) ∈ infinityChart A (n - m) := by
  have hT : (T m : LaurentPolynomial A) ∈ supported A (Set.Iic m) := by
    rw [mem_supported]
    intro k hk
    have hne : m ≠ k := fun he => hk (Set.mem_Iic.mpr he.ge)
    rw [T_apply, ite_eq_right hne]
  refine ⟨?_, ?_⟩
  · have h := mul_mem_supported_Iic hT hx.1
    rwa [show m + -n = -(n - m) by omega] at h
  · have h := mul_mem_supported_Iic hT hx.2
    rwa [show m + (-n - 2) = -(n - m) - 2 by omega] at h

section Quotients

variable {B : Type*} [CommRing B] [Algebra A B]

/-- Restriction of a chart quotient to an overlap quotient. -/
def chartRestriction (V : Subalgebra A B) (J : Ideal V) (I : Ideal B)
    (h : J ≤ I.comap V.val.toRingHom) : (V ⧸ J) →ₐ[A] (B ⧸ I) :=
  Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ A I).comp V.val) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (h hx)

@[simp]
theorem chartRestriction_mk (V : Subalgebra A B) (J : Ideal V) (I : Ideal B)
    (h : J ≤ I.comap V.val.toRingHom) (x : V) :
    chartRestriction V J I h (Ideal.Quotient.mk J x) = Ideal.Quotient.mk I (x : B) :=
  Ideal.Quotient.lift_mk _ _ _

/-- The algebra of pairs of chart sections that agree on the overlap. -/
def chartGluing (V₀ V₁ : Subalgebra A B) (J₀ : Ideal V₀) (J₁ : Ideal V₁) (I : Ideal B)
    (h₀ : J₀ ≤ I.comap V₀.val.toRingHom) (h₁ : J₁ ≤ I.comap V₁.val.toRingHom) :
    Subalgebra A ((V₀ ⧸ J₀) × (V₁ ⧸ J₁)) :=
  (chartRestriction V₀ J₀ I h₀ |>.comp (AlgHom.fst A _ _)).equalizer
    (chartRestriction V₁ J₁ I h₁ |>.comp (AlgHom.snd A _ _))

/-- If the infinity restriction is an isomorphism, the section algebra is the finite chart. -/
noncomputable def chartGluingEquivFinite (V₀ V₁ : Subalgebra A B)
    (J₀ : Ideal V₀) (J₁ : Ideal V₁) (I : Ideal B)
    (h₀ : J₀ ≤ I.comap V₀.val.toRingHom) (h₁ : J₁ ≤ I.comap V₁.val.toRingHom)
    (he : Function.Bijective (chartRestriction V₁ J₁ I h₁)) :
    chartGluing V₀ V₁ J₀ J₁ I h₀ h₁ ≃ₐ[A] (V₀ ⧸ J₀) :=
  let F := chartGluing V₀ V₁ J₀ J₁ I h₀ h₁
  let f₀ := chartRestriction V₀ J₀ I h₀
  let f₁ := chartRestriction V₁ J₁ I h₁
  AlgEquiv.ofBijective ((AlgHom.fst A _ _).comp F.val) ⟨by
    intro x y heq
    have hx : f₀ x.val.1 = f₁ x.val.2 := x.property
    have hy : f₀ y.val.1 = f₁ y.val.2 := y.property
    exact Subtype.ext (Prod.ext heq (he.1 (hx.symm.trans ((congrArg f₀ heq).trans hy)))), by
    intro x
    obtain ⟨y, hy⟩ := he.2 (f₀ x)
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩⟩

end Quotients

section SectionRing

variable (ε : A) (c g h : LaurentPolynomial A)

/-- The section equation in the overlap coordinates. -/
noncomputable def sectionEquation : Overlap ε c := ⟨h + ε • g, g⟩

theorem sectionEquation_mul (x : Overlap ε c) :
    overlapCoordinates ε c (sectionEquation ε c g h * x) =
      mulSection ε c g h (overlapCoordinates ε c x) := by
  rw [mulSection_eq_quadratic]
  rfl

theorem coordinates_laurent_smul (t : LaurentPolynomial A) (x : Overlap ε c) :
    overlapCoordinates ε c (t • x) = (t * x.re, t * x.im) :=
  rfl

theorem mem_overlapEquation_iff (x : Overlap ε c) :
    x ∈ Ideal.span {sectionEquation ε c g h} ↔
      overlapCoordinates ε c x ∈ (mulSection ε c g h).range := by
  rw [Ideal.mem_span_singleton', LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨overlapCoordinates ε c y, by rw [← sectionEquation_mul, mul_comm]⟩
  · rintro ⟨y, hy⟩
    refine ⟨(overlapCoordinates ε c).symm y, (overlapCoordinates ε c).injective ?_⟩
    rwa [mul_comm, sectionEquation_mul, LinearEquiv.apply_symm_apply]

variable (hc₀ : c ∈ supported A (Set.Ici 0)) (hc₁ : c ∈ supported A (Set.Iic 3))
  (n : ℤ)
  (h₀ : finiteChart A ≤ (finiteChart A).comap (mulSection ε c g h))
  (h₁ : infinityChart A n ≤ (infinityChart A 0).comap (mulSection ε c g h))

/-- The equation on the finite chart. -/
noncomputable def finiteEquation : finiteChartAlgebra ε c hc₀ :=
  ⟨sectionEquation ε c g h, by
    change overlapCoordinates ε c (sectionEquation ε c g h) ∈ finiteChart A
    rw [← mul_one (sectionEquation ε c g h), sectionEquation_mul]
    exact h₀ (finiteChartAlgebra ε c hc₀).one_mem⟩

/-- The equation on the infinity chart, rescaled by its trivializing monomial. -/
noncomputable def infinityEquation : infinityChartAlgebra ε c hc₁ :=
  ⟨(T (-n) : LaurentPolynomial A) • sectionEquation ε c g h, by
    change overlapCoordinates ε c ((T (-n) : LaurentPolynomial A) • sectionEquation ε c g h) ∈
      infinityChart A 0
    have hmem : overlapCoordinates ε c ((T (-n) : LaurentPolynomial A) • (1 : Overlap ε c)) ∈
        infinityChart A n := by
      rw [coordinates_laurent_smul]
      have h := scale_infinityChart (-n)
        ((infinityChartAlgebra ε c hc₁).one_mem :
          overlapCoordinates ε c (1 : Overlap ε c) ∈ infinityChart A 0)
      rwa [show 0 - (-n) = n by omega] at h
    have heq : (T (-n) : LaurentPolynomial A) • sectionEquation ε c g h =
        sectionEquation ε c g h * ((T (-n) : LaurentPolynomial A) • (1 : Overlap ε c)) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]
    rw [heq, sectionEquation_mul]
    exact h₁ hmem⟩

/-- The finite chart equation vanishes in the overlap quotient. -/
theorem finiteEquation_le_overlap :
    Ideal.span {finiteEquation ε c g h hc₀ h₀} ≤
      (Ideal.span {sectionEquation ε c g h}).comap (finiteChartAlgebra ε c hc₀).val.toRingHom :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton_self _)

/-- The rescaled infinity chart equation vanishes in the overlap quotient. -/
theorem infinityEquation_le_overlap :
    Ideal.span {infinityEquation ε c g h hc₁ n h₁} ≤
      (Ideal.span {sectionEquation ε c g h}).comap (infinityChartAlgebra ε c hc₁).val.toRingHom := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change (T (-n) : LaurentPolynomial A) • sectionEquation ε c g h ∈
    Ideal.span {sectionEquation ε c g h}
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- The section algebra of the zero scheme, formed by gluing its two chart quotients. -/
noncomputable def sectionAlgebra :=
  chartGluing (finiteChartAlgebra ε c hc₀) (infinityChartAlgebra ε c hc₁)
    (Ideal.span {finiteEquation ε c g h hc₀ h₀}) (Ideal.span {infinityEquation ε c g h hc₁ n h₁})
    (Ideal.span {sectionEquation ε c g h})
    (by exact finiteEquation_le_overlap ε c g h hc₀ h₀)
    (by exact infinityEquation_le_overlap ε c g h hc₁ n h₁)

/-- Coordinate form of a Laurent chart identified with its subalgebra in the overlap. -/
noncomputable def chartCoordinates (V : Subalgebra A (Overlap ε c))
    (W : Submodule A (LaurentPolynomial A × LaurentPolynomial A))
    (hV : ∀ x : Overlap ε c, x ∈ V ↔ overlapCoordinates ε c x ∈ W) :
    V ≃ₗ[A] W where
  toFun x := ⟨overlapCoordinates ε c x, (hV x).mp x.property⟩
  invFun x := ⟨(overlapCoordinates ε c).symm x, (hV _).mpr (by simp)⟩
  left_inv x := Subtype.ext ((overlapCoordinates ε c).symm_apply_apply x)
  right_inv x := Subtype.ext ((overlapCoordinates ε c).apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add (overlapCoordinates ε c) (x : Overlap ε c) (y : Overlap ε c))
  map_smul' r x := Subtype.ext (map_smul (overlapCoordinates ε c) r (x : Overlap ε c))

/-- Convert elements of the finite chart algebra into their two Laurent coordinates. -/
noncomputable def finiteChartCoordinates : finiteChartAlgebra ε c hc₀ ≃ₗ[A] finiteChart A :=
  chartCoordinates ε c _ _ (fun _ => Iff.rfl)

/-- Convert elements of the infinity chart algebra into their two Laurent coordinates. -/
noncomputable def infinityChartCoordinates : infinityChartAlgebra ε c hc₁ ≃ₗ[A] infinityChart A 0 :=
  chartCoordinates ε c _ _ (fun _ => Iff.rfl)

theorem finiteChartEquation_range (x : finiteChartAlgebra ε c hc₀) :
    x ∈ Ideal.span {finiteEquation ε c g h hc₀ h₀} ↔
      finiteChartCoordinates ε c hc₀ x ∈ (chartEquation (mulSection ε c g h) h₀).range := by
  rw [Ideal.mem_span_singleton', LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨finiteChartCoordinates ε c hc₀ y, Subtype.ext ?_⟩
    change mulSection ε c g h (overlapCoordinates ε c y) =
      overlapCoordinates ε c ((y : Overlap ε c) * sectionEquation ε c g h)
    rw [mul_comm, sectionEquation_mul]
  · rintro ⟨y, hy⟩
    let e := finiteChartCoordinates ε c hc₀
    refine ⟨e.symm y, e.injective (Subtype.ext ?_)⟩
    change overlapCoordinates ε c ((e.symm y : Overlap ε c) * sectionEquation ε c g h) = _
    rw [mul_comm, sectionEquation_mul]
    exact (congrArg (fun w : finiteChart A => mulSection ε c g h w.val)
      (e.apply_symm_apply y)).trans (congrArg Subtype.val hy)

theorem infinityChartEquation_range (x : infinityChartAlgebra ε c hc₁) :
    x ∈ Ideal.span {infinityEquation ε c g h hc₁ n h₁} ↔
      infinityChartCoordinates ε c hc₁ x ∈ (chartEquation (mulSection ε c g h) h₁).range := by
  rw [Ideal.mem_span_singleton', LinearMap.mem_range]
  let e := infinityChartCoordinates ε c hc₁
  constructor
  · rintro ⟨y, rfl⟩
    let z : Overlap ε c := (T (-n) : LaurentPolynomial A) • (y : Overlap ε c)
    have hz : overlapCoordinates ε c z ∈ infinityChart A n := by
      change overlapCoordinates ε c ((T (-n) : LaurentPolynomial A) • (y : Overlap ε c)) ∈
        infinityChart A n
      rw [coordinates_laurent_smul]
      have hm := scale_infinityChart (-n) (e y).property
      rwa [show 0 - (-n) = n by omega] at hm
    refine ⟨⟨overlapCoordinates ε c z, hz⟩, Subtype.ext ?_⟩
    change mulSection ε c g h
      (overlapCoordinates ε c ((T (-n) : LaurentPolynomial A) • (y : Overlap ε c))) =
      overlapCoordinates ε c ((y : Overlap ε c) *
        ((T (-n) : LaurentPolynomial A) • sectionEquation ε c g h))
    rw [← sectionEquation_mul, Algebra.smul_def, Algebra.smul_def]
    congr 1
    ac_rfl
  · rintro ⟨y, hy⟩
    let z := (overlapCoordinates ε c).symm y.val
    have hz : overlapCoordinates ε c ((T n : LaurentPolynomial A) • z) ∈ infinityChart A 0 := by
      have hcoord : overlapCoordinates ε c z = y.val := (overlapCoordinates ε c).apply_symm_apply _
      rw [coordinates_laurent_smul]
      have hm := scale_infinityChart n y.property
      rw [sub_self] at hm
      rwa [← hcoord] at hm
    refine ⟨⟨(T n : LaurentPolynomial A) • z, hz⟩, e.injective (Subtype.ext ?_)⟩
    change overlapCoordinates ε c
      (((T n : LaurentPolynomial A) • z) *
        ((T (-n) : LaurentPolynomial A) • sectionEquation ε c g h)) = overlapCoordinates ε c x
    have hprod : ((T n : LaurentPolynomial A) • z) *
        ((T (-n) : LaurentPolynomial A) • sectionEquation ε c g h) =
        sectionEquation ε c g h * z := by
      rw [Algebra.smul_def, Algebra.smul_def]
      calc
        _ = (algebraMap (LaurentPolynomial A) (Overlap ε c) (T n * T (-n))) *
            (sectionEquation ε c g h * z) := by rw [map_mul]; ac_rfl
        _ = _ := by rw [← T_add, add_neg_cancel, T_zero, map_one, one_mul]
    rw [hprod, sectionEquation_mul, LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val hy

section QuotientCoordinates

variable {V M : Type*} [CommRing V] [Algebra A V] [AddCommGroup M] [Module A M]

/-- A coordinate identification transports an ideal quotient to its corresponding module quotient. -/
noncomputable def quotientCoordinates (e : V ≃ₗ[A] M) (J : Ideal V) (P : Submodule A M)
    (he : ∀ x : V, x ∈ J ↔ e x ∈ P) : (V ⧸ J) ≃ₗ[A] (M ⧸ P) :=
  (Submodule.Quotient.restrictScalarsEquiv A J).symm.trans <|
    Submodule.Quotient.equiv (J.restrictScalars A) P e (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (he x).mp hx
      · intro hy
        exact ⟨e.symm y, (he _).mpr (by simpa using hy), e.apply_symm_apply y⟩)

@[simp]
theorem quotientCoordinates_mk (e : V ≃ₗ[A] M) (J : Ideal V) (P : Submodule A M)
    (he : ∀ x : V, x ∈ J ↔ e x ∈ P) (x : V) :
    quotientCoordinates e J P he (Ideal.Quotient.mk J x) = P.mkQ (e x) :=
  rfl

end QuotientCoordinates

/-- Coordinate identifications for the two local quotient modules. -/
noncomputable def productQuotientCoordinates :=
  (quotientCoordinates (finiteChartCoordinates ε c hc₀) (Ideal.span {finiteEquation ε c g h hc₀ h₀})
    (chartEquation (mulSection ε c g h) h₀).range (finiteChartEquation_range ε c g h hc₀ h₀)).prodCongr
  (quotientCoordinates (infinityChartCoordinates ε c hc₁)
    (Ideal.span {infinityEquation ε c g h hc₁ n h₁})
    (chartEquation (mulSection ε c g h) h₁).range (infinityChartEquation_range ε c g h hc₁ n h₁))

/-- Agreement on the algebraic overlap is exactly the compatibility in Laurent coordinates. -/
theorem mem_sectionAlgebra_iff (x : _ × _) :
    x ∈ sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁ ↔
      productQuotientCoordinates ε c g h hc₀ hc₁ n h₀ h₁ x ∈
        GluedQuotients (mulSection ε c g h) h₀ h₁ := by
  obtain ⟨x, y⟩ := x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  let I := Ideal.span {sectionEquation ε c g h}
  let f := mulSection ε c g h
  let F₀ := finiteChartCoordinates ε c hc₀
  let F₁ := infinityChartCoordinates ε c hc₁
  have hl :
      (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ y) ∈ sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁ ↔
        Ideal.Quotient.mk I (x : Overlap ε c) = Ideal.Quotient.mk I (y : Overlap ε c) := by
    let J₀ := Ideal.span {finiteEquation ε c g h hc₀ h₀}
    let J₁ := Ideal.span {infinityEquation ε c g h hc₁ n h₁}
    change chartRestriction (finiteChartAlgebra ε c hc₀) J₀ I
        (finiteEquation_le_overlap ε c g h hc₀ h₀) (Ideal.Quotient.mk J₀ x) =
      chartRestriction (infinityChartAlgebra ε c hc₁) J₁ I
        (infinityEquation_le_overlap ε c g h hc₁ n h₁) (Ideal.Quotient.mk J₁ y) ↔ _
    rw [chartRestriction_mk, chartRestriction_mk]
  have hr :
      productQuotientCoordinates ε c g h hc₀ hc₁ n h₀ h₁
        (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ y) ∈ GluedQuotients f h₀ h₁ ↔
        (F₀ x).val - (F₁ y).val ∈ f.range := by
    change f.range.mkQ (F₀ x).val - f.range.mkQ (F₁ y).val = 0 ↔ _
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [hl, hr, Ideal.Quotient.eq, mem_overlapEquation_iff, map_sub]
  rfl

/-- The two-chart module calculation identifies the underlying module of the glued chart algebra. -/
noncomputable def sectionAlgebraEquiv :
    sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁ ≃ₗ[A] Sections (mulSection ε c g h) h₀ h₁ := by
  let e := productQuotientCoordinates ε c g h hc₀ hc₁ n h₀ h₁
  let hmem := mem_sectionAlgebra_iff ε c g h hc₀ hc₁ n h₀ h₁
  let pairEquiv :
      sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁ ≃ₗ[A] GluedQuotients (mulSection ε c g h) h₀ h₁ :=
    { toFun := fun x => ⟨e x.val, (hmem x.val).mp x.property⟩
      invFun := fun y => ⟨e.symm y.val, (hmem _).mpr (by
        change e (e.symm y.val) ∈ GluedQuotients (mulSection ε c g h) h₀ h₁
        rw [e.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun r x => Subtype.ext (map_smul e r x.val) }
  exact pairEquiv.trans (sectionsEquiv (mulSection ε c g h) h₀ h₁).symm

/-- Over a Noetherian base, the algebra of glued sections is module-finite. -/
theorem finite_sectionAlgebra [IsNoetherianRing A]
    (hi : Function.Injective (mulSection ε c g h)) :
    Module.Finite A (sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁) := by
  let := finite_sections ε hi h₀ h₁
  exact Module.Finite.equiv (sectionAlgebraEquiv ε c g h hc₀ hc₁ n h₀ h₁).symm

/-- In positive twist over a domain, the algebra of glued sections is torsion-free. -/
theorem torsionFree_sectionAlgebra [IsDomain A] (hn : 0 < n)
    (hi : Function.Injective (mulSection ε c g h)) :
    Module.IsTorsionFree A (sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁) := by
  let := torsionFree_sections ε hn hi h₀ h₁
  let e := sectionAlgebraEquiv ε c g h hc₀ hc₁ n h₀ h₁
  exact Function.Injective.moduleIsTorsionFree e e.injective (fun r x => map_smul e r x)

/-- Take the Laurent coefficients of the Čech boundary of an element of the section algebra. -/
noncomputable def algebraSectionCoordinates
    (hi : Function.Injective (mulSection ε c g h)) :
    sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁ →ₗ[A] pairWindow A n :=
  (sectionCoordinates ε hi h₀ h₁).comp (sectionAlgebraEquiv ε c g h hc₀ hc₁ n h₀ h₁).toLinearMap

theorem algebraSectionCoordinates_is_relation (hi : Function.Injective (mulSection ε c g h))
    (x : sectionAlgebra ε c g h hc₀ hc₁ n h₀ h₁) :
    coefficientRow g h (algebraSectionCoordinates ε c g h hc₀ hc₁ n h₀ h₁ hi x).val = 0 :=
  sectionCoordinates_is_relation ε hi h₀ h₁ _

/-- Every relation on the prescribed row is the boundary of an algebraic section. -/
theorem exists_algebraSection_for_row_relation (hi : Function.Injective (mulSection ε c g h))
    (x : pairWindow A n) (hx : coefficientRow g h x.val = 0) :
    ∃ t, algebraSectionCoordinates ε c g h hc₀ hc₁ n h₀ h₁ hi t = x := by
  obtain ⟨y, hy⟩ := exists_sections_for_row_relation ε hi h₀ h₁ x hx
  let e := sectionAlgebraEquiv ε c g h hc₀ hc₁ n h₀ h₁
  refine ⟨e.symm y, ?_⟩
  change sectionCoordinates ε hi h₀ h₁ (e (e.symm y)) = x
  rwa [e.apply_symm_apply]

end SectionRing

end DartLean.J2JapaneseSection

end
