module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

/-! # Nice families of idempotents (Osofsky)

B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer. Math. Soc. **151** (1970)
641–649, §1: a family `e : J → R` of pairwise commuting idempotents of a ring `R` is **nice** if
`∏_{i ∈ U} e i * ∏_{j ∈ V} (1 - e j) ≠ 0` for all disjoint finite `U, V ⊆ J`
(`IsNiceFamily`).  Theorem A of the paper (`OsofskyLowerBound.lean`) computes the projective
dimension of the one-sided ideal such a family generates from its cardinality.

* `IsNiceFamily.of_ringHom`, `IsNiceFamily.exists_frame`: a nice family is the same as a family of
  idempotents of a commutative ring `A` mapped into `R` by a ring hom, with the products nonzero
  in `R`; e.g. the indicator idempotents of `∏ K i`, or `ℚ[A] → ℚ[A ⋊ H]`.
* `IsNiceFamily.op`: a nice family of `R` is a nice family of `Rᵐᵒᵖ`.
* `IsNiceFamily.comp_injective`: subfamilies and reindexings (e.g. by `ULift`) stay nice;
  `IsNiceFamily.injective`.
* **Prop. 5** (`IsNiceFamily.of_indicators`, `IsNiceFamily.of_boolean`): if `E : Set ℕ → R` are
  commuting idempotents and nonzero `x k` satisfy `x k * E L = x k` for `k ∈ L` and `= 0` for
  `k ∉ L` (Osofsky's `e(k) e(L) = χ_L(k) e(k)`), then `X ↦ E (indepSet X)` is a nice family
  indexed by `Set ℕ`, of size `𝔠`.  Here `indepSet` is an *independent* family of subsets of `ℕ`
  (Fichtenholz–Kantorovich–Hausdorff, the "result of Hausdorff and Tarski" Osofsky cites from
  Sikorski): for disjoint finite `U, V`, `⋂_{X ∈ U} indepSet X \ ⋃_{Y ∈ V} indepSet Y ≠ ∅`.  An
  almost disjoint family does **not** suffice (two of its members meet in a finite set).
* `piIndicator K L ∈ ∏ K i`: the Boolean family of coordinate indicator idempotents
  (`piIndicator_inter`, `piIndicator_empty`, `piIndicator_singleton_ne_zero`).
-/

universe u v w

open Cardinal

namespace DartLean

variable {R : Type u} [Ring R]

theorem commute_one_sub {a b : R} (h : Commute a b) : Commute (1 - a) (1 - b) :=
  (Commute.one_right _).sub_right ((Commute.one_left b).sub_left h)

/-- **A nice family of idempotents** (Osofsky 1970, §1). -/
structure IsNiceFamily {J : Type v} (e : J → R) : Prop where
  isIdempotentElem : ∀ i, IsIdempotentElem (e i)
  commute : ∀ i j, Commute (e i) (e j)
  prod_ne_zero : ∀ U V : Finset J, Disjoint U V →
    U.noncommProd e (fun a _ b _ _ ↦ commute a b) *
      V.noncommProd (fun j ↦ 1 - e j) (fun a _ b _ _ ↦ commute_one_sub (commute a b)) ≠ 0

open scoped IsMulCommutative

namespace IsNiceFamily

variable {J : Type v}

/-- **A nice family from a commutative ring.**  Idempotents `e i` of a commutative ring `A` whose
products `∏_U e * ∏_V (1 - e)` (disjoint `U, V`) survive a ring hom `φ : A → R`. -/
theorem of_ringHom {A : Type w} [CommRing A] (φ : A →+* R) (e : J → A)
    (hidem : ∀ i, IsIdempotentElem (e i))
    (h : ∀ U V : Finset J, Disjoint U V → φ ((∏ i ∈ U, e i) * ∏ i ∈ V, (1 - e i)) ≠ 0) :
    IsNiceFamily (fun i ↦ φ (e i)) where
  isIdempotentElem i := (hidem i).map φ
  commute i j := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  prod_ne_zero U V hUV := by
    have h1 := Finset.map_noncommProd U e (fun a _ b _ _ ↦ Commute.all (e a) (e b)) φ
    have h2 := Finset.map_noncommProd V (fun j ↦ 1 - e j)
      (fun a _ b _ _ ↦ Commute.all (1 - e a) (1 - e b)) φ
    simp only [map_sub, map_one] at h2
    rw [← h1, ← h2, Finset.noncommProd_eq_prod, Finset.noncommProd_eq_prod, ← map_mul]
    exact h U V hUV

/-- **The commutative frame of a nice family**: `e` factors through the commutative subring
`Subring.closure (Set.range e)`, where the products are ordinary `Finset.prod`s. -/
theorem exists_frame {e : J → R} (he : IsNiceFamily e) :
    ∃ (A : Type u) (_ : CommRing A) (φ : A →+* R) (e₀ : J → A),
      Function.Injective φ ∧ (∀ i, φ (e₀ i) = e i) ∧ (∀ i, IsIdempotentElem (e₀ i)) ∧
      ∀ U V : Finset J, Disjoint U V → φ ((∏ i ∈ U, e₀ i) * ∏ i ∈ V, (1 - e₀ i)) ≠ 0 := by
  have hc : (Set.range e).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact he.commute i j
  have := Subring.isMulCommutative_closure hc
  refine ⟨Subring.closure (Set.range e), inferInstance, (Subring.closure (Set.range e)).subtype,
    fun i ↦ ⟨e i, Subring.subset_closure ⟨i, rfl⟩⟩, Subtype.val_injective, fun i ↦ rfl,
    fun i ↦ Subtype.ext (he.isIdempotentElem i), fun U V hUV ↦ ?_⟩
  have h1 := Finset.map_noncommProd U (fun i ↦ (⟨e i, Subring.subset_closure ⟨i, rfl⟩⟩ :
      Subring.closure (Set.range e)))
    (fun a _ b _ _ ↦ Commute.all _ _) (Subring.closure (Set.range e)).subtype
  have h2 := Finset.map_noncommProd V (fun i ↦ 1 - (⟨e i, Subring.subset_closure ⟨i, rfl⟩⟩ :
      Subring.closure (Set.range e)))
    (fun a _ b _ _ ↦ Commute.all _ _) (Subring.closure (Set.range e)).subtype
  rw [map_mul, ← Finset.noncommProd_eq_prod, ← Finset.noncommProd_eq_prod, h1, h2]
  simpa using he.prod_ne_zero U V hUV

/-- A nice family consists of pairwise distinct elements. -/
theorem injective {e : J → R} (he : IsNiceFamily e) : Function.Injective e := by
  classical
  intro i j hij
  by_contra hne
  have h := he.prod_ne_zero {i} {j} (Finset.disjoint_singleton.mpr hne)
  simp only [Finset.noncommProd_singleton] at h
  rw [hij, mul_sub, mul_one, (he.isIdempotentElem j).eq, sub_self] at h
  exact h rfl

/-- **Reindexing**: a nice family composed with an injection is nice (subfamilies, `ULift`). -/
theorem comp_injective {J' : Type w} {e : J → R} (he : IsNiceFamily e) (f : J' → J)
    (hf : Function.Injective f) : IsNiceFamily (e ∘ f) := by
  classical
  obtain ⟨A, _, φ, e₀, -, hφ, hidem, hne⟩ := he.exists_frame
  have : (e ∘ f) = fun i ↦ φ (e₀ (f i)) := funext fun i ↦ (hφ (f i)).symm
  rw [this]
  refine of_ringHom φ (e₀ ∘ f) (fun i ↦ hidem (f i)) fun U V hUV ↦ ?_
  have := hne (U.map ⟨f, hf⟩) (V.map ⟨f, hf⟩) (by
    rw [Finset.disjoint_map]; exact hUV)
  simpa [Finset.prod_map] using this

/-- Restriction of a nice family to a subset of the index type. -/
theorem restrict {e : J → R} (he : IsNiceFamily e) (s : Set J) :
    IsNiceFamily (fun i : s ↦ e i) :=
  he.comp_injective Subtype.val Subtype.val_injective

/-- **A nice family of `R` is a nice family of `Rᵐᵒᵖ`.** -/
theorem op {e : J → R} (he : IsNiceFamily e) : IsNiceFamily (fun i ↦ MulOpposite.op (e i)) := by
  obtain ⟨A, _, φ, e₀, -, hφ, hidem, hne⟩ := he.exists_frame
  let φ' : A →+* Rᵐᵒᵖ := φ.toOpposite fun x y ↦ by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have : (fun i ↦ MulOpposite.op (e i)) = fun i ↦ φ' (e₀ i) := funext fun i ↦ by
    simp [φ', hφ]
  rw [this]
  refine of_ringHom φ' e₀ hidem fun U V hUV h0 ↦ hne U V hUV ?_
  have : φ' ((∏ i ∈ U, e₀ i) * ∏ i ∈ V, (1 - e₀ i)) =
      MulOpposite.op (φ ((∏ i ∈ U, e₀ i) * ∏ i ∈ V, (1 - e₀ i))) := rfl
  rw [this] at h0
  exact MulOpposite.op_injective h0

theorem mk_le {e : J → R} (he : IsNiceFamily e) : lift.{u} #J ≤ lift.{v} #R :=
  lift_mk_le_lift_mk_of_injective he.injective

end IsNiceFamily

/-! ### An independent family of subsets of `ℕ` of size `𝔠` -/

/-- The countable base set of the independent family: pairs `(F, 𝒜)`, `F` finite, `𝒜` a finite
family of finite sets. -/
abbrev IndepBase : Type := Finset ℕ × Finset (Finset ℕ)

open Classical in
/-- `(F, 𝒜) ∈ indepBaseSet X ↔ X ∩ F ∈ 𝒜`. -/
noncomputable def indepBaseSet (X : Set ℕ) : Set IndepBase :=
  {t | t.1.filter (· ∈ X) ∈ t.2}

/-- **An independent family of subsets of `ℕ` indexed by `Set ℕ`.** -/
noncomputable def indepSet (X : Set ℕ) : Set ℕ :=
  Encodable.encode '' indepBaseSet X

/-- **Independence**: for disjoint finite `U, V ⊆ Set ℕ` some `k` lies in every `indepSet X`,
`X ∈ U`, and in no `indepSet Y`, `Y ∈ V`. -/
theorem exists_mem_indepSet (U V : Finset (Set ℕ)) (hUV : Disjoint U V) :
    ∃ k, (∀ X ∈ U, k ∈ indepSet X) ∧ ∀ Y ∈ V, k ∉ indepSet Y := by
  classical
  have hsep : ∀ X ∈ U, ∀ Y ∈ V, ∃ n, ¬ (n ∈ X ↔ n ∈ Y) := by
    intro X hX Y hY
    by_contra h
    push Not at h
    exact Finset.disjoint_left.mp hUV hX (Set.ext h ▸ hY)
  choose! n hn using hsep
  let F : Finset ℕ := (U ×ˢ V).image fun p ↦ n p.1 p.2
  let 𝒜 : Finset (Finset ℕ) := U.image fun X ↦ F.filter (· ∈ X)
  refine ⟨Encodable.encode ((F, 𝒜) : IndepBase), fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
  · refine ⟨(F, 𝒜), ?_, rfl⟩
    change F.filter (· ∈ X) ∈ 𝒜
    exact Finset.mem_image.mpr ⟨X, hX, rfl⟩
  · rw [indepSet, Encodable.encode_injective.mem_set_image]
    change F.filter (· ∈ Y) ∉ 𝒜
    intro h
    obtain ⟨X, hX, hXY⟩ := Finset.mem_image.mp h
    have hmem : n X Y ∈ F := Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hX, hY⟩, rfl⟩
    apply hn X hX Y hY
    have := congrArg (n X Y ∈ ·) hXY
    simpa [hmem] using this

/-! ### Prop. 5 -/

namespace IsNiceFamily

/-- `x * φ (∏ f) = x` when `x * φ (f i) = x` for every factor. -/
theorem mul_map_prod_eq {A : Type w} [CommRing A] (φ : A →+* R) {ι : Type*} (s : Finset ι)
    (f : ι → A) (x : R) (h : ∀ i ∈ s, x * φ (f i) = x) : x * φ (∏ i ∈ s, f i) = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ← mul_assoc, h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- **Osofsky's Prop. 5, commutative-frame form.**  Let `E : Set ℕ → A` be idempotents of a
commutative ring `A`, `φ : A →+* R`, and `x k ∈ R` nonzero with `x k * φ (E L) = x k` for
`k ∈ L` and `x k * φ (E L) = 0` for `k ∉ L`.  Then `X ↦ φ (E (indepSet X))` is nice. -/
theorem of_indicators_ringHom {A : Type w} [CommRing A] (φ : A →+* R) (E : Set ℕ → A)
    (hidem : ∀ L, IsIdempotentElem (E L)) (x : ℕ → R) (hx : ∀ k, x k ≠ 0)
    (hin : ∀ k L, k ∈ L → x k * φ (E L) = x k) (hout : ∀ k L, k ∉ L → x k * φ (E L) = 0) :
    IsNiceFamily (fun X : Set ℕ ↦ φ (E (indepSet X))) := by
  refine of_ringHom φ (fun X ↦ E (indepSet X)) (fun X ↦ hidem _) fun U V hUV h0 ↦ ?_
  obtain ⟨k, hkU, hkV⟩ := exists_mem_indepSet U V hUV
  have h1 : x k * φ (∏ X ∈ U, E (indepSet X)) = x k :=
    mul_map_prod_eq φ U _ (x k) fun X hX ↦ hin k _ (hkU X hX)
  have h2 : x k * φ (∏ Y ∈ V, (1 - E (indepSet Y))) = x k :=
    mul_map_prod_eq φ V _ (x k) fun Y hY ↦ by
      rw [map_sub, map_one, mul_sub, mul_one, hout k _ (hkV Y hY), sub_zero]
  apply hx k
  rw [← h2, ← h1, mul_assoc, ← map_mul, h0, mul_zero]

/-- **Osofsky's Prop. 5.**  Let `E : Set ℕ → R` be pairwise commuting idempotents and `x k ∈ R`
nonzero with `x k * E L = x k` for `k ∈ L` and `x k * E L = 0` for `k ∉ L` (e.g. orthogonal
idempotents `x k = e(k)` with `e(k) e(L) = χ_L(k) e(k)`).  Then `X ↦ E (indepSet X)`,
`X : Set ℕ`, is a nice family of size `𝔠`. -/
theorem of_indicators (E : Set ℕ → R) (hidem : ∀ L, IsIdempotentElem (E L))
    (hcomm : ∀ L M, Commute (E L) (E M)) (x : ℕ → R) (hx : ∀ k, x k ≠ 0)
    (hin : ∀ k L, k ∈ L → x k * E L = x k) (hout : ∀ k L, k ∉ L → x k * E L = 0) :
    IsNiceFamily (fun X : Set ℕ ↦ E (indepSet X)) := by
  have hc : (Set.range E).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j
  have := Subring.isMulCommutative_closure hc
  exact of_indicators_ringHom (Subring.closure (Set.range E)).subtype
    (fun L ↦ ⟨E L, Subring.subset_closure ⟨L, rfl⟩⟩) (fun L ↦ Subtype.ext (hidem L)) x hx
    hin hout

/-- **Prop. 5, Boolean form**: `e (S ∩ T) = e S * e T`, `e ∅ = 0`, `e {i} ≠ 0`. -/
theorem of_boolean (e : Set ℕ → R) (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0)
    (h3 : ∀ i, e {i} ≠ 0) : IsNiceFamily (fun X : Set ℕ ↦ e (indepSet X)) := by
  refine of_indicators e (fun L ↦ by
      change e L * e L = e L; rw [← h1, Set.inter_self])
    (fun L M ↦ by rw [Commute, SemiconjBy, ← h1, ← h1, Set.inter_comm])
    (fun k ↦ e {k}) h3 (fun k L hk ↦ ?_) (fun k L hk ↦ ?_)
  · rw [← h1, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hk)]
  · rw [← h1, Set.singleton_inter_eq_empty.mpr hk, h2]

/-- The `Set ℕ`-indexed nice family of `of_boolean`, reindexed by `ULift.{u} (Set ℕ)` (so that it
lives in the universe of `R`); its index type has cardinality `𝔠`. -/
theorem of_boolean_uLift (e : Set ℕ → R) (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0)
    (h3 : ∀ i, e {i} ≠ 0) :
    IsNiceFamily (fun X : ULift.{u} (Set ℕ) ↦ e (indepSet X.down)) :=
  (of_boolean e h1 h2 h3).comp_injective ULift.down ULift.down_injective

end IsNiceFamily

/-! ### The coordinate indicator idempotents of `∏_{i ∈ ℕ} K i` -/

section PiIndicator

variable (K : ℕ → Type*)

open Classical in
/-- The indicator idempotent `1_L ∈ ∏ K i`. -/
noncomputable def piIndicator [∀ i, Zero (K i)] [∀ i, One (K i)] (L : Set ℕ) : ∀ i, K i :=
  fun i ↦ if i ∈ L then 1 else 0

variable [∀ i, MulZeroOneClass (K i)]

theorem piIndicator_inter (L M : Set ℕ) :
    piIndicator K (L ∩ M) = piIndicator K L * piIndicator K M := by
  classical
  funext i
  simp only [piIndicator, Pi.mul_apply, Set.mem_inter_iff]
  by_cases hL : i ∈ L <;> by_cases hM : i ∈ M <;> simp [hL, hM]

theorem piIndicator_empty : piIndicator K ∅ = 0 := by
  funext i; simp [piIndicator]

theorem piIndicator_singleton_ne_zero [∀ i, Nontrivial (K i)] (i : ℕ) :
    piIndicator K {i} ≠ 0 := fun h ↦ by
  have := congrFun h i
  simp [piIndicator] at this

end PiIndicator

theorem mk_uLift_set_nat : #(ULift.{u} (Set ℕ)) = 𝔠 := by
  rw [mk_uLift, mk_set, mk_nat, two_power_aleph0, lift_continuum]

end DartLean
