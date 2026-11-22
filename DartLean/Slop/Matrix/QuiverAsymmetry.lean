module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Matrix.CornerMorita

@[expose] public section

/-! # Asymmetry between two full idempotents: a toolkit

For any ring `C`, `C × Cᵐᵒᵖ` is involutive via the exchange involution `(x, y) ↦ (y.unop, op x)`,
and for a full idempotent `e₁ ∈ C` the idempotent `(e₁, 1)` is full with corner `e₁Ce₁ × Cᵐᵒᵖ`.
If that corner is not anti-automorphic, `P_162`/`P_163` fail `MP_8` (full corners).

This file holds the ring-independent part: full corners of products, the exchange involution, and
a one-sided square-zero invariant `AsymLeft` that detects non-anti-automorphy.  The concrete witness
is `R_100017 = M₂(B) × M₂(B)ᵐᵒᵖ` with full corner `R_100018 = B × M₂(B)ᵐᵒᵖ`
(`DartLean/Slop/Rings/R_100017/`, `DartLean/Slop/Rings/R_100018/`). -/

namespace DartLean

namespace QuiverAsymmetry

/-! ## Full corners of products -/

theorem isIdempotentElem_prod {R S : Type*} [Ring R] [Ring S] {e : R} {f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e, f) :=
  Prod.ext he hf

theorem span_prod_eq_top {R S : Type*} [Ring R] [Ring S] {e : R} {f : S}
    (he : TwoSidedIdeal.span ({e} : Set R) = ⊤) (hf : TwoSidedIdeal.span ({f} : Set S) = ⊤) :
    TwoSidedIdeal.span ({(e, f)} : Set (R × S)) = ⊤ := by
  obtain ⟨n, a, b, hab⟩ := Corner.exists_sum_mul_mul_eq_one he
  obtain ⟨m, c, d, hcd⟩ := Corner.exists_sum_mul_mul_eq_one hf
  have hmem : ∀ x y : R × S, x * (e, f) * y ∈ TwoSidedIdeal.span ({(e, f)} : Set (R × S)) :=
    fun x y => TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  have h1 : ((1 : R), (0 : S)) = ∑ i, ((a i, 0) : R × S) * (e, f) * (b i, 0) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, hab]
  have h2 : ((0 : R), (1 : S)) = ∑ j, ((0, c j) : R × S) * (e, f) * (0, d j) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, hcd]
  refine TwoSidedIdeal.eq_top _ ?_
  have h12 : (1 : R × S) = ((1 : R), (0 : S)) + ((0 : R), (1 : S)) := by ext <;> simp
  rw [h12, h1, h2]
  exact add_mem (sum_mem fun i _ => hmem _ _) (sum_mem fun j _ => hmem _ _)

/-- The corner of `(e, f)` in `R × S` is the product of the corners. -/
def cornerProdEquiv {R S : Type*} [Ring R] [Ring S] {e : R} {f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (isIdempotentElem_prod he hf).Corner ≃+* he.Corner × hf.Corner where
  toFun x :=
    (⟨x.val.1, (Subsemigroup.mem_corner_iff he).mpr
        ⟨congrArg Prod.fst ((Subsemigroup.mem_corner_iff (isIdempotentElem_prod he hf)).mp x.property).1,
          congrArg Prod.fst ((Subsemigroup.mem_corner_iff (isIdempotentElem_prod he hf)).mp x.property).2⟩⟩,
      ⟨x.val.2, (Subsemigroup.mem_corner_iff hf).mpr
        ⟨congrArg Prod.snd ((Subsemigroup.mem_corner_iff (isIdempotentElem_prod he hf)).mp x.property).1,
          congrArg Prod.snd ((Subsemigroup.mem_corner_iff (isIdempotentElem_prod he hf)).mp x.property).2⟩⟩)
  invFun y := ⟨(y.1.val, y.2.val), by
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).mp y.1.property
    obtain ⟨k1, k2⟩ := (Subsemigroup.mem_corner_iff hf).mp y.2.property
    exact (Subsemigroup.mem_corner_iff (isIdempotentElem_prod he hf)).mpr
      ⟨Prod.ext h1 k1, Prod.ext h2 k2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem fullCornerOf_prod {A A' B B' : Type*} [Ring A] [Ring A'] [Ring B] [Ring B']
    (h : FullCornerOf A B) (h' : FullCornerOf A' B') : FullCornerOf (A × A') (B × B') := by
  obtain ⟨e, he, hfull, ⟨φ⟩⟩ := h
  obtain ⟨f, hf, hfull', ⟨ψ⟩⟩ := h'
  exact ⟨(e, f), isIdempotentElem_prod he hf, span_prod_eq_top hfull hfull',
    ⟨(RingEquiv.prodCongr φ ψ).trans (cornerProdEquiv he hf).symm⟩⟩

theorem fullCornerOf_self (A : Type*) [Ring A] : FullCornerOf A A :=
  ⟨1, IsIdempotentElem.one, TwoSidedIdeal.eq_top _ (TwoSidedIdeal.subset_span rfl),
    ⟨Corner.oneEquiv.symm⟩⟩

/-! ## The exchange involution on `C × Cᵐᵒᵖ` -/

/-- The exchange involution `(x, y) ↦ (y.unop, op x)` on `C × Cᵐᵒᵖ`. -/
@[implicit_reducible]
def exchangeStarRing (C : Type*) [Ring C] : StarRing (C × Cᵐᵒᵖ) where
  star p := (p.2.unop, MulOpposite.op p.1)
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl

/-! ## The one-sided invariant -/

/-- A nonzero square-zero element all of whose left multiples lie in `{0, x}`, but with a right
multiple outside `{0, x}`. -/
def AsymLeft (T : Type*) [Ring T] : Prop :=
  ∃ x : T, x ≠ 0 ∧ x * x = 0 ∧ (∀ t, t * x = 0 ∨ t * x = x) ∧ ∃ s, x * s ≠ 0 ∧ x * s ≠ x

theorem AsymLeft.of_ringEquiv {T T' : Type*} [Ring T] [Ring T'] (φ : T ≃+* T')
    (h : AsymLeft T) : AsymLeft T' := by
  obtain ⟨x, hx0, hxx, ht, s, hs0, hsx⟩ := h
  refine ⟨φ x, by simpa using hx0, by rw [← map_mul, hxx, map_zero], fun t => ?_,
    φ s, fun h => hs0 (φ.injective (by rw [map_mul, h, map_zero])),
    fun h => hsx (φ.injective (by rw [map_mul, h]))⟩
  rcases ht (φ.symm t) with h | h
  · left; simpa using congrArg φ h
  · right; simpa using congrArg φ h

/-- `AsymLeft` as a `RingProperty`. -/
def P_asym : RingProperty.{0} where
  toPred T _ := AsymLeft T
  well_defined φ h := AsymLeft.of_ringEquiv φ h

/-- In `M₂(A)`, if every left multiple of `M` lies in `{0, M}` then `M = 0`. -/
theorem matrix_eq_zero_of_left {A : Type*} [Ring A] (M : Matrix (Fin 2) (Fin 2) A)
    (h : ∀ u, u * M = 0 ∨ u * M = M) : M = 0 := by
  ext i j
  have key : ∀ k : Fin 2, M i j = 0 ∨ M (1 - k) j = 0 := by
    intro k
    rcases h (Matrix.single k i 1) with h0 | h0
    · left
      simpa using congrFun (congrFun h0 k) j
    · right
      have := congrFun (congrFun h0 (1 - k)) j
      rw [Matrix.single_mul_apply_of_ne] at this
      · exact this.symm
      · fin_cases k <;> decide
  rcases key 0 with h0 | h0
  · exact h0
  rcases key 1 with h1 | h1
  · exact h1
  fin_cases i
  · simpa using h1
  · simpa using h0

end QuiverAsymmetry

end DartLean
