module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

namespace DartLean

/-! # Coordinate factors of a product ring

For a product ring `∀ j, R j` the coordinate element `e i = Pi.single i 1` is an idempotent whose
corner ring `e (∏ R) e` is (isomorphic to) the factor `R i`.  Consequently **every ring property
that passes to corners (`MP_7`) passes from a product to each of its factors** — which is the
uniform mechanism behind DART's recurring justification "it has quotients isomorphic to `R i`,
which lacks the property".

The second half of the file records the two refutations that an *infinite* index set forces on a
product of nontrivial rings: the coordinate idempotents are an infinite orthogonal family
(`¬ P_39`, orthogonally finite) and the ideals they generate are an infinite independent family
(`¬ P_85`, finite uniform dimension).
-/

namespace PiFactor

universe u

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)] [DecidableEq ι]

section Corner

/-- The coordinate element `Pi.single i 1` of a product ring is idempotent. -/
theorem isIdempotentElem_single (i : ι) :
    IsIdempotentElem (Pi.single i (1 : R i) : ∀ j, R j) := by
  change (Pi.single i (1 : R i) : ∀ j, R j) * Pi.single i 1 = Pi.single i 1
  funext j
  rcases eq_or_ne j i with rfl | h
  · rw [Pi.mul_apply, Pi.single_eq_same, one_mul]
  · rw [Pi.mul_apply, Pi.single_eq_of_ne h, mul_zero]

/-- Membership in the corner of the coordinate idempotent: exactly the tuples concentrated at
`i`. -/
theorem mem_corner_single_iff (i : ι) {x : ∀ j, R j} :
    x ∈ Subsemigroup.corner (Pi.single i (1 : R i) : ∀ j, R j) ↔ ∀ j, j ≠ i → x j = 0 := by
  rw [Subsemigroup.mem_corner_iff (isIdempotentElem_single R i)]
  constructor
  · rintro ⟨h, -⟩ j hj
    have h2 := congrFun h j
    rw [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul] at h2
    exact h2.symm
  · intro h
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Pi.mul_apply, Pi.single_eq_same, one_mul]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul, h j hj]
    · rcases eq_or_ne j i with rfl | hj
      · rw [Pi.mul_apply, Pi.single_eq_same, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero, h j hj]

/-- **The corner at a coordinate idempotent is the corresponding factor.** -/
def cornerEquiv (i : ι) : (isIdempotentElem_single R i).Corner ≃+* R i where
  toFun q := q.val i
  invFun y := ⟨Pi.single i y,
    (mem_corner_single_iff R i).mpr fun j hj => Pi.single_eq_of_ne hj y⟩
  left_inv q := by
    apply Subtype.ext
    funext j
    rcases eq_or_ne j i with rfl | hj
    · exact Pi.single_eq_same _ _
    · rw [(mem_corner_single_iff R i).mp q.property j hj]
      exact Pi.single_eq_of_ne hj _
  right_inv y := Pi.single_eq_same i y
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

omit [DecidableEq ι] in
open scoped Classical in
/-- **Factor descent.**  A ring property that passes to corner rings (`MP_7`) passes from a
product to each of its coordinate factors. -/
theorem left_factor_of_MP_7 {P : RingProperty} (h : MP_7.{u} P) (i : ι)
    (hP : P.left (∀ j, R j)) : P.left (R i) :=
  P.well_defined (cornerEquiv R i) (h (isIdempotentElem_single R i) hP)

omit [DecidableEq ι] in
/-- **Factor refutation.**  If one factor lacks an `MP_7` property, so does the product. -/
theorem not_left_of_MP_7 {P : RingProperty} (h : MP_7.{u} P) (i : ι)
    (hP : ¬ P.left (R i)) : ¬ P.left (∀ j, R j) :=
  fun H => hP (left_factor_of_MP_7 R h i H)

end Corner

section Infinite

/-- The `i`-th coordinate kernel, an ideal of the product. -/
def coordKer (i : ι) : Ideal (∀ j, R j) := Ideal.comap (Pi.evalRingHom R i) ⊥

omit [DecidableEq ι] in
@[simp] theorem mem_coordKer {i : ι} {x : ∀ j, R j} : x ∈ coordKer R i ↔ x i = 0 := Iff.rfl

variable {R}

theorem single_ne_zero {i : ι} [Nontrivial (R i)] :
    (Pi.single i (1 : R i) : ∀ j, R j) ≠ 0 := by
  intro h
  have h2 : (1 : R i) = 0 := by
    have := congrFun h i
    rwa [Pi.single_eq_same] at this
  exact one_ne_zero h2

theorem single_mul_single_of_ne {i j : ι} (h : i ≠ j) :
    (Pi.single i (1 : R i) : ∀ k, R k) * Pi.single j (1 : R j) = 0 := by
  funext k
  rcases eq_or_ne k i with rfl | hk
  · rw [Pi.mul_apply, Pi.single_eq_of_ne h, mul_zero]; rfl
  · rw [Pi.mul_apply, Pi.single_eq_of_ne hk, zero_mul]; rfl

variable (R)

omit [DecidableEq ι] in
/-- **An infinite product of nontrivial rings is not orthogonally finite.**  The coordinate
idempotents `Pi.single (f n) 1`, for an injection `f : ℕ ↪ ι`, are an infinite family of nonzero
pairwise-orthogonal idempotents. -/
theorem not_P_39_pi [Infinite ι] [∀ i, Nontrivial (R i)] : ¬ P_39.left (∀ j, R j) := by
  classical
  intro h
  set f : ℕ ↪ ι := Infinite.natEmbedding ι with hf
  exact h ⟨fun n => Pi.single (f n) (1 : R (f n)),
    ⟨fun n => isIdempotentElem_single R (f n),
      fun m n hmn => single_mul_single_of_ne (fun hc => hmn (f.injective hc))⟩,
    fun n => single_ne_zero⟩

omit [DecidableEq ι] in
/-- **An infinite product of nontrivial rings has infinite uniform dimension.**  The principal
ideals generated by the coordinate idempotents are an infinite independent family of nonzero
left ideals. -/
theorem not_P_85_pi [Infinite ι] [∀ i, Nontrivial (R i)] : ¬ P_85.left (∀ j, R j) := by
  classical
  intro h
  set f : ℕ ↪ ι := Infinite.natEmbedding ι with hf
  refine h ⟨fun n => Ideal.span {(Pi.single (f n) (1 : R (f n)) : ∀ j, R j)}, fun n hn => ?_, ?_⟩
  · exact single_ne_zero (i := f n)
      ((Submodule.eq_bot_iff _).mp hn _ (Ideal.subset_span (Set.mem_singleton _)))
  · intro n
    have hle : (⨆ m, ⨆ _ : m ≠ n,
        Ideal.span {(Pi.single (f m) (1 : R (f m)) : ∀ j, R j)}) ≤ coordKer R (f n) := by
      refine iSup₂_le fun m hm => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have hne : f n ≠ f m := fun hc => hm (f.injective hc.symm)
      exact Pi.single_eq_of_ne hne _
    refine Disjoint.mono_right hle (disjoint_iff.mpr ?_)
    refine le_bot_iff.mp fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
    change _ = (0 : ∀ j, R j)
    funext j
    rcases eq_or_ne j (f n) with rfl | hj
    · exact hx2
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero]; rfl

end Infinite

end PiFactor

end DartLean
