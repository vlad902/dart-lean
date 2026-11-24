module

public import DartLean.Slop.Rings.R_163.UGPPaths
public import DartLean.Slop.Rings.R_163.UGPReducedRows
public import Mathlib.LinearAlgebra.Isomorphisms
public import DartLean.Slop.Rings.R_163.UGPFinite

@[expose] public section

/-! Turn mutual multiplier identities into a generating-tuple comparison. -/

namespace DartLean.R163UGP

open _root_.Matrix
open scoped _root_.Matrix

section Rows

variable {F I J : Type*} [Ring F] [Fintype I] [Fintype J] [DecidableEq I]

/-- Right multiplication of rectangular matrices gives a left-linear map. -/
def mulRow (A : Matrix I J F) : (I → F) →ₗ[F] (J → F) where
  toFun x := x ᵥ* A
  map_add' x y := add_vecMul A x y
  map_smul' c x := smul_vecMul c x A

omit [Fintype J] [DecidableEq I] in
@[simp] lemma mulRow_apply (A : Matrix I J F) (x : I → F) : mulRow A x = x ᵥ* A := rfl

/-- The quotient in the second component identifies two rows exactly when
their difference is a left-linear combination of the rows of `T`. -/
abbrev TupleModule (T : Matrix J I F) :=
  (J → F) × ((I → F) ⧸ LinearMap.range (mulRow T))

/-- The tuple represented as a map on coefficient rows. The second component
remembers the coefficients modulo the row space of `T`. -/
def tupleMap (T : Matrix J I F) (A : Matrix I J F) :
    (I → F) →ₗ[F] TupleModule T :=
  (mulRow A).prod (LinearMap.range (mulRow T)).mkQ

omit [DecidableEq I] in
@[simp] lemma tupleMap_apply (T : Matrix J I F) (A : Matrix I J F) (x : I → F) :
    tupleMap T A x = (x ᵥ* A, (LinearMap.range (mulRow T)).mkQ x) := rfl

lemma tupleMap_comp_of_multiplier (T : Matrix J I F) (A B Y : Matrix I J F)
    (h : (1 + Y * T) * B = A) :
    (tupleMap T B).comp (mulRow (1 + Y * T)) = tupleMap T A := by
  apply LinearMap.ext
  intro x
  change tupleMap T B (x ᵥ* (1 + Y * T)) = tupleMap T A x
  simp only [tupleMap_apply]
  apply Prod.ext
  · exact (vecMul_vecMul x _ B).trans (congrArg (fun C => x ᵥ* C) h)
  · rw [vecMul_add, vecMul_one, ← vecMul_vecMul, map_add]
    apply add_eq_left.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x ᵥ* Y, rfl⟩

lemma tupleMap_range_eq (T : Matrix J I F) (A B Y Z : Matrix I J F)
    (hAB : (1 + Y * T) * B = A) (hBA : (1 + Z * T) * A = B) :
    LinearMap.range (tupleMap T A) = LinearMap.range (tupleMap T B) := by
  apply le_antisymm
  · rw [← tupleMap_comp_of_multiplier T A B Y hAB]
    exact LinearMap.range_comp_le_range _ _
  · rw [← tupleMap_comp_of_multiplier T B A Z hBA]
    exact LinearMap.range_comp_le_range _ _

lemma exists_multiplier_of_tuple_change (T : Matrix J I F) (A B : Matrix I J F)
    (U : Matrix I I F) (hU : IsUnit U)
    (h : (tupleMap T B).comp (mulRow U) = tupleMap T A) :
    ∃ Y : Matrix I J F, IsUnit (1 + Y * T) ∧ (1 + Y * T) * B = A := by
  classical
  have ha (i : I) := LinearMap.congr_fun h (Pi.single i 1)
  have hab (i : I) : (U * B) i = A i := by
    have hi := congrArg Prod.fst (ha i)
    change ((Pi.single i 1) ᵥ* U) ᵥ* B = (Pi.single i 1) ᵥ* A at hi
    change U i ᵥ* B = A i
    simpa only [vecMul_vecMul, single_vecMul, one_smul, Matrix.row] using hi
  have hq (i : I) : ∃ y : J → F, y ᵥ* T = (U - 1) i := by
    let Q := LinearMap.range (mulRow T)
    have hi := congrArg Prod.snd (ha i)
    change Q.mkQ ((Pi.single i 1) ᵥ* U) = Q.mkQ (Pi.single i 1) at hi
    have hi' : ((Pi.single i 1) ᵥ* (U - 1)) ∈ Q := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      rw [vecMul_sub, vecMul_one, show (Submodule.Quotient.mk ((Pi.single i 1) ᵥ* U - Pi.single i 1) : (I → F) ⧸ Q) =
        Q.mkQ ((Pi.single i 1) ᵥ* U - Pi.single i 1) from rfl, map_sub, hi, sub_self]
    have hi'' : (U - 1) i ∈ Q := by
      simpa only [single_vecMul, one_smul, Matrix.row] using hi'
    exact hi''
  choose Y hY using hq
  let Y' : Matrix I J F := Matrix.of Y
  have hu : 1 + Y' * T = U := by
    have hYT : Y' * T = U - 1 := Matrix.ext (fun i j => congrFun (hY i) j)
    rw [hYT, add_comm 1, sub_add_cancel]
  exact ⟨Y', hu.symm ▸ hU, hu.symm ▸ Matrix.ext (fun i j => congrFun (hab i) j)⟩

omit [Fintype J] [DecidableEq I] in
lemma mulRow_injective : Function.Injective (mulRow (I := I) (J := J) (F := F)) := by
  classical
  intro A B h
  ext i j
  simpa [Matrix.single_vecMul, Matrix.row] using
    congrFun (LinearMap.congr_fun h (Pi.single i 1)) j

omit [Fintype J] [DecidableEq I] in
lemma exists_mulRow_eq (f : (I → F) →ₗ[F] (J → F)) :
    ∃ A : Matrix I J F, mulRow A = f := by
  classical
  refine ⟨Matrix.of (fun i => f (Pi.single i 1)), ?_⟩
  apply LinearMap.ext
  intro x
  funext j
  rw [linearMap_on_rows f x, Finset.sum_apply]
  simp [Matrix.vecMul, dotProduct, Pi.smul_apply]

/-- An automorphism of the left row space is right multiplication by a
two-sided invertible matrix. -/
lemma exists_unit_mulRow_eq (e : (I → F) ≃ₗ[F] (I → F)) :
    ∃ U : Matrix I I F, IsUnit U ∧ mulRow U = e.toLinearMap := by
  obtain ⟨U, hU⟩ := exists_mulRow_eq e.toLinearMap
  obtain ⟨V, hV⟩ := exists_mulRow_eq e.symm.toLinearMap
  have huv : U * V = 1 := by
    apply mulRow_injective
    apply LinearMap.ext
    intro x
    change x ᵥ* (U * V) = x ᵥ* 1
    rw [← Matrix.vecMul_vecMul, ← mulRow_apply V, ← mulRow_apply U, hV, hU]
    simp
  have hvu : V * U = 1 := by
    apply mulRow_injective
    apply LinearMap.ext
    intro x
    change x ᵥ* (V * U) = x ᵥ* 1
    rw [← Matrix.vecMul_vecMul, ← mulRow_apply U, ← mulRow_apply V, hU, hV]
    simp
  exact ⟨U, ⟨⟨U, V, huv, hvu⟩, rfl⟩, hU⟩

end Rows

section AmbientTuple

variable {F I J : Type*} [Ring F] [Fintype J]

/-- The relation rows in the free ambient space containing both tuple components. -/
def ambientRelations (T : Matrix J I F) : Set (J ⊕ I → F) :=
  Set.range fun j : J => Sum.elim (fun _ : J => 0) (T j)

/-- Read a free ambient row as its two tuple components. -/
def ambientToTuple (T : Matrix J I F) :
    (J ⊕ I → F) →ₗ[F] TupleModule T :=
  (LinearMap.id.prodMap (LinearMap.range (mulRow T)).mkQ).comp
    (LinearEquiv.sumArrowLequivProdArrow J I F F).toLinearMap

lemma ambientToTuple_surjective (T : Matrix J I F) :
    Function.Surjective (ambientToTuple T) := by
  rintro ⟨v, q⟩
  obtain ⟨u, rfl⟩ := (LinearMap.range (mulRow T)).mkQ_surjective q
  exact ⟨Sum.elim v u, rfl⟩

lemma ambientToTuple_ker (T : Matrix J I F) :
    (ambientToTuple T).ker = Submodule.span F (ambientRelations T) := by
  classical
  let P := (LinearEquiv.sumArrowLequivProdArrow J I F F).symm.toLinearMap.comp
    ((0 : (J → F) →ₗ[F] (J → F)).prod (mulRow T))
  have hp (j : J) : P (Pi.single j 1) = Sum.elim (fun _ : J => 0) (T j) := by
    funext a
    rcases a with a | a
    · rfl
    · change ((Pi.single j 1) ᵥ* T) a = T j a
      simp [Matrix.single_vecMul, Matrix.row]
  have hspan : LinearMap.range P = Submodule.span F (ambientRelations T) := by
    have hP : P = Fintype.linearCombination F (fun j => Sum.elim (fun _ : J => 0) (T j)) := by
      apply LinearMap.ext
      intro x
      rw [linearMap_on_rows P x, Fintype.linearCombination_apply]
      simp only [hp]
    rw [hP, Fintype.range_linearCombination]
    rfl
  rw [← hspan]
  ext x
  constructor
  · intro hx
    have h := LinearMap.mem_ker.mp hx
    have h₁ : (fun a => x (Sum.inl a)) = 0 := congrArg Prod.fst h
    have h₂ : (fun a => x (Sum.inr a)) ∈ LinearMap.range (mulRow T) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd h)
    obtain ⟨y, hy⟩ := h₂
    refine ⟨y, ?_⟩
    funext a
    rcases a with a | a
    · exact (congrFun h₁ a).symm
    · exact congrFun hy a
  · rintro ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · rfl
    · exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (mulRow T) y)

/-- The presentation by homogeneous relation rows gives the tuple quotient. -/
noncomputable def ambientTupleEquiv (T : Matrix J I F) :
    ((J ⊕ I → F) ⧸ Submodule.span F (ambientRelations T)) ≃ₗ[F] TupleModule T :=
  ((Submodule.span F (ambientRelations T)).quotEquivOfEq (ambientToTuple T).ker (ambientToTuple_ker T).symm).trans
    ((ambientToTuple T).quotKerEquivOfSurjective (ambientToTuple_surjective T))

lemma ambientTupleEquiv_mkQ (T : Matrix J I F) (y : J ⊕ I → F) :
    ambientTupleEquiv T ((Submodule.span F (ambientRelations T)).mkQ y) = ambientToTuple T y := by
  rw [ambientTupleEquiv, LinearEquiv.trans_apply]
  change (ambientToTuple T).quotKerEquivOfSurjective _
    (((Submodule.span F (ambientRelations T)).quotEquivOfEq (ambientToTuple T).ker _)
      (Submodule.Quotient.mk y)) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

variable [Fintype I] [DecidableEq I]

def ambientLift (A : Matrix I J F) : (I → F) →ₗ[F] (J ⊕ I → F) :=
  (LinearEquiv.sumArrowLequivProdArrow J I F F).symm.toLinearMap.comp
    ((mulRow A).prod LinearMap.id)

end AmbientTuple

/-- The generating-tuple comparison for the row quotient whose relations
are homogeneous of degree one. -/
theorem linear_tuple_change {E I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (T : Matrix J I (WordAlgebra E)) (A B : Matrix I J (WordAlgebra E))
    (hT : ∀ j i w, w ∈ (T j i).coeff.support → w.toList.length = 1)
    (h : LinearMap.range (tupleMap T A) = LinearMap.range (tupleMap T B)) :
    ∃ U : Matrix I I (WordAlgebra E), IsUnit U ∧
      (tupleMap T B).comp (mulRow U) = tupleMap T A := by
  classical
  let N := Submodule.span (WordAlgebra E) (ambientRelations T)
  let f (A : Matrix I J (WordAlgebra E)) := N.mkQ.comp (ambientLift A)
  let e := ambientTupleEquiv T
  have he (A : Matrix I J (WordAlgebra E)) : e.toLinearMap.comp (f A) = tupleMap T A := by
    apply LinearMap.ext
    intro x
    exact ambientTupleEquiv_mkQ T (ambientLift A x)
  have hr : LinearMap.range (f A) = LinearMap.range (f B) := by
    apply Submodule.map_injective_of_injective e.injective
    rw [← LinearMap.range_comp, ← LinearMap.range_comp, he, he, h]
  let φ : (J ⊕ I → WordAlgebra E) →ₗ[ZMod 2] (I → ZMod 2) :=
    (LinearMap.pi fun i => LinearMap.proj (Sum.inr i)).comp rowAugmentation
  have hN (r : J ⊕ I → WordAlgebra E) (hr : r ∈ ambientRelations T) (i : J ⊕ I) :
      Homogeneous 1 (r i) := by
    obtain ⟨j, rfl⟩ := hr
    rcases i with i | i
    · intro w hw
      simp at hw
    · exact hT j i
  have hφ (A : Matrix I J (WordAlgebra E)) (x : I → WordAlgebra E)
      (y : J ⊕ I → WordAlgebra E) (hy : N.mkQ y = f A x) :
      φ y = rowAugmentation x := by
    have hy' : y - ambientLift A x ∈ N := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change N.mkQ _ = 0
      rw [map_sub, hy]
      exact sub_self _
    have hz := rowAugmentation_eq_zero_of_mem_span hN _ hy'
    rw [map_sub, sub_eq_zero] at hz
    funext i
    exact congrFun hz (Sum.inr i)
  obtain ⟨u, hu⟩ := exists_equiv_of_augmented_ranges (ambientRelations T) hN (f A) (f B)
    φ (hφ A) (hφ B) hr
  obtain ⟨U, hU, hmul⟩ := exists_unit_mulRow_eq u
  refine ⟨U, hU, ?_⟩
  rw [hmul, ← he A, ← he B, LinearMap.comp_assoc, hu]

end DartLean.R163UGP

end

@[expose] public section

/-! The positive ideal over a finite alphabet in junction coordinates. -/

namespace DartLean.R163UGP

open R163ACCP

variable {S : Finset Let163} (hS : ClosedAlphabet S)

/-- The augmentation ideal of the retained alphabet ring. -/
noncomputable def positiveIdeal : Ideal (retainedAlphabetRing hS) :=
  RingHom.ker ((eps163 : R_163 →+* ZMod 2).comp (retainedAlphabetRing hS).subtype)

lemma mem_positiveIdeal (r : retainedAlphabetRing hS) :
    r ∈ positiveIdeal hS ↔ eps163 r.val = 0 := Iff.rfl

lemma positive_toNormal (r : positiveIdeal hS) : Phi163 r.val.val ∈
    wordsSat163 (PositiveNormal S) := by
  have hpos : eps163 r.val.val = 0 := r.property
  have hn := Phi_mem_normal r.val.val
  have hS' : Phi163 r.val.val ∈ wordsSat163 (Over S) := r.val.property
  apply (Finsupp.mem_supported _ _).mpr
  intro w hw
  refine ⟨?_, (Finsupp.mem_supported _ _).mp hn hw, (Finsupp.mem_supported _ _).mp hS' hw⟩
  rintro rfl
  exact (Finsupp.mem_support_iff.mp hw) ((eps_Phi r.val.val).symm.trans hpos)

/-- The normal-form vectors of the positive ideal are exactly the vectors
supported on positive normal words over the retained alphabet. -/
noncomputable def positiveNormalEquiv :
    positiveIdeal hS ≃+ wordsSat163 (PositiveNormal S) where
  toFun r := ⟨Phi163 r.val.val, positive_toNormal hS r⟩
  invFun x := by
    have hnorm : x.val ∈ wordsSat163 Normal := wordsSat163_mono (fun _ hw => hw.2.1) x.property
    have hPhi := sec_filter_normal hnorm
    have hh : sec163 x.val ∈ retainedAlphabetRing hS := by
      change Phi163 (sec163 x.val) ∈ wordsSat163 (Over S)
      rw [hPhi]
      exact wordsSat163_mono (fun _ hw => hw.2.2) x.property
    refine ⟨⟨sec163 x.val, hh⟩, ?_⟩
    rw [mem_positiveIdeal, eps_Phi, hPhi]
    by_contra h
    exact ((Finsupp.mem_supported _ _).mp x.property (Finsupp.mem_support_iff.mpr h)).1 rfl
  left_inv r := Subtype.ext (Subtype.ext (sec163_Phi163 r.val.val))
  right_inv x := Subtype.ext (sec_filter_normal
    (wordsSat163_mono (fun _ hw => hw.2.1) x.property))
  map_add' a b := by
    apply Subtype.ext
    exact Phi_add a.val.val b.val.val

/-- The additive encoding of the positive ideal. -/
noncomputable def positiveEncode : positiveIdeal hS →+ JunctionMatrix S :=
  encodeVector.toAddMonoidHom.comp (positiveNormalEquiv hS).toAddMonoidHom

lemma positiveEncode_injective : Function.Injective (positiveEncode hS) :=
  encodeVector_injective.comp (positiveNormalEquiv hS).injective

lemma positiveEncode_paths (x : positiveIdeal hS) :
    PathMatrix source target initialCoarse finalCoarse (positiveEncode hS x) :=
  encodeVector_paths (positiveNormalEquiv hS x)

lemma positiveEncode_onto (A : JunctionMatrix S)
    (h : PathMatrix source target initialCoarse finalCoarse A) :
    ∃ x, positiveEncode hS x = A := by
  obtain ⟨x, hx⟩ := encodeVector_onto A h
  exact ⟨(positiveNormalEquiv hS).symm x, by
    change encodeVector (positiveNormalEquiv hS ((positiveNormalEquiv hS).symm x)) = A
    rwa [AddEquiv.apply_symm_apply]⟩

/-- The two-literal basis map whose nonzero values are junction variables. -/
noncomputable def junctionVariable (S : Finset Let163) :
    List Let163 → WordAlgebra (Junction S)
  | [a, b] => by
    classical
    exact if h : a ∈ S ∧ b ∈ S ∧ Allowed a b then
      MonoidAlgebra.single (FreeMonoid.of (junction ⟨a, h.1⟩ ⟨b, h.2.1⟩ h.2.2)) 1
      else 0
  | _ => 0

noncomputable def junctionForm (S : Finset Let163) : V163 →ₗ[ZMod 2] WordAlgebra (Junction S) :=
  Finsupp.linearCombination (ZMod 2) (junctionVariable S)

lemma junctionForm_basis (l : List Let163) : junctionForm S (e163 l) = junctionVariable S l := by
  simp [junctionForm]

lemma junctionVariable_pair (a b : Literal S) (h : Allowed a b) :
    junctionVariable S [a.val, b.val] =
      MonoidAlgebra.single (FreeMonoid.of (junction a b h)) 1 := by
  classical
  have hh : a.val ∈ S ∧ b.val ∈ S ∧ Allowed a b := ⟨a.property, b.property, h⟩
  simp only [junctionVariable, dite_eq_left hh]

/-- The junction matrix reduces the adjacent pair at each final/initial
label combination. The choice of representatives affects neither the
adjacent word's reduction in junction coordinates nor its endpoints. -/
noncomputable def junctionMatrix (S : Finset Let163) :
    Matrix (Final S) (Initial S) (WordAlgebra (Junction S)) :=
  Matrix.of (fun j i => junctionForm S
    (act163 (final_surjective j).choose.val [(initial_surjective i).choose.val]))

lemma pair_shape (a b : Let163) :
    act163 a [b] ∈ wordsSat163 (fun l => l.map coarseVertex = [coarseVertex a, coarseVertex b]) := by
  by_cases hk : kill163 a b
  · rw [act163_cons_of_kill _ hk]
    exact zero_mem _
  rw [act163_cons_of_not_kill _ hk]
  refine add_mem (e163_mem_wordsSat163 rfl) ?_
  unfold corr163
  split
  · exact Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl
  · exact add_mem (Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl)
      (Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl)
  · exact Submodule.sum_mem _ fun _ _ => e163_mem_wordsSat163 rfl
  · exact zero_mem _

/-- Every junction-matrix entry is homogeneous of degree one and every
variable in the entry connects the specified final and initial vertices. -/
theorem junctionMatrix_support (S : Finset Let163) :
    PathMatrix source target finalCoarse initialCoarse (junctionMatrix S) ∧
      ∀ j i w, w ∈ ((junctionMatrix S) j i).coeff.support → w.toList.length = 1 := by
  classical
  have h (j : Final S) (i : Initial S) :
      ((junctionMatrix S) j i).coeff ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {w | Connects source target (finalCoarse j) w.toList (initialCoarse i) ∧
          w.toList.length = 1} := by
    let a := (final_surjective j).choose
    let b := (initial_surjective i).choose
    have ha : final a = j := (final_surjective j).choose_spec
    have hb : initial b = i := (initial_surjective i).choose_spec
    change (junctionForm S (act163 a.val [b.val])).coeff ∈ _
    have hd := pair_shape a.val b.val
    refine wordsSat163_induction (C := fun x => (junctionForm S x).coeff ∈ _)
      (by simp) (fun x y hx hy => by simpa only [map_add, MonoidAlgebra.coeff_add] using add_mem hx hy)
      (fun c x hx => by simpa only [map_smul, MonoidAlgebra.coeff_smul] using Submodule.smul_mem _ c hx)
      ?_ hd
    intro l hl
    change l.map coarseVertex = [coarseVertex a.val, coarseVertex b.val] at hl
    rw [junctionForm_basis]
    rcases l with _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩ <;> simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_true, and_false] at hl
    have hca : coarseVertex c = coarseVertex a.val := hl.1
    have hdb : coarseVertex d = coarseVertex b.val := hl.2
    by_cases hg : c ∈ S ∧ d ∈ S ∧ Allowed c d
    · let e := junction (⟨c, hg.1⟩ : Literal S) (⟨d, hg.2.1⟩ : Literal S) hg.2.2
      rw [junctionVariable_pair (⟨c, hg.1⟩ : Literal S) (⟨d, hg.2.1⟩ : Literal S) hg.2.2]
      change Finsupp.single (FreeMonoid.of e) 1 ∈ _
      apply Finsupp.single_mem_supported
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · rw [← ha, finalCoarse_final]
        change coarse a = finalCoarse (final (⟨c, hg.1⟩ : Literal S))
        rw [finalCoarse_final]
        exact Subtype.ext hca.symm
      · rw [← hb, initialCoarse_initial]
        change initialCoarse (initial (⟨d, hg.2.1⟩ : Literal S)) = coarse b
        rw [initialCoarse_initial]
        exact Subtype.ext hdb
    · rw [junctionVariable, dite_eq_right hg, MonoidAlgebra.coeff_zero]
      exact zero_mem _
  exact ⟨fun j i w hw => ((Finsupp.mem_supported _ _).mp (h j i) hw).1,
    fun j i w hw => ((Finsupp.mem_supported _ _).mp (h j i) hw).2⟩

lemma kill_replace_initial {a b : Let163} (h : initialLabel a = initialLabel b)
    (c : Let163) : kill163 c a ↔ kill163 c b := by
  by_cases hv : coarseVertex a = .left
  · have hv' : coarseVertex b = .left := by
      rw [← initialVertex_initialLabel b, ← h, initialVertex_initialLabel, hv]
    cases a <;> cases b <;> simp [coarseVertex] at hv hv'
    rename_i a b
    cases a <;> cases b <;> simp at hv hv' <;> cases c <;> simp [kill163]
  · have hv' : coarseVertex b ≠ .left := by
      rwa [← initialVertex_initialLabel b, ← h, initialVertex_initialLabel]
    have he : a = b := by simpa [initialLabel, hv, hv'] using h
    subst b
    rfl

lemma kill_replace_final {a b : Let163} (h : finalLabel a = finalLabel b)
    (c : Let163) : kill163 a c ↔ kill163 b c := by
  by_cases hv : coarseVertex a = .right
  · have hv' : coarseVertex b = .right := by
      rw [← finalVertex_finalLabel b, ← h, finalVertex_finalLabel, hv]
    cases a <;> cases b <;> simp [coarseVertex] at hv hv'
    rename_i a b
    cases a <;> cases b <;> simp at hv hv' <;> cases c <;> simp [kill163]
  · have hv' : coarseVertex b ≠ .right := by
      rwa [← finalVertex_finalLabel b, ← h, finalVertex_finalLabel]
    have he : a = b := by simpa [finalLabel, hv, hv'] using h
    subst b
    rfl

lemma junctionMatrix_apply_pair (a b : Literal S) :
    junctionMatrix S (final a) (initial b) = junctionForm S (act163 a.val [b.val]) := by
  classical
  let c := (final_surjective (final a)).choose
  let d := (initial_surjective (initial b)).choose
  have hc : final c = final a := (final_surjective (final a)).choose_spec
  have hd : initial d = initial b := (initial_surjective (initial b)).choose_spec
  have hcv : finalLabel c.val = finalLabel a.val := congrArg Subtype.val hc
  have hdv : initialLabel d.val = initialLabel b.val := congrArg Subtype.val hd
  have hkill : kill163 c.val d.val ↔ kill163 a.val b.val :=
    (kill_replace_final hcv d.val).trans (kill_replace_initial hdv a.val)
  change junctionForm S (act163 c.val [d.val]) = _
  by_cases hk : kill163 a.val b.val
  · rw [act163_cons_of_kill _ hk, act163_cons_of_kill _ (hkill.mpr hk)]
  by_cases hl : leading a.val b.val
  · have hverts : coarseVertex a.val = .left ∧ coarseVertex b.val = .right := by
      generalize a.val = a' at hl ⊢
      generalize b.val = b' at hl ⊢
      unfold leading at hl
      split at hl <;> simp_all [coarseVertex]
    have hca : coarseVertex c.val = .left := by
      rw [← finalVertex_finalLabel c.val, hcv, finalVertex_finalLabel, hverts.1]
    have hdb : coarseVertex d.val = .right := by
      rw [← initialVertex_initialLabel d.val, hdv, initialVertex_initialLabel, hverts.2]
    have hec : c.val = a.val := by simpa [finalLabel, hca, hverts.1] using hcv
    have hed : d.val = b.val := by simpa [initialLabel, hdb, hverts.2] using hdv
    rw [hec, hed]
  · have hab : Allowed a b := ⟨hk, hl⟩
    have hcd : Allowed c d := (allowed_replace_labels hcv hdv).mpr hab
    rw [act_of_allowed [] hab, act_of_allowed [] hcd, junctionForm_basis, junctionForm_basis,
      junctionVariable_pair a b hab, junctionVariable_pair c d hcd]
    exact congrArg (fun e => MonoidAlgebra.single (FreeMonoid.of e) 1)
      (Subtype.ext (Prod.ext hc hd))

/-- The positive ideal element represented by a normal basis word. -/
noncomputable def positiveBasis (w : NormalWord S) : positiveIdeal hS :=
  (positiveNormalEquiv hS).symm (wordBasis w)

lemma positiveBasis_val (w : NormalWord S) : (positiveBasis hS w).val.val = word163 w.val :=
  sec163_e163 w.val

open Classical in
lemma positiveEncode_basis (w : NormalWord S) :
    positiveEncode hS (positiveBasis hS w) =
      Matrix.single (pathOf w).val.1.1 (pathOf w).val.1.2
        (MonoidAlgebra.single (pathOf w).val.2 1) := by
  change encodeVector (positiveNormalEquiv hS ((positiveNormalEquiv hS).symm (wordBasis w))) = _
  rw [AddEquiv.apply_symm_apply]
  exact encodeVector_wordBasis w

lemma positive_induction (P : positiveIdeal hS → Prop)
    (h₀ : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hbasis : ∀ w, P (positiveBasis hS w)) (r : positiveIdeal hS) : P r := by
  let e := positiveNormalEquiv hS
  have aux (x : V163) (hx : x ∈ wordsSat163 (PositiveNormal S)) :
      P (e.symm ⟨x, hx⟩) := by
    have aux' : ∃ hv : x ∈ wordsSat163 (PositiveNormal S), P (e.symm ⟨x, hv⟩) := by
      refine wordsSat163_induction (C := fun v => ∃ hv : v ∈ wordsSat163 (PositiveNormal S),
        P (e.symm ⟨v, hv⟩)) ?_ ?_ ?_ ?_ hx
      · refine ⟨zero_mem _, ?_⟩
        change P (e.symm 0)
        rw [map_zero]
        exact h₀
      · rintro x y ⟨hx, ihx⟩ ⟨hy, ihy⟩
        let x' : wordsSat163 (PositiveNormal S) := ⟨x, hx⟩
        let y' : wordsSat163 (PositiveNormal S) := ⟨y, hy⟩
        have hc : P (e.symm (x' + y')) := by
          rw [e.symm.map_add]
          exact hadd _ _ ihx ihy
        exact ⟨add_mem hx hy, hc⟩
      · rintro c x ⟨hx, ih⟩
        have hcases (c : ZMod 2) : c = 0 ∨ c = 1 := by decide +revert
        rcases hcases c with rfl | rfl
        · rw [zero_smul]
          refine ⟨zero_mem _, ?_⟩
          change P (e.symm 0)
          rwa [map_zero]
        · rw [one_smul]
          exact ⟨hx, ih⟩
      · intro w hw
        exact ⟨e163_mem_wordsSat163 hw, hbasis ⟨w, hw⟩⟩
    exact aux'.choose_spec
  rw [← e.symm_apply_apply r]
  exact aux (e r).val (e r).property

private lemma pair_labels (a b : Let163) :
    act163 a [b] ∈ wordsSat163 (fun l =>
      ∃ c d, l = [c, d] ∧ initialLabel c = initialLabel a ∧ finalLabel d = finalLabel b) := by
  by_cases hk : kill163 a b
  · rw [act163_cons_of_kill _ hk]
    exact zero_mem _
  rw [act163_cons_of_not_kill _ hk]
  refine add_mem (e163_mem_wordsSat163 ⟨a, b, rfl, rfl, rfl⟩) ?_
  unfold corr163
  split
  · exact Submodule.sum_mem _ fun p _ => e163_mem_wordsSat163
      ⟨LA163 p.1, LC163 p.2, rfl, by simp [initialLabel, coarseVertex], by simp [finalLabel, coarseVertex]⟩
  · exact add_mem
      (Submodule.sum_mem _ fun p _ => e163_mem_wordsSat163
        ⟨LA163 p.1, LD163 p.2, rfl, by simp [initialLabel, coarseVertex], by simp [finalLabel, coarseVertex]⟩)
      (Submodule.sum_mem _ fun p _ => e163_mem_wordsSat163
        ⟨LB163 p.1, LC163 p.2, rfl, by simp [initialLabel, coarseVertex], by simp [finalLabel, coarseVertex]⟩)
  · exact Submodule.sum_mem _ fun p _ => e163_mem_wordsSat163
      ⟨LB163 p.1, LD163 p.2, rfl, by simp [initialLabel, coarseVertex], by simp [finalLabel, coarseVertex]⟩
  · exact zero_mem _

open Classical in
private lemma encode_describes {i : Initial S} {j : Final S}
    {es : List (Junction S)} {l : List (Literal S)}
    (h : Describes i es j l) :
    ∃ w : NormalWord S, w.val = l.map Subtype.val ∧
      positiveEncode hS (positiveBasis hS w) =
        Matrix.single i j (MonoidAlgebra.single (FreeMonoid.ofList es) 1) := by
  have hOver : Over S (l.map Subtype.val) := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.property
  have hne : l.map Subtype.val ≠ [] := by
    intro hm
    apply h.nonempty_word
    cases l <;> simp_all
  let w : NormalWord S := ⟨l.map Subtype.val, hne, h.normal, hOver⟩
  have hw : attached w = l := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    exact attached_map w
  have h' : Describes i es j (attached w) := hw.symm ▸ h
  let path : PathData S := ⟨((i, j), FreeMonoid.ofList es), h.connects⟩
  have hp : pathOf w = path :=
    (existsUnique_pathData w).unique (pathOf_describes w) h'
  refine ⟨w, rfl, ?_⟩
  rw [positiveEncode_basis, hp]

/-- Normal-form multiplication on basis words reduces only the adjacent
pair at the join. -/
theorem positiveEncode_basis_mul (a b : NormalWord S) :
    positiveEncode hS (positiveBasis hS a * positiveBasis hS b) =
      positiveEncode hS (positiveBasis hS a) * junctionMatrix S *
        positiveEncode hS (positiveBasis hS b) := by
  classical
  let u := (attached a).dropLast
  let p := (attached a).getLast (attached_ne_nil a)
  have hp : attached a = u ++ [p] := (List.dropLast_append_getLast (attached_ne_nil a)).symm
  obtain ⟨q, v, hq⟩ := List.ne_nil_iff_exists_cons.mp (attached_ne_nil b)
  have ha := pathOf_describes a
  have hb := pathOf_describes b
  rw [hp] at ha
  rw [hq] at hb
  have ha' : a.val = (u.map Subtype.val) ++ [p.val] := by
    rw [← attached_map a, hp, List.map_append]
    rfl
  have hb' : b.val = q.val :: v.map Subtype.val := by
    rw [← attached_map b, hq]
    rfl
  let i := (pathOf a).val.1.1
  let j := (pathOf b).val.1.2
  let L := MonoidAlgebra.single (pathOf a).val.2 (1 : ZMod 2)
  let R := MonoidAlgebra.single (pathOf b).val.2 (1 : ZMod 2)
  let context (x : V163) := word163 (u.map Subtype.val) * sec163 x * word163 (v.map Subtype.val)
  let P (l : List Let163) := Over S l ∧ Normal l ∧
    ∃ c d, l = [c, d] ∧ initialLabel c = initialLabel p.val ∧ finalLabel d = finalLabel q.val
  have hs : act163 p.val [q.val] ∈ wordsSat163 P := by
    have hv := hS.act_mem p.property ((show Over S [q.val] from over_cons.mpr ⟨q.property, by simp [Over]⟩))
    have hn := act_mem_normal p.val (List.IsChain.singleton q.val)
    have hl := pair_labels p.val q.val
    exact (Finsupp.mem_supported _ _).mpr fun w hw =>
      ⟨(Finsupp.mem_supported _ _).mp hv hw, (Finsupp.mem_supported _ _).mp hn hw,
        (Finsupp.mem_supported _ _).mp hl hw⟩
  have aux : ∀ x ∈ wordsSat163 P, ∃ z : positiveIdeal hS, z.val.val = context x ∧
      positiveEncode hS z = Matrix.single i j (L * junctionForm S x * R) := by
    apply wordsSat163_induction
    · exact ⟨0, by simp [context], by simp⟩
    · rintro x y ⟨zx, hx, hzx⟩ ⟨zy, hy, hzy⟩
      refine ⟨zx + zy, ?_, ?_⟩
      · change zx.val.val + zy.val.val = _
        simp [context, hx, hy, mul_add, add_mul]
      · rw [map_add, hzx, hzy, map_add, mul_add, add_mul, Matrix.single_add]
    · rintro k x ⟨zx, hx, hzx⟩
      have hcases (k : ZMod 2) : k = 0 ∨ k = 1 := by decide +revert
      rcases hcases k with rfl | rfl
      · exact ⟨0, by simp [context], by simp⟩
      · simpa only [one_smul] using (show ∃ z : positiveIdeal hS, z.val.val = context x ∧
          positiveEncode hS z = Matrix.single i j (L * junctionForm S x * R) from
          ⟨zx, hx, hzx⟩)
    · rintro _ ⟨ho, hn, c, d, rfl, hc, hd⟩
      obtain ⟨hcS, hdS, _⟩ := over_cons.mp ho |>.imp_right over_cons.mp
      let c' : Literal S := ⟨c, hcS⟩
      let d' : Literal S := ⟨d, hdS⟩
      have hcd : Allowed c d := (List.isChain_cons_cons.mp hn).1
      have h1 : initial c' = initial p := Subtype.ext hc
      have h2 : final d' = final q := Subtype.ext hd
      have hdesc := (ha.change_last h1).append_junction (e := junction c' d' hcd)
        (hb.change_first h2)
      obtain ⟨w, hw, henc⟩ := encode_describes hS hdesc
      refine ⟨positiveBasis hS w, ?_, ?_⟩
      · dsimp only [context]
        rw [positiveBasis_val, hw, sec163_e163]
        simp only [List.map_append, List.map_cons, List.map_nil, word_append, word163_cons,
          word163_nil, mul_one, mul_assoc]
        rfl
      · rw [henc, junctionForm_basis, junctionVariable_pair c' d' hcd]
        congr 1
        simp only [L, R, MonoidAlgebra.single_mul_single, one_mul]
        congr 1
        exact congrArg FreeMonoid.ofList (by simp [List.append_assoc])
  obtain ⟨z, hz, he⟩ := aux _ hs
  have hprod : (positiveBasis hS a * positiveBasis hS b).val.val =
      context (act163 p.val [q.val]) := by
    change (positiveBasis hS a).val.val * (positiveBasis hS b).val.val = _
    dsimp only [context]
    rw [positiveBasis_val, positiveBasis_val, ha', hb', word_append, sec163_act]
    simp only [word163_cons, word163_nil, mul_one, mul_assoc]
  have hz' : positiveBasis hS a * positiveBasis hS b = z :=
    Subtype.ext (Subtype.ext (hprod.trans hz.symm))
  rw [hz', he, positiveEncode_basis, positiveEncode_basis, Matrix.single_mul_mul_single,
    ← ha.final_label, ← hb.head_label, junctionMatrix_apply_pair]

/-- Normal-form multiplication joins two encodings through the junction matrix. -/
theorem positiveEncode_mul (a b : positiveIdeal hS) :
    positiveEncode hS (a * b) = positiveEncode hS a * junctionMatrix S * positiveEncode hS b := by
  refine positive_induction hS (fun a =>
    positiveEncode hS (a * b) = positiveEncode hS a * junctionMatrix S * positiveEncode hS b)
    (by simp) ?_ ?_ a
  · intro x y hx hy
    simp only [add_mul, map_add, Matrix.add_mul, hx, hy]
  · intro w
    refine positive_induction hS (fun b =>
      positiveEncode hS (positiveBasis hS w * b) =
        positiveEncode hS (positiveBasis hS w) * junctionMatrix S * positiveEncode hS b)
      (by simp) ?_ (positiveEncode_basis_mul hS w) b
    intro x y hx hy
    simp only [mul_add, map_add, Matrix.mul_add, hx, hy]

open Classical in
noncomputable def positiveSandwich :
    SandwichEncoding (positiveIdeal hS) source target initialCoarse finalCoarse (junctionMatrix S) where
  encode := positiveEncode hS
  injective := positiveEncode_injective hS
  paths := positiveEncode_paths hS
  onto := positiveEncode_onto hS
  mul_encode := positiveEncode_mul hS

end DartLean.R163UGP

end
