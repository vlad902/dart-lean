module

public import DartLean.Slop.RingTheorems.T_101472.Diagonal
public import DartLean.Slop.RingTheorems.T_602
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.Radicals.LocalRingBasic
public import Mathlib.Data.Finset.Image

@[expose] public section

/-! # Subdirectly reducible compact chain rings are finitely pseudo-Frobenius

A nonzero left ideal in a subdirectly reducible left chain ring contains a nonzero
two-sided ideal. Diagonalize any finite subset of the relations of a faithful module
by the local case of Warfield's elementary divisor theorem, and use this ideal
condition to find a free coordinate. Right linear compactness glues the homomorphisms
obtained from the finite subsets of relations. No published source for this
implication is known beyond the cited decomposition ingredient.
-/

namespace DartLean

open MulOpposite

universe u

namespace CompactChainFPF

variable {R : Type u} [Ring R]

private theorem exists_ideal_below (hl : P_76.left R) (hs : ¬ P_178 R)
    (L : Ideal R) (hL : L ≠ ⊥) :
    ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ I.asIdeal ≤ L := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).mp hL
  have H : ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ x ∉ I := by
    by_contra! h
    let I := TwoSidedIdeal.span ({x} : Set R)
    have hIx : x ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton _)
    refine hs ⟨I, ?_, fun J hJ => TwoSidedIdeal.span_le.mpr ?_⟩
    · intro he
      exact hx0 (by simpa only [TwoSidedIdeal.mem_bot] using (he ▸ hIx : x ∈ (⊥ : TwoSidedIdeal R)))
    · simpa using h J hJ
  obtain ⟨I, hI, hIx⟩ := H
  exact ⟨I, hI, (hl I.asIdeal L).resolve_right (fun h => hIx (h hx))⟩

private theorem exists_common_ideal {n : ℕ} (hl : P_76.left R) (hcore : ∀ L : Ideal R, L ≠ ⊥ → ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ I.asIdeal ≤ L)
    [Nontrivial R] (a : Fin n → R) (ha : ∀ i, a i ≠ 0) :
    ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ i, I.asIdeal ≤ R ∙ a i := by
  classical
  have key (s : Finset (Fin n)) :
      ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ i ∈ s, I.asIdeal ≤ R ∙ a i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, top_ne_bot, by simp⟩
    | insert i s hi ih =>
      obtain ⟨I, hI, hIs⟩ := ih
      obtain ⟨J, hJ, hJi⟩ := hcore (R ∙ a i)
        (by simpa using ha i)
      rcases hl I.asIdeal J.asIdeal with h | h
      · refine ⟨I, hI, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h.trans hJi
        · exact hIs j hj
      · refine ⟨J, hJ, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hJi
        · exact h.trans (hIs j hj)
  obtain ⟨I, hI, hIall⟩ := key Finset.univ
  exact ⟨I, hI, fun i => hIall i (Finset.mem_univ i)⟩

private theorem exists_map_of_fg {n : ℕ} [Nontrivial R]
    (hl : P_76.left R) (hr : P_76.right R) (hcore : ∀ L : Ideal R, L ≠ ⊥ → ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ I.asIdeal ≤ L)
    (K : Submodule R (Fin n → R)) (hK : K.FG) (hfaith : FaithfulSMul R ((Fin n → R) ⧸ K)) :
    ∃ f : (Fin n → R) →ₗ[R] R, K ≤ LinearMap.ker f ∧ Function.Surjective f := by
  obtain ⟨e, a, he⟩ := diagonal hl hr n K hK
  have hz : ∃ i, a i = 0 := by
    by_contra! ha
    obtain ⟨I, hI, hIa⟩ := exists_common_ideal hl hcore a ha
    have hIN : I.asIdeal ≠ ⊥ := by
      intro h
      apply hI
      ext z
      change z ∈ I.asIdeal ↔ z ∈ (⊥ : TwoSidedIdeal R)
      rw [h]
      simp
    obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff I.asIdeal).mp hIN
    apply hr0
    apply hfaith.eq_of_smul_eq_smul
    intro x
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    rw [zero_smul, ← map_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hy : e (r • y) ∈ K.map e.toLinearMap := by
      rw [he]
      apply Submodule.mem_pi.mpr
      intro i _
      rw [e.map_smul]
      exact hIa i (I.mul_mem_right r (e y i) hr)
    obtain ⟨z, hz, hzy⟩ := hy
    exact e.injective hzy ▸ hz
  obtain ⟨i, hi⟩ := hz
  refine ⟨(LinearMap.proj i).comp e.toLinearMap, fun x hx => ?_,
    ?_⟩
  · have hm : e x ∈ K.map e.toLinearMap := Submodule.mem_map_of_mem hx
    rw [he] at hm
    simpa [LinearMap.mem_ker, hi] using Submodule.mem_pi.mp hm i (Set.mem_univ _)
  · intro r
    exact ⟨e.symm (fun _ => r), by simp⟩

private def pair {n : ℕ} (row col : Fin n → R) : R := ∑ i, row i * col i

private def colMap {n : ℕ} (col : Fin n → R) : (Fin n → R) →ₗ[R] R where
  toFun row := pair row col
  map_add' x y := by simp [pair, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [pair, smul_eq_mul, mul_assoc, Finset.mul_sum]

private def rowMap {n : ℕ} (row : Fin n → R) : (Fin n → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun col := op (pair row fun i => (col i).unop)
  map_add' x y := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    apply unop_injective
    simp [pair, smul_eq_mul, mul_assoc, Finset.sum_mul]

private theorem pair_of_linearMap {n : ℕ} (f : (Fin n → R) →ₗ[R] R) (row : Fin n → R) :
    pair row (fun i => f (Pi.single i 1)) = f row := by
  classical
  conv_rhs => rw [← Finset.univ_sum_single row, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Pi.single i (row i) = row i • Pi.single i (1 : R) by simp [← Pi.single_smul]]
  rw [map_smul, smul_eq_mul]

private theorem finite_columns {n : ℕ} [IsLocalRing R]
    (hl : P_76.left R) (hr : P_76.right R) (hcore : ∀ L : Ideal R, L ≠ ⊥ → ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ I.asIdeal ≤ L)
    (K : Submodule R (Fin n → R)) (hfaith : FaithfulSMul R ((Fin n → R) ⧸ K))
    (s : Finset K) :
    ∃ (i : Fin n) (col : Fin n → R), col i = 1 ∧ ∀ x ∈ s, pair x.val col = 0 := by
  classical
  let L := Submodule.span R (↑(s.image Subtype.val) : Set (Fin n → R))
  have hLK : L ≤ K := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have hfL : FaithfulSMul R ((Fin n → R) ⧸ L) := by
    let q := Submodule.mapQ L K LinearMap.id (by simpa using hLK)
    have hq : Function.Surjective q :=
      fun x => by
        obtain ⟨y, rfl⟩ := K.mkQ_surjective x
        exact ⟨L.mkQ y, rfl⟩
    constructor
    intro a b hab
    apply hfaith.eq_of_smul_eq_smul
    intro x
    obtain ⟨y, rfl⟩ := hq x
    simpa only [map_smul] using congrArg q (hab y)
  obtain ⟨f, hf, hfs⟩ := exists_map_of_fg hl hr hcore L ⟨_, rfl⟩ hfL
  let c (i : Fin n) := f (Pi.single i 1)
  have hu : ∃ i, IsUnit (c i) := by
    by_contra! h
    obtain ⟨y, hy⟩ := hfs 1
    have hj : pair y c ∈ Ring.jacobson R :=
      (Ring.jacobson R).sum_mem
        (fun i _ => (Ring.jacobson R).mul_mem_left _ (IsLocalRing.mem_jacobson_of_not_isUnit (h i)))
    rw [pair_of_linearMap, hy] at hj
    exact (Ring.jacobson_lt_top R).ne (Ideal.eq_top_of_isUnit_mem _ hj isUnit_one)
  obtain ⟨i, u, hui⟩ := hu
  refine ⟨i, fun j => c j * ↑u⁻¹, by change c i * ↑u⁻¹ = 1; rw [← hui, Units.mul_inv], fun x hx => ?_⟩
  have hxL : x.val ∈ L := Submodule.subset_span (Finset.mem_image_of_mem _ hx)
  have hx0 := LinearMap.mem_ker.mp (hf hxL)
  simp only [pair, ← mul_assoc, ← Finset.sum_mul]
  rw [show (∑ i, x.val i * c i) = f x.val from pair_of_linearMap f _, hx0, zero_mul]

private theorem fixed_column {n : ℕ} (K : Submodule R (Fin n → R))
    (h : ∀ s : Finset K,
      ∃ (i : Fin n) (col : Fin n → R), col i = 1 ∧ ∀ x ∈ s, pair x.val col = 0) :
    ∃ i : Fin n, ∀ s : Finset K,
      ∃ col : Fin n → R, col i = 1 ∧ ∀ x ∈ s, pair x.val col = 0 := by
  classical
  by_contra! ha
  choose s hs using ha
  obtain ⟨i, col, hi, hc⟩ := h (Finset.univ.biUnion s)
  obtain ⟨x, hx, hn⟩ := hs i col hi
  exact hn (hc x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))

private theorem compact_column {n : ℕ} (hlc : P_170.right R)
    (K : Submodule R (Fin n → R)) (i : Fin n)
    (h : ∀ s : Finset K, ∃ col : Fin n → R, col i = 1 ∧ ∀ x ∈ s, pair x.val col = 0) :
    ∃ col : Fin n → R, col i = 1 ∧ K ≤ LinearMap.ker (colMap col) := by
  classical
  have hc := ((p170_left_iff_isLinearlyCompact Rᵐᵒᵖ).mp hlc).funFin n
  let M : Option K → Submodule Rᵐᵒᵖ (Fin n → Rᵐᵒᵖ)
    | none => LinearMap.ker (LinearMap.proj i)
    | some x => LinearMap.ker (rowMap x.val)
  let ctr : Option K → Fin n → Rᵐᵒᵖ
    | none => Pi.single i (1 : Rᵐᵒᵖ)
    | some _ => 0
  have hf (s : Finset (Option K)) : ∃ y, ∀ j ∈ s, y - ctr j ∈ M j := by
    have hinj : ∀ a a' : Option K, ∀ b ∈ id a, b ∈ id a' → a = a' := by simp; grind
    obtain ⟨col, hci, hcs⟩ := h (s.filterMap id hinj)
    refine ⟨fun k => op (col k), fun j hj => ?_⟩
    cases j with
    | none => simp [M, ctr, LinearMap.mem_ker, hci]
    | some x =>
      have hx : x ∈ s.filterMap id hinj := by
        rw [Finset.mem_filterMap]
        exact ⟨some x, hj, rfl⟩
      change rowMap x.val ((fun k => op (col k)) - 0) = 0
      rw [sub_zero]
      simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, unop_op, hcs x hx, op_zero]
  obtain ⟨col, hcol⟩ := hc.system M ctr hf
  refine ⟨fun j => (col j).unop, ?_, fun x hx => ?_⟩
  · have hi := hcol none
    change col i - (Pi.single i (1 : Rᵐᵒᵖ) : Fin n → Rᵐᵒᵖ) i = 0 at hi
    simpa using congrArg unop (sub_eq_zero.mp hi)
  · have hx' := hcol (some ⟨x, hx⟩)
    change rowMap x (col - 0) = 0 at hx'
    change pair x (fun i => (col i).unop) = 0
    simpa only [sub_zero, rowMap, LinearMap.coe_mk, AddHom.coe_mk, unop_op, unop_zero]
      using congrArg unop hx'

/-- Over a two-sided chain ring with right linear compactness, it suffices for every
nonzero left ideal to contain a nonzero two-sided ideal. -/
theorem leftFPF_of_nonzero_twoSidedIdeal {R : Type u} [Ring R]
    (hl : P_76.left R) (hr : P_76.right R) (hc : P_170.right R)
    (hcore : ∀ L : Ideal R, L ≠ ⊥ → ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ I.asIdeal ≤ L) :
    P_79.left R := by
  classical
  change (∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
    ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f)
  apply P79.reduce.mpr
  intro n K hfaith
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, 0, fun x => ⟨0, Subsingleton.elim _ x⟩⟩
  let : IsLocalRing R := T_602 hr
  obtain ⟨i, hi⟩ := CompactChainFPF.fixed_column K
    (CompactChainFPF.finite_columns hl hr hcore K hfaith)
  obtain ⟨col, hcol, hk⟩ := CompactChainFPF.compact_column hc K i hi
  let f := K.liftQ (CompactChainFPF.colMap col) hk
  have hfi : f (K.mkQ (Pi.single i 1)) = 1 := by
    change CompactChainFPF.pair (Pi.single i 1) col = 1
    rw [CompactChainFPF.pair, Finset.sum_eq_single i]
    · simp [hcol]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  exact ⟨1, f.comp (LinearMap.proj 0), fun r =>
    ⟨fun _ => r • K.mkQ (Pi.single i 1), by
      change f (r • K.mkQ (Pi.single i 1)) = r
      rw [map_smul, hfi, smul_eq_mul, mul_one]⟩⟩

end CompactChainFPF

variable {R : Type u} [Ring R]

/-- Right linearly compact two-sided chain rings that are subdirectly reducible are left FPF. -/
@[dart_ring_theorem]
theorem T_101472 :
    P_76.left R ∧ P_76.right R ∧ P_170.right R ∧ ¬ P_178 R → P_79.left R :=
  fun ⟨hl, hr, hc, hs⟩ => CompactChainFPF.leftFPF_of_nonzero_twoSidedIdeal hl hr hc
    (CompactChainFPF.exists_ideal_below hl hs)

/-- The opposite-ring form of the compact chain FPF criterion. -/
theorem T_101472_right :
    P_76.right R ∧ P_76.left R ∧ P_170.left R ∧ ¬ P_178 R → P_79.right R :=
  fun ⟨hr, hl, hc, hs⟩ => T_101472 (R := Rᵐᵒᵖ)
    ⟨hr, (RingProperty.left_iff_right_op R).mp hl, (RingProperty.left_iff_right_op R).mp hc,
      fun h => hs ((P_178.symmetric_iff R).mpr h)⟩

end DartLean
