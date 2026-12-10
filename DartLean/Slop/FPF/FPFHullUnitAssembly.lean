module

public import DartLean.Slop.FPF.FPFHullMatrix
public import DartLean.Slop.Regular.BiregularPatching
public import DartLean.Slop.Matrix.CornerSimple
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import DartLean.Slop.FPF.FPFHullFiniteType
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.RingProperties.P_12.Meta
public import DartLean.Slop.RingTheorems.T_101441

@[expose] public section

/-! # Unit assembly and co-Hopfian FPF rings -/

/-! ## Unit assembly over a division corner -/

section

namespace DartLean.FPFHullInvariant

open MulOpposite _root_.Module

universe u

variable {R : Type u} [Ring R]

theorem isDivisionRing_of_simple_stronglyRegular [IsSimpleRing R] (h : P_12 R) :
    IsDivisionRing R := by
  have : IsReduced R := h.2
  refine ⟨inferInstance, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := h.1 x
  have H (a b : R) (h : a = a * b * a) : IsIdempotentElem (a * b) := by
    change a * b * (a * b) = a * b
    rw [← mul_assoc, ← h]
  have hid {e : R} (he : IsIdempotentElem e) (hne : e ≠ 0) : e = 1 := by
    have hc : e ∈ Set.center R := Semigroup.mem_center_iff.mpr
      fun t => (IsIdempotentElem.mul_comm_of_isReduced (R := R) he t).symm
    let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {r : R | r * e = r}
      (by simp) (by intro a b ha hb; change (a+b)*e=a+b; rw [add_mul, ha, hb])
      (by intro a ha; change (-a)*e= -a; rw [neg_mul, ha])
      (by intro a b hb; change a*b*e=a*b; rw [mul_assoc, hb])
      (by intro a b ha; change a*b*e=a*b; rw [mul_assoc, Semigroup.mem_center_iff.mp hc b,
        ← mul_assoc, ha])
    have heJ : e ∈ J := by simpa only [J, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using he.eq
    have hJ : J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left fun hJ =>
      hne ((TwoSidedIdeal.mem_bot R).mp (hJ ▸ heJ))
    have h1 : (1 : R) ∈ J := hJ ▸ TwoSidedIdeal.mem_top R
    simpa [J, TwoSidedIdeal.mem_mk'] using h1
  have hxyr : x * y = 1 := hid (H x y hy) fun hz => hx (by rwa [hz, zero_mul] at hy)
  have hyx : y * x = 1 := hid (by
    change y * x * (y * x) = y * x
    rw [show y * x * (y * x) = y * (x * y * x) by noncomm_ring, ← hy])
    fun hz => hx (by rwa [mul_assoc, hz, mul_zero] at hy)
  exact isUnit_iff_exists.mpr ⟨y, hxyr, hyx⟩

private theorem eq_of_mul_left_sub (he : IsIdempotentElem (e : R)) {a b : R}
    {m : ℕ} (u v : Fin m → R) (hs : ∑ i, u i * e * v i = 1)
    (h : ∀ x : Corner.sub he R, x.val * a = x.val * b) : a = b := by
  have h' (i : Fin m) : e * v i * a = e * v i * b :=
    h ⟨e * v i, by change e * (e * v i) = e * v i; rw [← mul_assoc, he.eq]⟩
  calc
    a = ∑ i, u i * (e * v i * a) := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hs, one_mul]
    _ = ∑ i, u i * (e * v i * b) := by simp_rw [h']
    _ = b := by simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hs, one_mul]

theorem idemOp {e : R} (he : IsIdempotentElem e) : IsIdempotentElem (op e) :=
  unop_injective he.eq

-- The pairing between the row and column modules of an idempotent.
private def rowPair {e : R} (he : IsIdempotentElem e)
    (y : Corner.sub (idemOp he) Rᵐᵒᵖ) :
    Corner.sub he R →ₗ[he.Corner] he.Corner where
  toFun x := Corner.embed he (x.val * y.val.unop)
  map_add' x z := by
    change Corner.embed he ((x.val + z.val) * y.val.unop) = _
    rw [add_mul, Corner.embed_add]
  map_smul' c x := by
    apply Subtype.ext
    have hc := Corner.e_mul_coe he c
    have hx : e * x.val = x.val := x.property
    have hy : y.val.unop * e = y.val.unop := congrArg unop y.property
    change e * (c.val * x.val * y.val.unop) * e = c.val * (e * (x.val * y.val.unop) * e)
    simp only [← mul_assoc, hc, hx]

private def row {e : R} (he : IsIdempotentElem e) (b : R) : Corner.sub he R :=
  ⟨e * b, by change e * (e * b) = e * b; rw [← mul_assoc, he.eq]⟩

private theorem sum_rows {e : R} (he : IsIdempotentElem e)
    {α : Type*} [Fintype α] (a b : α → R) (hs : ∑ i, a i * e * b i = 1)
    (x : Corner.sub he R) :
    ∑ i, Corner.embed he (x.val * a i) • row he (b i) = x := by
  apply Subtype.ext
  have hx : e * x.val = x.val := x.property
  change (Corner.sub he R).subtype (∑ i, Corner.embed he (x.val * a i) • row he (b i)) = x.val
  rw [map_sum]
  calc
    (∑ i, (Corner.sub he R).subtype (Corner.embed he (x.val * a i) • row he (b i))) =
        ∑ i, x.val * (a i * e * b i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change e * (x.val * a i) * e * (e * b i) = _
      rw [← mul_assoc e x.val, hx, show x.val * a i * e * (e * b i) =
        x.val * (a i * (e * e) * b i) by noncomm_ring, he.eq]
    _ = x.val := by rw [← Finset.mul_sum, hs, mul_one]

private theorem span_rows {e : R} (he : IsIdempotentElem e)
    {α : Type*} [Fintype α] (a b : α → R) (hs : ∑ i, a i * e * b i = 1) :
    Submodule.span he.Corner (Set.range fun i => row he (b i)) = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← sum_rows he a b hs x]
  exact sum_mem fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

private theorem rowPair_val {e : R} (he : IsIdempotentElem e)
    (x : Corner.sub he R) (y : Corner.sub (idemOp he) Rᵐᵒᵖ) :
    (rowPair he y x).val = x.val * y.val.unop := by
  have hx : e * x.val = x.val := x.property
  have hy : y.val.unop * e = y.val.unop := congrArg unop y.property
  change e * (x.val * y.val.unop) * e = _
  rw [← mul_assoc e, hx, mul_assoc, hy]

private def colPair {e : R} (he : IsIdempotentElem e) (x : Corner.sub he R) :
    Corner.sub (idemOp he) Rᵐᵒᵖ →ₗ[(idemOp he).Corner] (idemOp he).Corner where
  toFun y := Corner.embed (idemOp he) (op (x.val * y.val.unop))
  map_add' y z := by
    change Corner.embed (idemOp he) (op (x.val * (y.val.unop + z.val.unop))) = _
    rw [mul_add, op_add, Corner.embed_add]
  map_smul' c y := by
    apply Subtype.ext
    apply unop_injective
    have hx : e * x.val = x.val := x.property
    have hy : y.val.unop * e = y.val.unop := congrArg unop y.property
    have hc : c.val.unop * e = c.val.unop := congrArg unop (Corner.e_mul_coe (idemOp he) c)
    simp only [Corner.sub_smul_val, smul_eq_mul, Corner.coe_embed, Corner.coe_mul,
      unop_mul, unop_op, RingHom.id_apply]
    calc
      _ = (e * x.val) * y.val.unop * (c.val.unop * e) := by noncomm_ring
      _ = x.val * y.val.unop * c.val.unop := by rw [hx, hc]
      _ = _ := by
        have hxy : e * (x.val * y.val.unop * e) = x.val * y.val.unop := by
          rw [mul_assoc x.val, hy, ← mul_assoc e, hx]
        rw [hxy]

private theorem colPair_val {e : R} (he : IsIdempotentElem e)
    (x : Corner.sub he R) (y : Corner.sub (idemOp he) Rᵐᵒᵖ) :
    (colPair he x y).val.unop = x.val * y.val.unop := by
  have hx : e * x.val = x.val := x.property
  have hy : y.val.unop * e = y.val.unop := congrArg unop y.property
  change (Corner.embed (idemOp he) (op (x.val * y.val.unop))).val.unop = _
  simp only [Corner.coe_embed, unop_mul, unop_op]
  rw [mul_assoc x.val, hy, ← mul_assoc e, hx]

private theorem eq_zero_of_all_pair_right {e : R} (he : IsIdempotentElem e)
    {m : ℕ} (a b : Fin m → R) (hs : ∑ i, a i * e * b i = 1)
    {x : Corner.sub he R} (h : ∀ y : Corner.sub (idemOp he) Rᵐᵒᵖ, x.val * y.val.unop = 0) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  rw [← mul_one x.val, ← hs, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : x.val * (a i * e) = 0 := h (row (idemOp he) (op (a i)))
  rw [← mul_assoc x.val (a i * e) (b i), hz, zero_mul]

private theorem eq_zero_of_all_pair_left {e : R} (he : IsIdempotentElem e)
    {m : ℕ} (a b : Fin m → R) (hs : ∑ i, a i * e * b i = 1)
    {y : Corner.sub (idemOp he) Rᵐᵒᵖ} (h : ∀ x : Corner.sub he R, x.val * y.val.unop = 0) : y = 0 := by
  apply Subtype.ext
  apply unop_injective
  change y.val.unop = 0
  rw [← one_mul y.val.unop, ← hs, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : e * b i * y.val.unop = 0 := h (row he (b i))
  rw [mul_assoc (a i), mul_assoc, hz, mul_zero]

private theorem injective_rowPair_basis {e : R} (he : IsIdempotentElem e)
    {m : ℕ} (a b : Fin m → R) (hs : ∑ i, a i * e * b i = 1)
    {κ : Type*} (B : Basis κ (idemOp he).Corner (Corner.sub (idemOp he) Rᵐᵒᵖ)) :
    Function.Injective (LinearMap.pi fun i => rowPair he (B i)) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
  have hzero : colPair he x = 0 := by
    apply B.ext
    intro i
    have hxi : rowPair he (B i) x = 0 := congrFun hx i
    apply Subtype.ext
    apply unop_injective
    rw [colPair_val, ← rowPair_val he, hxi]
    rfl
  exact eq_zero_of_all_pair_right he a b hs fun y => by
    rw [← colPair_val he, hzero]
    rfl

private theorem injective_colPair_basis {e : R} (he : IsIdempotentElem e)
    {m : ℕ} (a b : Fin m → R) (hs : ∑ i, a i * e * b i = 1)
    {κ : Type*} (B : Basis κ he.Corner (Corner.sub he R)) :
    Function.Injective (LinearMap.pi fun i => colPair he (B i)) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun y hy => ?_)
  have hzero : rowPair he y = 0 := by
    apply B.ext
    intro i
    have hyi : colPair he (B i) y = 0 := congrFun hy i
    apply Subtype.ext
    rw [rowPair_val, ← colPair_val he, hyi]
    rfl
  exact eq_zero_of_all_pair_left he a b hs fun x => by
    rw [← rowPair_val he, hzero]
    rfl

private theorem exists_basis_from_finite_span {D V α : Type*} [DivisionRing D]
    [AddCommGroup V] [Module D V] [Finite α] (v : α → V)
    (h : Submodule.span D (Set.range v) = ⊤) :
    ∃ (k : ℕ) (B : Basis (Fin k) D V) (s : Fin k → α), ∀ i, B i = v (s i) := by
  classical
  have hspan : ⊤ ≤ Submodule.span D (Set.range v) := h ▸ le_rfl
  let ι := (linearIndepOn_empty D id).extend (Set.empty_subset (Set.range v))
  let B : Basis ι D V := Basis.ofSpan hspan
  have : Module.Finite D V := ⟨Submodule.fg_def.mpr ⟨Set.range v, Set.finite_range _, h⟩⟩
  have : Finite ι := B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 D V)
  let : Fintype ι := Fintype.ofFinite ι
  let eqv := Fintype.equivFin ι
  choose s hs using fun i : ι => Basis.ofSpan_subset hspan (Set.mem_range_self i)
  refine ⟨_, B.reindex eqv, fun i => s (eqv.symm i), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact (hs (eqv.symm i)).symm

private theorem isUnit_of_injective_rmul {e : R} (he : IsIdempotentElem e)
    (hD : IsDivisionRing he.Corner) [Module.Finite he.Corner (Corner.sub he R)]
    {m : ℕ} (a b : Fin m → R) (hs : ∑ i, a i * e * b i = 1)
    {r : R} (hr : Function.Injective (Corner.rmul he r)) : IsUnit r := by
  let := hD.toDivisionRing
  let F := LinearEquiv.ofBijective (Corner.rmul he r)
    ⟨hr, LinearMap.injective_iff_surjective.mp hr⟩
  let s : R := ∑ i, a i * (F.symm (row he (b i))).val
  have hF (x : Corner.sub he R) : x.val * s = (F.symm x).val := by
    have hx : e * x.val = x.val := x.property
    have H (i : Fin m) : x.val * (a i * (F.symm (row he (b i))).val) =
        (Corner.embed he (x.val * a i) • F.symm (row he (b i))).val := by
      have hy : e * (F.symm (row he (b i))).val = (F.symm (row he (b i))).val :=
        (F.symm (row he (b i))).property
      change _ = e * (x.val * a i) * e * (F.symm (row he (b i))).val
      rw [← mul_assoc e x.val, hx, mul_assoc (x.val * a i), hy, mul_assoc x.val]
    calc
      x.val * s = (F.symm (∑ i, Corner.embed he (x.val * a i) • row he (b i))).val := by
        rw [Finset.mul_sum, map_sum]
        change _ = (Corner.sub he R).subtype
          (∑ i, F.symm (Corner.embed he (x.val * a i) • row he (b i)))
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [H, map_smul]; rfl
      _ = (F.symm x).val := by rw [sum_rows he a b hs x]
  have hforward (x : Corner.sub he R) : (F x).val = x.val * r := rfl
  refine isUnit_iff_exists.mpr ⟨s, eq_of_mul_left_sub he a b hs ?_, eq_of_mul_left_sub he a b hs ?_⟩
  · intro x
    rw [← mul_assoc, ← hforward, hF, F.symm_apply_apply, mul_one]
  · intro x
    rw [← mul_assoc, hF, ← hforward, F.apply_symm_apply, mul_one]

/-- From a fixed decomposition through a division corner, select finitely many
products that form a unit. The possible right factors depend only on the fixed decomposition. -/
theorem exists_sum_unit_of_basis {e : R} (he : IsIdempotentElem e)
    (hD : IsDivisionRing he.Corner) (hDop : IsDivisionRing (idemOp he).Corner)
    {m n : ℕ} (a b : Fin m → R) (d w : Fin n → R)
    (hs : ∑ i, a i * e * b i = 1) (ht : ∑ i, d i * w i = 1) :
    ∃ (k : ℕ) (idx : Fin k → Fin n × Fin m × Fin m),
      IsUnit (∑ i, d (idx i).1 * (a (idx i).2.1 * e * b (idx i).2.2)) := by
  classical
  let := hD.toDivisionRing
  let := hDop.toDivisionRing
  have hspan := span_rows he a b hs
  obtain ⟨k, X, xidx, hX⟩ := exists_basis_from_finite_span _ hspan
  let ac : Fin n × Fin m → Rᵐᵒᵖ := fun ij => op (b ij.2 * w ij.1)
  let bc : Fin n × Fin m → Rᵐᵒᵖ := fun ij => op (d ij.1 * a ij.2)
  have hc : ∑ i, ac i * op e * bc i = 1 := by
    apply unop_injective
    change (opAddEquiv : R ≃+ Rᵐᵒᵖ).symm (∑ i, ac i * op e * bc i) = 1
    rw [map_sum, Fintype.sum_prod_type]
    change ∑ i, ∑ j, (d i * a j) * (e * (b j * w i)) = 1
    calc
      _ = ∑ i, d i * (∑ j, a j * e * b j) * w i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by noncomm_ring
      _ = 1 := by simpa [hs] using ht
  obtain ⟨l, Y, yidx, hY⟩ := exists_basis_from_finite_span _ (span_rows (idemOp he) ac bc hc)
  have hkl : k ≤ l := by
    have h := LinearMap.finrank_le_finrank_of_injective (injective_rowPair_basis he a b hs Y)
    simpa [Module.finrank_eq_card_basis X] using h
  have hlk : l ≤ k := by
    have h := LinearMap.finrank_le_finrank_of_injective (injective_colPair_basis he a b hs X)
    simpa [Module.finrank_eq_card_basis Y] using h
  have heq : l = k := le_antisymm hlk hkl
  subst l
  let idx : Fin k → Fin n × Fin m × Fin m := fun i =>
    ((yidx i).1, (yidx i).2, xidx i)
  let r := ∑ i, d (idx i).1 * (a (idx i).2.1 * e * b (idx i).2.2)
  have : Module.Finite he.Corner (Corner.sub he R) := Module.Finite.of_basis X
  refine ⟨k, idx, isUnit_of_injective_rmul he hD a b hs (r := r) ?_⟩
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
  have hsum : ∑ i, rowPair he (Y i) x • X i = 0 := by
    apply Subtype.ext
    have hxr := congrArg Subtype.val hx
    change x.val * r = 0 at hxr
    rw [Finset.mul_sum] at hxr
    change (Corner.sub he R).subtype (∑ i, rowPair he (Y i) x • X i) = 0
    rw [map_sum, ← hxr]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (rowPair he (Y i) x).val * (X i).val = _
    rw [rowPair_val, hY, hX]
    change x.val * (d (yidx i).1 * a (yidx i).2 * e) * (e * b (xidx i)) = _
    change _ = x.val * (d (yidx i).1 * (a (yidx i).2 * e * b (xidx i)))
    rw [show x.val * (d (yidx i).1 * a (yidx i).2 * e) * (e * b (xidx i)) =
      x.val * (d (yidx i).1 * (a (yidx i).2 * (e * e) * b (xidx i))) by noncomm_ring, he.eq]
  have hp := (Fintype.linearIndependent_iff.mp X.linearIndependent) _ hsum
  exact (injective_rowPair_basis he a b hs Y) (funext fun i => by simpa using hp i)

end DartLean.FPFHullInvariant

end

/-! ## The trace assembly criterion for co-Hopfian FPF rings -/

section

namespace DartLean.FPFHullTrace

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

include hι

/-- If a unit of the hull endomorphism ring sends both the regular module and a vector
into the regular module, co-Hopficity puts that vector in the regular module. -/
theorem mem_range_of_isUnit_of_preserves (h83 : P_83.left R) {F : A} (hF : IsUnit F)
    (hFr : F (ι 1) ∈ LinearMap.range ι) {x : E} (hx : F x ∈ LinearMap.range ι) :
    x ∈ LinearMap.range ι := by
  have hFinj : Function.Injective F := ((Module.End.isUnit_iff F).mp hF).1
  obtain ⟨a, ha⟩ := hFr
  have hmul (r : R) : F (ι r) = ι (r * a) := by
    conv_lhs => rw [show r = r • (1 : R) by simp]
    rw [map_smul, map_smul, ← ha, ← map_smul, smul_eq_mul]
  have ha0 (r : R) (hr : r * a = 0) : r = 0 := by
    apply hι.injective_map
    apply hFinj
    rw [hmul, hr, map_zero ι, map_zero F]
  obtain ⟨a', rfl⟩ := h83 a ha0
  obtain ⟨y, hy⟩ := hx
  refine ⟨y * ↑a'⁻¹, hFinj ?_⟩
  rw [← hy, hmul, mul_assoc, Units.inv_mul, mul_one]

/-- A fixed finite family in the hull quotient suffices for the trace assembly argument
if right products by that family allow the coefficients of any trace to yield a unit.
Left coefficients come from the multiplier image. -/
theorem injective_of_trace_assembly (h79 : P_79.left R) (h83 : P_83.left R)
    {k : ℕ} (H : Fin k → Q)
    (hassemble : ∀ {n : ℕ} (d : Fin n → Q), (∃ b : Fin n → Q, ∑ i, d i * b i = 1) →
      ∃ (m : ℕ) (i : Fin m → Fin n) (j : Fin m → Option (Fin k)) (a : Fin m → Rᵐᵒᵖ),
        IsUnit (∑ l, multiplierClass hι (a l) * d (i l) * (j l).elim 1 H)) :
    Module.Injective R R := by
  classical
  have hsurj : Function.Surjective ι := by
    intro x
    choose L hL using fun j => Ideal.Quotient.mk_surjective (H j)
    let L' (j : Option (Fin k)) : A := j.elim 1 L
    have hπL (j : Option (Fin k)) : π (L' j) = j.elim 1 H := by
      cases j with
      | none => exact map_one π
      | some j => exact hL j
    let N := Submodule.span R (Set.range (fun j => L' j (ι 1)) ∪
      Set.range (fun j => L' j x))
    have hN₁ (j : Option (Fin k)) : L' j (ι 1) ∈ N :=
      Submodule.subset_span (Or.inl ⟨j, rfl⟩)
    have hNx (j : Option (Fin k)) : L' j x ∈ N :=
      Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    have hN : LinearMap.range ι ≤ N := by
      rintro _ ⟨r, rfl⟩
      simpa [L', ← map_smul, smul_eq_mul] using N.smul_mem r (hN₁ none)
    let : Module.Finite R N := Module.Finite.of_fg (Submodule.fg_span
      ((Set.finite_range _).union (Set.finite_range _)))
    obtain ⟨n, g, v, hg, hv⟩ := exists_trace hι h79 N hN
    choose B hB using fun i => hι.injective_module.out ι hι.injective_map
      (LinearMap.toSpanSingleton R E (v i : E))
    have hgen : ∃ b : Fin n → Q, ∑ i, π (g i) * b i = 1 := by
      refine ⟨fun i => π (B i), ?_⟩
      simp_rw [← map_mul, ← map_sum]
      rw [← map_one π]
      apply eq_class_of_agree hι
      intro r
      change (∑ i, g i * B i) (ι r) = ι r
      have hr : ι r = r • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      have hB₁ (i : Fin n) : B i (ι 1) = v i := by
        simpa [LinearMap.toSpanSingleton_apply] using hB i 1
      rw [hr, map_smul]
      congr 1
      rw [LinearMap.sum_apply]
      simp_rw [mul_apply_eq_comp, hB₁]
      exact hv
    obtain ⟨m, i, j, a, hu⟩ := hassemble _ hgen
    let F : A := ∑ l, multiplier hι (a l) * g (i l) * L' (j l)
    have hπF : IsUnit (π F) := by
      change IsUnit (π (∑ l, multiplier hι (a l) * g (i l) * L' (j l)))
      simp only [map_sum, map_mul, hπL]
      exact hu
    have hF : IsUnit F :=
      (isUnit_iff_isUnit_map_of_ker_le_jacobson π Ideal.Quotient.mk_surjective
        (fun y hy => by
          rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hy)).mpr hπF
    have hFy (y : E) (hy : ∀ l, L' l y ∈ N) : F y ∈ LinearMap.range ι := by
      change (∑ l, multiplier hι (a l) * g (i l) * L' (j l)) y ∈ LinearMap.range ι
      rw [LinearMap.sum_apply]
      apply Submodule.sum_mem
      intro l _
      have hly := hg (i l) _ (hy (j l))
      obtain ⟨r, hr⟩ := hly
      change multiplier hι (a l) (g (i l) (L' (j l) y)) ∈ LinearMap.range ι
      rw [← hr, multiplier_apply]
      exact LinearMap.mem_range_self ι _
    exact mem_range_of_isUnit_of_preserves hι h83 hF (hFy _ hN₁) (hFy _ hNx)
  exact injective_of_linearEquiv (LinearEquiv.ofBijective ι ⟨hι.injective_map, hsurj⟩).symm
    hι.injective_module

end DartLean.FPFHullTrace

end

/-! ## Global unit assembly from the simple quotient basis argument -/

section

namespace DartLean.FPFHullTrace

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem isSimpleRing_quotient (I : TwoSidedIdeal R) (hI : IsCoatom I) :
    IsSimpleRing I.ringCon.Quotient := by
  let π := I.ringCon.mk'
  have hker (x : R) : π x = 0 ↔ x ∈ I :=
    (RingCon.eq I.ringCon).trans (I.mem_iff x).symm
  have : Nontrivial I.ringCon.Quotient := nontrivial_iff.mpr ⟨1, 0, fun h =>
    hI.1 ((TwoSidedIdeal.one_mem_iff _).mp ((hker 1).mp h))⟩
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro J
  let K := J.comap π
  have hIK : I ≤ K := fun x hx => by
    change π x ∈ J
    rw [(hker _).mpr hx]
    exact J.zero_mem
  rcases eq_or_lt_of_le hIK with h | h
  · left
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
    exact (TwoSidedIdeal.mem_bot _).mpr ((hker _).mpr (h.symm ▸ (show y ∈ K from hx)))
  · right
    apply TwoSidedIdeal.eq_top J
    have H : (1 : R) ∈ K := (hI.2 K h) ▸ TwoSidedIdeal.mem_top R
    change π 1 ∈ J at H
    simpa only [map_one] using H

private theorem p12_of_surjective {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_12 R) : P_12 S := by
  refine ⟨?_, isReduced_of_exists_mul_self_mul ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, hy⟩ := h.1 x
    exact ⟨f y, by simpa only [map_mul] using congrArg f hy⟩
  · intro x
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, hy⟩ := exists_mul_self_mul_of_P_12 h x
    exact ⟨f y, by simpa only [map_mul] using congrArg f hy⟩

private theorem op_division_corner {e : R} (he : IsIdempotentElem e)
    (hD : IsDivisionRing he.Corner) : IsDivisionRing (FPFHullInvariant.idemOp he).Corner := by
  let := hD.toDivisionRing
  let f := opCornerEquiv' he (FPFHullInvariant.idemOp he)
  refine ⟨⟨⟨f 1, f 0, fun h => one_ne_zero (f.injective h)⟩⟩, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hy : y ≠ 0 := fun h => hx (by rw [h, map_zero])
  exact (isUnit_iff_ne_zero.mpr hy).map f

/-- Patch the basis argument from the simple quotients of a biregular ring. The finite
test family depends only on the expression for 1 through the full abelian idempotent.
For a new trace, the coefficients used to patch local units lie in the prescribed subring. -/
theorem exists_trace_assembly_of_support
    (hsupport : ∀ x : R, ∃ c : R, IsIdempotentElem c ∧ c ∈ Set.center R ∧
      c * x = x ∧ c ∈ TwoSidedIdeal.span {x})
    (S : Subring R) (hS : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c ∈ S)
    {e : R} (he : IsIdempotentElem e) (hD : P_12 he.Corner)
    {m : ℕ} (a b : Fin m → R) (hs : ∑ i, a i * e * b i = 1) :
    ∃ (k : ℕ) (H : Fin k → R),
      ∀ {n : ℕ} (d : Fin n → R), (∃ w : Fin n → R, ∑ i, d i * w i = 1) →
        ∃ (t : ℕ) (i : Fin t → Fin n) (j : Fin t → Fin k) (c : Fin t → S),
          IsUnit (∑ l, (c l : R) * d (i l) * H (j l)) := by
  classical
  let Z := Fin m × Fin m
  let z := Fintype.equivFin Z
  let H (j : Fin (Fintype.card Z)) := a (z.symm j).1 * e * b (z.symm j).2
  refine ⟨Fintype.card Z, H, ?_⟩
  intro n d ⟨w, ht⟩
  let eligible (x : R) := ∃ (t : ℕ) (i : Fin t → Fin n) (j : Fin t → Fin (Fintype.card Z))
    (c : Fin t → S), x = ∑ l, (c l : R) * d (i l) * H (j l)
  have hzero : eligible 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
  have hadd {x y : R} (hx : eligible x) (hy : eligible y) : eligible (x + y) := by
    obtain ⟨t, i, j, c, rfl⟩ := hx
    obtain ⟨t', i', j', c', rfl⟩ := hy
    refine ⟨t + t', Fin.append i i', Fin.append j j', Fin.append c c', ?_⟩
    simp [Fin.sum_univ_add]
  have hcut {c x : R} (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R) (hx : eligible x) :
      eligible (c * x) := by
    obtain ⟨t, i, j, a, rfl⟩ := hx
    refine ⟨t, i, j, fun l => (⟨c, hS c hc hcc⟩ : S) * a l, ?_⟩
    simp only [Finset.mul_sum, Subring.coe_mul, mul_assoc]
  have hlocal (I : TwoSidedIdeal R) (hI : IsCoatom I) :
      ∃ x y : R, eligible x ∧ x * y - 1 ∈ I ∧ y * x - 1 ∈ I := by
    let T := I.ringCon.Quotient
    let π : R →+* T := I.ringCon.mk'
    have hπ := I.ringCon.mk'_surjective
    let : IsSimpleRing T := isSimpleRing_quotient I hI
    let ε := π e
    have hε : IsIdempotentElem ε := he.map π
    have hs' : ∑ i, π (a i) * ε * π (b i) = 1 := by
      simp only [ε, ← map_mul, ← map_sum, hs, map_one]
    have ht' : ∑ i, π (d i) * π (w i) = 1 := by
      simp only [← map_mul, ← map_sum, ht, map_one]
    have hε0 : ε ≠ 0 := fun h =>
      zero_ne_one (by simpa only [h, mul_zero, zero_mul, Finset.sum_const_zero] using hs')
    let : IsSimpleRing hε.Corner := Corner.isSimpleRing hε hε0
    have hεD : P_12 hε.Corner := p12_of_surjective
      (PIFPFNoetherian.cornerMap π he) (PIFPFNoetherian.cornerMap_surjective π hπ he) hD
    have hdiv := FPFHullInvariant.isDivisionRing_of_simple_stronglyRegular hεD
    obtain ⟨t, f, hu⟩ := FPFHullInvariant.exists_sum_unit_of_basis hε hdiv
      (op_division_corner hε hdiv)
      (π ∘ a) (π ∘ b) (π ∘ d) (π ∘ w) hs' ht'
    let x := ∑ l, d (f l).1 * H (z (f l).2)
    have hx : eligible x := ⟨t, fun l => (f l).1, fun l => z (f l).2, fun _ => 1,
      by simp only [Subring.coe_one, one_mul, x]⟩
    have hπx : IsUnit (π x) := by
      change IsUnit (π (∑ l, d (f l).1 * H (z (f l).2)))
      simpa only [map_sum, map_mul, H, Equiv.symm_apply_apply, Function.comp_apply] using hu
    obtain ⟨u, hu⟩ := hπx
    obtain ⟨y, hy⟩ := hπ ↑u⁻¹
    change π y = ↑u⁻¹ at hy
    have hker (q : R) (hq : π q = 0) : q ∈ I :=
      (I.mem_iff q).mpr ((RingCon.eq I.ringCon).mp hq)
    refine ⟨x, y, hx, hker _ ?_, hker _ ?_⟩
    · simp [map_sub, map_mul, hy, ← hu]
    · simp [map_sub, map_mul, hy, ← hu]
  obtain ⟨x, ⟨t, i, j, c, rfl⟩, hx⟩ :=
    exists_unit_of_biregular_quotient_units hsupport eligible hzero hadd hcut hlocal
  exact ⟨t, i, j, c, hx⟩

end DartLean.FPFHullTrace

end
