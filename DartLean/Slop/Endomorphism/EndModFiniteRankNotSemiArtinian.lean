module

public import DartLean.Slop.Endomorphism.EndFiniteRank
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentsNotNoetherian
public import DartLean.Slop.RingProperties.P_177.Def
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Idempotents

@[expose] public section

namespace DartLean

universe u

/-! # `End_K(K^(ℕ)) ⧸ finite rank` is not semi-Artinian on either side

For a field `K` and `V = ℕ →₀ K` the quotient `Q = End_K(V) ⧸ finiteRankIdeal` (DaRT's
`RING_000058` at `K = ℚ`) is

* **simple**: a class `[f] ≠ 0` has `f` of infinite rank, so `g f h = 1`
  (`exists_mul_mul_eq_one_of_not_fg_range`);
* **not Noetherian on either side**: the projections `p n` onto the infinite, pairwise disjoint
  coordinate sets `{m | (Nat.unpair m).1 = n}` give infinitely many nonzero orthogonal idempotents.

A simple ring with a minimal left ideal is Artinian (`IsSimpleRing.tfae`), hence Noetherian; a
semi-Artinian ring has a minimal left ideal (above `⊥`).  So `Q` is semi-Artinian on neither side.

Also here: the generic corner/quotient transport of `P_177` used with this lemma
(`P_177_left_of_corner_surjective`, `P_177_right_corner`).
-/

/-- **A simple ring that is not (left) Noetherian is not (left) semi-Artinian.** -/
theorem not_P_177_left_of_isSimpleRing {R : Type u} [Ring R] [IsSimpleRing R]
    (hN : ¬ IsNoetherianRing R) : ¬ P_177.left R := by
  intro h
  obtain ⟨M, -, hM, hmin⟩ := h ⊥ bot_ne_top
  have hatom : IsAtom M := by
    refine ⟨hM, fun M' hlt => ?_⟩
    rcases hmin M' bot_le hlt.le with h1 | h1
    · exact h1
    · exact absurd h1 hlt.ne
  have hA : IsArtinianRing R := ((IsSimpleRing.tfae (R := R)).out 3 2 (a := ∃ I : Ideal R, IsAtom I)
    (b := IsArtinianRing R)).mp ⟨M, hatom⟩
  exact hN inferInstance

namespace EndModFin

variable (K : Type u) [Field K]

/-- `V = K^(ℕ)`. -/
abbrev V : Type u := ℕ →₀ K

/-- The finite-rank ideal of `End_K(V)`. -/
noncomputable abbrev I : TwoSidedIdeal (Module.End K (V K)) := finiteRankIdeal K (V K)

/-- `Q = End_K(V) ⧸ finite rank`. -/
abbrev Q : Type u := (I K).ringCon.Quotient

/-- The quotient map. -/
noncomputable def mk : Module.End K (V K) →+* Q K := (I K).ringCon.mk'

variable {K}

theorem mk_surjective : Function.Surjective (mk K) := (I K).ringCon.mk'_surjective

theorem mk_eq_zero_iff {f : Module.End K (V K)} : mk K f = 0 ↔ f ∈ I K := by
  change ((I K).ringCon.toQuotient f) = ((I K).ringCon.toQuotient 0) ↔ _
  rw [RingCon.eq, TwoSidedIdeal.rel_iff]
  exact Iff.of_eq (congrArg (· ∈ I K) (sub_zero f))

theorem mk_eq_mk_iff {f g : Module.End K (V K)} : mk K f = mk K g ↔ f - g ∈ I K := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

theorem one_not_mem : (1 : Module.End K (V K)) ∉ I K := by
  intro h1
  have hfg : (LinearMap.range (1 : Module.End K (V K))).FG := mem_finiteRankIdeal.mp h1
  rw [show (1 : Module.End K (V K)) = LinearMap.id from rfl, LinearMap.range_id] at hfg
  have : Module.Finite K (V K) := Module.finite_def.mpr hfg
  have hrank : Module.rank K (V K) < Cardinal.aleph0 := Module.rank_lt_aleph0 K _
  rw [rank_finsupp_self K ℕ] at hrank
  simp at hrank

instance : Nontrivial (Q K) :=
  ⟨⟨mk K 1, mk K 0, fun h => one_not_mem (mk_eq_zero_iff.mp (h.trans (map_zero _)))⟩⟩

instance : IsSimpleRing (Q K) := by
  have hnt : Nontrivial (TwoSidedIdeal (Q K)) := ⟨⟨⊥, ⊤, fun h => by
    have : (1 : Q K) ∈ (⊥ : TwoSidedIdeal (Q K)) := h ▸ TwoSidedIdeal.mem_top _
    exact one_ne_zero ((TwoSidedIdeal.mem_bot _).mp this)⟩⟩
  refine ⟨{ toNontrivial := hnt, eq_bot_or_eq_top := fun J => ?_ }⟩
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  refine Or.inr ?_
  obtain ⟨x, hxJ, hx0⟩ : ∃ x, x ∈ J ∧ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hJ (eq_bot_iff.mpr fun y hy => (TwoSidedIdeal.mem_bot _).mpr (hcon y hy))
  obtain ⟨f, rfl⟩ := mk_surjective x
  have hfg : ¬ (LinearMap.range f).FG := fun h =>
    hx0 (mk_eq_zero_iff.mpr (mem_finiteRankIdeal.mpr h))
  obtain ⟨g, h, hgh⟩ := exists_mul_mul_eq_one_of_not_fg_range (K := K) (V := V K) (by simp) f hfg
  have hone : (1 : Q K) ∈ J := by
    have : mk K g * mk K f * mk K h ∈ J :=
      TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hxJ)
    rwa [← map_mul, ← map_mul, hgh, map_one] at this
  exact eq_top_iff.mpr fun y _ => by simpa using TwoSidedIdeal.mul_mem_left _ y _ hone

/-! ### Infinitely many orthogonal idempotents -/

/-- The coordinates of block `n`. -/
def blk (n m : ℕ) : Prop := (Nat.unpair m).1 = n

instance (n : ℕ) : DecidablePred (blk n) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- The projection onto the coordinates of block `n`. -/
noncomputable def proj (n : ℕ) : Module.End K (V K) where
  toFun v := v.filter (blk n)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem proj_apply (n : ℕ) (v : V K) (m : ℕ) :
    proj n v m = if blk n m then v m else 0 := Finsupp.filter_apply _ _ _

theorem proj_mul (i j : ℕ) : (proj i : Module.End K (V K)) * proj j =
    if i = j then proj i else 0 := by
  refine LinearMap.ext fun v => Finsupp.ext fun m => ?_
  rw [mul_apply_eq_comp, proj_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, proj_apply]
    split_ifs <;> rfl
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : blk i m
    · have hj : ¬ blk j m := fun hj => hij (hi.symm.trans hj)
      simp [hi, hj, proj_apply]
    · simp [hi]

/-- Embed `V` into block `n`. -/
noncomputable def inj (n : ℕ) : Module.End K (V K) := Finsupp.lmapDomain K K (Nat.pair n)

/-- Read off the second coordinate. -/
noncomputable def ret : Module.End K (V K) := Finsupp.lmapDomain K K (fun m => (Nat.unpair m).2)

theorem ret_proj_inj (n : ℕ) : (ret : Module.End K (V K)) * proj n * inj n = 1 := by
  refine Finsupp.lhom_ext fun k c => ?_
  simp only [mul_apply_eq_comp, inj, ret, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    one_apply_eq_self]
  have : proj n (Finsupp.single (Nat.pair n k) c) = Finsupp.single (Nat.pair n k) c := by
    refine Finsupp.ext fun m => ?_
    rw [proj_apply]
    split_ifs with h
    · rfl
    · have hm : m ≠ Nat.pair n k := fun hm => h (by simp [blk, hm])
      simp [Ne.symm hm]
  rw [this, Finsupp.mapDomain_single, Nat.unpair_pair]

theorem proj_not_mem (n : ℕ) : (proj n : Module.End K (V K)) ∉ I K := fun h =>
  one_not_mem (K := K) (by
    rw [← ret_proj_inj n]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ h))

/-- The classes of the block projections. -/
noncomputable def qproj (n : ℕ) : Q K := mk K (proj n)

theorem qproj_orthogonal : OrthogonalIdempotents (qproj (K := K)) where
  idem n := by
    change mk K _ * mk K _ = mk K _
    rw [← map_mul, proj_mul]; simp
  ortho {i j} hij := by
    change mk K _ * mk K _ = 0
    rw [← map_mul, proj_mul]; simp [hij]

theorem qproj_ne_zero (n : ℕ) : qproj (K := K) n ≠ 0 := fun h =>
  proj_not_mem n (mk_eq_zero_iff.mp h)

/-- `Q K` is not left `P_177`. -/
theorem not_P_177_left : ¬ P_177.left (Q K) :=
  not_P_177_left_of_isSimpleRing
    (not_isNoetherianRing_of_orthogonalIdempotents qproj_orthogonal qproj_ne_zero)

/-- `Q K` is not right `P_177`. -/
theorem not_P_177_right : ¬ P_177.right (Q K) :=
  not_P_177_left_of_isSimpleRing (R := (Q K)ᵐᵒᵖ)
    (not_isNoetherianRing_op_of_orthogonalIdempotents qproj_orthogonal qproj_ne_zero)

end EndModFin

/-! ### Transport of `P_177` through corners and surjections -/

section Transport

variable {R S : Type u} [Ring R] [Ring S]

/-- The corner of `Rᵐᵒᵖ` at `op e` is the opposite of the corner of `R` at `e`. -/
def opCornerEquivSA {e : R} (he : IsIdempotentElem e) (he' : IsIdempotentElem (MulOpposite.op e)) :
    (he.Corner)ᵐᵒᵖ ≃+* he'.Corner where
  toFun x := ⟨MulOpposite.op (MulOpposite.unop x).val, (Subsemigroup.mem_corner_iff he').mpr
    ⟨by rw [← MulOpposite.op_mul, Corner.val_mul he],
      by rw [← MulOpposite.op_mul, Corner.mul_val he]⟩⟩
  invFun y := MulOpposite.op ⟨MulOpposite.unop y.val, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by simpa using congrArg MulOpposite.unop (Corner.val_mul he' y),
      by simpa using congrArg MulOpposite.unop (Corner.mul_val he' y)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := Subtype.ext (MulOpposite.op_mul (MulOpposite.unop y).val (MulOpposite.unop x).val)
  map_add' x y := Subtype.ext (MulOpposite.op_add (MulOpposite.unop x).val (MulOpposite.unop y).val)

end Transport

end DartLean
