module

public import DartLean.Slop.Endomorphism.EndFiniteRank
public import DartLean.Slop.Rings.R_15.Def
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

/-! # `RING_000058` — "Simple, non-Artinian, von Neumann regular ring"

DART: *let `T = R_15` be the ring of linear transformations of a countable-dimensional vector space
over `ℚ`.  This is known to have exactly one nontrivial ideal `S`.  The required ring is `R = T/S`.*

`T = R_15 = Module.End ℚ (ℕ →₀ ℚ)`, and its unique nontrivial two-sided ideal is the ideal of
**finite-rank** endomorphisms (Jacobson, *Structure of Rings*, Ch. IV; Lam, *A First Course in
Noncommutative Rings*, Ex. 3.16: for `V` of dimension `ℵ₀` over a division ring the two-sided
ideals of `End(V)` are exactly `0`, the finite-rank endomorphisms, and `End(V)` itself).  That
ideal is `R_58S` below, built from the general `finiteRankIdeal` of `DartLean/Slop/EndFiniteRank`;
`R_58S ≠ ⊥` and `R_58S ≠ ⊤` are proved here, so it *is* a nontrivial ideal.  DART's uniqueness
claim is not proved in full, but the half that matters — no two-sided ideal of `T` sits strictly
between `S` and `T` — is: see `R_58_isSimpleRing` below.

The quotient is taken as the quotient of `R_15` by the ring congruence attached to the two-sided
ideal, `RingCon.Quotient`, since Mathlib's `Ideal.Quotient` only produces a ring for *commutative*
base rings. -/

/-- `S`: the two-sided ideal of finite-rank endomorphisms of `ℕ →₀ ℚ`, i.e. the unique nontrivial
two-sided ideal of `T = R_15`. -/
noncomputable def R_58S : TwoSidedIdeal R_15 := finiteRankIdeal ℚ (ℕ →₀ ℚ)

theorem mem_R_58S {f : R_15} :
    f ∈ R_58S ↔ (LinearMap.range (f : Module.End ℚ (ℕ →₀ ℚ))).FG :=
  mem_finiteRankIdeal

/-- `S ≠ ⊤`: the identity has infinite rank, because `ℕ →₀ ℚ` is not a finitely generated
`ℚ`-module. -/
theorem R_58S_ne_top : R_58S ≠ ⊤ := by
  intro htop
  have h1 : (1 : R_15) ∈ R_58S := htop ▸ TwoSidedIdeal.mem_top _
  have hfg : (LinearMap.range (1 : Module.End ℚ (ℕ →₀ ℚ))).FG := mem_R_58S.mp h1
  rw [show (1 : Module.End ℚ (ℕ →₀ ℚ)) = LinearMap.id from rfl, LinearMap.range_id] at hfg
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.finite_def.mpr hfg
  have hrank : Module.rank ℚ (ℕ →₀ ℚ) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℚ _
  rw [rank_finsupp_self ℚ ℕ] at hrank
  simp at hrank

/-- `S ≠ ⊥`: the rank-one endomorphism `x ↦ x 0 • e₀` is a nonzero element of finite rank. -/
theorem R_58S_ne_bot : R_58S ≠ ⊥ := by
  set f : Module.End ℚ (ℕ →₀ ℚ) :=
    (Finsupp.lsingle (0 : ℕ)) ∘ₗ (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) (0 : ℕ)) with hf
  have hmem : f ∈ R_58S := by
    refine mem_R_58S.mpr (Submodule.FG.of_le (Submodule.fg_span_singleton
      (Finsupp.single (0 : ℕ) (1 : ℚ))) ?_)
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨x 0, ?_⟩
    simp [hf, Finsupp.smul_single]
  intro hbot
  have hf0 : f = 0 := (TwoSidedIdeal.mem_bot _).mp (hbot ▸ hmem)
  have := congrArg (fun g : Module.End ℚ (ℕ →₀ ℚ) => g (Finsupp.single (0 : ℕ) (1 : ℚ))) hf0
  simp [hf] at this

/-- `RING_000058`: `R = T/S`, the quotient of the full linear ring of a countable-dimensional
`ℚ`-vector space by its ideal of finite-rank endomorphisms. -/
@[implicit_reducible]
noncomputable def R_58 := R_58S.ringCon.Quotient

noncomputable instance : Ring R_58 := inferInstanceAs (Ring R_58S.ringCon.Quotient)

/-- The quotient map `T → T/S`. -/
noncomputable def R_58.mk : R_15 →+* R_58 := R_58S.ringCon.mk'

theorem R_58.mk_surjective : Function.Surjective R_58.mk := R_58S.ringCon.mk'_surjective

theorem R_58.mk_eq_zero_iff {f : R_15} : R_58.mk f = 0 ↔ f ∈ R_58S := by
  change (R_58S.ringCon.toQuotient f) = (R_58S.ringCon.toQuotient 0) ↔ _
  rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]

instance : Nontrivial R_58 := by
  refine ⟨1, 0, fun h => R_58S_ne_top ?_⟩
  have h1 : (1 : R_15) ∈ R_58S := R_58.mk_eq_zero_iff.mp (by simpa using h)
  exact eq_top_iff.mpr fun x _ => by
    simpa using TwoSidedIdeal.mul_mem_right _ _ x h1

/-- `dim_ℚ (ℕ →₀ ℚ) = ℵ₀`. -/
theorem rank_R_15_module : Module.rank ℚ (ℕ →₀ ℚ) = Cardinal.aleph0 := by
  simp

/-- `TwoSidedIdeal R_58` is nontrivial, since `R_58` is. -/
private theorem twoSidedIdeal_R_58_nontrivial : (⊥ : TwoSidedIdeal R_58) ≠ ⊤ := by
  intro h
  have : (1 : R_58) ∈ (⊥ : TwoSidedIdeal R_58) := h ▸ TwoSidedIdeal.mem_top _
  exact one_ne_zero ((TwoSidedIdeal.mem_bot _).mp this)

/-- **`R_58 = T/S` is a simple ring.**

A nonzero element of an ideal `I` of `T/S` lifts to some `f ∈ T` outside `S`, i.e. to an
endomorphism of *infinite* rank; since `dim_ℚ (ℕ →₀ ℚ) = ℵ₀`, such an `f` satisfies `g f h = 1` for
suitable `g, h` (`exists_mul_mul_eq_one_of_not_fg_range`), so `1 ∈ I` and `I = ⊤`.

Equivalently: the only two-sided ideal of `T` strictly containing `S` is `T` itself — which is the
half of DART's "`S` is the unique nontrivial ideal of `T`" that simplicity of the quotient actually
needs.  (The other half — that every nonzero ideal of `T` contains `S` — is not needed anywhere
here and is not proved.) -/
instance R_58_isSimpleRing : IsSimpleRing R_58 := by
  have hnt : Nontrivial (TwoSidedIdeal R_58) := ⟨⟨⊥, ⊤, twoSidedIdeal_R_58_nontrivial⟩⟩
  refine ⟨{ toNontrivial := hnt, eq_bot_or_eq_top := fun I => ?_ }⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  refine Or.inr ?_
  obtain ⟨x, hxI, hx0⟩ : ∃ x, x ∈ I ∧ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.mpr fun y hy => (TwoSidedIdeal.mem_bot _).mpr (hcon y hy))
  obtain ⟨f, rfl⟩ := R_58.mk_surjective x
  have hfS : f ∉ R_58S := fun h => hx0 (R_58.mk_eq_zero_iff.mpr h)
  have hfg : ¬ (LinearMap.range (f : Module.End ℚ (ℕ →₀ ℚ))).FG := fun h => hfS (mem_R_58S.mpr h)
  obtain ⟨g, h, hgh⟩ :=
    exists_mul_mul_eq_one_of_not_fg_range rank_R_15_module (f : Module.End ℚ (ℕ →₀ ℚ)) hfg
  have hone : (1 : R_58) ∈ I := by
    have : R_58.mk g * R_58.mk f * R_58.mk h ∈ I :=
      TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hxI)
    have hmap : R_58.mk g * R_58.mk f * R_58.mk h = (1 : R_58) := by
      rw [← map_mul, ← map_mul]
      exact (congrArg R_58.mk hgh).trans (map_one _)
    rwa [hmap] at this
  exact eq_top_iff.mpr fun y _ => by simpa using TwoSidedIdeal.mul_mem_left _ y _ hone

/-- **No element of the Jacobson radical has a right inverse** (in a nontrivial ring).

If `j ∈ J(R)` and `j * w = 1` then `e = w * j` is idempotent and lies in `J` (a left ideal), so
`1 - e` is a unit while `(1 - e) * e = 0`; hence `e = 0`, then `j = (j*w)*j = j*(w*j) = 0`, and
finally `1 = j * w = 0`. -/
theorem not_mul_eq_one_of_mem_jacobson {R : Type*} [Ring R] [Nontrivial R] {j w : R}
    (hj : j ∈ Ring.jacobson R) (hw : j * w = 1) : False := by
  have hemem : w * j ∈ Ring.jacobson R := Submodule.smul_mem _ w hj
  have hidem : (w * j) * (w * j) = w * j := by
    rw [mul_assoc, ← mul_assoc j w j, hw, one_mul]
  have hunit : IsUnit (1 - w * j) := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hemem (-1)
    simpa [sub_eq_add_neg] using h
  have hzero : (1 - w * j) * (w * j) = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
  obtain ⟨u, hu⟩ := hunit
  have he0 : w * j = 0 := by
    have h2 : (u : R) * (w * j) = 0 := by rw [hu]; exact hzero
    calc w * j = (↑u⁻¹ * ↑u) * (w * j) := by rw [Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((u : R) * (w * j)) := by rw [mul_assoc]
      _ = 0 := by rw [h2, mul_zero]
  have hj0 : j = 0 := by
    calc j = (j * w) * j := by rw [hw, one_mul]
      _ = j * (w * j) := by rw [mul_assoc]
      _ = 0 := by rw [he0, mul_zero]
  exact one_ne_zero (α := R) (by rw [← hw, hj0, zero_mul])

attribute [dart_ring] R_58

end DartLean
