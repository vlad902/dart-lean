module

public import DartLean.Slop.Rings.R_133.Basis
public import DartLean.Slop.Rings.R_133.MaxRingRank
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_133.Involution
public import DartLean.Slop.Framework.StarRingOfAntiHom
public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Regular.PurelyInfiniteExchange
public import DartLean.Slop.RingProperties.P_70.Meta
public import DartLean.Slop.Rings.R_133.FactorProjective

@[expose] public section

/-! # `R_133`: ring-property facts

Proofs of `P_m` facts about `R_133` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `R_133` is simple (`PROP_000003`, recorded `true`)

`L_K(R_∞)`, the Leavitt path algebra of the infinite rose, is simple: every cycle has an exit and
the one-vertex graph is cofinal.  Directly: a nonzero element `a` can be multiplied on both sides
to a nonzero scalar (`R_133.exists_mul_mul_eq_algebraMap`, which uses the faithful canonical
representation and a letter fresh for `a`), so every nonzero two-sided ideal contains a unit. -/

/-- **`R_133` is a simple ring.** -/
@[dart_ring_property]
theorem P_3_R_133 (prm : R_133.Param.{u}) : P_3 (R_133 prm) := by
  change IsSimpleRing (R_133 prm)
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    obtain ⟨a, haJ, ha⟩ : ∃ a ∈ J, a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hJ (TwoSidedIdeal.ext fun x => ⟨fun hx => by
        rw [hcon x hx]; exact (⊥ : TwoSidedIdeal (R_133 prm)).zero_mem, fun hx => by
        rw [TwoSidedIdeal.mem_bot] at hx; rw [hx]; exact J.zero_mem⟩)
    obtain ⟨c, hc, l, r, hlr⟩ := R_133.exists_mul_mul_eq_algebraMap prm ha
    have hmem : algebraMap prm.K (R_133 prm) c ∈ J := by
      rw [← hlr]; exact J.mul_mem_right _ _ (J.mul_mem_left _ _ haJ)
    have h1 : (1 : R_133 prm) = algebraMap prm.K (R_133 prm) c⁻¹ * algebraMap prm.K (R_133 prm) c := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    exact (TwoSidedIdeal.one_mem_iff J).mp (h1 ▸ J.mul_mem_left _ _ hmem)

end

section

universe u

/-! ### `R_133` is not Dedekind finite (`PROP_000041`)

`R_133` is the Leavitt path algebra of the rose with infinitely many petals `X`.  For a letter
`x`, `x* x = 1` (`R_133.gS_mul_gE_self`), but `x x* ≠ 1`: for another letter `y ≠ x`, left
multiplication by `y*` sends `x x*` to `(y* x) x* = 0` (`R_133.gS_mul_gE_of_ne`) and `1` to
`y* ≠ 0`. -/

/-- **`R_133` is not Dedekind finite**: `x* x = 1` but `x x* ≠ 1`. -/
@[dart_ring_property]
theorem not_P_41_R_133 (prm : R_133.Param.{u}) : ¬ P_41 (R_133 prm) := by
  intro h
  have : IsDedekindFiniteMonoid (R_133 prm) := h
  obtain ⟨x⟩ := (inferInstance : Nonempty prm.X)
  obtain ⟨y, hy⟩ := exists_ne x
  have hxx : R_133.gE prm x * R_133.gS prm x = 1 :=
    mul_eq_one_comm.mp (R_133.gS_mul_gE_self prm x)
  have h1 := congrArg (R_133.gS prm y * ·) hxx
  simp only [mul_one, ← mul_assoc, R_133.gS_mul_gE_of_ne prm hy, zero_mul] at h1
  have := R_133.gS_mul_gE_self prm y
  rw [← h1, zero_mul] at this
  exact zero_ne_one this

end

section

universe u

/-! ### `R_133` is an exchange ring (`PROP_000047`)

Every nonzero `a ∈ R_133` has `l a r = c` for a nonzero scalar `c`
(`R_133.exists_mul_mul_eq_algebraMap`), so `R_133` is purely infinite simple in the sense of
Ara–Goodearl–Pardo, hence exchange by P. Ara, *The exchange property for purely infinite simple
rings*, Proc. Amer. Math. Soc. **132** (2004), 2543–2547, Theorem 1.1
(`PurelyInfiniteExchange.P_47_of_forall_exists_mul_mul_eq_one`). -/

/-- **`R_133` is an exchange ring.** -/
@[dart_ring_property]
theorem P_47_R_133 (prm : R_133.Param.{u}) : P_47 (R_133 prm) := by
  refine PurelyInfiniteExchange.P_47_of_forall_exists_mul_mul_eq_one fun a ha => ?_
  obtain ⟨c, hc, l, r, hlr⟩ := R_133.exists_mul_mul_eq_algebraMap prm ha
  refine ⟨algebraMap prm.K (R_133 prm) c⁻¹ * l, r, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc l, hlr, ← map_mul, inv_mul_cancel₀ hc, map_one]

end

section

universe u

/-- **`RING_000133` is involutive** (`PROP_000163`): the `K`-linear anti-endomorphism
`x ↔ x*` (`R_133.sigma`) is an involution. -/
@[dart_ring_property]
theorem P_163_R_133 (prm : R_133.Param.{u}) : P_163 (R_133 prm) :=
  ⟨starRingOfAntiHom (R_133.sigma (prm := prm)).toRingHom
    (RingHom.ext fun r => R_133.sigma_sigma r)⟩

end

section

universe u

/-! ### `RING_000133` is left and right hereditary (`PROP_000070`)

Ara–Goodearl (*Leavitt path algebras of separated graphs*, J. reine angew. Math. 669 (2012),
Thm 3.7) prove that Cohn–Leavitt algebras are hereditary via Bergman–Dicks.  Here instead:
`M₂(R_133)` is the coproduct over `k²` of `M₂(k)` and the unitized finitary matrices `A_X`
(`R_133/Coproduct.lean`), and Bergman's theorem on submodules of coproducts
(`BergmanSubmodules.lean`, with a well-ordered code so that `X` may be uncountable, and the
non-semisimple factor `A_X` handled by `BergmanUnitizedFactor.lean`) shows every left ideal of
`M₂(R_133)` is projective (`R_133.projective_ideal`).  Heredity is Morita invariant
(`MP_1_P_70`), and the right side follows from the involution `x ↔ x*` (`P_163_R_133`).
-/

/-- **`RING_000133` is left hereditary.** -/
@[dart_ring_property]
theorem P_70_left_R_133 (prm : R_133.Param.{u}) : P_70.left (R_133 prm) := by
  have hT : P_70.left (Matrix (Fin 2) (Fin 2) (R_133 prm)) := fun I => R_133.projective_ideal prm I
  exact MP_1_P_70.{u} (IsMoritaEquivalent.matrix (ι := Fin 2) (R_133 prm) ℤ).symm hT

/-- **`RING_000133` is right hereditary.** -/
@[dart_ring_property]
theorem P_70_right_R_133 (prm : R_133.Param.{u}) : P_70.right (R_133 prm) := by
  obtain ⟨_⟩ := P_163_R_133 prm
  exact P_70.well_defined (starRingEquiv (R := R_133 prm)) (P_70_left_R_133 prm)

end

section

/-! ### `RING_000133` is neither a left nor a right max ring (`PROP_000148`)

`R = K₀[M]` is spanned over `K` by the image of the polycyclic monoid `M`,
so `dim_K R ≤ |M| = |X|`.  The idempotents `e_x = x x*` (`x ∈ X`) are orthogonal and full
(`x* e_x x = 1`), so the dimension form
(`MaxRingIND.rank_fun_le_of_P_148_left`) would give `|K|^|X| = dim_K Kˣ ≤ dim_K R ≤ |X|`
(Erdős–Kaplansky), contradicting `|X| < 2^|X| ≤ |K|^|X|`.  This holds for every infinite `X`
and every field `K`. -/

namespace R_133

open R_133

universe u

variable (prm : R_133.Param.{u})

/-- `e_x = x x*`. -/
noncomputable def e (x : prm.X) : R_133 prm := gE prm x * gS prm x

theorem orthogonalIdempotents_e : OrthogonalIdempotents (e prm) where
  idem x := by
    change gE prm x * gS prm x * (gE prm x * gS prm x) = gE prm x * gS prm x
    rw [mul_assoc, ← mul_assoc (gS prm x), gS_mul_gE_self, one_mul]
  ortho x y hxy := by
    change gE prm x * gS prm x * (gE prm y * gS prm y) = 0
    rw [mul_assoc, ← mul_assoc (gS prm x), gS_mul_gE_of_ne prm hxy, zero_mul, mul_zero]

theorem full_e (x : prm.X) : ∃ a b : R_133 prm, a * e prm x * b = 1 :=
  ⟨gS prm x, gE prm x, by
    rw [e, mul_assoc, mul_assoc, gS_mul_gE_self, mul_one, gS_mul_gE_self]⟩

theorem card_Mon_le : Cardinal.mk (Mon prm) ≤ Cardinal.mk prm.X := by
  have h1 : Cardinal.mk (Mon prm) ≤ Cardinal.mk (W prm) :=
    Cardinal.mk_le_of_surjective (mk_surjective prm)
  have hX : Cardinal.aleph0 ≤ Cardinal.mk prm.X := Cardinal.infinite_iff.mp inferInstance
  have h2 : Cardinal.mk (W prm) = Cardinal.mk prm.X := by
    change Cardinal.mk (Option (FreeMonoid (prm.X ⊕ prm.X))) = _
    rw [Cardinal.mk_option, Cardinal.mk_congr FreeMonoid.toListEquiv, Cardinal.mk_list_eq_mk,
      Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self hX,
      Cardinal.add_one_eq hX]
  exact h1.trans h2.le

theorem rank_le : Module.rank prm.K (R_133 prm) ≤ Cardinal.mk prm.X := by
  have htop : Submodule.span prm.K (Set.range (ofM prm)) = ⊤ := by
    rw [eq_top_iff]
    rintro r -
    obtain ⟨y, rfl⟩ := proj_surjective prm r
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single m c =>
      have : MonoidAlgebra.single m c = c • MonoidAlgebra.single m (1 : prm.K) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  calc Module.rank prm.K (R_133 prm) = Module.rank prm.K (⊤ : Submodule prm.K (R_133 prm)) :=
        (rank_top prm.K (R_133 prm)).symm
    _ = Module.rank prm.K (Submodule.span prm.K (Set.range (ofM prm))) := by rw [htop]
    _ ≤ Cardinal.mk (Set.range (ofM prm)) := rank_span_le _
    _ ≤ Cardinal.mk (Mon prm) := Cardinal.mk_range_le
    _ ≤ Cardinal.mk prm.X := card_Mon_le prm

theorem lt_rank_fun : Module.rank prm.K (R_133 prm) < Module.rank prm.K (prm.X → prm.K) := by
  rw [rank_fun_infinite, ← Cardinal.power_def]
  refine (rank_le prm).trans_lt ((Cardinal.cantor _).trans_le ?_)
  refine Cardinal.power_le_power_right ?_
  exact Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩

end R_133

/-- **`RING_000133` is not a left max ring** (every `X`, every `K`). -/
@[dart_ring_property]
theorem not_P_148_left_R_133 (prm : R_133.Param.{u}) : ¬ P_148.left (R_133 prm) := fun h =>
  (R_133.lt_rank_fun prm).not_ge (MaxRingIND.rank_fun_le_of_P_148_left h
    (R_133.orthogonalIdempotents_e prm) (R_133.full_e prm))

/-- **`RING_000133` is not a right max ring** (every `X`, every `K`). -/
@[dart_ring_property]
theorem not_P_148_right_R_133 (prm : R_133.Param.{u}) : ¬ P_148.right (R_133 prm) := fun h =>
  (R_133.lt_rank_fun prm).not_ge (MaxRingIND.rank_fun_le_of_P_148_right h
    (R_133.orthogonalIdempotents_e prm) (R_133.full_e prm))

end

end DartLean
