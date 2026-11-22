module

public import DartLean.Slop.QuasiFrobenius.Frobenius
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

namespace DartLean

universe u

/-! # A local quasi-Frobenius ring is Frobenius

DART's `PROP_000018` asks for `PROP_000019` (quasi-Frobenius) together with a left-module
isomorphism `soc(R) ≅ R ⧸ J(R)`.  For a **local** ring the second conjunct is free once the
socle is known to be simple:

* `DartLean.isSimpleModule_socle_of_isLocalRing` (in `DartLean/Slop/QuasiFrobenius/Frobenius.lean`) already
  gives that the socle of a local left-Artinian left self-injective ring is simple — this is
  DART's `PROP_000098`;
* and over a local ring there is **only one** simple left module, namely `R ⧸ J(R)`
  (`nonempty_linearEquiv_quotient_jacobson_of_isSimpleModule` below), because every maximal left
  ideal is the ideal of nonunits (`IsLocalRing.eq_nonunitsIdeal_of_isMaximal`), which is the
  Jacobson radical.

So for a local ring, quasi-Frobenius ⟹ Frobenius, with no Nakayama-permutation bookkeeping.
This is the counterpart, on the local side, of `P18.P_18_of_P_19_of_commRing` on the commutative
side.
-/

/-- The nonunits of a local ring form its unique maximal left ideal. -/
theorem IsLocalRing.nonunitsIdeal_isMaximal (R : Type u) [Ring R] [IsLocalRing R] :
    (IsLocalRing.nonunitsIdeal R).IsMaximal := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (IsLocalRing.nonunitsIdeal_ne_top (R := R))
  rwa [IsLocalRing.eq_nonunitsIdeal_of_isMaximal hm] at hm

/-- In a local ring the Jacobson radical is exactly the (left) ideal of nonunits. -/
theorem IsLocalRing.jacobson_eq_nonunitsIdeal (R : Type u) [Ring R] [IsLocalRing R] :
    Ring.jacobson R = IsLocalRing.nonunitsIdeal R := by
  have := IsLocalRing.nonunitsIdeal_isMaximal R
  exact le_antisymm (Ring.jacobson_le_of_isMaximal _)
    (fun x hx => IsLocalRing.mem_jacobson_of_not_isUnit hx)

/-- **Over a local ring there is exactly one simple left module**, namely `R ⧸ J(R)`. -/
theorem nonempty_linearEquiv_quotient_jacobson_of_isSimpleModule
    {R : Type u} [Ring R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsSimpleModule R M) : Nonempty (M ≃ₗ[R] R ⧸ Ring.jacobson R) := by
  have hnt : Nontrivial M := h.nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  set φ : R →ₗ[R] M := LinearMap.toSpanSingleton R M m with hφ
  have hrange : LinearMap.range φ = ⊤ := by
    have hne : LinearMap.range φ ≠ ⊥ := by
      intro hc
      refine hm ?_
      have : φ 1 = 0 := by
        have : φ 1 ∈ LinearMap.range φ := ⟨1, rfl⟩
        rw [hc] at this
        exact Submodule.mem_bot _ |>.mp this
      simpa [hφ, LinearMap.toSpanSingleton_apply] using this
    exact (h.eq_bot_or_eq_top _).resolve_left hne
  have hquot : Nonempty ((R ⧸ LinearMap.ker φ) ≃ₗ[R] M) :=
    ⟨(φ.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange |>.trans Submodule.topEquiv)⟩
  obtain ⟨e⟩ := hquot
  -- `ker φ` is a maximal left ideal, hence the nonunits, hence `J(R)`.
  have hsimple : IsSimpleModule R (R ⧸ LinearMap.ker φ) :=
    haveI := h; IsSimpleModule.congr e
  have hcoatom : IsCoatom (LinearMap.ker φ) := by
    rw [← isSimpleModule_iff_isCoatom]; exact hsimple
  have hmax : Ideal.IsMaximal (LinearMap.ker φ) := Ideal.isMaximal_def.mpr hcoatom
  have hker : (LinearMap.ker φ) = Ring.jacobson R := by
    rw [IsLocalRing.eq_nonunitsIdeal_of_isMaximal hmax, IsLocalRing.jacobson_eq_nonunitsIdeal]
  exact ⟨e.symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

/-- Being a local ring is left-right symmetric: `Rᵐᵒᵖ` is local whenever `R` is.  (Only the
unit-or-unit-of-add-one axiom is involved, and `IsUnit` is `op`-invariant.) -/
theorem isLocalRing_op (R : Type u) [Ring R] [IsLocalRing R] : IsLocalRing Rᵐᵒᵖ where
  exists_pair_ne := ⟨(0 : Rᵐᵒᵖ), (1 : Rᵐᵒᵖ), fun h => (zero_ne_one (α := R))
    (MulOpposite.op_injective (by simp at h))⟩
  isUnit_or_isUnit_of_add_one {a b} hab := by
    have h : a.unop + b.unop = 1 := by
      have := congrArg MulOpposite.unop hab
      simpa using this
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with hu | hu
    · exact Or.inl (isUnit_unop.mp hu)
    · exact Or.inr (isUnit_unop.mp hu)

/-- **`PROP_000098` (simple socle) for a local quasi-Frobenius ring.** -/
theorem P_98_of_isLocalRing_of_P_19 (R : Type u) [Ring R] [IsLocalRing R] (h : P_19 R) :
    P_98.left R := by
  obtain ⟨hnoeth, hinj⟩ := h
  have : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth hinj
  have : IsArtinianRing R := P19.isArtinianRing_of_isSemiprimaryRing hnoeth
  exact isSimpleModule_socle_of_isLocalRing R hinj

/-- **A local quasi-Frobenius ring is Frobenius** (`PROP_000018`). -/
theorem P_18_of_isLocalRing_of_P_19 (R : Type u) [Ring R] [IsLocalRing R] (h : P_19 R) :
    P_18 R :=
  ⟨h, nonempty_linearEquiv_quotient_jacobson_of_isSimpleModule
    (P_98_of_isLocalRing_of_P_19 R h)⟩

end DartLean
