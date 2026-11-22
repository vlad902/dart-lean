module

public import DartLean.Slop.Rings.R_145.Subsets
public import DartLean.Slop.Rings.R_144.Dimension
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import DartLean.Slop.Rings.R_145.P_generated
public import DartLean.Slop.RingTheorems.T_100321
public import DartLean.Slop.Rings.R_145.Localization
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

variable {prm : R_145.Param}

/-- **`ringKrullDim R_145 = 1`** (`DIM_000001`): the projection `T(R_144, Q/S_ℳ) ↠ R_144` is
surjective with nil (square-zero) kernel, so it preserves Krull dimension, and
`ringKrullDim R_144 = 1`. -/
@[dart_ring_fact]
theorem R_145_krullDim_eq : ringClassicalKrullDim (R_145 prm) = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hsurj : Function.Surjective (TrivSqZeroExt.fstRingHom (R_144 prm) (Mod145 prm)) :=
    fun b => ⟨TrivSqZeroExt.inl b, by simp⟩
  have hker : RingHom.ker (TrivSqZeroExt.fstRingHom (R_144 prm) (Mod145 prm)) ≤ nilradical
      (R_145 prm) := by
    intro x hx
    have h : x ∈ nilpotents (R_145 prm) := by
      rw [R_145_nilpotents_eq]
      simpa [RingHom.mem_ker] using hx
    exact h
  have := ringKrullDim_eq_of_surjective_of_ker_le_nilradical _ hsurj hker
  change ringKrullDim (TrivSqZeroExt (R_144 prm) (Mod145 prm)) = 1
  rw [← this]
  exact ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_144_krullDim_eq)

/-- **`udim R_145 = 1`** (`DIM_000006`): `R_145` is FGC (`P_168`) and directly irreducible (`P_38`),
so it is uniform (`T_100321`).  The ring is commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_145_udim_eq : udim (R_145 prm) (R_145 prm) = 1 :=
  (((and_congr_right_iff.mp T_100321 (P_168_R_145 prm))).mp (P_38_R_145 prm)).1

/-- **`RING_000145` has cardinality `𝔠`** (`DIM_000003`): `R_145 = R_144 ⋉ Q/S_ℳ` is
`R_144 × Q/S_ℳ` as a set, with `#R_144 = 𝔠` and `Q/S_ℳ` a nonzero quotient of `Q = Frac R_144`. -/
@[dart_ring_fact]
theorem R_145_card_eq : Cardinal.mk (R_145 prm) = Cardinal.continuum := by
  have hM : Cardinal.mk (Mod145 prm) ≤ Cardinal.continuum := by
    refine (Cardinal.mk_le_of_surjective (Submodule.mkQ_surjective _)).trans ?_
    rw [IsFractionRing.cardinalMk (R := R_144 prm) (Q145 prm), R_144_card_eq]
  change Cardinal.mk (R_144 prm × (Mod145 prm)) = _
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, R_144_card_eq]
  exact Cardinal.mul_eq_left Cardinal.aleph0_le_continuum hM (Cardinal.mk_ne_zero _)

/-- `TT145 = D₁ ⋉ (F/D₁)` is not a domain: `(0, m)² = 0` for `m ≠ 0`. -/
theorem TT145_not_isDomain : ¬ IsDomain TT145 := by
  intro h
  have : Nontrivial (Mod145 (default : R_144.Param)) := Mod145_nontrivial
  have : Nontrivial TorchMod := (psi145_injective (prm := default)).nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : TorchMod)
  have hsq : (TrivSqZeroExt.inr m : TT145) * TrivSqZeroExt.inr m = 0 :=
    TrivSqZeroExt.inr_mul_inr _ m m
  rcases mul_eq_zero.mp hsq with h0 | h0 <;>
  exact hm (by simpa using congrArg TrivSqZeroExt.snd h0)

/-- **`DIM_000005` for `RING_000145`: weak global dimension `∞`.**  The localization
`(R_145)_{ℳ'} ≅ D₁ ⋉ (F/D₁)` is a (maximal) valuation ring with nonzero nilpotents, so it has
infinite weak global dimension (Osofsky 1969 with Jensen's remark,
`OsofskyChain.weakGlobalDim_eq_top`), and localization does not raise weak global dimension. -/
@[dart_ring_fact]
theorem R_145_weakGlobalDim_eq : weakGlobalDim (R_145 prm) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_localization (Mprime145 prm).primeCompl
    (GlobalDimNonReduced.weakGlobalDim_eq_top_of_ringEquiv_uniserial
      localizationAtMprime145Equiv TT145_isMaximalValuationRing.1 TT145_not_isDomain)

/-- **`DIM_000004` for `RING_000145`: global dimension `∞`** (both sides, `R_145` being
commutative). -/
@[dart_ring_fact]
theorem R_145_globalDimension_eq : globalDimension.{0} (R_145 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_145_weakGlobalDim_eq

end DartLean
