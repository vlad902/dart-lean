module

public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.Slop.Excellence.J2LinearlyCompactHelpers
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

/-! # `T_101269` — a π-regular J-2 maximal ring is Noetherian

**Proof** (`DartLean/Slop/Excellence/J2LinearlyCompactHelpers.lean`).  `R` is commutative (J-2 and
"maximal ring" are commutative-only), π-regular, hence zero-dimensional
(`ExcellenceRulesBasic.krullDimLE_zero_of_piRegular`).  A zero-dimensional J-2 ring has finite spectrum and `R → R_𝔪`
is onto, so it suffices that each local ring `(S, 𝔫) = R_𝔪` (J-2, linearly compact, `𝔫` nil) has
finitely generated maximal ideal:

1. the ideals `K_q = (a : a^q = 0)` increase and exhaust `𝔫`; the NN obstruction
   (`JTwoChain.not_isJ2_of_nil_chain`) forces `𝔫 = K_q` for some `q`;
2. J-2 makes `𝔫/𝔫²` finite-dimensional, so `𝔫 = T + 𝔫²` with `T` finitely generated;
3. **T-nil** (`J2LC.exists_prod_eq_zero_of_pow_eq_zero`, from
   `J2LC.exists_prod_eq_zero_of_sq_eq_zero`, which is where linear compactness enters): every
   sequence `bᵢ` with `bᵢ^q = 0` has a vanishing finite product.  An element of `𝔫 ∖ T` would,
   since `𝔫² = K_q 𝔫`, give such a sequence with all finite products nonzero.  So `𝔫 = T`.

The proof in fact gives `R` Artinian (`J2LC.isNoetherianRing_of_isJ2_of_P_170_of_krullDimLE_zero`
goes through `IsArtinianRing`), which for a zero-dimensional ring is the same as Noetherian.

**Citation.**  No published source is known for J-2 maximal rings. -/

variable {R : Type u} [Ring R]

/-- **T_101269**: *J-2 ∧ maximal ring ∧ π-regular ⟹ (left) Noetherian.* -/
@[dart_ring_theorem]
theorem T_101269 : P_134 R ∧ P_171 R ∧ P_46 R → P_64.left R := by
  rintro ⟨⟨hc, hJ⟩, ⟨_, hLC⟩, hpi⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Ring.KrullDimLE 0 R := ExcellenceRulesBasic.krullDimLE_zero_of_piRegular hpi
  exact J2LC.isNoetherianRing_of_isJ2_of_P_170_of_krullDimLE_zero hJ hLC

/-- Mirror of **T_101269** (right Noetherian; the ring is commutative). -/
theorem T_101269_right : P_134 R ∧ P_171 R ∧ P_46 R → P_64.right R := by
  intro h
  have hc : IsMulCommutative R := h.1.1
  exact (RingProperty.left_iff_right_of_isMulCommutative hc).mp (T_101269 h)

end DartLean
