module

public import DartLean.Slop.Rings.R_19.P_generated
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100017.Properties
public import DartLean.Slop.Rings.R_100018.Properties
public import DartLean.Slop.NCAdicCompletion.Triangular
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_162`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- **Full corners — REFUTED** (DaRT-unrecorded). `R := R_100017 = M₂(B) × M₂(B)ᵐᵒᵖ` with `B = 𝔽₂Q`,
`Q : 0 → 1, 0 → 2` (`R_100017.QB`), is involutive via the exchange involution (hence
anti-automorphic); `e := (E₀₀, 1)` is full with corner `R_100018 = B × M₂(B)ᵐᵒᵖ`, which is not
anti-automorphic (hence not involutive): it has a one-sided square-zero asymmetry
(`asymLeft_R_100018` / `not_asymLeft_op_R_100018`). -/
@[dart_metaproperty]
theorem not_MP_8_P_162.{u} : ¬ MP_8.{u} P_162 :=
  fullCornerOf_R_100018_R_100017.not_MP_8
    (P_162.ulift_iff.mpr P_162_R_100017)
    (fun h => not_P_162_R_100018 (P_162.ulift_iff.mp h))

/-- **`I`-adic completions — REFUTED** (noncommutative `MP_13`). `R := R_19 × R_19ᵐᵒᵖ` is
anti-automorphic via the exchange involution (`P_163_prod_op`, `T_496`); the kernel `0 × R_19ᵐᵒᵖ`
of the first projection is idempotent (`(0, y) = (0, y) (0, 1)`), so the completion at it is
`R ⧸ ker ≅ R_19`, which is not anti-automorphic (`not_P_162_R_19`). -/
@[dart_metaproperty]
theorem not_MP_13_P_162.{u} : ¬ MP_13.{u} P_162 :=
  not_MP_13_of_surjective_of_forall_mem_ker.{u, 0} (R := R_19 × R_19ᵐᵒᵖ) (A := R_19)
    (RingHom.fst _ _) Prod.fst_surjective
    (fun p hp ↦ ⟨(0, 1), by simp [RingHom.mem_ker], Or.inl (Prod.ext (by
      simpa [RingHom.mem_ker] using hp) (by simp))⟩)
    (P_162.ulift_iff.mpr (T_496 (DartLean.prod_op_P_163 R_19)))
    (fun h => not_P_162_R_19 (P_162.ulift_iff.mp h))

end DartLean
