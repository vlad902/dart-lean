module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Triangular.TriangularArtinian
public import DartLean.Slop.Rings.R_87.Def
public import DartLean.Slop.Triangular.TriangularChain

@[expose] public section

namespace DartLean

open Quaternion

/-! # `PROP_000063` (Artinian) for `RING_000087 = [[ℂ, ℍ], [0, ℍ]]`

DART's reason on both sides is *"It's a finite dimensional `ℝ` algebra"*.  The two sides are
proved by the two halves of `DartLean/Slop/Triangular/TriangularArtinian.lean` and
`DartLean/Slop/Triangular/TriangularChain.lean`:

* **left** — `isArtinianRing_trivSqZeroExt` needs the off-diagonal bimodule `ℍ` to be Artinian as
  a left `ℂ × ℍ`-module, i.e. (the action being through `ℂ`) as a left `ℂ`-module.  It is *not*
  simple there — `ℂ · 1` is a proper nonzero `ℂ`-submodule — which is why the right-handed
  `isArtinianRing_op_trivSqZeroExt` cannot be reused verbatim; `ℍ` is however of `ℂ`-dimension
  `2`, which the scalar tower `ℝ → ℂ → ℍ` supplies from `Module.Finite ℝ ℍ`.
* **right** — `isArtinianRing_op_trivSqZeroExt`, since `ℍ` *is* simple as a right `ℍ`-module.
-/

namespace R_87

/-- The off-diagonal bimodule `ℍ`, as a real vector space. -/
noncomputable instance : Module ℝ R_87N := inferInstanceAs (Module ℝ ℍ[ℝ])

instance : Module.Finite ℝ R_87N := inferInstanceAs (Module.Finite ℝ ℍ[ℝ])

/-- The scalar tower `ℝ → ℂ → ℍ`: the `ℂ`-action on the off-diagonal entry goes through the
`ℝ`-algebra map `R_87emb`, so it restricts to the usual real scalar multiplication. -/
noncomputable instance : IsScalarTower ℝ ℂ R_87N where
  smul_assoc r c n := by
    have hc : (r • c : ℂ) = (algebraMap ℝ ℂ r) * c := by
      rw [Algebra.smul_def]
    have hemb : R_87emb (algebraMap ℝ ℂ r) = algebraMap ℝ ℍ[ℝ] r :=
      (Complex.lift ⟨R_87I, R_87I_sq⟩ : ℂ →ₐ[ℝ] ℍ[ℝ]).commutes r
    change R_87emb (r • c) • (n : R_87N) = r • (R_87emb c • (n : R_87N))
    rw [hc, map_mul, hemb]
    change (algebraMap ℝ ℍ[ℝ] r * R_87emb c) * R_87N.val n
      = r • (R_87emb c * R_87N.val n)
    rw [mul_assoc]
    exact (Algebra.smul_def r (R_87emb c * R_87N.val n)).symm

instance : Module.Finite ℂ R_87N := Module.Finite.of_restrictScalars_finite ℝ ℂ R_87N

instance : IsArtinian ℂ R_87N := inferInstance

instance : IsArtinian ℂ (TriBimod ℂ ℍ[ℝ] R_87N) := inferInstanceAs (IsArtinian ℂ R_87N)

end R_87

/-- **`PROP_000063` (Artinian) for `RING_000087`, on the left.** -/
@[dart_ring_property]
theorem P_63_left_R_87 : P_63.left R_87 := by
  have hW : IsArtinian (ℂ × ℍ[ℝ]) (TriBimod ℂ ℍ[ℝ] R_87N) :=
    TriBimod.isArtinian_diag inferInstance
  exact isArtinianRing_trivSqZeroExt hW

/-- **`PROP_000063` (Artinian) for `RING_000087`, on the right.** -/
@[dart_ring_property]
theorem P_63_right_R_87 : P_63.right R_87 :=
  isArtinianRing_op_trivSqZeroExt
    (TriBimod.isSimpleModule_diagOp (isSimpleModule_op_self ℍ[ℝ]))

end DartLean
