module

public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100679` — simple socle (left) ∧ ACC principal (right) ⟹ nonzero socle (right)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Let `L = soc(_R R)` be a minimal (two-sided) left ideal and suppose the right socle is `0`.  Fix
`0 ≠ ℓ ∈ L`.  As `ℓ R` is not a minimal right ideal there is `r` with `ℓ r ≠ 0` and
`ℓ ∉ ℓ r R`.  Right multiplication by `r` is injective on `L`, hence onto (`L` is simple), so
there are `ℓ = ℓ₀, ℓ₁, …` in `L` with `ℓ_{j+1} r = ℓ_j`.  Then `ℓ_j R ⊆ ℓ_{j+1} R`, and the
inclusion is strict: `ℓ_{j+1} = ℓ_j s` gives `ℓ_{j+1} (1 - r s) = 0`, hence `L (1 - r s) = 0` and
`ℓ = ℓ r s`.  This infinite strictly ascending chain of principal right ideals contradicts ACC
principal (R) (`SimpleSocle.exists_strictMono_principal_op`).  `L² = 0` is allowed.
-/

/-- **T_100679**: simple left socle ∧ ACC on principal right ideals ⟹ nonzero right socle. -/
@[dart_ring_theorem]
theorem T_100679 {R : Type u} [Ring R] :
    P_98.left R ∧ P_88.right R → P_100.right R :=
  fun ⟨h98, h88⟩ => by
  intro h0
  obtain ⟨f, hf⟩ := SimpleSocle.exists_strictMono_principal_op
    (isSimpleModule_iff_isAtom.mp h98) h0
  exact @not_strictMono_of_wellFoundedGT _ _ _ h88 _ _ _ f hf

/-- **T_100679, mirror**: simple right socle ∧ ACC on principal left ideals ⟹ nonzero left socle. -/
theorem T_100679_left {R : Type u} [Ring R] (h98 : P_98.right R) (h88 : P_88.left R) :
    P_100.left R :=
  P_100.well_defined (RingEquiv.opOp R).symm
    (T_100679 (R := Rᵐᵒᵖ) ⟨h98, (P_88.well_defined (RingEquiv.opOp R) h88)⟩)

end DartLean
