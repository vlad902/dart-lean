module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Injectivity.SimpleInjectiveCMPI

@[expose] public section

universe u

namespace DartLean

/-! # `T_100903` — semiprime ∧ polynomial identity ⟹ simple-injective

**Proof** (`SimpleInjectiveCMPI.P_107_left_of_P_11_of_P_51`).  Let `f : T → R` have simple image
`K`, `P = ann K` and `S = R/P` (realised as the image of `R → End(K)`).
1. `S` is left primitive (`K` is faithful simple) and PI, so simple Artinian by Kaplansky's theorem
   (`Kaplansky.P_4_of_P_74_of_P_51`; I. Kaplansky, *Rings with a polynomial identity*, Bull. Amer.
   Math. Soc. **54** (1948), 575–580).
2. `H = {x | P x = 0}` is a two-sided ideal containing `K`; semiprimeness gives `H ∩ P = 0` and
   `K ⊄ P`.  So the image of `H` is a nonzero ideal of the simple ring `S`, and some `u ∈ H` maps
   to `1`.  Then `f t = u f t = f (u t)` with `u t ∈ H`, so `f` vanishes on `T ∩ P`.
3. The image of `T` is a left ideal of the semisimple ring `S`, hence `= S·ρ(t₀)` with `ρ(t) =
   ρ(t t₀)` for `t ∈ T`; so `f t = f (t t₀) = t f(t₀)`.

Only "the primitive factor `R/ann K` is simple Artinian for each minimal left ideal `K`" is used
from PI.  The rule cannot be raised to P-injective (`ℤ`), and PI cannot be dropped
(`ℚ·1 + FM_ω(ℚ(i))` is semiprime and not simple-injective).  No literature source for the rule
itself.  `T_100903_right` is the
mirror (`P_11`, `P_51` are symmetric).
-/

variable {R : Type u} [Ring R]

/-- **T_100903** (`0:11 ∧ 0:51 ⟹ 2:107`): *semiprime ∧ PI ⟹ left simple-injective.* -/
@[dart_ring_theorem]
theorem T_100903 : P_11 R ∧ P_51 R → P_107.left R :=
  fun ⟨h11, h51⟩ => SimpleInjectiveCMPI.P_107_left_of_P_11_of_P_51 h11 h51

/-- **T_100903, mirror** (`0:11 ∧ 0:51 ⟹ 3:107`). -/
theorem T_100903_right : P_11 R ∧ P_51 R → P_107.right R :=
  fun ⟨h11, h51⟩ => (SimpleInjectiveCMPI.P_107_left_and_right_of_P_11_of_P_51 h11 h51).2

end DartLean
