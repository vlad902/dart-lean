module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.Injectivity.SimpleInjectiveCMPI

@[expose] public section

universe u

namespace DartLean

/-! # `T_100902` — commutative ∧ Cohen–Macaulay ∧ simple socle ⟹ simple-injective

**Proof** (`SimpleInjectiveCMPI.P_107_left_of_isCohenMacaulayRing`).  Let `f : T → R` have simple
image `R s`, so `𝔪 = ann(s)` is maximal.
1. `𝔪 R_𝔪 = ann(s/1)` is an associated prime of the Cohen–Macaulay local ring `R_𝔪`, hence minimal
   (`associatedPrimes_self_eq_minimalPrimes`), so `R_𝔪` is Artinian local.
2. Its socle is `R_𝔪 · s/1`: an element `y/w` killed by `𝔪 R_𝔪` gives `v y` killed by `𝔪` for one
   `v ∉ 𝔪`, so `v y` lies in `soc R = R s` (simple socle).  So `R_𝔪` is quasi-Frobenius (`T_266`),
   hence self-injective, hence an injective `R`-module.
3. Extending `T → R → R_𝔪` and clearing denominators modulo `𝔪` (the descent of T_100422) gives
   `f(x) = x c`.

Only "Noetherian, and every maximal associated prime is minimal" is used from Cohen–Macaulay.  CM
cannot be dropped (`k[x,y]/(x², xy)`: simple socle `kx`, embedded prime, `y ↦ x` does not extend),
and simple socle cannot be weakened to nonzero socle (`k[x,y]/(x,y)²`).  No literature source.  Since `R` is
commutative the side is immaterial; `T_100902_right` is the mirror.
-/

variable {R : Type u} [Ring R]

/-- **T_100902** (`0:1 ∧ 0:117 ∧ 2:98 ⟹ 2:107`): *commutative ∧ Cohen–Macaulay ∧ simple socle ⟹
simple-injective.* -/
@[dart_ring_theorem]
theorem T_100902 : P_1 R ∧ P_117 R ∧ P_98.left R → P_107.left R := by
  rintro ⟨h1, h117, h98⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, hrest⟩ := h117
  have : IsNoetherianRing R := hrest.1
  have : IsCohenMacaulayRing R := hrest.2
  exact SimpleInjectiveCMPI.P_107_left_of_isCohenMacaulayRing h98

/-- **T_100902, mirror** (`0:1 ∧ 0:117 ∧ 3:98 ⟹ 3:107`). -/
theorem T_100902_right : P_1 R ∧ P_117 R ∧ P_98.right R → P_107.right R := by
  rintro ⟨h1, h117, h98⟩
  exact T_100902 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_1).mp h1,
    (SymmetricRingProperty.symmetric_iff R P_117).mp h117, h98⟩

end DartLean
