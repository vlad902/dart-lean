module

public import DartLean.Slop.Injectivity.PInjectiveAnnihilatorACC

@[expose] public section

universe u

namespace DartLean

/-! # `T_100686` — P-injective (left) ∧ DCC annihilator (left) ∧ semiprime ⟹ semisimple

`P_90.left` is DCC on left annihilators, i.e. ACC on right annihilators.

**Proof** (`PInjACC.isSemisimpleRing`, in `PInjectiveAnnihilatorACC.lean`).  Write `S_r` for the
right socle.  Left P-injectivity says `r l(a) = aR`.
1. *Every `x ≠ 0` has a left multiple `yx ≠ 0` with `yxR` a minimal right ideal*: choose `y` with
   `yx ≠ 0` and `r(yx)` maximal (ACC on right annihilators).  If `yxt ≠ 0` and `c yx t = 0` but
   `c yx ≠ 0`, then `r(cyx) ⊋ r(yx)`, contradicting maximality; so `l(yxt) ⊆ l(yx)` and
   P-injectivity gives `yx ∈ yxtR`.  (Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 8.6(2),
   whose proof uses only this chain condition.)
2. *Brauer*: in a semiprime ring each minimal right ideal is `eR`, `e² = e`.
3. Choose an idempotent `f ∈ S_r` with `fR = r(1 - f)` maximal.  Every minimal right ideal `K` lies
   in `fR`: otherwise `(1 - f)K = gR` with `fg = 0`, and `h = f + g - gf` is an idempotent in `S_r`
   with `hR = fR + gR ⊋ fR`.
4. If `f ≠ 1`, step 1 gives `z = y(1 - f) ≠ 0` with `zR` minimal.  Every `rz` is `0` or generates a
   minimal right ideal, so `rz ∈ fR`, and `zf = 0` gives `zRz = 0`, so `z = 0` by semiprimeness.
   Hence `f = 1`, `S_r = R`, and `R` is semisimple.

Own proof (DaRT's publications were searched); step 1 is N–Y Lemma 8.6(2).
-/

/-- **T_100686**: a semiprime, left P-injective ring with ACC on right annihilators is semisimple. -/
@[dart_ring_theorem]
theorem T_100686 {R : Type u} [Ring R] : P_95.left R ∧ P_90.left R ∧ P_11 R → P_5 R :=
  fun ⟨h95, h90, h11⟩ => PInjACC.isSemisimpleRing h95 h90 h11

/-- Mirror of **T_100686**: right P-injective ∧ ACC on left annihilators ∧ semiprime ⟹ semisimple. -/
theorem T_100686_right {R : Type u} [Ring R] : P_95.right R ∧ P_90.right R ∧ P_11 R → P_5 R :=
  fun ⟨h95, h90, h11⟩ => (SymmetricRingProperty.symmetric_iff R P_5).mpr
    (T_100686 (R := Rᵐᵒᵖ) ⟨h95, h90, P_11.symmetric h11⟩)

end DartLean
