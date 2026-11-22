module

public import DartLean.Slop.Injectivity.PInjectiveAnnihilatorACC
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100687` — P-injective (left) ∧ DCC annihilator (left) ⟹ nonzero socle (right)

`P_90.left` is DCC on left annihilators, i.e. ACC on right annihilators.

**Proof** (`PInjACC.socle_op_ne_bot`).  Choose `y ≠ 0` with `r(y)` maximal among right
annihilators of nonzero elements.  If `yt ≠ 0`, `c y t = 0` and `c y ≠ 0`, then `r(cy) ⊋ r(y)`,
contradicting maximality; so `l(yt) ⊆ l(y)`, and left P-injectivity (`r l(a) = aR`) gives
`y ∈ ytR`.  Hence `yR` is a minimal right ideal.  This is Nicholson–Yousif, *Quasi-Frobenius
Rings*, Lemma 8.6(2), with `x = 1`; that lemma assumes `R` right Noetherian but its proof uses only
ACC on right annihilators.  Own proof (DaRT's publications were searched).

`Nontrivial R` is needed (the zero ring is P-injective with ACC but has zero socle); DaRT assumes
nontrivial rings.
-/

/-- **T_100687**: a nontrivial left P-injective ring with ACC on right annihilators has nonzero right
socle. -/
@[dart_ring_theorem]
theorem T_100687 {R : Type u} [Ring R] [Nontrivial R] : P_95.left R ∧ P_90.left R → P_100.right R :=
  fun ⟨h95, h90⟩ => PInjACC.socle_op_ne_bot h95 h90

/-- Mirror of **T_100687**: right P-injective ∧ ACC on left annihilators ⟹ nonzero left socle. -/
theorem T_100687_right {R : Type u} [Ring R] [Nontrivial R] :
    P_95.right R ∧ P_90.right R → P_100.left R :=
  fun h => (RingProperty.left_iff_right_op R).mpr (T_100687 (R := Rᵐᵒᵖ) h)

end DartLean
