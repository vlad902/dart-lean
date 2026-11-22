module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100683` — ¬IBN ∧ nonzero socle (right) ⟹ ¬DCC annihilator (right)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Stated for left ideals (the theorem applies it to `Rᵐᵒᵖ`).  Let `W` be a minimal left ideal of a
ring without IBN.  If finitely many `u₁, …, uₙ ∈ W` had `l(u₁, …, uₙ) = l(W)`, the ring
`R / l(W)` would embed as a left module in `Wⁿ`, hence be left Noetherian and have IBN, and IBN
pulls back along `R → R / l(W)` (`NonIBNSocle.invariantBasisNumber_of_ann`; this replaces the
Jacobson density theorem).  So for every finite `F ⊆ W` some `a ∈ l(F)`
does not kill `W`, and as `l(F) w` is `0` or `W` we get `0 ≠ w ∈ W` with `a w = w`.  Iterating,
`w₀, w₁, …` give a strictly descending chain of left annihilators `l(w₀, …, w_{k-1})`
(`a_k` lies in the `k`-th but not the `(k+1)`-st).  Read in `Rᵐᵒᵖ` this is the failure of DCC on
right annihilators (DaRT's `PROP_000090` sentence, side 3).
-/

namespace T100683

variable {R : Type u} [Ring R]

theorem core (hsoc : Ring.socle R ≠ ⊥) (hnot : ¬ InvariantBasisNumber R) : ¬ P_90.toPred R := by
  obtain ⟨W, hW⟩ := NonIBNSocle.exists_isAtom hsoc
  obtain ⟨w, a, -, hw0, haw, hann⟩ := NonIBNSocle.exists_seq hW hnot
  intro h90
  obtain ⟨n, hn⟩ := h90 (fun k => {x : R | ∀ y ∈ w '' {j | j < k}, x * y = 0})
    (fun k => ⟨_, rfl⟩) (by
      rintro k x hx y ⟨j, hj, rfl⟩
      exact hx _ ⟨j, Nat.lt_succ_of_lt hj, rfl⟩)
  have h1 : a n ∈ {x : R | ∀ y ∈ w '' {j | j < n}, x * y = 0} := by
    rintro _ ⟨j, hj, rfl⟩
    exact hann j n hj
  have h2 := hn h1 _ ⟨n, Nat.lt_succ_self n, rfl⟩
  exact hw0 n (by rw [← haw n, h2])

end T100683

/-- **T_100683**: a ring without IBN and with nonzero right socle fails DCC on right annihilators. -/
@[dart_ring_theorem]
theorem T_100683 {R : Type u} [Ring R] :
    ¬ P_44 R ∧ P_100.right R → ¬ P_90.right R :=
  fun ⟨h44, h100⟩ => T100683.core h100 fun h => h44 (MulOpposite.invariantBasisNumber_iff.mp h)

/-- **T_100683, mirror**: no IBN ∧ nonzero left socle ⟹ no DCC on left annihilators. -/
theorem T_100683_left {R : Type u} [Ring R] (h44 : ¬ P_44 R) (h100 : P_100.left R) :
    ¬ P_90.left R :=
  T100683.core h100 h44

end DartLean
