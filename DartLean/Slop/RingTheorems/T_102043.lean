module

public import DartLean.Slop.ChainConditions.PerfectDualHelpers
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_102043` — left perfect and left dual imply semiprimary

**Statement.** `P_82.left R ∧ P_91.left R → P_20 R`: a left perfect ring whose
left ideals are all left annihilators is semiprimary.

No published source for this statement is known; the proof is this project's own.

**Proof sketch.** Write `J = J(R)`, and assume for contradiction that `J` is not nilpotent, so
`J^n ≠ 0` for every `n`.

1. Let `W = ⋃_{k ≥ 1} r(J^k)`. Left duality gives
   `J^n W ≥ J^n r(J^{n+1}) ≠ 0` for every `n`: otherwise `J^n ≤ l(r(J^{n+1})) = J^{n+1}`,
   contradicting left T-nilpotence (Nakayama).
2. Right-translate `W` by elements of `J` as long as unboundedness
   (`∀ n, J^n A ≠ 0`) is preserved. Left T-nilpotence stops the process, giving an unbounded
   left ideal `A ⊆ W` with `∀ a ∈ J, ∃ n, J^n A a = 0`.
3. A semiperfect decomposition `1 = ∑ e_i` into local idempotents yields an unbounded right
   translate `A = A f` at one local idempotent `f`. Every element of `A` satisfies `x f = x`,
   and `f b ∈ J` whenever `u ≠ 0`, `u b = 0`, and `u = u f` (the local idempotent property).
4. Put `H = ⋂ₙ J^n A` and let `G_n` be the part of `J^n A / H` annihilated by `J`.
   Every layer is nonzero by Nakayama, and every nonzero layer contains a nonzero element
   killed by `J`: a lift lies in `W`, so take the last nonzero action by a power of `J`.
   The `G_n` have zero intersection. Over the semisimple ring `R ⧸ J`, choose a complement
   to `G_{n+1}` in each `G_n`. These complements form a direct sum, with nonzero summands
   at arbitrarily large depths. Map each nonzero summand nontrivially into `R ⧸ J` and
   extend the resulting map to the submodule of `A / H` killed by `J`. The images of
   the `G_n` stabilize because `R ⧸ J` is Artinian, so they share a nonzero element `z`.
5. Pull the kernel back to a left ideal `I ⊆ A`. Given a lift `v` of `z`, left duality
   gives `b` with `I b = 0` and `v b ≠ 0`. Every layer contains a lift `w` of `z`,
   so `w b = v b`. If `f b ∉ J`, right multiplication by `b` is injective on `A`
   by the local idempotent property. Then every such `w` equals `v`, putting `v` in
   `H`, where its image is zero. Thus `f b ∈ J`, and the terminal bound makes
   `w b = w (f b) = 0` for sufficiently deep `w`.

Hence `J` is nilpotent and `R` is semiprimary. -/

variable {R : Type u} [Ring R]

/-- **T_102043** (side codes `2:82 ∧ 2:91 ⟹ 0:20`): *left perfect ∧ left dual ⟹ semiprimary*. -/
@[dart_ring_theorem]
theorem T_102043 : P_82.left R ∧ P_91.left R → P_20 R := by
  rintro ⟨h82, h91⟩
  have hLP : IsLeftPerfectRing R := (P_82_left_iff_tc).mp h82
  exact ⟨hLP.isSemisimpleRing,
    PerfectDual.isNilpotent_jacobson_of_leftPerfect_of_leftDual hLP h91⟩

end DartLean
