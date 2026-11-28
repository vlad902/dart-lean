module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.Slop.Excellence.SemilocalGRingJ2
public import DartLean.Slop.Radicals.SemilocalRefutations

@[expose] public section

universe u

namespace DartLean

/-! # `T_638` — a semilocal G-ring is quasi-excellent

DART `LOG_000638`: *"ring is commutative AND ring is semilocal AND ring is Grothendieck ===> ring
is quasi-excellent"*.

**Citation** (DaRT `CITE_000743`): H. Matsumura, *Commutative Ring Theory*, Cambridge Studies
in Advanced Mathematics 8 (1986), §32, remark after the definition of excellent ring, p. 260:
for a semilocal Noetherian ring the G-ring condition (2) implies the J-2 condition (3).
Matsumura only asserts it; the proof is EGA IV 7.8.3 (ii).

**Proof.**  `isJ2_of_isGrothendieckRing_of_finite_maximal` (`DartLean/Slop/Excellence/SemilocalGRingJ2.lean`):
for a finite type `R`-algebra `A`, the maps `A → A ⊗[R] (R_𝔪)^∧` (finitely many `𝔪`) are flat
with regular fibres (the G-ring hypothesis plus Stacks 0381), jointly surjective on `Spec`, and
their targets are J-1 (complete local rings are J-2, Stacks 07PJ); regularity ascends along them
and descends at minimal primes of the fibres, so the singular locus of `A` is a finite union of
closed sets (`DartLean/Slop/Excellence/FlatRegularLocusDescent.lean`).

Matsumura's "Noetherian" is not a hypothesis here: it is part of Grothendieck (`T_465`).  The
commutativity hypothesis is not used: `P_133` is commutative-only.
-/

variable {R : Type u} [Ring R]

/-- DART `LOG_000638` (side codes `0 ∧ 0 ∧ 0 ⟹ 0`): *commutative ∧ semilocal ∧ Grothendieck ⟹
quasi-excellent*. -/
@[dart_ring_theorem]
theorem T_638 : P_1 R ∧ P_24 R ∧ P_133 R → P_135 R := by
  rintro ⟨-, h24, ⟨hcomm, hG⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hfin : {m : Ideal R | m.IsMaximal}.Finite := by
    by_contra hinf
    exact SemilocalRefute.not_P_24_of_infinite_maximal hinf h24
  exact ⟨hcomm, hG, isJ2_of_isGrothendieckRing_of_finite_maximal R hG hfin⟩

end DartLean
