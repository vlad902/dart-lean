module

public import DartLean.Slop.Framework.LocalFamilyProducts

@[expose] public section

universe u

namespace DartLean

/-! # `T_100356` — analytically normal ⟹ analytically unramified

**Citation** (`T_100356/CITE.yaml`): W. Heinzer, C. Rotthaus and S. Wiegand, *Integral Domains
inside Noetherian Power Series Rings: Constructions and Examples*, Mathematical Surveys and
Monographs 259, American Mathematical Society (2021), Definitions 3.20 and the remark following
them: a normal ring is reduced, so an analytically normal local ring is analytically unramified.

**Generalization over the entry.**  T_100356 reads *commutative ∧ local ∧ Noetherian (both sides) ∧
analytically normal ⟹ analytically unramified*.  With DaRT's literal definitions (which this repo
follows: `P_119`, `P_120` carry no Noetherian hypothesis, and `P_119` already contains
commutativity and locality) none of the extra hypotheses is needed, so the theorem is the bare
`P_119 ⟹ P_120`.  Proof: the completion is a normal ring, normal rings are locally domains hence
reduced (`IsNormalRing.isReduced`), see `P_120_of_P_119`. -/

/-- **T_100356** (generalized): analytically normal ⟹ analytically unramified, with no commutative,
local or Noetherian hypothesis beyond those built into `P_119`. -/
@[dart_ring_theorem]
theorem T_100356 {R : Type u} [Ring R] (h : P_119 R) : P_120 R :=
  P_120_of_P_119 h

end DartLean
