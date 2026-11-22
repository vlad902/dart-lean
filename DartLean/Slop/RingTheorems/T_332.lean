module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingTheorems.T_1
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_126
public import DartLean.Slop.RingTheorems.T_149
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.RingTheorems.T_335
public import DartLean.Slop.RingTheorems.T_380
public import DartLean.Slop.RingTheorems.T_390

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000332` (no citation recorded upstream): *"ring is Artinian on the left and right
AND ring is commutative AND ring is directly irreducible `===>` ring is local."*

Raw DART: `hyps = ring_deduced("has",1,63) AND ring_deduced("has",0,1) AND ring_deduced("has",0,38)`,
`concs = ring_deduced("has",0,23)`. Side `1` on `P_63` is the two-sided conjunction; `P_1`, `P_38`,
`P_23` all carry side `0` and are `SymmetricRingProperty`s.

**Extra hypothesis (flag).** `[Nontrivial R]` is required, and is not implied by DART's hypotheses:
the zero ring is Artinian, commutative, and vacuously directly irreducible (its only idempotent is
`0 = 1`, satisfying "only central idempotents are `0` and `1`"), but is not local (`IsLocalRing`
extends `Nontrivial`). This is exactly the zero-ring gap already flagged on `T_380`'s own docstring
for `LOG_000380`/`LOG_000239`/`LOG_000462`.

**Chain**, composing the `derived_from` set:

1. `T_335` (`LOG_000335`, forward direction: commutative Artinian `⟹` coherent ∧ perfect, both
   sides) gives `P_82.left R` (left perfect) from `P_63.left R` (Artinian) and `P_1 R`
   (commutative).
2. `T_390` (`LOG_000390`, via its left-handed core `T_390_mirror`: perfect `⟺` π-regular ∧ max
   ring ∧ orthogonally finite) extracts `P_46 R` (π-regular) from `P_82.left R`.
3. `T_126` (`LOG_000126`, π-regular `⟹` exchange) turns `P_46 R` into `P_47 R`.
4. `T_1` (`LOG_000001`, commutative `⟹` duo, both sides), `T_112` (`LOG_000112`, duo `⟹`
   semicommutative) and `T_180` (`LOG_000180`, semicommutative `⟹` Abelian) chain from `P_1 R` to
   `P_40 R` (every idempotent central).
5. `T_149` (`LOG_000149`, strongly connected `⟺` Abelian ∧ directly irreducible) combines `P_40 R`
   with the given `P_38 R` to give `P_37 R` (strongly connected).
6. `T_380` (`LOG_000380`, over `[Nontrivial R]`: exchange ∧ strongly connected `⟺` local) combines
   `P_47 R` and `P_37 R` to close the goal. -/
@[dart_ring_theorem]
theorem T_332 [Nontrivial R] :
    (P_63.left R ∧ P_63.right R) ∧ P_1 R ∧ P_38 R → P_23 R := by
  rintro ⟨⟨hartL, -⟩, hcomm, hdi⟩
  have hperf : P_82.left R := (T_335_forward hartL hcomm).2
  have hreg : P_46 R := (T_390_mirror.mp hperf).1
  have hexch : P_47 R := T_126 hreg
  have hduo := T_1 hcomm
  have hsc : P_32 R := T_112 (Or.inl hduo.1)
  have habel : P_40 R := T_180 hsc
  have hsconn : P_37 R := T_149.mpr ⟨habel, hdi⟩
  exact T_380.mp ⟨hexch, hsconn⟩

end DartLean
