module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.RingTheorems.T_1
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_127
public import DartLean.Slop.RingTheorems.T_130
public import DartLean.Slop.RingTheorems.T_149
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.RingTheorems.T_239
public import DartLean.Slop.RingTheorems.T_539
public import DartLean.Slop.RingTheorems.T_540
public import DartLean.Slop.RingTheorems.T_543

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000547`: *"ring is `π`-regular AND ring is commutative `===>` ring is not torch."*

`PROP_000046` (π-regular), `PROP_000001` (commutative) and `PROP_000167` (torch) all carry DART
side code `0` and are `SymmetricRingProperty`s (`P_46 R`, `P_1 R`, `P_167 R`), so no `.left`/`.right`
decoration is involved.

**Proof, by contradiction.** Suppose `htorch : P_167 R`. Ten already-formalized theorems combine:

1. `T_539` (`LOG_000539`, torch `⟹` `?`-ring): `h175 : P_175 R`.
2. `T_543` (`LOG_000543`, `?`-ring `⟹` directly irreducible): `hdi : P_38 R`.
3. `T_1` (`LOG_000001`, commutative `⟹` duo on both sides) then `T_112` (`LOG_000112`, duo `⟹`
   semicommutative) then `T_180` (`LOG_000180`, semicommutative `⟹` Abelian) chain commutativity
   down to `hab : P_40 R` (every idempotent is central — trivially true for a commutative ring,
   routed here through the same three theorems the redundancy certificate names).
4. `T_149` (`LOG_000149`, strongly connected `⟺` Abelian ∧ directly irreducible), used backwards
   on `hab`/`hdi`, gives `hconn : P_37 R`.
5. `T_127` (`LOG_000127`, π-regular `⟹` Zorn) then `T_130` (`LOG_000130`, Zorn `⟺` `I₀` ∧ nil
   radical) give `hI0 : P_48 R`.
6. `T_239` (`LOG_000239`, `I₀` ∧ strongly connected `⟹` local), fed `hI0`/`hconn`,
   gives `hlocal : P_23 R`. Its `[Nontrivial R]` side condition is discharged from the torch
   witness itself: DART's torch clause 2 supplies a prime ideal `P ≠ ⊥`, and any nonzero element
   of `P` already makes `R` nontrivial.
7. `T_540` (`LOG_000540`, local `⟹` not `?`-ring) gives `¬ P_175 R`, contradicting `h175` from
   step 1. -/
@[dart_ring_theorem]
theorem T_547 : P_46 R ∧ P_1 R → ¬ P_167 R := by
  rintro ⟨hreg, hcomm⟩
  intro htorch
  have h175 : P_175 R := T_539 htorch
  have hdi : P_38 R := T_543 h175
  have hduo : P_84.left R ∧ P_84.right R := T_1 hcomm
  have hsemi : P_32 R := T_112 (Or.inl hduo.1)
  have hab : P_40 R := T_180 hsemi
  have hconn : P_37 R := T_149.mpr ⟨hab, hdi⟩
  have hzorn : P_49 R := T_127 hreg
  have hI0 : P_48 R := (T_130.mp hzorn).1
  have hnt : Nontrivial R := by
    have htorch' := htorch
    dsimp only [P_167] at htorch'
    obtain ⟨_, _, ⟨_, _, _, hP0, _, _, _⟩, _, _⟩ := htorch'
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    exact ⟨0, x, fun h => hx0 h.symm⟩
  have := hnt
  have hlocal : P_23 R := T_239 ⟨hI0, hconn⟩
  exact T_540 hlocal h175

end DartLean
