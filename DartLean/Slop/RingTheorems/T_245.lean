module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.RingTheorems.T_86
public import DartLean.Slop.RingTheorems.T_87
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_95
public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.RingTheorems.T_136
public import DartLean.Slop.RingTheorems.T_262
public import DartLean.Slop.RingTheorems.T_270
public import DartLean.Slop.RingTheorems.T_380
public import DartLean.Slop.RingTheorems.T_458

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000245`: *"ring is commutative AND ring is essential socle on the right AND ring is
self-injective on the right AND ring is simple socle on the right `===>` ring is cogenerator ring
on the right."*

`PROP_000101` (essential socle), `PROP_000080` (self-injective) and `PROP_000098` (simple socle)
all carry DART side code `3` ("on the right"), and so does the conclusion `PROP_000102`
(cogenerator ring); `PROP_000001` (commutative) carries side code `0`. Per this repo's side-code
convention, side `3` maps directly onto `.right`, so the statement below is literally

> `R` commutative, `Soc(_R R)` essential, `R` self-injective, `Soc(_R R)` simple `⟹` `R` is a
> right cogenerator ring.

**Why commutativity trivializes the sidedness.** Since `R` is commutative,
`RingProperty.left_iff_right_of_isMulCommutative` converts every `.right` hypothesis/conclusion
above to the corresponding `.left` one (via `RingEquiv.toOpposite R : R ≃+* Rᵐᵒᵖ`, the identity
map read as a ring isomorphism), so the whole rule reduces to its `.left` reading, where the
composed theorems below are all already stated.

**The chain**, composing ten already-formalized theorems:

1. `T_270` (`LOG_000270`, essential socle ∧ simple socle `⟹` uniform): the hypotheses on the
   socle give `P_105.left R`, i.e. `R` is uniform (as a nonzero ring — `Nontrivial R` is extracted
   here from the simple socle being nonzero).
2. `T_458` (`LOG_000458`, CS ∧ strongly connected `⟺` uniform), used **backwards**: uniformity
   gives back `P_37 R`, "strongly connected" (only trivial idempotents).
3. `T_89` (`LOG_000089`, self-injective `⟹` continuous) then `T_136` (`LOG_000136`, continuous
   `⟹` semiregular) then `T_131` (`LOG_000131`, semiregular `⟹` exchange) chain self-injectivity
   down to `P_47 R`, the exchange condition.
4. `T_380` (`LOG_000380`, exchange ∧ strongly connected `⟺` local), used forwards on the outputs
   of steps 2–3, gives `P_23 R`, i.e. `R` is local.
5. `T_95` (`LOG_000095`, local `⟹` top simple Artinian) then `T_262` (`LOG_000262`, top simple
   Artinian `⟹` semilocal) give `P_24 R`, semilocality.
6. `T_86` (`LOG_000086`, PF `⟺` essential socle ∧ self-injective ∧ semilocal), used **backwards**
   with the essential-socle hypothesis, self-injectivity, and the semilocality from step 5, gives
   `P_78.left R`, i.e. `R` is a (left) pseudo-Frobenius ring.
7. `T_87` (`LOG_000087`, PF `⟺` right Kasch ∧ left cogenerator ring), used forwards, extracts the
   cogenerator half: `P_102.left R`.

Converting that `.left` conclusion back to `.right` via commutativity finishes the proof. The `[Nontrivial R]`
side conditions of `T_380`/`T_458` are discharged internally from the simple-socle hypothesis. -/
@[dart_ring_theorem]
theorem T_245 :
    P_1 R ∧ P_101.right R ∧ P_80.right R ∧ P_98.right R → P_102.{u}.right R := by
  rintro ⟨hcomm, hEss, hSI, hSS⟩
  have hcommMul : IsMulCommutative R := hcomm
  have hEssL : P_101.left R := (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr hEss
  have hSIL : P_80.left R := (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr hSI
  have hSSL : P_98.left R := (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr hSS
  -- `R` is nontrivial: the simple socle is nonzero.
  have hSSL' : IsSimpleModule R (Ring.socle R) := hSSL
  have hne : Ring.socle R ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R (Ring.socle R))
  obtain ⟨x, -, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnt : Nontrivial R := ⟨0, x, fun h => hx0 h.symm⟩
  have := hnt
  -- uniform, from essential + simple socle
  have huniform : P_105.left R := T_270 ⟨hEssL, hSSL⟩
  -- strongly connected, from uniform via `T_458` backwards
  have hstrong : P_37 R := (T_458_mirror (R := R)).mpr huniform |>.2
  -- exchange, from self-injective via continuous, semiregular
  have hcont : P_92.left R := T_89 hSIL
  have hsemireg : P_50 R := T_136 (Or.inl hcont)
  have hexch : P_47 R := T_131 hsemireg
  -- local, from exchange + strongly connected
  have hlocal : P_23 R := (T_380 (R := R)).mp ⟨hexch, hstrong⟩
  -- semilocal, from local via top simple Artinian
  have htsA : P_30 R := T_95 hlocal
  have hsemilocal : P_24 R := T_262 htsA
  -- pseudo-Frobenius, from essential socle + self-injective + semilocal
  have hpf : P_78.left R := (T_86 (R := R)).mpr ⟨hEssL, hSIL, hsemilocal⟩
  -- cogenerator ring, the second half of PF
  have hcogL : P_102.{u}.left R := ((T_87 (R := R)).mp hpf).2
  exact (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mp hcogL

end DartLean
