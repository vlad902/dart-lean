module

public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingTheorems.T_104
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingTheorems.T_390

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000391`: "ring is perfect on the right `<==>` ring is max ring on the right AND ring
is orthogonally finite AND ring is strongly π-regular".

**Sidedness.** `PROP_000082` (perfect) and `PROP_000148` (max ring) both carry DART side code `3`
("on the right"); `PROP_000039` (orthogonally finite) and `PROP_000045` (strongly π-regular) are
`symmetric: true` in DART. The rule is `P_82.right R ↔ P_148.right R ∧ P_39 R ∧ P_45 R`.

**Chain**, reusing `T_390` (Tuganbaev's characterization `P_82.right R ↔ P_46 R ∧ P_148.right R ∧
P_39 R`, where `P_46` is plain π-regular):

* `⟹`: `T_390.mp` supplies the `P_148.right`/`P_39` conjuncts directly; `T_104` (a one-sided
  perfect ring is strongly π-regular, via the powers case of Bass's Theorem P plus Dischinger's
  side-symmetry) supplies `P_45 R` from `P_82.right R`.
* `⟸`: `T_125` (Azumaya/Dischinger: strongly π-regular implies π-regular) downgrades `P_45 R` to
  `P_46 R`, and `T_390.mpr` repackages. -/
@[dart_ring_theorem]
theorem T_391 : P_82.right R ↔ P_148.right R ∧ P_39 R ∧ P_45 R := by
  constructor
  · intro h
    obtain ⟨_, hmax, horth⟩ := T_390.mp h
    exact ⟨hmax, horth, T_104 (Or.inr h)⟩
  · rintro ⟨hmax, horth, h45⟩
    exact T_390.mpr ⟨T_125 h45, hmax, horth⟩

end DartLean
