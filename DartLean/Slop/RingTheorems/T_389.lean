module

public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_390

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000389`: "ring is perfect on the right `<==>` ring is max ring on the right AND ring
is semilocal".

**Sidedness.** `PROP_000082` (perfect) and `PROP_000148` (max ring) both carry DART side code `3`
("on the right"), i.e. `.right` directly; `PROP_000024` (semilocal) is `symmetric: true` in DART,
so no suffix. The rule is `P_82.right R ↔ P_148.right R ∧ P_24 R`.

**Chain.**

* `⟹`: `T_390` (Tuganbaev's π-regular/orthogonally-finite/max-ring characterization of right
  perfect rings, *Rings Close to Regular*, Remark 26.5) supplies the `P_148.right R` conjunct
  directly out of `P_82.right R`; `T_105`'s right-handed form `T_105_right` (Bass's *definition*
  of a perfect ring, unfolded) supplies the `P_24 R` conjunct.
* `⟸`: `T_388` (Hamsher's theorem) upgrades the max-ring hypothesis `P_148.right R` to
  `P_97.right R` (right T-nilpotence of `J(R)`), and `T_105_right` repackages
  `P_97.right R ∧ P_24 R` as `P_82.right R`. -/
@[dart_ring_theorem]
theorem T_389 : P_82.right R ↔ P_148.right R ∧ P_24 R := by
  constructor
  · intro h
    exact ⟨(T_390.mp h).2.1, (T_105_right.mp h).2⟩
  · rintro ⟨hmax, hsemi⟩
    exact T_105_right.mpr ⟨T_388 hmax, hsemi⟩

end DartLean
