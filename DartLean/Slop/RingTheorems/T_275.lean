module

public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_253

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000275`: "ring is Noetherian on the right AND ring is semiprime `===>` ring is
nonsingular on the right".

`P_64` (Noetherian) and `P_73` (nonsingular) are plain `RingProperty`s carrying DART side code `3`
("on the right"), i.e. `.right` per this repo's convention; `P_11` (semiprime) is a
`SymmetricRingProperty` (side code `0`).

**Chain.** `T_10` (`LOG_000010`) gives right-Noetherian `⟹` right-Goldie (`P_86.right`), by
instantiating the left-handed statement `P_64.left → P_86.left` at `Rᵐᵒᵖ`. `T_253`
(`LOG_000253`) identifies, given semiprimeness, right-Goldie with "finite right uniform dimension
AND right nonsingular"; its `.mpr` direction, fed the right-Goldie fact just obtained and the
semiprime hypothesis, hands back right nonsingularity directly. -/
@[dart_ring_theorem]
theorem T_275 : P_64.right R ∧ P_11 R → P_73.right R := by
  rintro ⟨h64, h11⟩
  have h86 : P_86.right R := T_10 (R := Rᵐᵒᵖ) h64
  obtain ⟨-, h73, -⟩ := T_253.mpr ⟨h86, h11⟩
  exact h73

end DartLean
