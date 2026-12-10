module

public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101902` — a left mininjective ring with ACC on left annihilators and essential left
socle is right Artinian

**Statement** (side codes `2:179 ∧ 2:89 ∧ 2:101 ⟹ 3:63`).  In particular a left Artinian left
mininjective ring is right Artinian (`T_101902_artinian`): a left Artinian ring has ACC on left
annihilators and essential left socle (`DistributiveNoetherianDuo.P_89_left_of_noetherian`,
`NY422.isEssential_socle`).  It is the mirror of `T_101873_artinian`.

**Proof.**  `MinInjArtinian.isArtinianRing_op_of_P_179`: by Shen–Chen, *A Note on Quasi-Frobenius
Rings*, arXiv:math/0504068, Lemma 2.11 (mirrored) the ring is semiprimary; then
Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Prop. 5.50 / Thm 5.52 (mirrored) put `r(J)` in a
finite sum of minimal right ideals, and the annihilator filtration
`r(Jᵐ⁺¹)/r(Jᵐ) ↪ Hom(Jᵐ/Jᵐ⁺¹, R)` finishes.  No published source states exactly this
conclusion: N–Y Thm 3.35 needs a min-PF condition, and Thm 3.7(1) gives only that the socle is
finitely generated. -/

variable {R : Type u} [Ring R]

/-- **T_101902** (`2:179 ∧ 2:89 ∧ 2:101 ⟹ 3:63`): *a left mininjective ring with ACC
on left annihilators and essential left socle is right Artinian.* -/
@[dart_ring_theorem]
theorem T_101902 : P_179.left R ∧ P_89.left R ∧ P_101.left R → P_63.right R :=
  fun ⟨hmi, h89, h101⟩ => MinInjArtinian.isArtinianRing_op_of_P_179 hmi h89 h101

/-- A left Artinian left mininjective ring is right Artinian. -/
theorem T_101902_artinian : P_63.left R ∧ P_179.left R → P_63.right R := by
  rintro ⟨h63, hmi⟩
  have : IsArtinianRing R := h63
  have : IsNoetherianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr inferInstance
  exact T_101902 ⟨hmi, DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance,
    NY422.isEssential_socle⟩

end DartLean
