module

public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101902` — a left Artinian left mininjective ring is right Artinian

**Statement** (`T_101902/LOG.yaml`, side codes `2:63 ∧ 2:179 ⟹ 3:63`).

**Stronger statement** (`T_101902_2`, `T_101902/LOG_2.yaml`, side codes `2:179 ∧ 2:89 ∧ 2:101 ⟹ 3:63`;
both LOGs are kept because the engine cannot recover the contrapositives of the Artinian form from
the strong one).  The hypothesis "left Artinian" can be
weakened to `2:89 ∧ 2:101` (ACC on left annihilators and essential left socle): a left Artinian
ring has both (`DistributiveNoetherianDuo.P_89_left_of_noetherian`, `NY422.isEssential_socle`).
It is the mirror of `T_101873_artinian`.  `check_subsumption.py` reports the 3-hypothesis rule NEW.

**Proof.**  `MinInjArtinian.isArtinianRing_op_of_P_179`: by Shen–Chen, *A Note on Quasi-Frobenius
Rings*, arXiv:math/0504068, Lemma 2.11 (mirrored) the ring is semiprimary; then
Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Prop. 5.50 / Thm 5.52 (mirrored) put `r(J)` in a
finite sum of minimal right ideals, and the annihilator filtration
`r(Jᵐ⁺¹)/r(Jᵐ) ↪ Hom(Jᵐ/Jᵐ⁺¹, R)` finishes.  No published source states exactly this
conclusion: N–Y Thm 3.35 needs a min-PF condition, and Thm 3.7(1) gives only that the socle is
finitely generated. -/

variable {R : Type u} [Ring R]

/-- **T_101902_2** (`2:179 ∧ 2:89 ∧ 2:101 ⟹ 3:63`): *a left mininjective ring with ACC
on left annihilators and essential left socle is right Artinian.* -/
@[dart_ring_theorem]
theorem T_101902_2 : P_179.left R ∧ P_89.left R ∧ P_101.left R → P_63.right R :=
  fun ⟨hmi, h89, h101⟩ => MinInjArtinian.isArtinianRing_op_of_P_179 hmi h89 h101

/-- **T_101902** (`2:63 ∧ 2:179 ⟹ 3:63`): *a left Artinian left mininjective ring is right
Artinian.* -/
@[dart_ring_theorem]
theorem T_101902 : P_63.left R ∧ P_179.left R → P_63.right R := by
  rintro ⟨h63, hmi⟩
  have : IsArtinianRing R := h63
  have : IsNoetherianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr inferInstance
  exact T_101902_2 ⟨hmi, DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance,
    NY422.isEssential_socle⟩

end DartLean
