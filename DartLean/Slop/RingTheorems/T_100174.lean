module

public import DartLean.Slop.Distributive.UniserialSemiprimary
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100174` — a left serial semiprimary ring is left Artinian

**Source** (extended here, so not the rule's citation): G. Puninski, *Serial Rings*, Kluwer (2001), Corollary 1.31,
p. 13: a serial ring is right Artinian iff it is left Artinian.

**Generalization over the entry.**  T_100174 states *serial (both sides) ∧ right Artinian ⟹ left
Artinian*.  `T_100174` proves *left serial ∧ semiprimary ⟹ left Artinian* (side `2 ∧ 0 ⟹ 2`,
mirror included), which goes beyond Puninski's corollary: right seriality is not used, and right
Artinian is weakened to semiprimary.  The entry row is `T_100174_entry`.

Proof: write `R = ⨆ Uᵢ` with every `Uᵢ` a uniserial left ideal; `1` lies in a finite sub-sum, so
`R` is a finite sum of the `Uᵢ`.  Each `Uᵢ` is a uniserial module over a semiprimary ring, hence
Artinian (`isArtinian_of_chain_of_isSemiprimaryRing`: the factors `Jᵏ Uᵢ / Jᵏ⁺¹ Uᵢ` are semisimple
and uniserial, hence simple or zero).  (The independence of the `Uᵢ` is not needed.) -/

variable {R : Type u} [Ring R]

/-- **T_100174, generalized** (DaRT side codes `2 ∧ 0 ⟹ 2`): *left serial ∧ semiprimary ⟹ left
Artinian*. -/
@[dart_ring_theorem]
theorem T_100174 : P_77.left R ∧ P_20 R → P_63.left R := by
  rintro ⟨⟨ι, f, -, hsup, hchain⟩, h20⟩
  have : IsSemiprimaryRing R := h20
  have hf : ∀ i, IsArtinian R (f i) := fun i =>
    isArtinian_of_chain_of_isSemiprimaryRing _ fun A B => by
      rcases hchain i (A.map (f i).subtype) (B.map (f i).subtype)
        (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _) with hle | hle
      · exact Or.inl ((Submodule.map_le_map_iff_of_injective (f i).injective_subtype _ _).mp hle)
      · exact Or.inr ((Submodule.map_le_map_iff_of_injective (f i).injective_subtype _ _).mp hle)
  have h1 : (1 : R) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  have htop : (⨆ i ∈ s, f i) = ⊤ := (Ideal.eq_top_iff_one _).mpr hs
  have hA := isArtinian_biSup f hf s
  rw [htop] at hA
  exact isArtinian_of_linearEquiv Submodule.topEquiv

/-- **T_100174** as stated (Puninski, Cor. 1.31): *serial on both sides ∧ right Artinian ⟹ left
Artinian*. -/
theorem T_100174_entry : (P_77.left R ∧ P_77.right R) ∧ P_63.right R → P_63.left R := by
  rintro ⟨⟨hl, -⟩, h63⟩
  have : IsArtinianRing Rᵐᵒᵖ := h63
  have h20 : P_20 Rᵐᵒᵖ := (inferInstance : IsSemiprimaryRing Rᵐᵒᵖ)
  exact T_100174 ⟨hl, (P_20.symmetric_iff R).mpr h20⟩

end DartLean
