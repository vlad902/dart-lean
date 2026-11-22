module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.ChainConditions.CommACCSocleArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100128` — commutative + ACC⊥ + f.g. essential socle ⟹ Artinian

**Citation** (`T_100128/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS Math. Surveys and Monographs 65 (1999), Theorem 7.10 (Faith
[91A]), p. 140: a commutative ring with ACC on annihilators and finitely generated essential
("f.e.") socle is Artinian.  Faith gives no proof there; the argument formalized in
`DartLean/Slop/ChainConditions/CommACCSocleArtinian.lean` is a reconstruction (Mewborn–Winton nilpotence of
`I = ann(soc)`, then the annihilator filtration `ann(Iⁱ)`).

**Statement vs entry.**  The theorem is the entry.  Only the left-hand hypotheses are used
(`T_100128_left`); for a commutative ring each one-sided property equals its mirror, so this is no
real generalization.  Both hypotheses `P_99` and `P_101` are needed: `ℤ × 𝔽₂` and the idealization
`k ⋉ V` (`dim_k V = ∞`) are the counterexamples. -/

variable {R : Type u} [Ring R]

/-- Left-hand form of `T_100128`: only the `.left` hypotheses are used. -/
theorem T_100128_left (hc : P_1 R) (hacc : P_89.left R) (hess : P_101.left R)
    (hfg : P_99.left R) : P_63.left R ∧ P_63.right R := by
  have hart : P_63.left R :=
    CommACCSocle.isArtinianRing_of_comm_of_acc_of_socle hc hacc hess hfg
  exact ⟨hart, RingProperty.right_of_isMulCommutative hc hart⟩

/-- **T_100128** (not a DaRT `LOG` id; rule in `T_100128/LOG.yaml`): Faith, *Rings and Things*,
Theorem 7.10, p. 140 — a commutative ring with ACC on annihilators and finitely generated essential
socle is Artinian.  Stated exactly as the entry. -/
@[dart_ring_theorem]
theorem T_100128 : P_1 R ∧ (P_89.left R ∧ P_89.right R) ∧ (P_101.left R ∧ P_101.right R) ∧
    (P_99.left R ∧ P_99.right R) → P_63.left R ∧ P_63.right R :=
  fun ⟨hc, ⟨hacc, _⟩, ⟨hess, _⟩, ⟨hfg, _⟩⟩ => T_100128_left hc hacc hess hfg

end DartLean
