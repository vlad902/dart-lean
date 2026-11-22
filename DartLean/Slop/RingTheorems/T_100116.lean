module

public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.RingProperties.P_24.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100116` — Kasch + DCC on annihilators ⟹ semilocal

**Citation** (`T_100116/CITE.yaml`): B. Stenström, *Rings of Quotients*, Grundlehren 217,
Springer (1975), Chap. XI Exercise 16(ii), p. 243: a right Kasch ring with DCC on right
annihilators is semilocal (`A ⧸ J` semisimple Artinian).

**Statement vs entry.**  The theorem is the entry (right-handed hypotheses).  The core
(`KaschNonsingular.isArtinianRing_quotient_jacobson_of_kasch_of_dcc`) is left-handed; the mirror
holds, so `LOG.yaml` has `symmetric: false`.

Proof (left form): left Kasch makes every maximal left ideal `T = l(y)`.  DCC on left
annihilators gives `a₁, …, aₙ` with each `l(aᵢ)` maximal and `l(a₁, …, aₙ)` minimal among such;
minimality forces `l(a₁, …, aₙ) ⊆ T` for every maximal `T`, so `J = l(a₁, …, aₙ)` and
`R ⧸ J ↪ ∏ R ⧸ l(aᵢ)`, a finite product of simple modules. -/

variable {R : Type u} [Ring R]

/-- Left-handed form of `T_100116`. -/
theorem T_100116_left : P_81.left R ∧ P_90.left R → P_24 R := fun ⟨hk, hd⟩ =>
  KaschNonsingular.isArtinianRing_quotient_jacobson_of_kasch_of_dcc hk hd

/-- **T_100116** (not a DaRT `LOG` id; rule in `T_100116/LOG.yaml`): Stenström, *Rings of Quotients*,
XI Exercise 16(ii) — a right Kasch ring with DCC on right annihilators is semilocal. -/
@[dart_ring_theorem]
theorem T_100116 : P_81.right R ∧ P_90.right R → P_24 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_24).mpr (T_100116_left (R := Rᵐᵒᵖ) h)

end DartLean
