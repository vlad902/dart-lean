module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.Excellence.NagataReducedCompletion

@[expose] public section

universe u

namespace DartLean

/-! # `T_100178` — a reduced local Nagata ring is analytically unramified

**Citation** (`T_100178/CITE.yaml`): M. Nagata, *Local Rings*, Interscience (1962),
Theorem (36.4), p. 131: a pseudo-geometric (= Nagata) reduced local ring is analytically
unramified.

**Generalization.**  T_100178 reads *local ∧ domain ∧ commutative ∧ Nagata ⟹ analytically
unramified*.  `T_100178` replaces *domain* by *reduced* (which is what Nagata's (36.4) states) and
drops *commutative* (implied by `P_140`).  `T_100178_domain` is the literal entry.

Proof: `P_140` gives a Noetherian universally Japanese ring, hence `IsNagata`
(`isNagata_of_universallyJapanese`); then `isReduced_localCompletion_of_isNagata_of_isReduced`
(Stacks 0331 for the domains `R ⧸ 𝔭`, `𝔭` minimal, plus flatness of `R → R^`). -/

variable {R : Type u} [Ring R]

/-- **`T_100178`** (T_100178, generalized from domain to reduced): a reduced local Nagata ring is
analytically unramified. -/
@[dart_ring_theorem]
theorem T_100178 :
    P_140 R ∧ P_23 R ∧ P_10 R → P_120 R :=
  fun ⟨hN, hloc, hred⟩ => by
  obtain ⟨hcomm, hJ, hNoeth⟩ := hN
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hNoeth
  have : IsLocalRing R := hloc
  have : IsReduced R := hred
  obtain ⟨_, hJ'⟩ := hJ
  exact ⟨hcomm, inferInstance,
    isReduced_localCompletion_of_isNagata_of_isReduced (isNagata_of_universallyJapanese hJ')⟩

/-- The literal T_100178 row: a local Nagata commutative domain is analytically unramified. -/
theorem T_100178_domain (hloc : P_23 R) (hd : P_8 R) (_ : P_1 R) (hN : P_140 R) : P_120 R :=
  have : IsDomain R := hd
  T_100178 ⟨hN, hloc, (show IsReduced R from inferInstance)⟩

end DartLean
