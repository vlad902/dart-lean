module

public import DartLean.Slop.Divisibility.PIRMininjective
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101885` — a left principal ideal ring is right mininjective

**Statement.**  *"ring is principal ideal ring on the left ===> ring is mininjective on the right"*
(`T_101885/LOG.yaml`, side codes `2:66 ⟹ 3:179`).  The zero ring has no minimal right ideal.

**Proof.**  Elementary, assembled from Johnson's decomposition; no published source is known
(neither Nicholson–Yousif, *Mininjective rings* (1997) nor *Quasi-Frobenius Rings* (2003) states
this).  See `DartLean/Slop/Divisibility/PIRMininjective.lean`.

1. (Johnson's decomposition, Jategaonkar, *Left Principal Ideal Rings*, LNM 123, Ch. II 4.1–4.2;
   `PIRSocleFactor.exists_primary_decomposition`.)  `R ≅ ∏ Bᵢ`, finitely many primary left PIRs.
2. Right mininjectivity passes to finite products (`MP_6_P_179`), so it suffices to treat each
   `B = Bᵢ`; if `B` has zero right socle it is vacuous, otherwise `B` is left Artinian
   (`PIRSocleFactor.isArtinianRing_of_primary`).
3. For left Artinian primary `B`, `B/W` is prime Artinian hence simple; a local idempotent `e` of
   `B` (`e ∉ W`) is therefore *full*, `B e B = B`, so `B` is Morita equivalent to the corner
   `A = eBe` (`Corner.corner_isMoritaEquivalent`), and right mininjectivity is a Morita invariant
   (`MP_1_P_179`).
4. `A` is local with nilpotent radical, and its principal left ideals form a chain, because the
   submodules of `B e` form a chain (`PIRSerial.chain_of_le_span`).
5. A local left chain ring with nilpotent radical `J` is right mininjective
   (`PIRMininjective.P_179_right_of_local_chain`): `x ∈ Jˢ ∖ Jˢ⁺¹` gives `Jˢ = A x`; if `x J = 0`
   then `Jˢ⁺¹ = A x J = 0`, so two nonzero elements `k, b` of the right socle have the same depth
   `s` and `A b = Jˢ = A k`, which is the elementwise form of right mininjectivity. -/

variable {R : Type u} [Ring R]

/-- **T_101885** (`LOG.yaml`, side codes `2:66 ⟹ 3:179`): *a left principal ideal ring is right
mininjective.* -/
@[dart_ring_theorem]
theorem T_101885 : P_66.left R → P_179.right R := fun h =>
  have : IsPrincipalIdealRing R := h
  PIRMininjective.P_179_right_of_isPrincipalIdealRing

end DartLean
