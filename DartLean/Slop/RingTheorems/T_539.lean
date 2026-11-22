module

public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Distributive.Arithmetical

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000539`: *"ring is torch `===>` ring is ?-ring."*

`PROP_000167` ⟹ `PROP_000175`, both side code `0`, both `commutative_only` and `symmetric`
(`SymmetricRingProperty.ofCommRingProperty`), so no sidedness is involved and the
commutativity witness is simply passed through.

DART's two definitions line up clause by clause:

| torch (`P_167`) | ?-ring (`P_175`) |
|---|---|
| 4) `R` is Bezout, 5) every `Rₘ` is an almost maximal valuation ring | 1) `R` is arithmetical |
| 2) unique nonzero minimal prime `P`, uniserial | 2) same |
| `R ⧸ P` is an h-local domain | 3) `R ⧸ P` is a domain and h-local |
| 1) `R` is not local | 4) same |

Only the first row needs an argument. Rather than going through Bezout, we use torch's clause
5 directly: an almost maximal valuation ring is in particular *uniserial*, so every
localization `Localization.AtPrime m` at a maximal ideal has a linearly ordered ideal lattice,
and **Jensen's theorem** (`distrib_iff_forall_localization_total`, proved in
`DartLean/Slop/Distributive/Arithmetical.lean`) turns that into the distributive-ideal-
lattice form in which `P_159` is stated.

The h-local clauses match on the nose: `Torch.IsHLocalDomain` is by definition
`IsDomain ∧ IsHLocal`, the same pair `P_175` asks for. -/
@[dart_ring_theorem]
theorem T_539 : P_167 R → P_175 R := by
  dsimp [P_167, P_175]
  rintro ⟨hcomm, hnotlocal, ⟨P, hPprime, hPmin, hP0, hPuni, hPdom, hPhl⟩, _hbez, hlocal⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, ?_, ⟨P, hP0, hPprime, hPmin, hPuni, hPdom, hPhl⟩, hnotlocal⟩
  refine ⟨hcomm, (distrib_iff_forall_localization_total R).mpr fun m hm => (hlocal m hm).1⟩

end DartLean
