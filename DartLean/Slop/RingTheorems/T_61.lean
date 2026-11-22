module

public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000061`: "ring is Rickart on the right ===> ring is nonsingular on the right".

Both properties are plain `RingProperty`s and are read on the left, per this repo's convention.
Unfolded, the hypothesis says every left annihilator `ann(x) = {r | r * x = 0}` is a direct
summand of `R`, and the conclusion says the left singular ideal vanishes, i.e. `ann(x)` essential
forces `x = 0`.

The argument: pick a complement `p` of `ann(x)`. Since `ann(x) ⊓ p = ⊥` and `ann(x)` is
essential, `p = ⊥`; codisjointness then gives `ann(x) = ⊤`, so `1 * x = 0`, i.e. `x = 0`. -/
@[dart_ring_theorem]
theorem T_61 : P_72.left R → P_73.left R := by
  dsimp [P_72, P_73, RingProperty.left]
  intro h x hx
  obtain ⟨p, hp⟩ := h x
  have hker : LinearMap.ker (LinearMap.mulRight R x) = leftAnnihilator {x} := by
    ext y
    simp
  rw [hker] at hp
  -- Essentiality of `ann x` plus disjointness from `p` forces `p = ⊥`.
  have hpbot : p = ⊥ := by
    by_contra hne
    exact hx p hne (by simpa [disjoint_iff] using hp.disjoint)
  -- Hence `ann x` is codisjoint with `⊥`, i.e. all of `R`, so `1 * x = 0`.
  have htop : leftAnnihilator {x} = ⊤ := by
    have hcod := hp.codisjoint
    rw [hpbot] at hcod
    simpa [codisjoint_iff] using hcod
  have h1 : (1 : R) ∈ leftAnnihilator {x} := htop ▸ trivial
  simpa using h1

end DartLean
