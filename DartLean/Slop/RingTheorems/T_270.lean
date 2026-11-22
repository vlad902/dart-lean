module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000270`: "ring is essential socle on the right AND ring is simple socle on the right
===> ring is uniform on the right".

`P_101` (essential socle), `P_98` (simple socle) and `P_105` (uniform) are all plain `RingProperty`s
carrying DART side code 3 ("on the right"), mirrored uniformly to `.left` by this repo's settled
left-handed convention.

Proof: as in `T_581`, the two hypotheses force `Soc(R)` to be contained in *every* nonzero left
ideal — `Soc(R) ⊓ K` is a submodule of the simple module `Soc(R)`, so it is `⊥` or `Soc(R)`, and
essentiality rules out `⊥`. Hence for nonzero `I`, `J` we get `⊥ ≠ Soc(R) ≤ I ⊓ J`. Simplicity of
`Soc(R)` also supplies the `Nontrivial R` conjunct of `P_105` (a simple module is nonzero, so `R`
has a nonzero element). -/
@[dart_ring_theorem]
theorem T_270 : P_101.left R ∧ P_98.left R → P_105.left R := by
  dsimp [P_101, P_98, P_105]
  rintro ⟨hess, hsimple⟩
  have hsocne : Ring.socle R ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R (Ring.socle R))
  -- the socle is contained in every nonzero left ideal
  have key : ∀ K : Ideal R, K ≠ ⊥ → Ring.socle R ≤ K := by
    intro K hK
    rcases hsimple.eq_bot_or_eq_top (Submodule.comap (Ring.socle R).subtype K) with h | h
    · exact absurd (by rw [← Submodule.map_comap_subtype, h, Submodule.map_bot]) (hess K hK)
    · have : Ring.socle R ⊓ K = Ring.socle R := by
        rw [← Submodule.map_comap_subtype, h, Submodule.map_subtype_top]
      exact inf_eq_left.mp this
  obtain ⟨x, _hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsocne
  refine ⟨⟨x, 0, hx0⟩, fun I J hI hJ hIJ => hsocne (le_bot_iff.mp ?_)⟩
  rw [← hIJ]
  exact le_inf (key I hI) (key J hJ)

end DartLean
