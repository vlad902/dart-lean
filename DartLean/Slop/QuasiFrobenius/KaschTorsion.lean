module

public import DartLean.Slop.RingProperties.P_81.Def

@[expose] public section

universe u

namespace DartLean

/-! # A torsion obstruction to the Kasch condition

`RING_000026`'s cell was closed by the observation that a Kasch ring must realise **every** simple
module as a minimal left ideal, so a simple module annihilated by `n` forces a nonzero left ideal
annihilated by `n`; if `n` acts injectively on `R` there is none.

The statement below is universe-polymorphic: any simple module with an
exponent that `R` itself does not have refutes `PROP_000081`.  It applies to `RING_000063`
(`R = ℤ ⋉ ℤ(2^∞)` is `3`-torsion-free, but `R ⧸ (3, ℤ(2^∞))` is a simple module of exponent `3`)
— DART's own reason: *"there is a simple ideal whose elements have order `q` for a prime other
than `p`, but this obviously can't embed into the ring."* -/

/-- **A ring with a simple module of exponent `n` on which `n` acts injectively is not Kasch.** -/
theorem not_P_81_of_nsmul_torsion {R : Type u} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] (hM : IsSimpleModule R M) {n : ℕ} (hMn : ∀ x : M, n • x = 0)
    (hR : ∀ i : R, n • i = 0 → i = 0) : ¬ P_81.left R := by
  intro h
  obtain ⟨I, hIsimple, ⟨e⟩⟩ := h M hM
  have hzero : ∀ j : I, j = 0 := by
    intro j
    have hj : n • j = 0 := by
      have hc := congrArg e (show n • e.symm j = 0 from hMn _)
      rwa [map_nsmul, map_zero, e.apply_symm_apply] at hc
    refine Subtype.ext (hR (j : R) ?_)
    have hc := congrArg (Subtype.val (p := fun x => x ∈ I)) hj
    simpa using hc
  obtain ⟨p, q, hpq⟩ := hIsimple.nontrivial.exists_pair_ne
  exact hpq ((hzero p).trans (hzero q).symm)

end DartLean
