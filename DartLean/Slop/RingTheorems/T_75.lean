module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.ChainConditions.LocalIdempotents

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **Serial ⟹ semiperfect**, the left-handed branch of `LOG_000075`.

If `R = ⨁ᵢ fᵢ` is an internal direct sum of uniserial left ideals, then `R` is semiperfect.

The decomposition of `1` along the family, `1 = ∑ᵢ aᵢ` with `aᵢ ∈ fᵢ`, consists of idempotents
(`exists_idempotents_of_iSupIndep`), and each `aᵢ` is a **local** idempotent: the left ideals
contained in `R aᵢ ≤ fᵢ` form a chain, so for `a` in the corner `aᵢ R aᵢ` one of `R a`,
`R (aᵢ - a)` is all of `R aᵢ`, i.e. `a` or `aᵢ - a` is left invertible in the corner
(`isLocalIdempotent_of_chain`).  Anderson–Fuller, *Rings and Categories of Modules*, Thm. 27.6
— proved in `DartLean/Slop/ChainConditions/LocalIdempotents.lean` as `isSemiperfectRing_of_sum_local` — then says
that `R` is semiperfect. -/
theorem T_75_of_left (h : P_77.left R) : P_25 R := by
  dsimp [P_77, P_25, P_24] at h ⊢
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  obtain ⟨s, a, hmem, hidem, hsum⟩ := exists_idempotents_of_iSupIndep hindep hsup
  have hlsum : (s.toList.map a).sum = 1 := by rw [Finset.sum_map_toList]; exact hsum
  have hloc : ∀ y ∈ s.toList.map a, y = 0 ∨ IsLocalIdempotent y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hiS : i ∈ s := Finset.mem_toList.mp hi
    by_cases h0 : a i = 0
    · exact Or.inl h0
    refine Or.inr (isLocalIdempotent_of_chain (hidem i hiS) h0 ?_)
    have hle : (Ideal.span {a i} : Ideal R) ≤ f i :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmem i))
    exact fun J K hJ hK => hchain i J K (hJ.trans hle) (hK.trans hle)
  obtain ⟨hart, hlift⟩ :=
    isSemiperfectRing_iff_isArtinianRing.mp (isSemiperfectRing_of_sum_local hloc hlsum)
  exact ⟨hart, P25.liftRad_iff.mpr fun x hx => hlift x hx⟩

/-- `LOG_000075` (`variety = 0`, `app = "ring"`, `active = true`):
"ring is serial on the left or right **===>** ring is semiperfect".

Raw DART: `hyps = ring_deduced("has", 4, 77)`, `concs = ring_deduced("has", 0, 25)`. Side code
`4` = "on the left **or** right", so — per this repo's convention for disjunctive
hypotheses — the hypothesis is spelled `P_77.left R ∨ P_77.right R`. `PROP_000077` (serial) is
recorded `symmetric = false`, hence a plain `RingProperty`; `PROP_000025` (semiperfect) is
`symmetric = true` and is a `SymmetricRingProperty` here, so the conclusion is `P_25 R` with no
suffix. Because the conclusion is symmetric, the disjunction transports cleanly: the right branch
is `T_75_of_left` instantiated at `R := Rᵐᵒᵖ` followed by `P_25.symmetric_iff`.

## Mathematical content (why the rule is true)

Write `R = ⨁ᵢ Uᵢ` with each `Uᵢ` a uniserial left ideal. Since `1` lies in the sum, only finitely
many `Uᵢ` are nonzero and `R = U₁ ⊕ ⋯ ⊕ Uₙ`, with `1 = e₁ + ⋯ + eₙ` a decomposition into
orthogonal idempotents and `Uᵢ = R eᵢ`. Each `Uᵢ` is a *cyclic* module whose submodule lattice is
a chain, so its proper submodules have a largest element (the union of the proper submodules
cannot contain the generator), i.e. `Uᵢ` has a unique maximal submodule; a module whose submodule
lattice is a chain with a largest proper element has local endomorphism ring
`End(Uᵢ) ≅ eᵢ R eᵢ`. So the `eᵢ` are *local idempotents*, and a ring with `1` a finite sum of
orthogonal local idempotents is semiperfect (Anderson–Fuller, *Rings and Categories of Modules*,
Thm. 27.6; Lam, *A First Course in Noncommutative Rings*, §23–25; Nicholson–Yousif,
*Quasi-Frobenius Rings*, §B). Equivalently `R ⧸ J(R) ≅ ⨁ᵢ Uᵢ/J Uᵢ` is a finite direct sum of
simple modules, hence semisimple and in particular Artinian, and idempotents lift because each
`eᵢ R eᵢ` is local.

## Status

Fully proved. All the mathematical content is `T_75_of_left`, which reduces to
`isSemiperfectRing_of_sum_local` (Anderson–Fuller 27.6) in `DartLean/Slop/ChainConditions/LocalIdempotents.lean`;
`T_75` itself only performs the left/right bookkeeping on top of that single lemma. -/
@[dart_ring_theorem]
theorem T_75 : P_77.left R ∨ P_77.right R → P_25 R := by
  rintro (h | h)
  · exact T_75_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P_25).mpr (T_75_of_left (R := Rᵐᵒᵖ) h)

end DartLean
