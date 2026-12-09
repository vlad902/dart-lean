module

public import DartLean.Slop.Distributive.DualSemiperfect
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.Socle.SemiArtinianComparability
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_95.Def

/-! # Strongly connected left distributive dual rings with nonzero right socle are local

A nonzero right socle contains a minimal right ideal; choose a generator `a`. Left
duality gives right principal injectivity (`T_475`), hence mininjectivity on `Rᵐᵒᵖ`,
which turns `a` into the generator of a minimal *left* ideal `R · a.unop` (Nicholson–Yousif,
*Quasi-Frobenius Rings*, Lemma 2.21(a), as formalized in `MinInjKasch`). Left distributivity
and left duality then isolate this simple module in a local central factor
(`DistributiveDual.exists_local_projection`): there is a nonzero central idempotent `e`
with `e * a.unop = a.unop` and a surjection `π : R →+* B` onto a local ring such that
`π x = π y → e * x = e * y`. Strong connectedness (`P_37`, "all idempotents are `0` or `1`")
forces `e = 1`; then `π` is injective, so `R` is ring-isomorphic to the local factor `B`.

The mirror rule swaps all three one-sided hypotheses. No published source for this exact
implication is known; the ingredients are standard results. -/

@[expose] public section

namespace DartLean

open MulOpposite DistributiveDual

universe u

variable {R : Type u} [Ring R]

/-- A left dual, left distributive, strongly connected ring with nonzero right socle is local. -/
@[dart_ring_theorem]
theorem T_101816 : P_91.left R ∧ P_104.left R ∧ P_37 R ∧ P_100.right R → P_23 R := by
  rintro ⟨hdual, hd, h37, hsoc⟩
  obtain ⟨a, haAtom⟩ := SemiArtinianComparability.exists_atom_span (Q := Rᵐᵒᵖ) hsoc
  have ha0 : a ≠ 0 := by simpa using haAtom.ne_bot
  have haSoc : a ∈ Ring.socle Rᵐᵒᵖ :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr haAtom) (Ideal.mem_span_singleton_self a)
  let s : R := a.unop
  have hs0 : s ≠ 0 := fun h => ha0 (unop_injective h)
  have hpinj := T_475 hdual
  have hsLeft : IsAtom (Ideal.span {s} : Ideal R) :=
    MinInjKasch.isAtom_unop_of_isAtom (MinInjKasch.minInjective_of_P_95 hpinj) haAtom
  have hsSoc : op s ∈ Ring.socle Rᵐᵒᵖ := by simpa [s] using haSoc
  obtain ⟨e, B, _, _, π, he, _, hes, hπ, hproj⟩ :=
    exists_local_projection hd hdual hsLeft hsSoc
  have he0 : e ≠ 0 := by
    intro h
    apply hs0
    rw [← hes, h, zero_mul]
  have he1 : e = 1 := by
    rcases h37 e he with h | h
    · exact (he0 h).elim
    · exact h
  have hinj : Function.Injective π := by
    intro x y hxy
    simpa [he1] using hproj x y hxy
  let φ : R ≃+* B := RingEquiv.ofBijective π ⟨hinj, hπ⟩
  exact φ.symm.isLocalRing

/-- The opposite-ring version: right dual, right distributive, strongly connected, nonzero left
socle. -/
theorem T_101816_left :
    P_91.right R ∧ P_104.right R ∧ P_37 R ∧ P_100.left R → P_23 R := by
  rintro ⟨hdual, hd, h37, hsoc⟩
  exact (P_23.symmetric_iff' R).mpr
    (T_101816 (R := Rᵐᵒᵖ)
      ⟨hdual, hd, (P_37.symmetric_iff' R).mp h37, (RingProperty.left_iff_right_op R).mp hsoc⟩)

end DartLean
