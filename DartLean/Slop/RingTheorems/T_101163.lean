module

public import DartLean.Slop.Socle.TopSimpleSocleFG
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101163` — top simple ∧ left simple-injective ⟹ finitely generated left socle

**Proof.**  Let `S = Soc(_R R)`; if `S = 0` there is nothing to prove.  Otherwise split
`S = W ⊕ N` with `W` a minimal left ideal and let `π : S → R` be the projection onto `W`
(`TopSimpleSocleFG.exists_proj`).  Its image `W` is simple, so left simple-injectivity extends
`π` to `R → R`, i.e. `π(s) = s r` for some `r`.  Then `S r = W` is finitely generated, and
`w r = w` for `0 ≠ w ∈ W`, so `r ∉ J(R)`.  By the top simple socle dichotomy
(`TopSimpleSocleFG.socle_fg_of_map_mulRight_fg`: `1 = ∑ sᵢ r tᵢ`, so `S = ∑ (S r) tᵢ`), `S` is
finitely generated.

No source is known for "top simple" / "simple-injective" socle results; the argument is this project's own (the semilocal analogue is
already derivable in DaRT, but top simple rings need not be semilocal).  Both hypotheses and the
conclusion are left-handed; the mirror holds by the same proof, so `symmetric: false`. -/

open TopSimpleSocleFG

variable {R : Type u} [Ring R]

/-- **Top simple ∧ left simple-injective ⟹ finitely generated left socle.** -/
theorem T_101163_left (h29 : P_29 R) (h107 : P_107.left R) : P_99.left R := by
  change (Ring.socle R).FG
  by_cases hS : Ring.socle R = ⊥
  · rw [hS]; exact Submodule.fg_bot
  obtain ⟨f, hf, w, hw0, hfw⟩ := exists_proj hS
  obtain ⟨g, hg⟩ := h107 (Ring.socle R) f hf
  have hmul : ∀ x (hx : x ∈ Ring.socle R), x * g 1 = f ⟨x, hx⟩ := fun x hx => by
    rw [← hg x hx]
    simpa using (g.map_smul x 1).symm
  have hmap : Submodule.map (LinearMap.mulRight R (g 1)) (Ring.socle R) = LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hmul x hx).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, hmul x x.property⟩
  refine socle_fg_of_map_mulRight_fg h29 (a := g 1) ?_ ?_
  · refine notMem_jacobson_of_mul_eq_self hw0 ?_
    rw [hmul w w.property, hfw]
  · rw [hmap]
    exact fg_of_isSimpleModule _ hf

/-- The mirror: top simple ∧ right simple-injective ⟹ finitely generated right socle. -/
theorem T_101163_right (h29 : P_29 R) (h107 : P_107.right R) : P_99.right R :=
  T_101163_left (R := Rᵐᵒᵖ) (P_29.symmetric h29) h107

/-- **T_101163** (`T_101163/LOG.yaml`): `T_101163_left` as a tagged row. -/
@[dart_ring_theorem]
theorem T_101163 : P_29 R ∧ P_107.left R → P_99.left R := fun ⟨h29, h⟩ => T_101163_left h29 h

end DartLean
