module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Socle.Brauer

@[expose] public section

universe u

namespace DartLean

/-! # `T_100070` — a semiprime Abelian ring is simple-injective

**Citation** (`T_100070/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Example 6.5, p. 133: *"every semiprime ring with all
idempotents central is right and left simple injective."*

**Strengthening.**  The natural first form would be *reduced ⟹ simple-injective*.  The proof
only uses that a reduced ring is semiprime and Abelian, so the rule is stated with those two
hypotheses.  This is strictly weaker: DaRT's `RING_000112`, `ℚ⟨a,b⟩/(a²)`, is semiprime and
Abelian but not reduced.  The reduced form follows from DaRT's existing rules (reduced ⟹ semiprime,
reduced ⟹ Abelian).

Proof (left-handed): let `f : T → R` have simple image `S`.  By Brauer's lemma
(`exists_isIdempotentElem_of_isAtom`) `S = R e` with `e` idempotent, and `e` is central.  For
`x ∈ T`, `f x ∈ R e` gives `f x = f x * e = e * f x = f (e x)`, and `e x = x e ∈ T ⊓ S`.  If
`e ∉ T` then `T ⊓ S < S`, so `T ⊓ S = 0` and `f = 0`, contradicting simplicity.  Otherwise
`f x = f (x • e) = x * f e`, so `f` is right multiplication by `f e`. -/

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_100070`**: a semiprime Abelian ring is (left) simple-injective. -/
theorem P_107_left_of_semiprime_of_abelian (hsemi : P_11 R) (hab : P_40 R) : P_107.left R := by
  intro T f hS
  rw [isSimpleModule_iff_isAtom] at hS
  obtain ⟨e, he, -, hSe⟩ := exists_isIdempotentElem_of_isAtom hsemi hS
  -- every value of `f` is fixed by `e`, on either side
  have hfe : ∀ x : T, f x * e = f x := fun x => by
    have hx : f x ∈ Ideal.span ({e} : Set R) := hSe ▸ LinearMap.mem_range_self f x
    obtain ⟨b, hb⟩ := mem_span_singleton_iff.mp hx
    rw [← hb, mul_assoc, he.eq]
  have hfx : ∀ x : T, f x = f ⟨x * e, by simpa [hab e he x] using T.smul_mem e x.property⟩ := fun x => by
    have h1 : (⟨x * e, by simpa [hab e he x] using T.smul_mem e x.property⟩ : T) = e • x :=
      Subtype.ext (by simp [hab e he x])
    rw [h1, map_smul, smul_eq_mul, hab e he (f x), hfe]
  by_cases heT : e ∈ T
  · refine ⟨LinearMap.toSpanSingleton R R (f ⟨e, heT⟩), fun x hx => ?_⟩
    rw [toSpanSingleton_apply_mul, hfx ⟨x, hx⟩]
    have h2 : (⟨x * e, by simpa [hab e he x] using T.smul_mem e hx⟩ : T) = x • ⟨e, heT⟩ := rfl
    rw [h2, map_smul, smul_eq_mul]
  · -- `T ⊓ S` is a proper submodule of the atom `S`, hence zero, so `f = 0`
    have hbot : T ⊓ LinearMap.range f = ⊥ := by
      refine hS.2 _ (lt_of_le_of_ne inf_le_right fun h => heT ?_)
      have : e ∈ T ⊓ LinearMap.range f := by
        rw [h, hSe]
        exact Ideal.mem_span_singleton_self e
      exact this.1
    refine absurd (eq_bot_iff.mpr fun y hy => ?_) hS.1
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    have hxe : x * e ∈ T ⊓ LinearMap.range f := by
      refine ⟨by simpa [hab e he x] using T.smul_mem e x.property, ?_⟩
      rw [hSe]
      exact mem_span_singleton_iff.mpr ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hxe
    rw [hfx x, Submodule.mem_bot]
    convert f.map_zero

/-- **T_100070** (DaRT side codes `0 ⟹ 1`): *semiprime ∧ Abelian ⟹ simple-injective on both sides*. -/
@[dart_ring_theorem]
theorem T_100070 : P_11 R ∧ P_40 R → P_107.left R ∧ P_107.right R := by
  rintro ⟨hsemi, hab⟩
  exact ⟨P_107_left_of_semiprime_of_abelian hsemi hab,
    P_107_left_of_semiprime_of_abelian (P_11.symmetric hsemi) (P_40.symmetric hab)⟩

end DartLean
