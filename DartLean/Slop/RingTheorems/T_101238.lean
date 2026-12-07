module

public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.SimpleLeftSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_101238` — left continuous ∧ nonzero left socle ⟹ nonzero right socle

**Proof.**  Let `R s` be a minimal left ideal of a left continuous ring `R`.  We show that `s R`
is a minimal right ideal, i.e. that `s ∈ s r R` whenever `s r ≠ 0`.

1. *(C1)* `R s` is essential in a direct summand `D` of `R`.
2. Fix `r` with `s r ≠ 0`, and let `f : D → R`, `d ↦ d r`.  Its kernel misses `s`, so it meets
   the simple module `R s` trivially; as `R s` is essential in `D`, `f` is injective.
3. *(C2)* `f(D) = D r ≅ D` is therefore a direct summand of `R`, so the inverse
   `f(D) ≅ D` extends (through the projection onto `f(D)`) to a left-linear `φ : R → R`.
   Left-linearity makes `φ` right multiplication by `t = φ 1`, and `φ (s r) = s` gives
   `s r t = s`.

Hence `s R` is a minimal right ideal (`SimpleSocle.socle_op_ne_bot_of_cyclic`), and in fact
`Soc(_R R) ⊆ Soc(R_R)`: every minimal left ideal `R s` has `s R` minimal.  Both the CS and the
C2 halves of left continuity are used, on left ideals; the quasi-continuous version of the rule
(C1 + C3) fails in DaRT's table.  No idempotent calculus, Jacobson radical or locality of `eRe`
is needed.  No
`Nontrivial` hypothesis is needed.

The mirror `T_101238_right` (right continuous ∧ nonzero right socle ⟹ nonzero left socle) is
the same theorem at `Rᵐᵒᵖ`.

**Citation.**  None: this project's own proof.  It generalises Ara–Park / Nicholson–Yousif's
lemma for left continuous rings with finitely generated essential left socle; we searched DaRT's
publications (continuous rings, socle) and found no statement of this rule.
-/

namespace ContinuousSocle

variable {R : Type u} [Ring R]

/-- **In a left continuous ring, a minimal left ideal `R s` has `s R` minimal**: every `s r ≠ 0`
regenerates `s` on the right. -/
theorem exists_mul_eq (h92 : P_92.left R) {s : R} (hs : IsAtom (Ideal.span {s} : Ideal R)) (r : R)
    (hsr : s * r ≠ 0) : ∃ t : R, s * r * t = s := by
  obtain ⟨hcs, hC2⟩ := h92
  obtain ⟨D, ⟨D', hDD'⟩, hess⟩ := hcs (Ideal.span {s})
  have hsD : s ∈ D := hess.le (Ideal.mem_span_singleton_self s)
  let f : D →ₗ[R] R := (LinearMap.mulRight R r).comp D.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hk
    have hk' : (LinearMap.ker f).map D.subtype ≠ ⊥ := by
      intro h
      exact hk (Submodule.map_injective_of_injective D.injective_subtype
        (h.trans (Submodule.map_bot _).symm))
    have hne := hess.2 _ (Submodule.map_subtype_le _ _) hk'
    have hle : Ideal.span {s} ≤ (LinearMap.ker f).map D.subtype := by
      rcases hs.le_iff.mp (inf_le_left : Ideal.span {s} ⊓ _ ≤ _) with h | h
      · exact absurd h hne
      · rw [← h]; exact inf_le_right
    obtain ⟨z, hz, hzs⟩ := hle (Ideal.mem_span_singleton_self s)
    apply hsr
    have hfz : f z = 0 := hz
    rw [← hzs]
    simpa [f] using hfz
  let e : D ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hinj
  obtain ⟨I', hII'⟩ := hC2 (LinearMap.range f) D ⟨D', hDD'⟩ ⟨e.symm⟩
  let φ : R →ₗ[R] R :=
    D.subtype ∘ₗ e.symm.toLinearMap ∘ₗ Submodule.projectionOnto _ I' hII'
  have hmem : s * r ∈ LinearMap.range f := ⟨⟨s, hsD⟩, rfl⟩
  have he : e ⟨s, hsD⟩ = ⟨s * r, hmem⟩ := Subtype.ext rfl
  have h1 : φ (s * r) = s := by
    have hp : Submodule.projectionOnto _ I' hII' (s * r) = ⟨s * r, hmem⟩ :=
      Submodule.projectionOnto_apply_left hII' ⟨s * r, hmem⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hp, ← he, e.symm_apply_apply]
    rfl
  refine ⟨φ 1, ?_⟩
  calc s * r * φ 1 = φ ((s * r) • (1 : R)) := by rw [map_smul]; rfl
    _ = s := by rw [smul_eq_mul, mul_one, h1]

end ContinuousSocle

/-- **T_101238** (side codes `2:92 ∧ 2:100 ⟹ 3:100`): a left continuous ring with nonzero left
socle has nonzero right socle. -/
@[dart_ring_theorem]
theorem T_101238 {R : Type u} [Ring R] : P_92.left R ∧ P_100.left R → P_100.right R := by
  rintro ⟨h92, h100⟩
  obtain ⟨W, hW⟩ := NonIBNSocle.exists_isAtom (R := R) h100
  obtain ⟨s, hsW, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  have hspan : Ideal.span {s} = W := by
    rcases hW.le_iff.mp ((Ideal.span_singleton_le_iff_mem W).mpr hsW) with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self s : s ∈ (⊥ : Ideal R)) (by simpa using hs0)
    · exact h
  exact SimpleSocle.socle_op_ne_bot_of_cyclic hs0
    (ContinuousSocle.exists_mul_eq h92 (hspan ▸ hW))

/-- **T_101238, mirror** (side codes `3:92 ∧ 3:100 ⟹ 2:100`): `T_101238` at `Rᵐᵒᵖ`. -/
theorem T_101238_right {R : Type u} [Ring R] : P_92.right R ∧ P_100.right R → P_100.left R :=
  fun h ↦ P_100.well_defined (RingEquiv.opOp R).symm (T_101238 (R := Rᵐᵒᵖ) h)

end DartLean
