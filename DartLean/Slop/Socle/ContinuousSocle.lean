module

public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.SimpleLeftSocle

@[expose] public section

universe u

namespace DartLean

/-! # Minimal left ideals of a left continuous ring

In a left continuous ring every minimal left ideal `R s` has `s R` a minimal right ideal
(`ContinuousSocle.exists_mul_eq`): every `s r ≠ 0` satisfies `s r t = s` for some `t`.

**Proof.**
1. *(C1)* `R s` is essential in a direct summand `D` of `R`.
2. Fix `r` with `s r ≠ 0`, and let `f : D → R`, `d ↦ d r`.  Its kernel misses `s`, so it meets
   the simple module `R s` trivially; as `R s` is essential in `D`, `f` is injective.
3. *(C2)* `f(D) = D r ≅ D` is therefore a direct summand of `R`, so the inverse
   `f(D) ≅ D` extends (through the projection onto `f(D)`) to a left-linear `φ : R → R`.
   Left-linearity makes `φ` right multiplication by `t = φ 1`, and `φ (s r) = s` gives
   `s r t = s`.

Consequently a left continuous ring with nonzero left socle has nonzero right socle
(`ContinuousSocle.P_100_right`).  This generalises Ara–Park / Nicholson–Yousif's lemma for left
continuous rings with finitely generated essential left socle.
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

/-- A left continuous ring with nonzero left socle has nonzero right socle. -/
theorem P_100_right (h92 : P_92.left R) (h100 : P_100.left R) : P_100.right R := by
  obtain ⟨W, hW⟩ := NonIBNSocle.exists_isAtom (R := R) h100
  obtain ⟨s, hsW, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  have hspan : Ideal.span {s} = W := by
    rcases hW.le_iff.mp ((Ideal.span_singleton_le_iff_mem W).mpr hsW) with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self s : s ∈ (⊥ : Ideal R)) (by simpa using hs0)
    · exact h
  exact SimpleSocle.socle_op_ne_bot_of_cyclic hs0
    (exists_mul_eq h92 (hspan ▸ hW))

end ContinuousSocle

end DartLean
