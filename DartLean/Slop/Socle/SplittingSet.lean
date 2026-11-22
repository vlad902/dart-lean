module

public import DartLean.Slop.Socle.LoewySeries
public import Mathlib.RingTheory.FiniteLength

@[expose] public section

universe u

namespace DartLean

/-! # Splitting sets of idempotents and semi-Artinian rings

A **splitting set** of a ring `R` is a set `T` of nonzero elements each of which is the sum of two
orthogonal idempotents that again lie in `T`. (A nonempty splitting set is the same thing as an
"idempotent tree": a binary tree of nonzero idempotents, each the orthogonal sum of its two
children.)

The main result, `IsSplittingSet.eq_empty_of_semiArtinian`, is that a left semi-Artinian ring has
no nonempty splitting set; `eq_empty_of_semiArtinian_right` is the right-handed version.
Equivalently, every Boolean algebra of commuting idempotents of a semi-Artinian ring is
superatomic.

**Proof.** By Loewy induction (`semiArtinian_induction`, a Zorn stand-in for the Loewy series) it
suffices to push a proper two-sided ideal `I` missing `T` up to a larger two-sided ideal missing
`T`. Take the preimage `K` of the (nonzero, two-sided) socle of `R ⧸ I`. If some `g ∈ T` lay in
`K`, then in `R ⧸ I` the image of `T` is a splitting set (its elements are nonzero because `T`
misses `I`) with an element `ḡ` in the socle. Then `R ḡ` is a cyclic semisimple module, hence
Artinian, so among the left ideals `R h` (`h` in the image of `T`, `h ∈ R ḡ`) there is a minimal
one; but `h = c + d` gives `R c ⊊ R h` (`c = c h`, and `h = a c` would force `d = h d = a c d = 0`),
a contradiction. -/

/-- A **splitting set**: every member is nonzero and is the sum of two orthogonal idempotents
which are again members. -/
def IsSplittingSet {R : Type*} [Ring R] (T : Set R) : Prop :=
  ∀ g ∈ T, g ≠ 0 ∧ ∃ c ∈ T, ∃ d ∈ T,
    c * c = c ∧ d * d = d ∧ c * d = 0 ∧ d * c = 0 ∧ g = c + d

namespace IsSplittingSet

variable {R : Type u} [Ring R] {T : Set R}

/-- Every member `g` of a splitting set has a member `c` with `R c ⊊ R g`. -/
theorem exists_span_lt (hT : IsSplittingSet T) {g : R} (hg : g ∈ T) :
    ∃ c ∈ T, Ideal.span {c} < Ideal.span {g} := by
  obtain ⟨-, c, hc, d, hd, hcc, hdd, hcd, hdc, rfl⟩ := hT g hg
  refine ⟨c, hc, lt_of_le_not_ge ?_ ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨c, by rw [mul_add, hcc, hcd, add_zero]⟩
  · intro hle
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
    have : d = a * c * d := by rw [ha, add_mul, hcd, hdd, zero_add]
    rw [mul_assoc, hcd, mul_zero] at this
    exact (hT d hd).1 this

/-- The image of a splitting set under a ring hom is a splitting set, provided no member is
sent to `0`. -/
theorem image {S : Type*} [Ring S] (hT : IsSplittingSet T) (f : R →+* S)
    (hf : ∀ g ∈ T, f g ≠ 0) : IsSplittingSet (f '' T) := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨-, c, hc, d, hd, hcc, hdd, hcd, hdc, rfl⟩ := hT g hg
  refine ⟨hf _ hg, f c, ⟨c, hc, rfl⟩, f d, ⟨d, hd, rfl⟩, ?_, ?_, ?_, ?_, map_add f c d⟩ <;>
    simp only [← map_mul, hcc, hdd, hcd, hdc, map_zero]

/-- A splitting set of `R` gives one of `Rᵐᵒᵖ`. -/
theorem op (hT : IsSplittingSet T) : IsSplittingSet (MulOpposite.op '' T) := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨hg0, c, hc, d, hd, hcc, hdd, hcd, hdc, rfl⟩ := hT g hg
  refine ⟨fun h => hg0 (by simpa using congrArg MulOpposite.unop h), MulOpposite.op c, ⟨c, hc, rfl⟩, MulOpposite.op d, ⟨d, hd, rfl⟩,
    ?_, ?_, ?_, ?_, MulOpposite.op_add c d⟩ <;>
    simp only [← MulOpposite.op_mul, hcc, hdd, hcd, hdc, MulOpposite.op_zero]

/-- No member of a splitting set lies in the socle. -/
theorem not_mem_socle (hT : IsSplittingSet T) {g : R} (hg : g ∈ T)
    (hs : g ∈ Ring.socle R) : False := by
  set N : Ideal R := Ideal.span {g} with hN
  have hNle : N ≤ Ring.socle R := by rw [hN, Ideal.span_le]; simpa using hs
  have hNss : IsSemisimpleModule R N :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hNle)
      (Submodule.inclusion_injective hNle)
  have hfin : Module.Finite R N := by
    rw [Module.Finite.iff_fg, hN]; exact Submodule.fg_span_singleton g
  have hart : IsArtinian R N := inferInstance
  set F : Ideal R → Submodule R N := Submodule.comap N.subtype
  obtain ⟨_, ⟨h, ⟨hhT, hhN⟩, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule R N)).has_min
    ((fun h : R => F (Ideal.span {h})) '' {h : R | h ∈ T ∧ Ideal.span {h} ≤ N}) ⟨_, ⟨g, ⟨hg, le_rfl⟩, rfl⟩⟩
  obtain ⟨c, hcT, hlt⟩ := hT.exists_span_lt hhT
  refine hmin (F (Ideal.span {c})) ⟨c, ⟨hcT, hlt.le.trans hhN⟩, rfl⟩ ?_
  refine lt_of_le_not_ge (Submodule.comap_mono hlt.le) fun hle => hlt.not_ge ?_
  have := Submodule.map_mono (f := N.subtype) hle
  simp only [F, Submodule.map_comap_subtype] at this
  rwa [inf_eq_right.mpr hhN, inf_eq_right.mpr (hlt.le.trans hhN)] at this

/-- **A left semi-Artinian ring has no nonempty splitting set.** -/
theorem eq_empty_of_semiArtinian (hsa : P_177.left R) (hT : IsSplittingSet T) : T = ∅ := by
  by_contra hne
  obtain ⟨g₀, hg₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  have key := semiArtinian_induction (R := R) (fun I => ∀ g ∈ T, g ∉ I)
    (fun g hg hg0 => (hT g hg).1 ((Submodule.mem_bot R).mp hg0))
    (fun c hc hdir hcI g hg hgc => by
      obtain ⟨J, hJc, hgJ⟩ := (Submodule.mem_sSup_of_directed hc hdir).mp hgc
      exact (hcI J hJc).2 g hg hgJ)
    (fun I hI2 hIT hItop => by
      have := hI2
      have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
      set π := Ideal.Quotient.mk I
      have hsaQ := p177_quotient I hsa
      have hsoc := socle_ne_bot_of_semiArtinian hsaQ
      refine ⟨Ideal.comap π (Ring.socle (R ⧸ I)), lt_of_le_of_ne ?_ ?_, inferInstance, ?_⟩
      · intro x hx
        simp [Ideal.mem_comap, π, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      · intro heq
        obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : x ∈ Ideal.comap π (Ring.socle (R ⧸ I)) := hy
        rw [← heq] at hx
        exact hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      · intro g hg hgK
        have hT' := hT.image π fun g hg h0 => hIT g hg (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        exact hT'.not_mem_socle ⟨g, hg, rfl⟩ hgK)
  exact key g₀ hg₀ Submodule.mem_top

/-- **A right semi-Artinian ring has no nonempty splitting set.** -/
theorem eq_empty_of_semiArtinian_right (hsa : P_177.right R) (hT : IsSplittingSet T) :
    T = ∅ := by
  have := eq_empty_of_semiArtinian hsa hT.op
  simpa using this

end IsSplittingSet

end DartLean
