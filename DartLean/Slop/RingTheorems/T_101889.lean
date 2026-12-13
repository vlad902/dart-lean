module

public import DartLean.Slop.Injectivity.ReversibleMininjective
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

open RevMin IdealHomExtension

variable {R : Type u} [Ring R]

/-! # `T_101889`: a reversible left simple-injective ring is right mininjective

*"ring is reversible AND ring is simple-injective on the left ===> ring is mininjective on the
right"* (`T_101889/LOG.yaml`, side codes `0:35 ∧ 2:107 ⟹ 3:179`).

**Proof.** No published source is known; the proof is this project's own.  If `R` is not right
mininjective, `RevMin.exists_setup` gives `k, y` with `Rk ∩ Ry = 0`.  On `T = Rk ⊕ Ry` the
projection `f(a k + b y) = a k` has simple image `Rk`, so extends to `R → R`, i.e. right
multiplication by some `c` with `k c = k`, `y c = 0`.  Then `k (1 - c) = 0`, so `(1 - c) y = 0`, and
`y c = 0` gives `c y = 0` (reversible), whence `y = (1 - c) y + c y = 0`. -/

theorem exists_projection {k y : R} (h : Setup k y) :
    ∃ (T : Ideal R) (f : T →ₗ[R] R), LinearMap.range f = Ideal.span ({k} : Set R) ∧
      ∃ (hk : k ∈ T) (hy : y ∈ T), f ⟨k, hk⟩ = k ∧ f ⟨y, hy⟩ = 0 := by
  set T : Ideal R := Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R) with hT
  have hkT : k ∈ T := Submodule.mem_sup_left (Ideal.mem_span_singleton_self k)
  have hyT : y ∈ T := Submodule.mem_sup_right (Ideal.mem_span_singleton_self y)
  set p : Submodule R T := Submodule.comap T.subtype (Ideal.span {k}) with hp
  set q : Submodule R T := Submodule.comap T.subtype (Ideal.span {y}) with hq
  have hc : IsCompl p q := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      have : (x : R) ∈ Ideal.span ({k} : Set R) ⊓ Ideal.span ({y} : Set R) := ⟨hx1, hx2⟩
      rw [inf_eq_bot h] at this
      exact Subtype.ext (by simpa using this)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.property
      have : x = ⟨a, Submodule.mem_sup_left ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ :=
        Subtype.ext hab.symm
      rw [this]
      exact Submodule.add_mem_sup (show (⟨a, Submodule.mem_sup_left ha⟩ : T) ∈ p from ha)
        (show (⟨b, Submodule.mem_sup_right hb⟩ : T) ∈ q from hb)
  set f : T →ₗ[R] R := LinearMap.ofIsCompl hc (T.subtype ∘ₗ p.subtype) 0 with hf
  have fa : ∀ (a : R) (ha : a ∈ Ideal.span ({k} : Set R)),
      f ⟨a, Submodule.mem_sup_left ha⟩ = a := fun a ha => by
    have := LinearMap.ofIsCompl_apply_left hc (φ := T.subtype ∘ₗ p.subtype) (ψ := 0)
      (⟨⟨a, Submodule.mem_sup_left ha⟩, ha⟩ : p)
    simpa using this
  have fb : ∀ (b : R) (hb : b ∈ Ideal.span ({y} : Set R)),
      f ⟨b, Submodule.mem_sup_right hb⟩ = 0 := fun b hb => by
    have := LinearMap.ofIsCompl_apply_right hc (φ := T.subtype ∘ₗ p.subtype) (ψ := 0)
      (⟨⟨b, Submodule.mem_sup_right hb⟩, hb⟩ : q)
    simpa using this
  refine ⟨T, f, ?_, hkT, hyT, fa k (Ideal.mem_span_singleton_self k),
    fb y (Ideal.mem_span_singleton_self y)⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.property
    have : x = ⟨a, Submodule.mem_sup_left ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    rw [this, map_add, fa a ha, fb b hb, add_zero]
    exact ha
  · intro hz
    exact ⟨⟨z, Submodule.mem_sup_left hz⟩, fa z hz⟩

@[dart_ring_theorem]
theorem T_101889 : P_35 R ∧ P_107.left R → P_179.right R := by
  rintro ⟨h35, h107⟩
  by_contra hn
  obtain ⟨k, y, h⟩ := exists_setup h35 hn
  obtain ⟨T, f, hrange, hk, hy, hfk, hfy⟩ := exists_projection h
  have hsimple : IsSimpleModule R (LinearMap.range f) := by
    rw [hrange]; exact isSimpleModule_iff_isAtom.mpr (atom_k h)
  obtain ⟨g, hg⟩ := (h107 : ∀ (T : Ideal R) (f : T →ₗ[R] R),
    IsSimpleModule R (LinearMap.range f) → Extends f) T f hsimple
  have hgk : k * g 1 = k := by
    have := hg k hk
    rw [hfk] at this
    have e : g k = k * g 1 := by simpa using congrArg (fun φ => φ k) (eq_mulRight_one g)
    rw [← e]; exact this
  have hgy : y * g 1 = 0 := by
    have := hg y hy
    rw [hfy] at this
    have e : g y = y * g 1 := by simpa using congrArg (fun φ => φ y) (eq_mulRight_one g)
    rw [← e]; exact this
  set c := g 1
  have h1 : k * (1 - c) = 0 := by rw [mul_sub, mul_one, hgk, sub_self]
  have h2 : (1 - c) * y = 0 := h.kill _ h1
  have h3 : c * y = 0 := h.rev _ _ hgy
  apply y_ne h
  calc y = (1 - c) * y + c * y := by rw [← add_mul, sub_add_cancel, one_mul]
    _ = 0 := by rw [h2, h3, add_zero]

end DartLean
