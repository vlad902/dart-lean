module

public import DartLean.Slop.Products.PiInjective
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Products.PiSocle

@[expose] public section

universe u

namespace DartLean

/-! # Extending a map out of an ideal of a product, one coordinate at a time

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column.  This is the *relative* form of `DartLean/Slop/Products/PiInjective.lean`'s argument.

`PiInjective.lean` proves `MP_6` for self-injectivity (`P_80`) by combining two steps that it
never separates: (a) a map `g : I →ₗ[∀j,Rj] ∀j,Rj` out of an ideal of a product **descends** to a
map on each coordinate ideal, because `(g x) i` depends only on `x i` (the central-idempotent
trick `vanish_of_eq_zero`), and (b) each descended map extends because the factor is
self-injective.  Steps (a) and (b) are pulled apart here: `descend` and `extends_of_descend`
package (a) alone, so that (b) can be supplied by *any* extension hypothesis on the factors.

That is exactly what DART's `PROP_000107` (simple-injective) and `PROP_000108` (FI-injective)
need — both are "maps out of an ideal whose **range** satisfies a smallness condition extend" —
and the reason it works for **arbitrary** index types is that the smallness condition is itself
coordinatewise, via `range_descend`:

  `range (descend g i) = proj (range g) i`.

For `P_108` that is immediate (`Ideal.FG.map`: the coordinate projection of a f.g. ideal is f.g.).
For `P_107` it is the structural fact that an **atom** of `Ideal (∏ⱼRⱼ)` is concentrated at
one coordinate (`PiSocle.exists_eq_singleI_of_isAtom`): all the other coordinates of the range are
`⊥`, so all the other descended maps are zero and extend by zero.

None of this needs `Finite ι`: a general ideal `I` of an infinite product does *not* decompose,
and the argument never asks it to — only `I`'s projections are used.
-/

namespace PiExt

open PiIdeal IdealHomExtension

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)] {I : Ideal (∀ j, R j)}

/-! ## Choosing a lift of a coordinate -/

/-- A chosen element of `I` with prescribed `i`-th coordinate. -/
noncomputable def pre (I : Ideal (∀ j, R j)) (i : ι) (y : ↥(proj I i)) : ↥I :=
  ⟨Classical.choose (mem_proj_iff.mp y.property),
    (Classical.choose_spec (mem_proj_iff.mp y.property)).1⟩

theorem pre_spec (I : Ideal (∀ j, R j)) (i : ι) (y : ↥(proj I i)) :
    ((pre R I i y : ↥I) : ∀ j, R j) i = (y : R i) :=
  (Classical.choose_spec (mem_proj_iff.mp y.property)).2

/-! ## The descended map -/

/-- The `i`-th coordinate of `g`, as a function on the coordinate ideal `proj I i`.  Well defined
by `eq_of_apply_eq` — this is the content of `PiInjective.lean`. -/
noncomputable def descendFun (g : ↥I →ₗ[∀ j, R j] ∀ j, R j) (i : ι) (y : ↥(proj I i)) : R i :=
  (g (pre R I i y) : ∀ j, R j) i

/-- **The defining property of the descent**: any lift of `y` computes it. -/
theorem descendFun_eq (g : ↥I →ₗ[∀ j, R j] ∀ j, R j) (i : ι) (y : ↥(proj I i)) (x : ↥I)
    (hx : (x : ∀ j, R j) i = (y : R i)) : descendFun R g i y = (g x : ∀ j, R j) i :=
  eq_of_apply_eq R g ((pre_spec R I i y).trans hx.symm)

/-- The `i`-th coordinate of `g` as an `R i`-linear map on `proj I i`. -/
noncomputable def descend (g : ↥I →ₗ[∀ j, R j] ∀ j, R j) (i : ι) :
    ↥(proj I i) →ₗ[R i] R i where
  toFun := descendFun R g i
  map_add' y z := by
    classical
    rw [descendFun_eq R g i (y + z) (pre R I i y + pre R I i z) (by
      change (pre R I i y : ∀ j, R j) i + (pre R I i z : ∀ j, R j) i = (y : R i) + (z : R i)
      rw [pre_spec, pre_spec])]
    rw [map_add]
    rfl
  map_smul' r y := by
    classical
    have hx : ((Pi.single i r • pre R I i y : ↥I) : ∀ j, R j) i = ((r • y : ↥(proj I i)) : R i) := by
      change (Pi.single i r : ∀ j, R j) i * (pre R I i y : ∀ j, R j) i = r * (y : R i)
      rw [pre_spec]
      simp
    rw [RingHom.id_apply, descendFun_eq R g i (r • y) (Pi.single i r • pre R I i y) hx]
    change (g (Pi.single i r • pre R I i y) : ∀ j, R j) i = r * descendFun R g i y
    rw [g.map_smul]
    change (Pi.single i r : ∀ j, R j) i * (g (pre R I i y) : ∀ j, R j) i = _
    simp [descendFun]

@[simp] theorem descend_apply (g : ↥I →ₗ[∀ j, R j] ∀ j, R j) (i : ι) (y : ↥(proj I i)) :
    descend R g i y = descendFun R g i y := rfl

/-! ## The range of the descent -/

/-- **The range of the descended map is the coordinate projection of the range.**  This is what
turns a smallness hypothesis on `range g` into one on each `range (descend g i)`. -/
theorem range_descend (g : ↥I →ₗ[∀ j, R j] ∀ j, R j) (i : ι) :
    LinearMap.range (descend R g i) = proj (LinearMap.range g) i := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_proj_iff.mpr ⟨g (pre R I i z), ⟨pre R I i z, rfl⟩, rfl⟩
  · intro hy
    obtain ⟨w, ⟨x, rfl⟩, hw⟩ := mem_proj_iff.mp hy
    have hmem : ((x : ∀ j, R j) i) ∈ proj I i := mem_proj_iff.mpr ⟨x, x.property, rfl⟩
    exact ⟨⟨(x : ∀ j, R j) i, hmem⟩, by
      rw [descend_apply, descendFun_eq R g i _ x rfl]; exact hw⟩

/-! ## Gluing the coordinate extensions -/

/-- **If every descended map extends, so does `g`.**  The extensions are glued coordinatewise;
`(∀ j, R j)`-linearity of the glued map is the coordinatewise `R i`-linearity of the pieces,
because `(a * s) i = a i * s i`.  No finiteness. -/
theorem extends_of_descend (g : ↥I →ₗ[∀ j, R j] ∀ j, R j)
    (h : ∀ i, Extends (descend R g i)) : Extends g := by
  choose Φ hΦ using h
  refine ⟨{ toFun := fun s i => Φ i (s i)
            map_add' := by intro s t; funext i; exact (Φ i).map_add (s i) (t i)
            map_smul' := by
              intro a s
              funext i
              change Φ i ((a * s) i) = (a * fun i => Φ i (s i)) i
              change Φ i (a i • s i) = a i * Φ i (s i)
              rw [(Φ i).map_smul]
              rfl }, ?_⟩
  intro x hx
  funext i
  have hmem : x i ∈ proj I i := mem_proj_iff.mpr ⟨x, hx, rfl⟩
  change Φ i (x i) = (g ⟨x, hx⟩ : ∀ j, R j) i
  rw [hΦ i (x i) hmem, descend_apply, descendFun_eq R g i ⟨x i, hmem⟩ ⟨x, hx⟩ rfl]

/-! ## Coordinates of a concentrated ideal -/

/-- Away from its own coordinate, a concentrated ideal projects to `⊥`. -/
theorem proj_singleI_of_ne {i₀ i : ι} (hi : i ≠ i₀) (a : Ideal (R i₀)) :
    proj (PiSocle.singleI (R := R) i₀ a) i = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := mem_proj_iff.mp hy
  rw [Ideal.mem_bot]
  exact (PiSocle.mem_singleI.mp hw).2 i hi

end PiExt

end DartLean
