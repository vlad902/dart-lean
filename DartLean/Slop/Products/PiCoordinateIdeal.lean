module

public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Products.PiChainConditions

@[expose] public section

universe u v

namespace DartLean

/-! # Coordinate ideals of a product of rings: meets, essentiality, annihilators

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column
(the injective/socle/duality family II, `P_73,102,103,105,106,107,108,109,110,147`).

Everything here holds for an **arbitrary** index type.  The recurring obstruction is that a general ideal `I` of an infinite product is *not* `Ideal.pi (proj I)`; the point
of this file is that several questions never need that, because they only ever look at `I` through
its coordinate projections `proj I i`, and *those* behave perfectly:

* `PiCoord.piSingle_mem` — `Pi.single i y ∈ I` as soon as `y ∈ proj I i`.  This is
  `PiSocle.singleI_proj_le` (multiply a lift of `y` by the central idempotent `Pi.single i 1`),
  restated elementwise, and it is what makes everything below work.
* `PiCoord.proj_inf` — **the projection of a meet is the meet of the projections**, with no
  finiteness.  (The projection of a *join* likewise, but only the meet is needed here.)  Contrast
  `PiIdeal.pi_proj_eq`, whose `Finite ι` is genuinely necessary.
* `PiCoord.isEssential_coord` — essentiality of `Ideal.pi A` inside the product forces each `A i`
  to be essential in `R i`: test against `singleI i K`.  Together with
  `PiCont.isEssentialIn_pi` (the converse direction) this makes essentiality of a *product* ideal
  a coordinatewise condition.
* `PiCoord.leftAnnihilator_singleton_eq_pi` — the left annihilator of a single tuple is the
  product of the coordinate annihilators (a specialization of `PiIdeal.leftAnnihilator_eq_pi`).

Used by `P_73` (nonsingular) and `P_106` (Ikeda–Nakayama), both of which come out `MP_6`-**true**
as a result.
-/

namespace PiCoord

open PiIdeal

variable {ι : Type u} {R : ι → Type v} [∀ i, Ring (R i)]

/-- **Coordinates are realized by `Pi.single`.**  If `y` is the `i`-th coordinate of some element
of the ideal `I`, then `Pi.single i y` itself lies in `I`. -/
theorem piSingle_mem [DecidableEq ι] {I : Ideal (∀ j, R j)} {i : ι} {y : R i}
    (hy : y ∈ proj I i) : (Pi.single i y : ∀ j, R j) ∈ I :=
  PiSocle.singleI_proj_le i I (PiSocle.piSingle_mem_singleI hy)

/-- **The projection of a meet is the meet of the projections.**  No finiteness: the `⊇`
inclusion holds because `Pi.single i y` lies in both ideals at once (`piSingle_mem`). -/
theorem proj_inf (I J : Ideal (∀ j, R j)) (i : ι) :
    proj (I ⊓ J) i = proj I i ⊓ proj J i := by
  classical
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right))
    fun y hy => ?_
  exact mem_proj_iff.mpr ⟨Pi.single i y, ⟨piSingle_mem hy.1, piSingle_mem hy.2⟩, by simp⟩

/-- **Essentiality of a product ideal is coordinatewise.**  A nonzero `K ≤ R i` is tested by the
concentrated ideal `PiSocle.singleI i K`, whose nonzero elements all have nonzero `i`-th
coordinate.  (The converse is `PiCont.isEssentialIn_pi` at `D = ⊤`.) -/
theorem isEssential_coord {A : ∀ i, Ideal (R i)} (h : IsEssential (Ideal.pi A)) (i : ι) :
    IsEssential (A i) := by
  classical
  intro K hK hcon
  obtain ⟨z, hz, hz0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (h (PiSocle.singleI i K) (PiSocle.singleI_ne_bot hK))
  obtain ⟨hzK, hzoff⟩ := PiSocle.mem_singleI.mp hz.2
  have hzi : z i ≠ 0 := by
    intro hzi
    refine hz0 (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact hzi
    · exact hzoff j hj
  exact hzi (by
    have : z i ∈ A i ⊓ K := ⟨(Ideal.mem_pi _ _).mp hz.1 i, hzK⟩
    simpa [hcon] using this)

/-- The left annihilator of a single tuple is the product of the coordinate left annihilators. -/
theorem leftAnnihilator_singleton_eq_pi (x : ∀ i, R i) :
    leftAnnihilator ({x} : Set (∀ i, R i))
      = Ideal.pi (fun i => leftAnnihilator ({x i} : Set (R i))) := by
  rw [leftAnnihilator_eq_pi]
  simp [projSet]

end PiCoord

end DartLean
