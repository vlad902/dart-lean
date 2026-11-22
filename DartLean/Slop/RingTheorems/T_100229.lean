module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingTheorems.T_277

@[expose] public section

universe u

namespace DartLean

/-! # `T_100229` — continuous + nonsingular ⟹ von Neumann regular

**Citation** (`T_100229/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Corollary 4.22 (6) (right continuous right nonsingular ⟹ regular; the key input is
Utumi's `J = Z` for continuous rings).

**Statement vs entry.**  Same as the entry.  The proof works for every ring, so the mirror (left
continuous + left nonsingular ⟹ regular, `T_100229_left`) holds too and `LOG.yaml` records
`symmetric: false` (the entry said `symmetric: true`).

Proof (left-handed).  `jacobson_le_singular_of_p92` (Utumi, the half not already in
`Continuous.lean`): for `x ∈ J`, CS puts `l(x)` essentially inside a summand `Re`; right
multiplication by `x` is injective on `R(1-e)` (its kernel lies in `Re ∩ R(1-e) = 0`), so C2 makes
`R(1-e)x` a summand `Rf ⊆ Rx ⊆ J`; an idempotent in `J` is `0`, so `R(1-e) = 0`, `e = 1` and
`l(x)` is essential.  With left nonsingularity `J = 0`, and `T_277` (continuous + semiprimitive ⟹
regular) finishes. -/

variable {R : Type u} [Ring R]

/-- **Utumi: in a left continuous ring every element of `J(R)` has essential left annihilator**
(`J ⊆ Z(_R R)`). -/
theorem isEssential_leftAnnihilator_of_mem_jacobson_of_p92 (hc : P_92.left R) {x : R}
    (hx : x ∈ Ring.jacobson R) : IsEssential (leftAnnihilator {x}) := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).mp hc
  obtain ⟨D, ⟨D', hD⟩, hlD⟩ := hcs (leftAnnihilator {x})
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hmemE : ∀ y, y ∈ (Ideal.span {e} : Ideal R) ↔ y * e = y := fun y =>
    TauCeti.mem_span_singleton_iff_mul_eq_self he
  have hmemE' : ∀ y, y ∈ (Ideal.span {1 - e} : Ideal R) ↔ y * (1 - e) = y := fun y =>
    TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub
  set φ : (Ideal.span {1 - e} : Ideal R) →ₗ[R] R :=
    (LinearMap.toSpanSingleton R R x).domRestrict (Ideal.span {1 - e}) with hφ
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ hyx
    have hyx' : y * x = 0 := by simpa [hφ] using hyx
    have h1 : y * e = y := (hmemE y).mp (hlD.1 (mem_leftAnnihilator_singleton.mpr hyx'))
    have h2 : y * (1 - e) = y := (hmemE' y).mp hy
    have : y = 0 := by
      rw [← h2, mul_sub, mul_one, h1, sub_self]
    exact Subtype.ext this
  obtain ⟨I', hI'⟩ := hC2 (LinearMap.range φ) (Ideal.span {1 - e})
    ⟨Ideal.span {e}, (isCompl_span_singleton_idempotent he).symm⟩
    ⟨(LinearEquiv.ofInjective φ hφinj).symm⟩
  obtain ⟨f, hf, hfr⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI'
  have hfJ : f ∈ Ring.jacobson R := by
    have : f ∈ LinearMap.range φ := hfr ▸ Ideal.mem_span_singleton_self f
    obtain ⟨⟨y, -⟩, rfl⟩ := this
    simpa [hφ] using Ideal.mul_mem_left _ y hx
  have hf0 : f = 0 := eq_zero_of_isIdempotentElem_of_mem_jacobson hf hfJ
  have hrange : LinearMap.range φ = ⊥ := by rw [hfr, hf0, Ideal.span_singleton_eq_bot.mpr rfl]
  have h1e : (1 : R) - e = 0 := by
    have hmem : φ ⟨1 - e, Ideal.mem_span_singleton_self _⟩ ∈ LinearMap.range φ :=
      LinearMap.mem_range_self _ _
    rw [hrange, Submodule.mem_bot] at hmem
    have := hφinj (hmem.trans (map_zero φ).symm)
    simpa using congrArg Subtype.val this
  have he1 : e = 1 := (sub_eq_zero.mp h1e).symm
  rw [he1, Ideal.span_singleton_one] at hlD
  exact isEssentialIn_top_iff.mp hlD

/-- Left-handed **T_100229**: left continuous + left nonsingular ⟹ von Neumann regular. -/
theorem T_100229_left : P_92.left R ∧ P_73.left R → P_14 R := by
  rintro ⟨hc, hns⟩
  refine T_277 ⟨Or.inl hc, ?_⟩
  refine eq_bot_iff.mpr fun x hx => ?_
  exact (Submodule.mem_bot R).mpr (hns x (isEssential_leftAnnihilator_of_mem_jacobson_of_p92 hc hx))

/-- **T_100229**: `P_92.right ∧ P_73.right ⟹ P_14`. -/
@[dart_ring_theorem]
theorem T_100229 : P_92.right R ∧ P_73.right R → P_14 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_14).mpr (T_100229_left (R := Rᵐᵒᵖ) h)

end DartLean
