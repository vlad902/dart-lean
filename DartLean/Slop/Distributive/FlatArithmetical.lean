module

public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.Dimension.GlobalDimension
public import TauCeti.RingTheory.Flat.Extensions
public import TauCeti.RingTheory.Flat.Pi

@[expose] public section

universe u

open CategoryTheory Limits TensorProduct

namespace DartLean

/-! # Flat two-generated ideals make a commutative ring arithmetical

Over a commutative ring `R`, if every two-generated ideal `(a, b)` is flat then `R` is arithmetical
(`ArithCriterion`, hence `P_159`).  This is the elementwise core of "a commutative ring of weak
global dimension `≤ 1` is locally a valuation ring" (S. Glaz, *Commutative Coherent Rings*, LNM
1371, Corollary 4.2.6), and in particular of "commutative semihereditary ⟹ arithmetical"
(C. Faith, *Rings and Things*, remark after 6.4).

**Proof.** In `I = (a, b)` the relation `b • a + (-a) • b = 0` holds; Lazard's equational
criterion writes `a = ∑ⱼ αⱼ yⱼ`, `b = ∑ⱼ βⱼ yⱼ` with `b αⱼ = a βⱼ` and `yⱼ ∈ I`, say
`yⱼ = pⱼ a + qⱼ b`.  Then `s = ∑ αⱼ pⱼ` satisfies `s b = (∑ pⱼ βⱼ) a` and
`(1 - s) a = (∑ αⱼ qⱼ) b`.

We also show that `weakGlobalDim R ≤ 1` makes every ideal flat (`flat_ideal_of_weakGlobalDim_le_one`):
from a flat resolution `0 → K → F → R/I → 0` and a lift `f₀ ∈ F` of `1`, the sequence
`0 → I → K × R → F → 0`, `r ↦ (-r f₀, r)`, `(k, r) ↦ k + r f₀`, is exact with flat middle and right
terms, and a kernel of a surjection onto a flat module with flat source is flat
(`LinearMap.lTensor_injective_of_exact_of_flat`). -/

variable {R : Type u} [CommRing R]

/-- **Flat two-generated ideals ⟹ the arithmetical criterion.** -/
theorem arithCriterion_of_flat_span_pair
    (h : ∀ a b : R, Module.Flat R (Ideal.span ({a, b} : Set R))) : ArithCriterion R := by
  intro a b
  set I := Ideal.span ({a, b} : Set R)
  have ha : a ∈ I := Ideal.subset_span (by simp)
  have hb : b ∈ I := Ideal.subset_span (by simp)
  let x : Fin 2 → I := ![⟨a, ha⟩, ⟨b, hb⟩]
  let f : Fin 2 → R := ![b, -a]
  have hsum : ∑ i, f i • x i = 0 := by
    apply Subtype.ext
    simp [x, f, Fin.sum_univ_two, mul_comm]
  obtain ⟨k, A, y, hxy, hrel⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum
  have hy : ∀ j, ∃ p q : R, p * a + q * b = (y j : R) := fun j => Ideal.mem_span_pair.mp (y j).property
  choose p q hpq using hy
  have hx0 : a = ∑ j, A 0 j * (p j * a + q j * b) := by
    have := congrArg Subtype.val (hxy 0)
    simpa [x, hpq] using this
  have hrel' : ∀ j, b * A 0 j = a * A 1 j := fun j => by
    have := hrel j
    simp only [Fin.sum_univ_two, f] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linear_combination this
  refine ⟨∑ j, A 0 j * p j, 1 - ∑ j, A 0 j * p j, ∑ j, p j * A 1 j, ∑ j, A 0 j * q j,
    by ring, ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination p j * hrel' j
  · have hx0' : a = (∑ j, A 0 j * p j) * a + (∑ j, A 0 j * q j) * b := by
      refine hx0.trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination hx0'

/-- Flat finitely generated ideals ⟹ arithmetical (`P_159`). -/
theorem P_159_of_flat_fg (h : ∀ I : Ideal R, I.FG → Module.Flat R I) : P_159 R :=
  (P_159_iff_arithCriterion R).mpr <| arithCriterion_of_flat_span_pair fun _ _ =>
    h _ (Submodule.fg_span (Set.toFinite _))

/-- **Weak global dimension `≤ 1` ⟹ every ideal is flat** (commutative ring). -/
theorem flat_ideal_of_weakGlobalDim_le_one (h : weakGlobalDim R ≤ 1) (I : Ideal R) :
    Module.Flat R I := by
  have h' : weakGlobalDim R ≤ ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
  obtain ⟨F, f, hF, hepi, hK⟩ :=
    (weakGlobalDim_le_natCast_iff R 1).mp h' (ModuleCat.of R (R ⧸ I))
  have : Module.Flat R F := (isFlat_iff_flat _).mp hF
  have hK' : Module.Flat R (kernel f : ModuleCat.{u} R) := (hasFlatDimensionLT_one_iff _).mp hK
  have hKflat : Module.Flat R (LinearMap.ker f.hom) :=
    Module.Flat.of_linearEquiv (ModuleCat.kernelIsoKer f).symm.toLinearEquiv
  have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hepi
  set K := LinearMap.ker f.hom
  obtain ⟨f₀, hf₀⟩ := hsurj (Ideal.Quotient.mk I 1)
  have hmem : ∀ r : I, -((r : R) • f₀) ∈ K := fun r => by
    simp [K, hf₀, Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.mpr r.property]
  let g : I →ₗ[R] K × R :=
    LinearMap.prod (LinearMap.codRestrict K (-(LinearMap.toSpanSingleton R F f₀ ∘ₗ I.subtype))
      hmem) I.subtype
  let ψ : K × R →ₗ[R] F := K.subtype.coprod (LinearMap.toSpanSingleton R F f₀)
  have : Module.Flat R (K × R) := inferInstance
  refine Function.Exact.flat_left_of_injective_of_surjective (f := g) (g := ψ) ?_ ?_ ?_
  rotate_left
  · intro x y hxy
    exact Subtype.ext (congrArg Prod.snd hxy)
  · intro z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f.hom z)
    refine ⟨(⟨z - r • f₀, ?_⟩, r), ?_⟩
    · simp [K, hf₀, ← hr, Algebra.smul_def]
    · simp [ψ]
  · rintro ⟨k, r⟩
    constructor
    · intro h0
      have h1 : (k : F) + r • f₀ = 0 := by simpa [ψ] using h0
      have hrI : r ∈ I := by
        have := congrArg f.hom h1
        have hk : f.hom k = 0 := k.property
        rw [map_add, hk, map_smul, hf₀, zero_add] at this
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa [Algebra.smul_def] using this
      refine ⟨⟨r, hrI⟩, Prod.ext (Subtype.ext ?_) rfl⟩
      exact neg_eq_of_add_eq_zero_left h1
    · rintro ⟨i, hi⟩
      rw [← hi]
      simp [g, ψ, LinearMap.codRestrict]

end DartLean
