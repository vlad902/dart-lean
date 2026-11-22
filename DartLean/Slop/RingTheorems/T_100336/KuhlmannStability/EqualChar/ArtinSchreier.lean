module

public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# Artin–Schreier helpers

* `exists_zmod_eq_of_pow_eq_self` — in characteristic `p`, the solutions of `y^p = y` are the
  elements of the prime field.
* `natDegree_minpoly_of_artinSchreier` — a root `θ` of `X^p - X - a` with `a ∉ ℘(F)` has degree
  `p` over `F` (the roots of `X^p - X - a` are `θ + i`, `i ∈ 𝔽_p`; the sum of the roots of the
  minimal polynomial is `d θ + (prime field)`, so `p ∣ d`).
* `exists_artinSchreier_generator` — a Galois extension of degree `p = char` contains `α ∉ N`
  with `α^p - α ∈ N` (additive Hilbert 90 via the trace).
-/

universe u

namespace DartLean

open Polynomial

section ArtinSchreier

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- The solutions of `y ^ p = y` in characteristic `p` are the images of `ZMod p`. -/
theorem exists_zmod_eq_of_pow_eq_self {y : F} (hy : y ^ p = y) :
    ∃ i : ZMod p, y = ZMod.castHom (dvd_refl p) F i := by
  classical
  let φ := ZMod.castHom (dvd_refl p) F
  have hf0 : (X ^ p - X : F[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp.out.one_lt
  have hdeg : (X ^ p - X : F[X]).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_X hp.out.one_lt
  set M : Multiset F := (Finset.univ : Finset (ZMod p)).val.map φ with hM
  have hMnd : M.Nodup := Multiset.Nodup.map (fun i j h => RingHom.injective φ h) Finset.univ.nodup
  have hMle : M ≤ (X ^ p - X : F[X]).roots := (Multiset.le_iff_subset hMnd).2 fun z hz => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [mem_roots hf0, IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hcard : Multiset.card (X ^ p - X : F[X]).roots ≤ Multiset.card M := by
    rw [hM, Multiset.card_map, Finset.card_val, Finset.card_univ, ZMod.card]
    exact (card_roots' _).trans hdeg.le
  have hMeq := Multiset.eq_of_le_of_card_le hMle hcard
  have hyr : y ∈ (X ^ p - X : F[X]).roots := by
    rw [mem_roots hf0, IsRoot, eval_sub, eval_pow, eval_X, hy, sub_self]
  rw [← hMeq] at hyr
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hyr
  exact ⟨i, hi.symm⟩

/-- **Artin–Schreier.** If `θ ^ p - θ = a` with `a ∉ ℘(F)`, then `θ` has degree `p` over `F`. -/
theorem natDegree_minpoly_of_artinSchreier {E : Type*} [Field E] [Algebra F E] {θ : E} {a : F}
    (hθ : θ ^ p - θ = algebraMap F E a) (ha : ∀ y : F, y ^ p - y ≠ a) :
    (minpoly F θ).natDegree = p := by
  classical
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hp1 : 1 < p := hp.out.one_lt
  set f : F[X] := X ^ p - X - C a with hf
  have hfdeg : (X ^ p - X : F[X]).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_X hp1
  have hfm : f.Monic := by
    rw [hf, sub_sub]
    refine (monic_X_pow p).sub_of_left ?_
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [degree_X]; exact_mod_cast hp1
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos)
  have hfnat : f.natDegree = p := by
    rw [hf, natDegree_sub_C, hfdeg]
  have hfθ : aeval θ f = 0 := by
    simp [hf, hθ]
  have hint : IsIntegral F θ := ⟨f, hfm, hfθ⟩
  set μ := minpoly F θ with hμ
  have hμf : μ ∣ f := minpoly.dvd F θ hfθ
  set fE := f.map (algebraMap F E) with hfE
  have hfE0 : fE ≠ 0 := (hfm.map _).ne_zero
  have hfEnat : fE.natDegree = p := by rw [hfE, natDegree_map, hfnat]
  -- the roots of `fE` are the `θ + i`
  have hroot : ∀ r : E, r ^ p - r = algebraMap F E a → fE.IsRoot r := by
    intro r hr
    simp [hfE, hf, hr]
  let φ := ZMod.castHom (dvd_refl p) E
  set M : Multiset E := (Finset.univ : Finset (ZMod p)).val.map (fun i => θ + φ i) with hM
  have hMnd : M.Nodup :=
    Multiset.Nodup.map (fun i j h => φ.injective (add_left_cancel h)) Finset.univ.nodup
  have hMle : M ≤ fE.roots := (Multiset.le_iff_subset hMnd).2 fun z hz => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [mem_roots hfE0]
    refine hroot _ ?_
    rw [add_pow_char, ← map_pow, ZMod.pow_card, ← hθ]
    ring
  have hsplit : fE.Splits := by
    rw [splits_iff_card_roots]
    refine le_antisymm (card_roots' _) ?_
    rw [hfEnat]
    calc p = Multiset.card M := by
          rw [hM, Multiset.card_map, Finset.card_val, Finset.card_univ, ZMod.card]
      _ ≤ _ := Multiset.card_le_card hMle
  set μE := μ.map (algebraMap F E) with hμE
  have hμEf : μE ∣ fE := Polynomial.map_dvd _ hμf
  have hμsplit : μE.Splits := hsplit.of_dvd hfE0 hμEf
  have hμm : μE.Monic := (minpoly.monic hint).map _
  have hnext := hμsplit.nextCoeff_eq_neg_sum_roots_of_monic hμm
  rw [hμE, nextCoeff_map (algebraMap F E).injective] at hnext
  -- every root of `μE` is `θ + (prime field)`
  have hdiff : ∀ r ∈ μE.roots, r - θ ∈ (algebraMap F E).range := by
    intro r hr
    have hr' : fE.IsRoot r := by
      have hμE0 : μE ≠ 0 := hμm.ne_zero
      have := (mem_roots hμE0).1 hr
      obtain ⟨g, hg⟩ := hμEf
      rw [IsRoot, hg, eval_mul, this.eq_zero, zero_mul]
    have hr2 : r ^ p - r = algebraMap F E a := by
      have := hr'.eq_zero
      simp only [hfE, hf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub,
        eval_pow, eval_X, eval_C] at this
      exact sub_eq_zero.1 this
    have hpow : (r - θ) ^ p = r - θ := by
      rw [sub_pow_char]
      linear_combination hr2 - hθ
    obtain ⟨i, hi⟩ := exists_zmod_eq_of_pow_eq_self p hpow
    refine ⟨ZMod.castHom (dvd_refl p) F i, ?_⟩
    rw [hi]
    exact congrFun (congrArg DFunLike.coe
      (RingHom.ext_zmod ((algebraMap F E).comp (ZMod.castHom (dvd_refl p) F)) φ)) i
  have hsum : μE.roots.sum = (Multiset.card μE.roots : E) * θ +
      (μE.roots.map fun r => r - θ).sum := by
    have : μE.roots.sum = (μE.roots.map fun r => θ + (r - θ)).sum := by
      congr 1
      conv_lhs => rw [← Multiset.map_id μE.roots]
      exact Multiset.map_congr rfl fun r _ => by simp
    rw [this, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hmemsum : (μE.roots.map fun r => r - θ).sum ∈ (algebraMap F E).range :=
    Subring.multiset_sum_mem _ _ fun z hz => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
      exact hdiff r hr
  have hcardroots : Multiset.card μE.roots = μ.natDegree := by
    rw [← hμsplit.natDegree_eq_card_roots, hμE, natDegree_map]
  have hdθ : (μ.natDegree : E) * θ ∈ (algebraMap F E).range := by
    rw [← hcardroots]
    have h1 : (Multiset.card μE.roots : E) * θ =
        -algebraMap F E μ.nextCoeff - (μE.roots.map fun r => r - θ).sum := by
      rw [hnext, neg_neg, show (map (algebraMap F E) μ) = μE from rfl, hsum]; ring
    rw [h1]
    exact Subring.sub_mem _ (Subring.neg_mem _ ⟨_, rfl⟩) hmemsum
  have hdvd : p ∣ μ.natDegree := by
    by_contra hnd
    have hd0 : (μ.natDegree : F) ≠ 0 := by
      rwa [Ne, CharP.cast_eq_zero_iff F p]
    obtain ⟨b, hb⟩ := hdθ
    have hθb : θ = algebraMap F E ((μ.natDegree : F)⁻¹ * b) := by
      have hdE : (μ.natDegree : E) ≠ 0 := by
        rw [← map_natCast (algebraMap F E)]; exact (_root_.map_ne_zero _).2 hd0
      rw [map_mul, hb, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hdE, one_mul]
    apply ha ((μ.natDegree : F)⁻¹ * b)
    apply (algebraMap F E).injective
    rw [map_sub, map_pow, ← hθb, hθ]
  have hle : μ.natDegree ≤ p := hfnat ▸ natDegree_le_of_dvd hμf hfm.ne_zero
  have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hint
  exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)

/-- **Additive Hilbert 90 for degree `p`.**  A Galois extension `E/N` of degree `p = char N`
is generated by an Artin–Schreier element: there is `α ∉ N` with `α ^ p - α ∈ N`. -/
theorem exists_artinSchreier_generator {N E : Type*} [Field N] [Field E] [Algebra N E]
    [CharP N p] [FiniteDimensional N E] [IsGalois N E] (hE : Module.finrank N E = p) :
    ∃ α : E, α ∉ Set.range (algebraMap N E) ∧ ∃ a : N, α ^ p - α = algebraMap N E a := by
  classical
  have : CharP E p := charP_of_injective_algebraMap (algebraMap N E).injective p
  have hNcard : Nat.card (E ≃ₐ[N] E) = p := by rw [IsGalois.card_aut_eq_finrank, hE]
  have hcard : Fintype.card (E ≃ₐ[N] E) = p := by rw [← Nat.card_eq_fintype_card, hNcard]
  have : Nontrivial (E ≃ₐ[N] E) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hcard]; exact hp.out.one_lt
  obtain ⟨σ, hσ⟩ := exists_ne (1 : E ≃ₐ[N] E)
  have hσp : σ ^ p = 1 := hNcard ▸ pow_card_eq_one'
  have hord : orderOf σ = p := orderOf_eq_prime hσp hσ
  have hgen : Subgroup.zpowers σ = ⊤ := zpowers_eq_top_of_prime_card hNcard hσ
  -- a nonzero trace value
  obtain ⟨z, hz⟩ : ∃ z : E, Algebra.trace N E z ≠ 0 := by
    by_contra h
    push Not at h
    exact Algebra.trace_ne_zero N E (LinearMap.ext h)
  have hbij : Function.Bijective (fun i : Fin p => σ ^ (i : ℕ)) := by
    rw [Fintype.bijective_iff_injective_and_card, hcard, Fintype.card_fin]
    refine ⟨fun i j hij => Fin.ext ?_, rfl⟩
    exact pow_injOn_Iio_orderOf (by simp [hord]) (by simp [hord]) hij
  set s : E := ∑ i ∈ Finset.range p, (σ ^ i) z with hs
  have hstr : s = algebraMap N E (Algebra.trace N E z) := by
    rw [trace_eq_sum_automorphisms, hs, ← Fin.sum_univ_eq_sum_range (fun i => (σ ^ i) z)]
    exact Fintype.sum_bijective _ hbij _ _ fun i => rfl
  have hs0 : s ≠ 0 := by
    rw [hstr]; exact (_root_.map_ne_zero _).2 hz
  have hσs : σ s = s := by rw [hstr]; exact σ.commutes _
  set β : E := ∑ i ∈ Finset.range p, (i : E) * (σ ^ i) z with hβ
  have hσβ : σ β = β - s := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
    have hσpz : (σ ^ p) z = z := by rw [hσp]; rfl
    have h1 : σ β = ∑ i ∈ Finset.range p, (i : E) * (σ ^ (i + 1)) z := by
      rw [hβ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_natCast, pow_succ', AlgEquiv.mul_apply]
    have hpE : (p : E) = 0 := CharP.cast_eq_zero E p
    rw [h1, hβ, hs, hq, Finset.sum_range_succ, Finset.sum_range_succ' _ q,
      Finset.sum_range_succ' (fun i => (σ ^ i) z) q]
    rw [hq] at hσpz hpE
    rw [hσpz]
    simp only [Nat.cast_add, Nat.cast_one, pow_zero, Nat.cast_zero, zero_mul, add_zero]
    have : ∑ i ∈ Finset.range q, ((i : E) + 1) * (σ ^ (i + 1)) z =
        ∑ i ∈ Finset.range q, (i : E) * (σ ^ (i + 1)) z +
          ∑ i ∈ Finset.range q, (σ ^ (i + 1)) z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, AlgEquiv.one_apply]
    push_cast at hpE
    linear_combination z * hpE
  set α : E := -(β * s⁻¹) with hα
  have hσα : σ α = α + 1 := by
    rw [hα, map_neg, map_mul, map_inv₀, hσβ, hσs]
    field_simp
    ring
  refine ⟨α, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have : σ α = α := by rw [← ha]; exact σ.commutes a
    rw [hσα] at this
    exact one_ne_zero (by linear_combination this)
  · have hfix : σ (α ^ p - α) = α ^ p - α := by
      rw [map_sub, map_pow, hσα, add_pow_char, one_pow]; ring
    have hstab : σ ∈ MulAction.stabilizer (E ≃ₐ[N] E) (α ^ p - α) := hfix
    have hall : ∀ τ : E ≃ₐ[N] E, τ (α ^ p - α) = α ^ p - α := by
      intro τ
      have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (E ≃ₐ[N] E) (α ^ p - α) :=
        (Subgroup.zpowers_le).2 hstab
      rw [hgen] at hle
      exact hle (Subgroup.mem_top τ)
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (α ^ p - α)).2 hall
    exact ⟨a, ha.symm⟩

end ArtinSchreier

end DartLean
