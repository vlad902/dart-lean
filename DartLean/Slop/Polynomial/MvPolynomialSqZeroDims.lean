module

public import DartLean.Slop.Polynomial.MvPolynomialSqZero
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular

@[expose] public section

/-! # Socle, length, Loewy length and uniform dimension of `k[σ]/(x_i)²`

For a field `k` and a finite nonempty type of variables `σ`, the local ring
`Q σ k = k[σ]/(x_i)²` (`DartLean.MvPolynomialSqZero`) has radical `𝔪 = ker ev` with
`𝔪² = 0 ≠ 𝔪`.  Hence:

* `ℓ(Q σ k) = |σ| + 1` (`Q σ k ≅ k ⋉ k^σ`);
* its socle is `𝔪` (`socle_eq`);
* its Loewy length is `2` (`loewyLengthLeft_eq`);
* its uniform dimension is `ℓ(𝔪) = |σ|` (`udim_eq`).

All four are stated for the left side; `Q σ k` is commutative. -/

open MvPolynomial

namespace DartLean

namespace MvPolynomialSqZero

universe u

variable {σ k : Type u} [Field k]

theorem jacobson_mul_eq_zero :
    ∀ a ∈ Ring.jacobson (Q σ k), ∀ b ∈ Ring.jacobson (Q σ k), a * b = 0 := by
  intro a ha b hb
  rw [jacobson_eq, RingHom.mem_ker] at ha hb
  exact mul_eq_zero_of_ev_eq_zero ha hb

theorem jacobson_sq_eq_bot : Ring.jacobson (Q σ k) ^ 2 = ⊥ := by
  refine (pow_two _).trans (eq_bot_iff.mpr (Ideal.mul_le.mpr fun a ha b hb ↦ ?_))
  exact (Ideal.mem_bot).2 (jacobson_mul_eq_zero a ha b hb)

theorem jacobson_ne_bot [Nonempty σ] : Ring.jacobson (Q σ k) ≠ ⊥ := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hi : Ideal.Quotient.mk (irr σ k ^ 2) (X i) ∈ Ring.jacobson (Q σ k) := by
    rw [jacobson_eq, RingHom.mem_ker, ev_mk]; simp
  rw [h, Ideal.mem_bot] at hi
  exact mk_X_ne_zero i hi

/-- **The socle of `k[σ]/(x_i)²` is its maximal ideal `ker ev`.** -/
theorem socle_eq [Nonempty σ] : Ring.socle (Q σ k) = RingHom.ker ev := by
  rw [socle_eq_jacobson_of_isLocalRing jacobson_mul_eq_zero jacobson_ne_bot, jacobson_eq]

/-- **`k[σ]/(x_i)²` has Loewy length `2`.** -/
theorem loewyLengthLeft_eq [Nonempty σ] : loewyLengthLeft (Q σ k) = 2 :=
  loewyLengthLeft_eq_two_of_isLocalRing jacobson_sq_eq_bot jacobson_ne_bot

variable [Fintype σ]

/-- **`ℓ(k[σ]/(x_i)²) = |σ| + 1`**, from `k[σ]/(x_i)² ≅ k ⋉ k^σ`. -/
theorem length_eq : Module.length (Q σ k) (Q σ k) = Fintype.card σ + 1 := by
  classical
  rw [length_eq_of_ringEquiv ringEquivTSZ, length_trivSqZeroExt k (σ → k),
    length_self_eq_one_of_divisionRing k, Module.length_eq_finrank,
    Module.finrank_fintype_fun_eq_card]

/-- The maximal ideal `ker ev` has length `|σ|`. -/
theorem length_ker_ev :
    Module.length (Q σ k) (RingHom.ker (ev : Q σ k →+* k)) = Fintype.card σ := by
  have hsimple : IsSimpleModule (Q σ k) (Q σ k ⧸ RingHom.ker (ev : Q σ k →+* k)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp ker_ev_isMaximal)
  have hex := Module.length_eq_add_of_exact (RingHom.ker (ev : Q σ k →+* k)).subtype
    (RingHom.ker (ev : Q σ k →+* k)).mkQ Subtype.val_injective
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [Module.length_eq_one (Q σ k) (Q σ k ⧸ RingHom.ker (ev : Q σ k →+* k)), length_eq] at hex
  exact (WithTop.add_right_cancel ENat.one_ne_top hex).symm

omit [Fintype σ] in
instance [Finite σ] : IsArtinianRing (Q σ k) := by
  cases nonempty_fintype σ
  have : IsFiniteLength (Q σ k) (Q σ k) := by
    rw [← Module.length_ne_top_iff, length_eq]; simp
  exact (isFiniteLength_iff_isNoetherian_isArtinian.mp this).2

/-- **`k[σ]/(x_i)²` has uniform dimension `|σ|`**: the length of its socle `ker ev`. -/
theorem udim_eq [Nonempty σ] : udim (Q σ k) (Q σ k) = Fintype.card σ := by
  refine udim_self_eq_of_length_socle ?_
  rw [socle_eq]
  exact length_ker_ev

end MvPolynomialSqZero

end DartLean
