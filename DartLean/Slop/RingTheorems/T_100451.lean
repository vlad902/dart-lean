module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingTheorems.T_100277
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Annihilators.CommAlgebraSubsets

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_100451` — a zero-dimensional commutative ring has singular ideal = Jacobson radical

**Citation.** No single source states `Z(R) = J(R)` for zero-dimensional commutative rings
(Goodearl, *Ring Theory: Nonsingular Rings and Modules*, Exercise 1.17 even asks for a commutative
ring with `Z(R) ≠ J(R)`), so the rule is cited by its three components:
* `CITE.yaml`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer (1999), **Lemma (7.11),
  p. 250** (a central nilpotent lies in the singular ideal, `Nil(R) ⊆ Z(R)` for commutative `R`)
  and **Exercise 7.8(a), p. 269** (for central `x`, `ann(x)` is essential iff `ann(xⁿ)` is).
* `CITE_2.yaml`: H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced
  Mathematics 8, Cambridge University Press (DaRT `PUB_000062`), **§1, p. 3**: `nil(A)` is the
  intersection of the prime ideals and `rad(A)` that of the maximal ideals, so they agree when
  every prime is maximal.
* `CITE_3.yaml`: F. Kasch, *Modules and Rings*, LMS Monographs 17, Academic Press (1982),
  **Chapter 6, Exercise 10, (1) ⟺ (3)**: a commutative ring of Krull dimension `0` is strongly
  π-regular (formalized as `T_100277`).

**Proof.** Write `xⁿ = xⁿ⁺¹y`. If `x` is singular and `xⁿ ≠ 0`, essentiality of `ann(x)` gives
`r` with `r xⁿ ≠ 0` and `r xⁿ x = 0`; but then `r xⁿ = r xⁿ x y = 0`. So `Z(R) ⊆ Nil(R)`, the reverse
inclusion is Lam (7.11), and `Nil(R) = J(R)` in dimension `0`. Commutativity makes the left and
right singular ideals the same set (`coe_singularIdeal_op_eq`, as in `T_100037`).

**Strengthening.** The Lean theorem is the equation for each side (all of DaRT's rows at once),
and `singularIdeal_eq_nilradical_of_P_45` records the intermediate
`Z(R) = Nil(R)` for every commutative strongly π-regular ring. This also generalizes the originally
proposed "commutative Artinian ⟹ `Z = J`" (Artinian ⟹ dimension `0`, DaRT's `LOG_000544`).
Dimension `0` cannot be relaxed to dimension `≤ 1` even for local rings: in `k⟦x,y⟧/(xy, y²)` the
Jacobson radical `(x, y)` is not `Z = (y)`. -/

section

variable {R : Type u} [CommRing R]

/-- In a commutative strongly π-regular ring (`PROP_000045`) every singular element is
nilpotent. -/
theorem isNilpotent_of_mem_singularIdeal_of_P_45 (h : P_45 R) {x : R}
    (hx : x ∈ singularIdeal R) : IsNilpotent x := by
  obtain ⟨n, y, -, hxy⟩ := h x
  refine ⟨n, ?_⟩
  by_contra hne
  rw [mem_singularIdeal, isEssential_iff_forall_ne_zero] at hx
  obtain ⟨r, hr0, hrmem⟩ := hx (x ^ n) hne
  rw [smul_eq_mul, mem_leftAnnihilator_singleton] at hrmem
  apply hr0
  rw [smul_eq_mul, hxy, pow_succ, ← mul_assoc, ← mul_assoc, hrmem, zero_mul]

/-- In a commutative strongly π-regular ring the singular ideal is the nilradical. -/
theorem singularIdeal_eq_nilradical_of_P_45 (h : P_45 R) :
    (singularIdeal R : Set R) = (nilradical R : Set R) := by
  ext x
  exact ⟨fun hx => mem_nilradical.mpr (isNilpotent_of_mem_singularIdeal_of_P_45 h hx),
    fun hx => mem_singularIdeal_of_isNilpotent (mem_nilradical.mp hx)⟩

/-- In a commutative ring of classical Krull dimension `0` the (left) singular ideal is the
Jacobson radical. -/
theorem singularIdeal_eq_jacobson_of_ringClassicalKrullDim_eq_zero
    (hd : ringClassicalKrullDim R = 0) :
    (singularIdeal R : Set R) = (Ring.jacobson R : Set R) := by
  have hd' : ringKrullDim R = 0 := by rwa [← ringClassicalKrullDim_eq_ringKrullDim]
  have _ : Nontrivial R := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton, ← ringKrullDim_eq_bot_iff_subsingleton, hd'] at hnt
    exact WithBot.zero_ne_bot hnt
  have _ : Ring.KrullDimLE 0 R := (ringKrullDimZero_iff_ringKrullDim_eq_zero).mpr hd'
  have hP45 : P_45 R := ((and_congr_right_iff.mp (T_100277 (R := R)) (inferInstanceAs (IsMulCommutative R)))).mpr hd
  rw [singularIdeal_eq_nilradical_of_P_45 hP45, Ring.jacobson_eq_nilradical_of_krullDimLE_zero]

end

section

variable {R : Type u} [Ring R]

/-- **T_100451**: in a commutative ring (`PROP_000001`) of classical Krull dimension `0`, the left
singular ideal and (seen in `R`) the right singular ideal are the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_100451 : P_1 R ∧ ringClassicalKrullDim R = 0 →
    (singularIdeal R : Set R) = Ring.jacobson R ∧
      op ⁻¹' (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) = Ring.jacobson R := by
  rintro ⟨h1, hd⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
  have h := singularIdeal_eq_jacobson_of_ringClassicalKrullDim_eq_zero hd
  exact ⟨h, Set.ext fun x => op_mem_singularIdeal_op_iff.trans (Set.ext_iff.mp h x)⟩

/-- **T_100451**, row `LOG_2.yaml`: in a commutative ring of classical Krull dimension `0` the right
singular ideal, seen in `R`, is the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_100451_2 : P_1 R ∧ ringClassicalKrullDim R = 0 →
    op ⁻¹' (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) = Ring.jacobson R := fun h => (T_100451 h).2

/-- **T_100451**, row `LOG_3.yaml`: in a commutative ring of classical Krull dimension `0` the left
singular ideal is the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_100451_3 : P_1 R ∧ ringClassicalKrullDim R = 0 →
    (singularIdeal R : Set R) = Ring.jacobson R := fun h => (T_100451 h).1

end

end DartLean
