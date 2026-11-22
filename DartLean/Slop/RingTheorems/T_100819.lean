module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingTheorems.T_100691

@[expose] public section

universe u

namespace DartLean

/-! # `T_100819` — top simple ∧ NI ⟹ strongly connected

**Proof** (elementary).  Let `R ⧸ J` be simple and the nilpotents of `R` form an ideal.
1. *Nilpotents lie in `J`*: for `x` nilpotent and any `y`, `y x` is nilpotent (NI), so `1 + y x`
   is a unit.
2. For an idempotent `e` and any `r`, `(e r (1 - e))² = 0`, so `e r (1 - e) ∈ J`.
3. In the simple ring `Q = R ⧸ J`, the set `{x | ē Q x = 0}` is a two-sided ideal containing
   `1 - ē`; so it is `0` (whence `ē = 1`) or `Q` (whence `ē = 0`).
4. An idempotent in `J` is `0`: so `e = 0` or `1 - e = 0`.

Only `R ⧸ J` *prime* is used in step 3 (`ē Q (1 - ē) = 0`).  The rule is uncited.
-/

namespace TopSimpleNI

variable {R : Type u} [Ring R]

/-- **T_100819 core.**  If `R ⧸ J` is simple and the nilpotents of `R` form an ideal, then `R` has
no idempotents other than `0` and `1`. -/
theorem p37_of_p29_of_p33 (h29 : P_29 R) (h33 : P_33 R) : P_37 R := by
  intro e he
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hmem : ∀ r : R, e * r * (1 - e) ∈ Ring.jacobson R := fun r =>
    DartLean.NITNilTwoPrimal.mem_jacobson_of_isNilpotent h33 ⟨2, by
      have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      calc (e * r * (1 - e)) ^ 2 = e * r * ((1 - e) * e) * r * (1 - e) := by noncomm_ring
        _ = 0 := by rw [h1, mul_zero, zero_mul, zero_mul]⟩
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hzero : ∀ q : R ⧸ Ring.jacobson R, π e * q * (1 - π e) = 0 := by
    intro q
    obtain ⟨r, rfl⟩ := hπ q
    rw [← map_one π, ← map_sub, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem r
  let A : Ideal (R ⧸ Ring.jacobson R) :=
    { carrier := {x | ∀ q, π e * q * x = 0}
      add_mem' := fun ha hb q => by rw [mul_add, ha q, hb q, add_zero]
      zero_mem' := fun q => by rw [mul_zero]
      smul_mem' := fun c x hx q => by
        rw [smul_eq_mul, ← mul_assoc, mul_assoc (π e) q c]; exact hx (q * c) }
  have htwo : A.IsTwoSided := ⟨fun b ha q => by rw [← mul_assoc, ha q, zero_mul]⟩
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hs).2 A htwo with h | h
  · have h1e : (1 : R ⧸ Ring.jacobson R) - π e ∈ A := hzero
    rw [h, Ideal.mem_bot, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h1e
    right
    exact (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_mem_jacobson he.one_sub h1e)).symm
  · have h1 : (1 : R ⧸ Ring.jacobson R) ∈ A := h ▸ Submodule.mem_top
    have := h1 1
    rw [mul_one, mul_one, Ideal.Quotient.eq_zero_iff_mem] at this
    exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson he this)

end TopSimpleNI

variable {R : Type u} [Ring R]

/-- **T_100819** (matching `T_100819/LOG.yaml`, side codes `0:29 ∧ 0:33 ⟹ 0:37`): *a top simple NI
ring is strongly connected.* -/
@[dart_ring_theorem]
theorem T_100819 : P_29 R ∧ P_33 R → P_37 R := fun ⟨h29, h33⟩ =>
  TopSimpleNI.p37_of_p29_of_p33 h29 h33

end DartLean
