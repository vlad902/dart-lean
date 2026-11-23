module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_166.Def
public import DartLean.Rings.R_1.Def

@[expose] public section

/-! # `RING_000001` (`ℤ`) is the center of `RING_000166` (`ℤ⟨x₀, x₁, …⟩`)

Read `R_166` as the monoid algebra `ℤ[FreeMonoid ℕ]`.  If `x` commutes with the letter `xᵢ` and
`w ≠ 1` is a word in the support of `x`, comparing coefficients of `w xᵢ` in `x xᵢ = xᵢ x` shows
`w xᵢ = xᵢ d` for some word `d`, so `w` begins with the letter `i`.  No word begins with both
`x₀` and `x₁`, so a central element is a scalar, and `ℤ → Z(R_166)` is onto; it is injective
because `algebraMap ℤ (FreeAlgebra ℤ ℕ)` is.  Not a DaRT row. -/

namespace DartLean

namespace RR_100025

open MonoidAlgebra

/-- If `x` commutes with the letter `i`, every non-empty word in its support begins with `i`. -/
theorem head_eq_of_commute {x : R_166.A} (i : ℕ)
    (hx : x * single (FreeMonoid.of i) 1 = single (FreeMonoid.of i) 1 * x)
    {w : FreeMonoid ℕ} (hw : x.coeff w ≠ 0) {a : ℕ} {l : List ℕ}
    (hwl : FreeMonoid.toList w = a :: l) : a = i := by
  have h1 : (x * single (FreeMonoid.of i) 1).coeff (w * FreeMonoid.of i) = x.coeff w := by
    rw [coeff_mul_single_eq_coeff_mul w fun m' _ => mul_left_inj _, mul_one]
  by_contra hai
  have h2 : (single (FreeMonoid.of i) 1 * x).coeff (w * FreeMonoid.of i) = 0 := by
    refine coeff_single_mul_of_forall_mul_ne _ _ fun d hd => hai ?_
    have := congrArg FreeMonoid.toList hd
    rw [FreeMonoid.toList_of_mul, FreeMonoid.toList_mul, hwl] at this
    exact (List.cons.inj this).1.symm
  exact hw (h1 ▸ hx ▸ h2)

/-- **A central element of `ℤ[FreeMonoid ℕ]` is a scalar.** -/
theorem eq_single_one {x : R_166.A}
    (hx : ∀ i : ℕ, x * single (FreeMonoid.of i) 1 = single (FreeMonoid.of i) 1 * x) :
    x = single 1 (x.coeff 1) := by
  classical
  refine coeff_injective (Finsupp.ext fun w => ?_)
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  by_contra hw
  obtain ⟨a, l, hwl⟩ : ∃ a l, FreeMonoid.toList w = a :: l := by
    cases hl : FreeMonoid.toList w with
    | nil => exact absurd (FreeMonoid.ext_iff.mpr (by rw [hl]; rfl)) (Ne.symm h)
    | cons a l => exact ⟨a, l, rfl⟩
  have h0 := head_eq_of_commute 0 (hx 0) hw hwl
  have h1 := head_eq_of_commute 1 (hx 1) hw hwl
  omega

/-- **`Z(R_166) ≅ ℤ`.** -/
noncomputable def centerEquiv : R_1 ≃+* Subring.center R_166 := by
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := ℕ)
  refine RingEquiv.ofBijective (Int.castRingHom (Subring.center R_166)) ⟨fun m k hmk => ?_, ?_⟩
  · have h := congrArg (fun z : Subring.center R_166 => (show FreeAlgebra ℤ ℕ from (z : R_166))) hmk
    change (((show ℤ from m) : FreeAlgebra ℤ ℕ)) = ((show ℤ from k) : FreeAlgebra ℤ ℕ) at h
    rwa [← eq_intCast (algebraMap ℤ (FreeAlgebra ℤ ℕ)),
      ← eq_intCast (algebraMap ℤ (FreeAlgebra ℤ ℕ)), FreeAlgebra.algebraMap_inj] at h
  · rintro ⟨x, hx⟩
    have hs := eq_single_one (x := e x) fun i => by
      have := Subring.mem_center_iff.mp hx (FreeAlgebra.ι ℤ i)
      have he : e (FreeAlgebra.ι ℤ i) = single (FreeMonoid.of i) 1 := by
        simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [← he, ← map_mul, ← map_mul]
      exact congrArg e this.symm
    refine ⟨(e x).coeff 1, Subtype.ext (e.injective ?_)⟩
    change e (((e x).coeff 1 : ℤ) : FreeAlgebra ℤ ℕ) = e x
    rw [map_intCast, hs, MonoidAlgebra.intCast_def, coeff_single, Finsupp.single_eq_same, Int.cast_id]

end RR_100025

/-- `RING_000001` (`ℤ`) `CENTER_OF` `RING_000166` (the free `ℤ`-algebra on countably many
generators): a central element commutes with `x₀` and `x₁`, hence is a scalar. Not a DaRT row. -/
@[dart_ring_rel]
theorem RR_100025 : CenterOf R_1 R_166 := ⟨RR_100025.centerEquiv⟩

end DartLean
