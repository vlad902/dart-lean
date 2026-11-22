module

public import DartLean.Slop.Distributive.PreValuationDistributive
public import DartLean.Slop.Rings.R_43.P_176

@[expose] public section

open TrivSqZeroExt Polynomial

namespace DartLean

/-! # `RING_000043` is Armendariz (`PROP_000155`)

For each prime `p` let `D_p = T(ℤ/p, ℤ/p) = 𝔽_p[ε]` (dual numbers) and
`ψ_p : R_43 → D_p`, `(a, m) ↦ (a mod p, m_p)`.  The family `(ψ_p)_p` is jointly injective: an
element killed by every `ψ_p` has first coordinate divisible by every prime and every component
zero.  Each `D_p` is a chain ring (`ℤ/p` a field), hence Armendariz
(`P_155_of_preValuationRing`).  So if `f g = 0` in `R_43[X]`, then `ψ_p(f) ψ_p(g) = 0` in
`D_p[X]`, so `ψ_p(f_i g_j) = 0` for every `p`, and `f_i g_j = 0`.

(This is the per-prime argument of the source, packaged through the dual numbers.) -/

namespace R_43

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_43` (definitionally `R_43`). -/
local notation "T" => TrivSqZeroExt ℤ R_43M

/-- The dual numbers over `ℤ/p`. -/
abbrev D (p : Nat.Primes) : Type := TrivSqZeroExt (ZMod (p : ℕ)) (ZMod (p : ℕ))

/-- `ψ_p : (a, m) ↦ (a mod p, m_p)`. -/
noncomputable def ψ (p : Nat.Primes) : T →+* D p where
  toFun x := inl (x.fst : ZMod (p : ℕ)) + inr (R_43.comp p x.snd)
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr,
        add_zero, map_add, map_zsmul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, zsmul_eq_mul, op_smul_eq_smul]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp

theorem eq_zero_of_forall_ψ {x : T} (h : ∀ p, ψ p x = 0) : x = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · by_contra hx
    obtain ⟨p, hp⟩ := R_43.exists_prime_not_dvd x.fst hx
    have := congrArg TrivSqZeroExt.fst (h p)
    simp only [ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl, fst_inr,
      add_zero, fst_zero] at this
    exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this)
  · refine R_43.eq_zero_of_comp fun p => ?_
    have := congrArg TrivSqZeroExt.snd (h p)
    simpa [ψ] using this

theorem P_155_D (p : Nat.Primes) : P_155 (D p) := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  have : PreValuationRing (D p) :=
    preValuationRing_trivSqZeroExt
      (fun d hd y => ⟨d⁻¹ * y, by rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]⟩)
      (fun x y => by
        by_cases hx : x = 0
        · exact Or.inr ⟨0, by rw [hx, zero_smul]⟩
        · exact Or.inl ⟨y * x⁻¹, by rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]⟩)
  exact P_155_of_preValuationRing (D p)

end R_43

/-- **`RING_000043` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_43 : P_155 R_43 := by
  change ∀ f g : Polynomial (TrivSqZeroExt ℤ R_43M), f * g = 0 → ∀ i j : ℕ,
    f.coeff i * g.coeff j = 0
  intro f g hfg i j
  refine R_43.eq_zero_of_forall_ψ fun p => ?_
  have hmap : f.map (R_43.ψ p) * g.map (R_43.ψ p) = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have := R_43.P_155_D p _ _ hmap i j
  rwa [Polynomial.coeff_map, Polynomial.coeff_map, ← map_mul] at this

end DartLean
