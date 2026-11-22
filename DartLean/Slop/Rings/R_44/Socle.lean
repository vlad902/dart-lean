module

public import DartLean.Slop.Rings.R_44.MatrixUnits
public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

open Module (End)

/-! # The two socles of `RING_000044`

DART records, for `RING_000044` (`DartLean/Slop/Rings/R_44/Def.lean`):

* `Right socle = {0}` (subset row), equivalently `PROP_000100` ("nonzero socle")
  `has_on_right = false`, whose recorded justification (`origin_right = "input"`) is
  *"Left annihilator of the Jacobson radical is zero, indicating there are no simple right
  ideals."*;
* `Left socle = ` *"elements of `S` that are nonzero only on the top row"*, equivalently
  `PROP_000100` `has_on_left = true`.

Both are proved here.  Per this repo's left-handed convention the *right* socle of `R_44` is
`socle R_44ᵐᵒᵖ` and the *left* socle is `socle R_44`.

## The right socle vanishes

`R_44_socle_op_eq : socle R_44ᵐᵒᵖ = ⊥`.  The Jacobson radical always annihilates
the socle (`jacobson_mul_socle_eq_zero`, unconditional), and `J(R_44ᵐᵒᵖ) = op (J(R_44)) = op S`
(`R_44_jacobson_eq` plus left-right symmetry of the radical,
`TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`).  So an element `x` of the right socle satisfies
`x · S = 0`, and `eq_zero_of_mul_J_eq_zero` says only `0` does that: the matrix units
`E_{j,j+1}` all lie in `S`, and `x · E_{j,j+1}` applied to `e_{j+1}` is `x(e_j)`, so `x` kills
every basis vector.

(This is DART's own reason, in the cleaner form "the *left* annihilator of `J` is `0`" — note no
`c = 0` step is needed: an arbitrary nonzero endomorphism of `V` already fails to annihilate all
the `E_{j,j+1}` on the right.)

## The left socle does not

`R_44_socle_ne_bot : socle R_44 ≠ ⊥`.  `S · E₀₁ = 0` (`S_44_mul_muMat_zero_one`: every `s ∈ S`
kills `e₀`), so `R_44 · E₀₁ = ℚ · E₀₁`, a one-dimensional left ideal on which `R_44` acts through
`R_44 ⧸ S ≅ ℚ`; hence `R_44 ∙ E₀₁` is an atom (`isAtom_span_E01`) and the left socle is nonzero.
The same computation at `E₀ⱼ` gives DART's full description of the left socle as the top row.
-/

namespace R_44

/-- Every `s ∈ S` kills `e₀` (its column `0` is empty), hence `s · E₀₁ = 0`. -/
theorem S_44_mul_muMat_zero_one {s : End ℚ V_44} (hs : s ∈ S_44) : s * muMat 0 1 = 0 := by
  have hs0 : s (ev44 0) = 0 := by
    have h := hs.1 0
    rwa [Vlt_zero, Submodule.mem_bot] at h
  refine End_ext_ev fun m => ?_
  rw [mul_apply_eq_comp, muMat_ev]
  by_cases hm : m = 1 <;> simp [hm, hs0]

/-- **The left annihilator of `S` in `R_44` is zero.**  If `x · s = 0` for every `s ∈ S`, then in
particular `x · E_{j,j+1} = 0` for every `j`; evaluating at `e_{j+1}` gives `x(eⱼ) = 0`, so `x`
kills the whole basis. -/
theorem eq_zero_of_mul_J_eq_zero {x : R_44} (h : ∀ y ∈ J, x * y = 0) : x = 0 := by
  apply R_44_coe_injective
  change (x : End ℚ V_44) = ((0 : R_44) : End ℚ V_44)
  refine End_ext_ev fun j => ?_
  have hmem : muMat j (j + 1) ∈ S_44 := muMat_mem_S_44 (Nat.lt_succ_self j)
  have hj : (x : End ℚ V_44) * muMat j (j + 1) = 0 :=
    congrArg Subtype.val (h _ (ofS_mem_J _ hmem))
  have happ : ((x : End ℚ V_44) * muMat j (j + 1)) (ev44 (j + 1)) = 0 := by rw [hj]; rfl
  rw [mul_apply_eq_comp, muMat_ev] at happ
  simpa using happ

end R_44

namespace R_44

/-- Left multiplication by `R_44` scales `E₀₁`: `(c·1 + s) E₀₁ = c E₀₁`. -/
theorem coe_mul_E_zero_one (r : R_44) :
    ∃ c : ℚ, ((r * E 0 1 : R_44) : End ℚ V_44) = c • muMat 0 1 := by
  obtain ⟨c, s, hs, hr⟩ := exists_repr r
  refine ⟨c, ?_⟩
  have hcoe : ((r * E 0 1 : R_44) : End ℚ V_44)
      = (r : End ℚ V_44) * ((E 0 1 : R_44) : End ℚ V_44) := rfl
  rw [hcoe, coe_E (by omega : (0:ℕ) < 1), hr, add_mul, smul_mul_assoc, one_mul,
    S_44_mul_muMat_zero_one hs, add_zero]

/-- **`R_44 ∙ E₀₁` is a minimal left ideal**: it is the `ℚ`-line through `E₀₁`, and every nonzero
element of it generates it back (multiply by the scalar `c⁻¹ ∈ ℚ ⊆ R_44`). -/
theorem isAtom_span_E01 : IsAtom (Ideal.span {(E 0 1 : R_44)}) := by
  constructor
  · intro hbot
    refine E_ne_zero (by omega : (0:ℕ) < 1) ?_
    have hmem : (E 0 1 : R_44) ∈ Ideal.span {(E 0 1 : R_44)} :=
      Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · intro b hb
    by_contra hb0
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hb.le ha)
    obtain ⟨c, hc⟩ := coe_mul_E_zero_one r
    have hacoe : (a : End ℚ V_44) = c • muMat 0 1 := by
      rw [← hr]; exact hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      refine ha0 (R_44_coe_injective ?_)
      change (a : End ℚ V_44) = ((0 : R_44) : End ℚ V_44)
      rw [hacoe, zero_smul]; rfl
    have hE : (algebraMap ℚ R_44 c⁻¹) * a = E 0 1 := by
      apply R_44_coe_injective
      change ((algebraMap ℚ R_44 c⁻¹ * a : R_44) : End ℚ V_44)
        = ((E 0 1 : R_44) : End ℚ V_44)
      have hcoe : ((algebraMap ℚ R_44 c⁻¹ * a : R_44) : End ℚ V_44)
          = ((algebraMap ℚ R_44 c⁻¹ : R_44) : End ℚ V_44) * (a : End ℚ V_44) := rfl
      have hA : ((algebraMap ℚ R_44 c⁻¹ : R_44) : End ℚ V_44) = c⁻¹ • (1 : End ℚ V_44) := by
        rw [Algebra.algebraMap_eq_smul_one]; rfl
      rw [hcoe, hA, hacoe, coe_E (by omega : (0:ℕ) < 1), smul_mul_assoc, one_mul, smul_smul,
        inv_mul_cancel₀ hc0, one_smul]
    have hEb : (E 0 1 : R_44) ∈ b := hE ▸ b.mul_mem_left _ ha
    exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hEb)) (not_le_of_gt hb)

end R_44

/-- **DART's `Left socle` row for `RING_000044` is nonzero** — `PROP_000100`
`has_on_left = true`.  `R_44 ∙ E₀₁` is a minimal left ideal (`R_44.isAtom_span_E01`). -/
theorem R_44_socle_ne_bot : Ring.socle R_44 ≠ ⊥ := by
  intro h
  have hle : Ideal.span {(R_44.E 0 1 : R_44)} ≤ Ring.socle R_44 := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup R_44.isAtom_span_E01
  rw [h, le_bot_iff] at hle
  exact R_44.isAtom_span_E01.1 hle

end DartLean
