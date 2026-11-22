module

public import DartLean.Slop.Rings.R_44.Def

@[expose] public section

namespace DartLean

open Module (End)

/-! # Matrix-unit arithmetic in `RING_000044`

`Def.lean` already builds the matrix unit `muMat i j : End ℚ V_44` (`E_{ij}`, the endomorphism
sending `eⱼ ↦ eᵢ` and every other basis vector to `0`) and shows `muMat i j ∈ S_44` for `i < j`.
This file records the multiplication table `E_{ij} E_{kl} = δ_{jk} E_{il}` and packages the
matrix units as elements `E i j : R_44`, which is what the property files below need. -/

theorem muMat_mul (i j k l : ℕ) :
    muMat i j * muMat k l = if j = k then muMat i l else 0 := by
  refine End_ext_ev fun m => ?_
  by_cases hm : m = l
  · subst hm
    by_cases hjk : j = k
    · subst hjk
      simp [mul_apply_eq_comp, muMat_ev]
    · simp [mul_apply_eq_comp, muMat_ev, hjk, Ne.symm hjk]
  · by_cases hjk : j = k
    · subst hjk
      simp [mul_apply_eq_comp, muMat_ev, hm]
    · simp [mul_apply_eq_comp, muMat_ev, hm, hjk]

theorem muMat_ne_zero (i j : ℕ) : muMat i j ≠ 0 := by
  intro h
  have : muMat i j (ev44 j) = 0 := by rw [h]; simp
  rw [muMat_ev] at this
  simp only [reduceIte] at this
  exact ev_ne_zero i this

namespace R_44

/-- The matrix unit `E_{ij}` as an element of `R_44` (junk value `0` unless `i < j`). -/
noncomputable def E (i j : ℕ) : R_44 :=
  if h : i < j then ofS (muMat i j) (muMat_mem_S_44 h) else 0

@[simp] theorem coe_E {i j : ℕ} (h : i < j) : ((E i j : R_44) : End ℚ V_44) = muMat i j := by
  simp only [E, h, reduceDIte, coe_ofS]

theorem E_ne_zero {i j : ℕ} (h : i < j) : (E i j : R_44) ≠ 0 := by
  intro h0
  have : ((E i j : R_44) : End ℚ V_44) = 0 := by rw [h0]; rfl
  rw [coe_E h] at this
  exact muMat_ne_zero i j this

theorem E_mul_E {i j l : ℕ} (hij : i < j) (hjl : j < l) :
    (E i j : R_44) * E j l = E i l := by
  apply R_44_coe_injective
  change ((E i j : R_44) : End ℚ V_44) * ((E j l : R_44) : End ℚ V_44)
      = ((E i l : R_44) : End ℚ V_44)
  rw [coe_E hij, coe_E hjl, coe_E (hij.trans hjl), muMat_mul]
  simp

theorem E_mul_E_of_ne {i j k l : ℕ} (hij : i < j) (hkl : k < l) (h : j ≠ k) :
    (E i j : R_44) * E k l = 0 := by
  apply R_44_coe_injective
  change ((E i j : R_44) : End ℚ V_44) * ((E k l : R_44) : End ℚ V_44)
      = ((0 : R_44) : End ℚ V_44)
  rw [coe_E hij, coe_E hkl, muMat_mul]
  simp [h]

end R_44

end DartLean
