module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_163.P_156

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000163` is not a left Ore ring (`PROP_000094`)

Camillo–Nielsen's McCoy ring (*McCoy rings and zero-divisors*, J. Pure Appl. Algebra **212**
(2008) 599–615, §3).  Take `s = 1 + a₀` and `r = y_∅` (the level-`1` letter `y_S`, `S = ∅`).

1. `s` is regular: under the grading coaction `ψ`, `ψ(s) = 1 + a₀·u`, and `f·(1 + a·u) = 0` or
   `(1 + a·u)·f = 0` forces `f = 0` in any polynomial ring (compare coefficients from the bottom).
2. A regular `s'` has `ε(s') = 1`: otherwise Camillo–Nielsen's Case A (`exists_left_annihilator`)
   gives a nonzero left annihilator of `s'`.
3. The specialization `φ : R₁₆₃ → M₂(𝔽₂)`, `a₀ ↦ E₂₂`, `y_∅ ↦ E₁₂`, every other letter `↦ 0`
   (no relation contains the product `a₀ y_∅`), lands in upper-triangular matrices and its
   `(1,1)` entry is `ε`.
4. A left Ore condition `s' y_∅ = r' (1 + a₀)` maps to `φ(s') E₁₂ = φ(r') E₁₁`; the `(1,2)` entry
   reads `ε(s') = 0`, contradicting 2. -/

/-! ### `1 + a₀` is regular -/

lemma eq_zero_of_mul_one_add_C_mul_X {A : Type*} [Ring A] {f : A[X]} (a : A)
    (h : f * (1 + C a * X) = 0) : f = 0 := by
  have hc : ∀ n, (f * (1 + C a * X)).coeff n = 0 := fun n => by rw [h, coeff_zero]
  ext n
  rw [coeff_zero]
  induction n with
  | zero =>
      have := hc 0
      rwa [mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_zero, add_zero] at this
  | succ n ih =>
      have := hc (n + 1)
      rwa [mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C, ih, zero_mul,
        add_zero] at this

lemma eq_zero_of_one_add_C_mul_X_mul {A : Type*} [Ring A] {f : A[X]} (a : A)
    (h : (1 + C a * X) * f = 0) : f = 0 := by
  have hc : ∀ n, ((1 + C a * X) * f).coeff n = 0 := fun n => by rw [h, coeff_zero]
  ext n
  rw [coeff_zero]
  induction n with
  | zero =>
      have := hc 0
      rwa [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero] at this
  | succ n ih =>
      have := hc (n + 1)
      rwa [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, ih, mul_zero,
        add_zero] at this

lemma psi163_one_add_v163 (v : Var163) :
    psi163 (1 + v163 v) = 1 + C (v163 v) * X := by
  rw [map_add, map_one, psi163_v163, C_mul_X_eq_monomial]

lemma psi163_injective {z : R_163} (h : psi163 z = 0) : z = 0 := by
  rw [← chi163_psi163 z, h, map_zero]

/-- `1 + v` is a (two-sided) non-zero-divisor for every letter `v`. -/
lemma one_add_v163_mem_nonZeroDivisors (v : Var163) :
    1 + v163 v ∈ nonZeroDivisors R_163 := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => psi163_injective ?_,
    fun z hz => psi163_injective ?_⟩
  · refine eq_zero_of_one_add_C_mul_X_mul (v163 v) ?_
    rw [← psi163_one_add_v163, ← map_mul, hz, map_zero]
  · refine eq_zero_of_mul_one_add_C_mul_X (v163 v) ?_
    rw [← psi163_one_add_v163, ← map_mul, hz, map_zero]

/-- A non-zero-divisor has augmentation `1`. -/
lemma eps163_eq_one_of_mem_nonZeroDivisors {s : R_163} (hs : s ∈ nonZeroDivisors R_163) :
    eps163 s = 1 := by
  by_contra hne
  have h0 : eps163 s = 0 := by
    generalize eps163 s = x at hne ⊢
    revert x
    decide
  obtain ⟨r, hr, hrs⟩ := exists_left_annihilator (g := C s) (fun i => by
    rw [coeff_C]
    split_ifs
    · exact h0
    · exact map_zero _)
  rw [← C_mul, C_eq_zero] at hrs
  exact hr ((mem_nonZeroDivisors_iff.mp hs).2 r hrs)

/-! ### The specialization `a₀ ↦ E₂₂`, `y_∅ ↦ E₁₂` -/

/-- Base values: `a₀ ↦ E₂₂`, everything else `↦ 0`. -/
def oreVal0163 : Gen163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | .a 0 => E22163
  | _ => 0

/-- Level-by-level values: the level-`1` letter `y_∅ ↦ E₁₂`, every other `x_S`/`y_S ↦ 0`. -/
noncomputable def oreValSig163 : ∀ k, Sig163 k → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => oreVal0163
  | 1 => Sum.elim oreVal0163 (Sum.elim (fun _ => 0) (fun S => if S = ∅ then E12163 else 0))
  | k + 2 => Sum.elim (oreValSig163 (k + 1)) (fun _ => 0)

/-- Values on `Σ n, Σₙ`. -/
noncomputable def oreVal163 : Var163 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | ⟨k, v⟩ => oreValSig163 k v

@[simp] lemma oreVal163_vb (i : ℕ) : oreVal163 (vb i) = 0 := by cases i <;> rfl
@[simp] lemma oreVal163_vc (i : ℕ) : oreVal163 (vc i) = 0 := by cases i <;> rfl
@[simp] lemma oreVal163_vd (i : ℕ) : oreVal163 (vd i) = 0 := by cases i <;> rfl
@[simp] lemma oreVal163_vx {k : ℕ} (S : Finset (Sig163 k)) : oreVal163 (vx S) = 0 := by
  cases k <;> rfl
@[simp] lemma oreVal163_vy_succ {k : ℕ} (S : Finset (Sig163 (k + 1))) :
    oreVal163 (vy S) = 0 := rfl

lemma oreVal163_vy_zero (S : Finset (Sig163 0)) :
    oreVal163 (vy S) = if S = ∅ then E12163 else 0 := rfl

lemma oreVal163_up (k : ℕ) (v : Sig163 k) :
    oreVal163 ⟨k + 1, Sig163.up v⟩ = oreVal163 ⟨k, v⟩ := by
  cases k <;> rfl

/-- Every value is upper triangular with zero `(1,1)` entry. -/
lemma oreValSig163_entries :
    ∀ (k : ℕ) (v : Sig163 k), oreValSig163 k v 1 0 = 0 ∧ oreValSig163 k v 0 0 = 0
  | 0, v => by
      change oreVal0163 v 1 0 = 0 ∧ oreVal0163 v 0 0 = 0
      rcases v with (_ | _) | _ | _ | _ <;> exact ⟨rfl, rfl⟩
  | 1, Sum.inl v => by
      change oreVal0163 v 1 0 = 0 ∧ oreVal0163 v 0 0 = 0
      rcases v with (_ | _) | _ | _ | _ <;> exact ⟨rfl, rfl⟩
  | 1, Sum.inr (Sum.inl _) => ⟨rfl, rfl⟩
  | 1, Sum.inr (Sum.inr S) => by
      change (if S = ∅ then E12163 else 0) 1 0 = 0 ∧ (if S = ∅ then E12163 else 0) 0 0 = 0
      split_ifs <;> exact ⟨rfl, rfl⟩
  | k + 2, Sum.inl v => oreValSig163_entries (k + 1) v
  | _ + 2, Sum.inr _ => ⟨rfl, rfl⟩

/-- The specialization `φ : R₁₆₃ → M₂(𝔽₂)`, `a₀ ↦ E₂₂`, `y_∅ ↦ E₁₂`, all else `↦ 0`. -/
noncomputable def oreSp163 : R_163 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) oreVal163, by
    intro p q h
    induction h with
    | tower k v => simp only [g163, FreeAlgebra.lift_ι_apply]; exact (oreVal163_up k v).symm
    | ac k => simp [g163]
    | adbc k => simp [g163]
    | bd k => simp [g163]
    | xa S j => simp [g163]
    | xb S j => simp [g163]
    | cy S j => simp [g163]
    | dy S j => simp [g163]
    | xs S s hs => simp [g163]
    | @sy k S s hs =>
        cases k with
        | zero =>
            simp only [g163, map_mul, FreeAlgebra.lift_ι_apply, map_zero]
            rw [oreVal163_vy_zero, ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_empty_of_mem hs)),
              mul_zero]
        | succ k => simp [g163]⟩

@[simp] lemma oreSp163_v163 (v : Var163) : oreSp163 (v163 v) = oreVal163 v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `φ` is upper triangular, and its `(1,1)` entry is the augmentation. -/
lemma oreSp163_entries (x : R_163) :
    oreSp163 x 1 0 = 0 ∧ oreSp163 x 0 0 = eps163 x := by
  obtain ⟨z, rfl⟩ := mk163_surjective x
  induction z using FreeAlgebra.induction with
  | grade0 c =>
      rw [AlgHom.commutes, AlgHom.commutes]
      simp [Matrix.algebraMap_matrix_apply]
  | grade1 v =>
      change oreSp163 (v163 v) 1 0 = 0 ∧ oreSp163 (v163 v) 0 0 = eps163 (v163 v)
      rw [oreSp163_v163, eps163_v163]
      exact oreValSig163_entries v.1 v.2
  | mul p q hp hq =>
      rw [map_mul, map_mul, map_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      rw [hp.1, hq.1, hp.2, hq.2]
      simp
  | add p q hp hq =>
      rw [map_add, map_add, map_add]
      simp only [Matrix.add_apply]
      rw [hp.1, hq.1, hp.2, hq.2]
      simp

/-- **`RING_000163` is not left Ore** (`PROP_000094`): `R (1 + a₀) ∩ (regular) · y_∅ = ∅`. -/
@[dart_ring_property]
theorem not_P_94_left_R_163 : ¬ P_94.left R_163 := by
  rintro ⟨inst⟩
  let s : nonZeroDivisors R_163 := ⟨1 + v163 (va 0), one_add_v163_mem_nonZeroDivisors (va 0)⟩
  have h := inst.ore_eq (v163 (vy (∅ : Finset (Sig163 0)))) s
  generalize inst.oreDenom (v163 (vy (∅ : Finset (Sig163 0)))) s = D at h
  generalize inst.oreNum (v163 (vy (∅ : Finset (Sig163 0)))) s = N at h
  have hY : oreSp163 (v163 (vy (∅ : Finset (Sig163 0)))) = E12163 := by
    rw [oreSp163_v163, oreVal163_vy_zero]
    simp only [↓reduceIte]
  have hs : oreSp163 (s : R_163) = !![1, 0; 0, 0] := by
    change oreSp163 (1 + v163 (va 0)) = _
    rw [map_add, map_one, oreSp163_v163]
    change 1 + E22163 = _
    decide
  have hφ := congrArg (fun m => oreSp163 m 0 1) h
  simp only [map_mul, hY, hs, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, E12163] at hφ
  have hD := oreSp163_entries (D : R_163)
  rw [eps163_eq_one_of_mem_nonZeroDivisors D.property] at hD
  simp [hD.2] at hφ

end DartLean
