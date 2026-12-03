module

public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.Rings.R_16.Def
public import DartLean.Slop.Triangular.UpperTriJacobson

@[expose] public section

namespace DartLean

/-! # `RING_000016` is compressible (`PROP_000144`)

DaRT's reason is "brute force", which only covers a single member of the family (`n = 2`).  Here
the cell is proved for every `n`, and indeed for `T_m(K)` over **any field** `K`
(`R_16.P_144_UT`): `Z(eTe) = K·e = e Z(T) e` for every idempotent `e` of `T = T_m(K)`.

The inclusion `⊇` is generic (`centerCorner_subset_cornerCenter`).  For `⊆`:

1. *Diagonalisation.*  Every idempotent `E` is `u D u⁻¹` for a unit `u` and a `0/1` diagonal
   idempotent `D` (`UpperTri.isIdempotentElem_iff_exists_unit_conj_diagUT`).
2. *Diagonal corners.*  An element `Z` of `D T D` commuting with all of `D T D` is `q · D`:
   commuting with `E_pp` (`p` in the support) kills row/column `p` off the diagonal, and
   commuting with `E_pq` (`p < q` in the support) gives `Z_pp = Z_qq`.

Conjugating back by `u`, `Z(E T E) = K·E`, and `q·E = E (q·1) E` with `q·1` central.

`exists_smul_of_corner_center` is also what `DartLean/Slop/Rings/R_181/Properties.lean` uses, level by
level, for the direct limit `⟶lim T_{2^m}(ℚ)`. -/

namespace R_16

open UpperTri

variable {K : Type*} [Field K] {m : ℕ}

theorem diagonal_mem_UT (d : Fin m → K) : Matrix.diagonal d ∈ UT m K := by
  intro i j h
  refine Matrix.diagonal_apply_ne d ?_
  rintro rfl
  omega

/-- If `Z` lives in the corner at a `0/1` diagonal idempotent `D` and centralises that corner,
then `Z = q • D`. -/
theorem exists_smul_diag {d : Fin m → K} (hd : ∀ i, d i = 0 ∨ d i = 1)
    {Z : Matrix (Fin m) (Fin m) K}
    (hZ : Z = Matrix.diagonal d * Z * Matrix.diagonal d)
    (hcomm : ∀ A ∈ UT m K, Z * (Matrix.diagonal d * A * Matrix.diagonal d)
      = (Matrix.diagonal d * A * Matrix.diagonal d) * Z) :
    ∃ q : K, Z = q • Matrix.diagonal d := by
  classical
  have hentry : ∀ p q, Z p q = d p * Z p q * d q := by
    intro p q
    conv_lhs => rw [hZ]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsupp : ∀ p q, d p = 0 ∨ d q = 0 → Z p q = 0 := by
    intro p q h
    rw [hentry p q]
    rcases h with h | h <;> rw [h] <;> ring
  have hoff : ∀ p, d p = 1 → ∀ t, Z p t = 0 ∨ t = p := by
    intro p hp t
    have hA : Matrix.diagonal (Pi.single p (1 : K)) ∈ UT m K := diagonal_mem_UT _
    have hDAD : Matrix.diagonal d * Matrix.diagonal (Pi.single p (1 : K)) * Matrix.diagonal d
        = Matrix.diagonal (Pi.single p (1 : K)) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases h : i = p
      · subst h; simp [hp]
      · simp [Pi.single_eq_of_ne h]
    have hc := hcomm _ hA
    rw [hDAD] at hc
    have h1 := congrFun (congrFun hc p) t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    by_cases h : t = p
    · exact Or.inr h
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_same] at h1
      exact Or.inl (by simpa using h1.symm)
  have heq : ∀ p q, d p = 1 → d q = 1 → p < q → Z p p = Z q q := by
    intro p q hp hq hpq
    have hA : Matrix.single p q (1 : K) ∈ UT m K := single_mem_UT (le_of_lt hpq) 1
    have hDAD : Matrix.diagonal d * Matrix.single p q (1 : K) * Matrix.diagonal d
        = Matrix.single p q (1 : K) := by
      funext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
      by_cases h : p = i ∧ q = j
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left ⟨rfl, rfl⟩, hp, hq]; ring
      · rw [ite_eq_right h]; ring
    have hc := hcomm _ hA
    rw [hDAD] at hc
    have hL : (Z * Matrix.single p q (1 : K)) p q = Z p p := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · rw [Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one]
      · intro b _ hb
        rw [Matrix.single_apply, ite_eq_right (fun h => hb h.1.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    have hR : (Matrix.single p q (1 : K) * Z) p q = Z q q := by
      rw [Matrix.mul_apply, Finset.sum_eq_single q]
      · rw [Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩, one_mul]
      · intro b _ hb
        rw [Matrix.single_apply, ite_eq_right (fun h => hb h.2.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [← hL, ← hR, hc]
  by_cases hall : ∀ i, d i = 0
  · refine ⟨0, ?_⟩
    funext i j
    rw [hsupp i j (Or.inl (hall i)), Matrix.smul_apply, zero_smul]
  · push Not at hall
    obtain ⟨p₀, hp₀⟩ := hall
    have hp₀1 : d p₀ = 1 := (hd p₀).resolve_left hp₀
    refine ⟨Z p₀ p₀, ?_⟩
    funext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      rcases hd i with h0 | h1
      · rw [hsupp i i (Or.inl h0), h0, mul_zero]
      · rw [h1, mul_one]
        rcases lt_trichotomy i p₀ with hlt | rfl | hgt
        · exact heq i p₀ h1 hp₀1 hlt
        · rfl
        · exact (heq p₀ i hp₀1 h1 hgt).symm
    · rw [Matrix.diagonal_apply_ne d hij, mul_zero]
      rcases hd i with h0 | h1
      · exact hsupp i j (Or.inl h0)
      · exact (hoff i h1 j).resolve_right (fun h => hij h.symm)

/-- Conjugation by a unit, as a ring automorphism. -/
def conjEquiv {R : Type*} [Ring R] (u : Rˣ) : R ≃+* R where
  toFun x := (↑u⁻¹ : R) * x * (u : R)
  invFun x := (u : R) * x * (↑u⁻¹ : R)
  left_inv x := by
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  right_inv x := by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  map_mul' x y := by
    simp only [mul_assoc]
    congr 1
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := by rw [mul_add, add_mul]

/-- **`Z(E T E) = K·E`** for an idempotent `E` of `T = T_m(K)`, `K` a field. -/
theorem exists_smul_of_corner_center {E Z : UT m K} (hE : IsIdempotentElem E)
    (hZ : Z = E * Z * E) (hcomm : ∀ A : UT m K, Z * (E * A * E) = (E * A * E) * Z) :
    ∃ q : K, Z.val = q • E.val := by
  obtain ⟨u, d, hd, hEu⟩ := (isIdempotentElem_iff_exists_unit_conj_diagUT E).mp hE
  have hDE : conjEquiv u E = diagUT d := by
    change (↑u⁻¹ : UT m K) * E * (u : UT m K) = diagUT d
    rw [hEu]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hY' : conjEquiv u Z = diagUT d * conjEquiv u Z * diagUT d := by
    conv_lhs => rw [hZ]
    rw [map_mul, map_mul, hDE]
  have hcomm' : ∀ A : UT m K, conjEquiv u Z * (diagUT d * A * diagUT d)
      = (diagUT d * A * diagUT d) * conjEquiv u Z := by
    intro A
    have hA : diagUT d * A * diagUT d = conjEquiv u (E * ((conjEquiv u).symm A) * E) := by
      rw [map_mul, map_mul, hDE, RingEquiv.apply_symm_apply]
    rw [hA, ← map_mul, ← map_mul, hcomm]
  obtain ⟨q, hq⟩ := exists_smul_diag hd
    (Z := (conjEquiv u Z).val) (congrArg Subtype.val hY')
    (fun A hA => congrArg Subtype.val (hcomm' ⟨A, hA⟩))
  refine ⟨q, ?_⟩
  have hZeq : Z = (conjEquiv u).symm (conjEquiv u Z) := (RingEquiv.symm_apply_apply _ _).symm
  rw [hZeq, hEu]
  change ((u : UT m K) * conjEquiv u Z * (↑u⁻¹ : UT m K)).val
    = q • ((u : UT m K) * diagUT d * (↑u⁻¹ : UT m K)).val
  simp only [Subring.coe_mul]
  rw [hq]
  change (u : UT m K).val * (q • (diagUT d).val) * (↑u⁻¹ : UT m K).val = _
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **`T_m(K)` is compressible** (`PROP_000144`) for every field `K` and every `m`. -/
theorem P_144_UT (m : ℕ) (K : Type*) [Field K] : P_144 (UT m K) := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro z ⟨⟨r, rfl⟩, hcomm⟩
  obtain ⟨q, hq⟩ := exists_smul_of_corner_center (E := e) (Z := e * r * e) he
    (by
      have h : e * (e * r * e) * e = (e * e) * r * (e * e) := by noncomm_ring
      rw [h, he.eq])
    (fun A => hcomm _ ⟨A, rfl⟩)
  let c : UT m K := ⟨Matrix.diagonal (fun _ => q), diagonal_mem_UT _⟩
  have hc : ∀ x : UT m K, c.val * x.val = q • x.val ∧ x.val * c.val = q • x.val := fun x =>
    ⟨by ext i j; simp [c, Matrix.diagonal_mul],
     by ext i j; simp [c, Matrix.mul_diagonal, mul_comm]⟩
  refine ⟨c, ?_, ?_⟩
  · rw [Semigroup.mem_center_iff]
    intro g
    refine Subtype.ext ?_
    simp only [Subring.coe_mul]
    rw [(hc g).1, (hc g).2]
  · refine Subtype.ext ?_
    rw [hq]
    simp only [Subring.coe_mul]
    rw [(hc e).2, Matrix.smul_mul]
    exact congrArg (q • ·) (congrArg Subtype.val he.eq)

end R_16

/-- **`RING_000016` (`T_n(F_2)`) is compressible** (`PROP_000144`), for every `n > 1`. -/
@[dart_ring_property]
theorem P_144_R_16 (prm : R_16.Param) : P_144 (R_16 prm) :=
  R_16.P_144_UT prm.n (ZMod 2)

end DartLean
