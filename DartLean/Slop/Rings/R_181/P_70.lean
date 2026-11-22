module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_181.P_176
public import DartLean.Slop.Rings.R_181.P_178

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # `RING_000181 = lim T_{2^n}(ℚ)` is not hereditary (`PROP_000070`), on either side

Points of the limit are `2`-adic integers (a level-`n` position is a residue mod `2ⁿ`; doubling
`A ↦ diag(A, A)` adds the most significant bit).  Follow the points `-1` (`cpos`, all bits `1`)
and `-2` (`rpos`): `χ₋₁`, `χ₋₂` (diagonal entries) are ring homs `R → ℚ` and the entry
`ε(z) = z_{-2,-1}` satisfies `ε(a z) = χ₋₂(a) ε(z) + ε(a) χ₋₁(z)` (`rk(-1) = rk(-2) + 1`).

**The left ideal `I = ker χ₋₁` is not projective.**  Let `u = E₀₁` at level `1`
(`χ₋₁(u) = 0`, `ε(u) = 1`).

* *Every `f : I → R` has `χ₋₂(f u) = 0`* (`chiR_apply_u`).  Say `f u` lives at level `N`.  With
  `d = (-1 mod 2ᴺ)` and `d' = d - 1` at level `N + 1` in block `0` (so `d ≠ -1`, and `d'` is a copy
  of `-2`), the idempotent `g = E_{dd}` lies in `I`, and `E_{d'd} = E_{d'd} g = E_{d'd'} u`.  Hence
  `E_{d'd} f(g) = E_{d'd'} f(u)`; the left side is strictly upper triangular, and the `(d', d')`
  entry of the right side is `χ₋₂(f u)`.
* *Projectivity would give `ε(u) = 0`.*  A dual basis `u = ∑ₚ s_p(u) p` (`p ∈ I`, `s_p : I → R`)
  gives `ε(u) = ∑ₚ (χ₋₂(s_p u) ε(p) + ε(s_p u) χ₋₁(p)) = 0`, as `χ₋₂(s_p u) = 0 = χ₋₁(p)`.

The right side follows from the involution. -/

namespace R_181

open R_181

/-- The point `-1`: all bits `1`. -/
def cpos : ∀ n : ℕ, I n
  | 0 => default
  | n + 1 => (cpos n, 1)

/-- The point `-2`: bit `0` is `0`, all other bits `1`. -/
def rpos : ∀ n : ℕ, I n
  | 0 => default
  | 1 => ((default : I 0), 0)
  | n + 2 => (rpos (n + 1), 1)

theorem rk_cpos : ∀ n : ℕ, rk n (cpos n) + 1 = 2 ^ n
  | 0 => by simp [rk]
  | n + 1 => by
    have h := rk_cpos n
    change (1 : Fin 2).val * 2 ^ n + rk n (cpos n) + 1 = 2 ^ (n + 1)
    simp only [Fin.val_one, one_mul, pow_succ]; omega

theorem rk_rpos : ∀ n : ℕ, rk (n + 1) (rpos (n + 1)) + 2 = 2 ^ (n + 1)
  | 0 => by
    change (0 : Fin 2).val * 2 ^ 0 + rk 0 default + 2 = 2 ^ 1
    simp [rk]
  | n + 1 => by
    have h := rk_rpos n
    change (1 : Fin 2).val * 2 ^ (n + 1) + rk (n + 1) (rpos (n + 1)) + 2 = 2 ^ (n + 2)
    simp only [Fin.val_one, one_mul, pow_succ] at h ⊢; omega

theorem rk_rpos_cpos (n : ℕ) : rk (n + 1) (cpos (n + 1)) = rk (n + 1) (rpos (n + 1)) + 1 := by
  have h1 := rk_cpos (n + 1)
  have h2 := rk_rpos n
  omega

theorem rpos_succ : ∀ n : ℕ, ∃ b, rpos (n + 1) = ((rpos n, b) : I (n + 1))
  | 0 => ⟨0, rfl⟩
  | _ + 1 => ⟨1, rfl⟩

/-- Diagonal entry at `-1`. -/
def χc (n : ℕ) (A : Tri n) : ℚ := (A : Mat n) (cpos n) (cpos n)
/-- Diagonal entry at `-2`. -/
def χr (n : ℕ) (A : Tri n) : ℚ := (A : Mat n) (rpos n) (rpos n)
/-- The entry at `(-2, -1)` (`0` on level `0`, where the two points coincide). -/
def εn : ∀ n : ℕ, Tri n → ℚ
  | 0 => fun _ => 0
  | n + 1 => fun A => (A : Mat (n + 1)) (rpos (n + 1)) (cpos (n + 1))

theorem χc_dbl (n : ℕ) (A : Tri n) : χc (n + 1) (dblUT n A) = χc n A := by
  simp only [χc, cpos]; rw [R_181.dblUT_apply]; simp

theorem χr_dbl (n : ℕ) (A : Tri n) : χr (n + 1) (dblUT n A) = χr n A := by
  obtain ⟨b, hb⟩ := rpos_succ n
  simp only [χr]; rw [hb, R_181.dblUT_apply]; simp

theorem εn_dbl : ∀ (n : ℕ) (A : Tri n), εn (n + 1) (dblUT n A) = εn n A
  | 0, A => by
    simp only [εn]
    rw [show rpos 1 = (((default : I 0), 0) : I 1) from rfl,
      show cpos 1 = (((default : I 0), 1) : I 1) from rfl, R_181.dblUT_apply]
    simp
  | n + 1, A => by
    simp only [εn]
    rw [show rpos (n + 2) = ((rpos (n + 1), 1) : I (n + 2)) from rfl,
      show cpos (n + 2) = ((cpos (n + 1), 1) : I (n + 2)) from rfl, R_181.dblUT_apply]
    simp

theorem tower_compat {C : Type} (φ : ∀ n, Tri n → C)
    (h : ∀ n (A : Tri n), φ (n + 1) (dblUT n A) = φ n A) :
    ∀ n m (hnm : n ≤ m) (A : Tri n), φ m (triHom n m hnm A) = φ n A := by
  intro n m hnm A
  induction m, hnm using Nat.le_induction with
  | base => simp [triHom, tower_self]
  | succ m hm ih => rw [R_181.triHom_succ n m hm, h, ih]

/-- `χ₋₁` on the limit. -/
noncomputable def Xc (z : R_181) : ℚ :=
  DirectLimit.lift (fun i j h ↦ triHom i j h) χc
    (fun i j h x => (tower_compat χc χc_dbl i j h x).symm) z
/-- `χ₋₂` on the limit. -/
noncomputable def Xr (z : R_181) : ℚ :=
  DirectLimit.lift (fun i j h ↦ triHom i j h) χr
    (fun i j h x => (tower_compat χr χr_dbl i j h x).symm) z
/-- `ε` on the limit. -/
noncomputable def Xe (z : R_181) : ℚ :=
  DirectLimit.lift (fun i j h ↦ triHom i j h) εn
    (fun i j h x => (tower_compat εn εn_dbl i j h x).symm) z

theorem Xc_ι (n : ℕ) (A : Tri n) : Xc (R_181.ι n A) = χc n A := rfl
theorem Xr_ι (n : ℕ) (A : Tri n) : Xr (R_181.ι n A) = χr n A := rfl
theorem Xe_ι (n : ℕ) (A : Tri n) : Xe (R_181.ι n A) = εn n A := rfl

/-- Two elements at a common level `≥ n₀`. -/
theorem common (z w : R_181) (n₀ : ℕ) :
    ∃ m, n₀ ≤ m ∧ ∃ A B : Tri m, z = R_181.ι m A ∧ w = R_181.ι m B := by
  obtain ⟨m, hm, A, rfl⟩ := R_181.exists_level_ge z n₀
  obtain ⟨m', hm', B, rfl⟩ := R_181.exists_level_ge w m
  exact ⟨m', hm.trans hm', triHom m m' hm' A, B, (R_181.ι_triHom _ _ _ _).symm, rfl⟩

/-- The diagonal of a product of upper triangular matrices. -/
theorem diag_mul {n : ℕ} (A B : Tri n) (x : I n) :
    ((A * B : Tri n) : Mat n) x x = (A : Mat n) x x * (B : Mat n) x x := by
  change ((A : Mat n) * (B : Mat n)) x x = _
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · intro l _ hl
    rcases lt_or_gt_of_ne (fun he => hl (rk_injective n he)) with hlt | hgt
    · rw [mem_UT.mp A.property _ _ hlt, zero_mul]
    · rw [mem_UT.mp B.property _ _ hgt, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem Xc_mul (a b : R_181) : Xc (a * b) = Xc a * Xc b := by
  obtain ⟨m, -, A, B, rfl, rfl⟩ := common a b 0
  rw [← map_mul, Xc_ι, Xc_ι, Xc_ι]
  exact diag_mul A B _

theorem Xc_add (a b : R_181) : Xc (a + b) = Xc a + Xc b := by
  obtain ⟨m, -, A, B, rfl, rfl⟩ := common a b 0
  rw [← map_add, Xc_ι, Xc_ι, Xc_ι]; rfl

theorem Xe_add (a b : R_181) : Xe (a + b) = Xe a + Xe b := by
  obtain ⟨m, -, A, B, rfl, rfl⟩ := common a b 0
  rw [← map_add, Xe_ι, Xe_ι, Xe_ι]
  cases m with
  | zero => simp [εn]
  | succ m => rfl

theorem Xe_zero : Xe 0 = 0 := by
  rw [show (0 : R_181) = R_181.ι 0 0 from (map_zero _).symm, Xe_ι]; rfl

/-- `ε` as an additive map. -/
noncomputable def XeHom : R_181 →+ ℚ where
  toFun := Xe
  map_zero' := Xe_zero
  map_add' := Xe_add

/-- **The product rule** `ε(a z) = χ₋₂(a) ε(z) + ε(a) χ₋₁(z)`. -/
theorem Xe_mul (a b : R_181) : Xe (a * b) = Xr a * Xe b + Xe a * Xc b := by
  obtain ⟨m, hm, A, B, rfl, rfl⟩ := common a b 1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← map_mul, Xe_ι, Xe_ι, Xe_ι, Xr_ι, Xc_ι]
  simp only [εn, χr, χc]
  change ((A : Mat (n + 1)) * (B : Mat (n + 1))) _ _ = _
  have hrc := rk_rpos_cpos n
  have hne : rpos (n + 1) ≠ cpos (n + 1) := fun h => by rw [h] at hrc; omega
  rw [Matrix.mul_apply, Fintype.sum_eq_add (rpos (n + 1)) (cpos (n + 1)) hne]
  rintro l ⟨h1, h2⟩
  have h1' : rk (n + 1) l ≠ rk (n + 1) (rpos (n + 1)) := fun he => h1 (rk_injective _ he)
  have h2' : rk (n + 1) l ≠ rk (n + 1) (cpos (n + 1)) := fun he => h2 (rk_injective _ he)
  by_cases hl : rk (n + 1) l < rk (n + 1) (rpos (n + 1))
  · rw [mem_UT.mp A.property _ _ hl, zero_mul]
  · rw [mem_UT.mp B.property _ _ (by omega), mul_zero]

theorem rk_rpos_cpos_one : rk 1 (cpos 1) = rk 1 (rpos 1) + 1 := rk_rpos_cpos 0

/-- The left ideal `ker χ₋₁`. -/
noncomputable def I₁ : Ideal R_181 where
  carrier := {z | Xc z = 0}
  add_mem' := fun {a b} ha hb => by
    change Xc (a + b) = 0; rw [Xc_add, show Xc a = 0 from ha, show Xc b = 0 from hb, add_zero]
  zero_mem' := by
    change Xc 0 = 0
    rw [show (0 : R_181) = R_181.ι 0 0 from (map_zero _).symm, Xc_ι]; rfl
  smul_mem' := fun r z hz => by
    change Xc (r * z) = 0; rw [Xc_mul, show Xc z = 0 from hz, mul_zero]

/-- `u = E₀₁` on level `1`. -/
noncomputable def U₁ : Tri 1 :=
  ⟨Matrix.single (rpos 1) (cpos 1) (1 : ℚ), by
    intro x y hxy
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩
    have := rk_rpos_cpos_one
    omega⟩

noncomputable def u : R_181 := R_181.ι 1 U₁

theorem u_mem : u ∈ I₁ := by
  change χc 1 U₁ = 0
  simp [χc, U₁, rpos, cpos]

theorem Xe_u : Xe u = 1 := by
  change εn 1 U₁ = 1
  simp [εn, U₁]

/-- The row of `u` at `-2`, on every level `N ≥ 1`. -/
theorem row_u : ∀ N (h : 1 ≤ N) (y : I N),
    ((triHom 1 N h U₁ : Tri N) : Mat N) (rpos N) y = if y = cpos N then 1 else 0 := by
  intro N h
  induction N, h using Nat.le_induction with
  | base =>
    intro y
    rw [show triHom 1 1 le_rfl U₁ = U₁ by simp [triHom, tower_self]]
    change Matrix.single (rpos 1) (cpos 1) (1 : ℚ) (rpos 1) y = _
    rw [Matrix.single_apply]
    simp [eq_comm]
  | succ N hN ih =>
    intro y
    rw [R_181.triHom_succ 1 N hN, R_181.dblUT_apply]
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨y1, y2⟩ := y
    change (if (1 : Fin 2) = y2 then ((triHom 1 (n + 1) hN U₁ : Tri (n + 1)) : Mat (n + 1))
      (rpos (n + 1)) y1 else 0) =
      if ((y1, y2) : I (n + 2)) = ((cpos (n + 1), 1) : I (n + 2)) then (1 : ℚ) else 0
    rw [ih]
    by_cases h1 : y1 = cpos (n + 1) <;> by_cases h2 : y2 = 1 <;> simp [h1, h2, eq_comm]

/-- **Every `f : I₁ → R` has `χ₋₂(f u) = 0`.** -/
theorem Xr_apply_u (f : I₁ →ₗ[R_181] R_181) : Xr (f ⟨u, u_mem⟩) = 0 := by
  obtain ⟨N, hN1, A, hA⟩ := R_181.exists_level_ge (f ⟨u, u_mem⟩) 1
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let d : I (n + 2) := (cpos (n + 1), 0)
  let d' : I (n + 2) := (rpos (n + 1), 0)
  have hrk : rk (n + 2) d' + 1 = rk (n + 2) d := by
    have := rk_rpos_cpos n
    change (0 : Fin 2).val * 2 ^ (n + 1) + rk (n + 1) (rpos (n + 1)) + 1 =
      (0 : Fin 2).val * 2 ^ (n + 1) + rk (n + 1) (cpos (n + 1))
    simp only [Fin.val_zero, zero_mul, zero_add]
    omega
  let G : Tri (n + 2) := ⟨Matrix.single d d (1 : ℚ), by
    intro x y hxy
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩; omega⟩
  let G' : Tri (n + 2) := ⟨Matrix.single d' d' (1 : ℚ), by
    intro x y hxy
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩; omega⟩
  let P : Tri (n + 2) := ⟨Matrix.single d' d (1 : ℚ), by
    intro x y hxy
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩; omega⟩
  have hG : R_181.ι (n + 2) G ∈ I₁ := by
    change Matrix.single d d (1 : ℚ) ((cpos (n + 1), 1) : I (n + 2))
      ((cpos (n + 1), 1) : I (n + 2)) = 0
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨h, -⟩
    exact absurd (congrArg Prod.snd h) (by simp [d])
  have h1K : 1 ≤ n + 2 := by omega
  have hUK : R_181.ι (n + 2) (triHom 1 (n + 2) h1K U₁) = u := R_181.ι_triHom 1 (n + 2) h1K U₁
  have hPG : P * G = P := by
    apply Subtype.ext
    change Matrix.single d' d (1 : ℚ) * Matrix.single d d 1 = Matrix.single d' d 1
    rw [Matrix.single_mul_single_same, mul_one]
  have hGU : G' * triHom 1 (n + 2) h1K U₁ = P := by
    apply Subtype.ext
    change Matrix.single d' d' (1 : ℚ) * ((triHom 1 (n + 2) h1K U₁ : Tri (n + 2)) : Mat (n + 2)) =
      Matrix.single d' d (1 : ℚ)
    ext x y
    by_cases hx : x = d'
    · subst hx
      rw [Matrix.single_mul_apply_same, one_mul, R_181.triHom_succ 1 (n + 1) (by omega),
        R_181.dblUT_apply, Matrix.single_apply]
      obtain ⟨y1, y2⟩ := y
      change (if (0 : Fin 2) = y2 then ((triHom 1 (n + 1) _ U₁ : Tri (n + 1)) : Mat (n + 1))
        (rpos (n + 1)) y1 else 0) = _
      rw [row_u]
      by_cases h1 : y1 = cpos (n + 1) <;> by_cases h2 : y2 = 0 <;> simp [h1, h2, d, eq_comm]
    · rw [Matrix.single_mul_apply_of_ne (c := (1 : ℚ)) d' d' x y hx, Matrix.single_apply_of_ne]
      rintro ⟨h, -⟩; exact hx h.symm
  have hPband : R_181.Band 1 P := by
    intro x y hxy
    by_contra hcon
    exact hxy (Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; omega))
  -- `E_{d'd} f(g) = E_{d'd'} f(u)`.
  let gI : I₁ := ⟨R_181.ι (n + 2) G, hG⟩
  have hsm : (R_181.ι (n + 2) P) • gI = (R_181.ι (n + 2) G') • (⟨u, u_mem⟩ : I₁) := by
    apply Subtype.ext
    change R_181.ι (n + 2) P * R_181.ι (n + 2) G = R_181.ι (n + 2) G' * u
    rw [← hUK, ← map_mul, ← map_mul, hPG, hGU]
  have hf := congrArg f hsm
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf
  obtain ⟨M, hKM, B, hB⟩ := R_181.exists_level_ge (f gI) (n + 2)
  have hNM : n + 1 ≤ M := by omega
  rw [hB, hA, ← R_181.ι_triHom (n + 2) M hKM P, ← map_mul, ← R_181.ι_triHom (n + 2) M hKM G',
    ← R_181.ι_triHom (n + 1) M hNM A, ← map_mul] at hf
  have hmat := R_181.ι_injective M hf
  set e : I M := up d' hKM
  have h0 : ((triHom (n + 2) M hKM P * B : Tri M) : Mat M) e e = 0 := by
    by_contra hne
    have := ((R_181.Band.triHom hPband M hKM).mul_right B) e e hne
    omega
  rw [hmat, diag_mul] at h0
  have h1 : ((triHom (n + 2) M hKM G' : Tri M) : Mat M) e e = 1 := by
    rw [triHom_up]
    exact Matrix.single_apply_same _ _ _
  have hupd' : d' = up (rpos (n + 1)) (Nat.le_succ (n + 1)) := by
    rw [up_succ _ le_rfl, up_self]
  have h2 : ((triHom (n + 1) M hNM A : Tri M) : Mat M) e e =
      (A : Mat (n + 1)) (rpos (n + 1)) (rpos (n + 1)) := by
    simp only [e]
    rw [hupd', up_trans, triHom_up]
  rw [h1, h2, one_mul] at h0
  rw [hA, Xr_ι]
  exact h0

end R_181

open R_181 in
/-- **`RING_000181` is not left hereditary** (`PROP_000070`, DART side `2`): the maximal left
ideal `ker χ₋₁` is not projective. -/
@[dart_ring_property]
theorem not_P_70_left_R_181 : ¬ P_70.left R_181 := by
  intro h
  obtain ⟨s, hs⟩ := Module.projective_def.mp (h I₁)
  set v := s ⟨u, u_mem⟩
  have h1 : ((v.sum fun p r => r • p : I₁) : R_181) = u := by
    have := congrArg Subtype.val (hs ⟨u, u_mem⟩)
    rwa [Finsupp.linearCombination_apply] at this
  rw [Finsupp.sum, Submodule.coe_sum] at h1
  have h2 := congrArg XeHom h1
  rw [map_sum] at h2
  have h3 : ∀ p ∈ v.support, XeHom ((v p • p : I₁) : R_181) = 0 := by
    intro p _
    change Xe ((v p : R_181) * (p : R_181)) = 0
    rw [Xe_mul, show Xc (p : R_181) = 0 from p.property, mul_zero, add_zero]
    have := Xr_apply_u ((Finsupp.lapply p).comp s)
    rw [LinearMap.comp_apply, Finsupp.lapply_apply] at this
    rw [this, zero_mul]
  rw [Finset.sum_eq_zero h3] at h2
  have h4 : XeHom u = 1 := Xe_u
  rw [h4] at h2
  exact zero_ne_one h2

/-- **`RING_000181` is not right hereditary** (`PROP_000070`, DART side `3`), via the
involution. -/
@[dart_ring_property]
theorem not_P_70_right_R_181 : ¬ P_70.right R_181 := fun h =>
  not_P_70_left_R_181 (R_181.left_of_right h)

end DartLean
