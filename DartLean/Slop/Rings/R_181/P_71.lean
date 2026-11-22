module

public import DartLean.Slop.Modules.Semihereditary
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Annihilators.Rickart
public import DartLean.Slop.Rings.R_181.Properties

@[expose] public section

namespace DartLean

open BlockDoubling Matrix

/-! # `RING_000181 = lim T_{2^n}(ℚ)` is semihereditary (`PROP_000071`), on both sides

By Lam (7.63) (`isLeftSemihereditaryRing_of_isLeftRickartRing_matrix`) it suffices that every
`M_k(R)` is left Rickart.  An element `A ∈ M_k(R)` lives at some level, `A = ι_n A_n`, and
`T_{2^n}(ℚ)` is hereditary, so `M_k(T_{2^n}(ℚ))` is left Rickart (`isLeftRickartRing_matrix`):
`l(A_n) = M_k(T) E_n`.

The point is that this annihilator does not grow along the tower.  View `X ∈ M_k(T_{2^n}(ℚ))` as
a `ℚ`-matrix `big X` indexed by `Fin k × I n`.  Since the row of index `(a, i₀)` (`rk i₀ = 0`) of
an element of `M_k(T)` is unconstrained, the Rickart property at level `n` says: **every** row
vector `v` with `v · big A_n = 0` satisfies `v · big E_n = v` (`fullRow_of_rickart`).  This
"full-row" property passes through doubling (`big (dbl A)` is `big A` on each of the two blocks,
`fullRow_dbl`), hence to every level `m ≥ n`, and there it gives back `X A_m = 0 → X E_m = X`
for every `X` (`mul_eq_self_of_fullRow`).  So `l(A) = M_k(R) ι_n(E_n)`.

The right side follows from the anti-diagonal involution (`R_181.right_of_left`). -/

namespace R_181

variable {k : ℕ}

/-- `M_k(T_{2^n}(ℚ))` as one big `ℚ`-matrix. -/
def big {n : ℕ} (X : Matrix (Fin k) (Fin k) (Tri n)) : Matrix (Fin k × I n) (Fin k × I n) ℚ :=
  fun p q => ((X p.1 q.1 : Tri n) : Mat n) p.2 q.2

theorem big_mul {n : ℕ} (X Y : Matrix (Fin k) (Fin k) (Tri n)) : big (X * Y) = big X * big Y := by
  ext p q
  simp only [big, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [show ((∑ c, X p.1 c * Y c q.1 : Tri n) : Mat n) = ∑ c, ((X p.1 c : Mat n) * (Y c q.1 : Mat n))
    by push_cast; rfl]
  simp [Matrix.sum_apply, Matrix.mul_apply]

theorem big_injective {n : ℕ} : Function.Injective (big (k := k) (n := n)) := by
  intro X Y h
  ext a b i j
  exact congrFun (congrFun h (a, i)) (b, j)

/-- The full-row property: every row vector killed by `A` is fixed by `E`. -/
def FullRow {n : ℕ} (A E : Matrix (Fin k) (Fin k) (Tri n)) : Prop :=
  ∀ v : Fin k × I n → ℚ, v ᵥ* big A = 0 → v ᵥ* big E = v

theorem rk_default : ∀ n : ℕ, rk n default = 0
  | 0 => rfl
  | n + 1 => by
    change (default : Fin 2).val * 2 ^ n + rk n default = 0
    simp [rk_default n, Fin.default_eq_zero]

/-- The matrix of `M_k(T)` whose only nonzero row is `v`, placed at index `(a₀, i₀)`. -/
def rowMat {n : ℕ} (a₀ : Fin k) (v : Fin k × I n → ℚ) : Matrix (Fin k) (Fin k) (Tri n) :=
  fun a b => ⟨fun i j => if a = a₀ ∧ i = default then v (b, j) else 0, by
    intro i j hij
    by_cases h : a = a₀ ∧ i = default
    · rw [h.2, rk_default] at hij; omega
    · simp [h]⟩

theorem big_rowMat {n : ℕ} (a₀ : Fin k) (v : Fin k × I n → ℚ) (p q : Fin k × I n) :
    big (rowMat a₀ v) p q = if p = (a₀, default) then v q else 0 := by
  simp only [big, rowMat, Prod.ext_iff]

theorem rowMat_mul {n : ℕ} (a₀ : Fin k) (v : Fin k × I n → ℚ) (B : Matrix (Fin k) (Fin k) (Tri n))
    (p q : Fin k × I n) : (big (rowMat a₀ v) * big B) p q = if p = (a₀, default) then (v ᵥ* big B) q
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hp : p = (a₀, default)
  · simp only [big_rowMat, hp, ite_true, Matrix.vecMul, dotProduct]
  · simp [big_rowMat, hp]

/-- The level-`n` Rickart property gives the full-row property. -/
theorem fullRow_of_rickart {n : ℕ} (A E : Matrix (Fin k) (Fin k) (Tri n))
    (h : ∀ X, X * A = 0 ↔ X * E = X) : FullRow A E := by
  intro v hv
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨a₀⟩⟩
  · funext p; exact (IsEmpty.false p.1).elim
  have h1 : rowMat a₀ v * A = 0 := by
    apply big_injective
    rw [big_mul]
    ext p q
    rw [rowMat_mul, hv]
    simp [big]
  have h2 := congrArg big ((h _).mp h1)
  rw [big_mul] at h2
  funext q
  have := congrFun (congrFun h2 (a₀, default)) q
  rw [rowMat_mul, big_rowMat] at this
  simpa using this

/-- The full-row property gives back the annihilator statement at the same level. -/
theorem mul_eq_self_of_fullRow {n : ℕ} {A E : Matrix (Fin k) (Fin k) (Tri n)} (h : FullRow A E)
    (X : Matrix (Fin k) (Fin k) (Tri n)) (hX : X * A = 0) : X * E = X := by
  apply big_injective
  have h0 := congrArg big hX
  rw [big_mul] at h0 ⊢
  ext p q
  have hrow : big X p ᵥ* big A = 0 := by
    funext r
    have := congrFun (congrFun h0 p) r
    rw [Matrix.mul_apply] at this
    simpa [Matrix.vecMul, dotProduct, big] using this
  have := congrFun (h _ hrow) q
  rw [Matrix.mul_apply]
  simpa [Matrix.vecMul, dotProduct] using this

theorem big_dbl {n : ℕ} (A : Matrix (Fin k) (Fin k) (Tri n)) (a b : Fin k) (i j : I n)
    (c d : Fin 2) :
    big ((dblUT n).mapMatrix A) (a, (i, c)) (b, (j, d)) = if c = d then big A (a, i) (b, j) else 0 := by
  simp only [big, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact dbl_apply n _ (i, c) (j, d)

theorem vecMul_big_dbl {n : ℕ} (A : Matrix (Fin k) (Fin k) (Tri n)) (w : Fin k × I (n + 1) → ℚ)
    (b : Fin k) (j : I n) (d : Fin 2) :
    (w ᵥ* big ((dblUT n).mapMatrix A)) (b, (j, d)) =
      ((fun p : Fin k × I n => w (p.1, (p.2, d))) ᵥ* big A) (b, j) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun (i : I n) _ => ?_
  rw [Fin.sum_univ_two]
  have h := big_dbl A a b i j
  simp only [RingHom.mapMatrix_apply] at h
  fin_cases d <;> simp [h]

theorem fullRow_dbl {n : ℕ} {A E : Matrix (Fin k) (Fin k) (Tri n)} (h : FullRow A E) :
    FullRow ((dblUT n).mapMatrix A) ((dblUT n).mapMatrix E) := by
  intro w hw
  funext p
  obtain ⟨b, j, d⟩ := p
  have hd : (fun p : Fin k × I n => w (p.1, (p.2, d))) ᵥ* big A = 0 := by
    funext q
    obtain ⟨b', j'⟩ := q
    rw [← vecMul_big_dbl, hw]; rfl
  rw [vecMul_big_dbl, h _ hd]

theorem fullRow_tower {n : ℕ} {A E : Matrix (Fin k) (Fin k) (Tri n)} (h : FullRow A E) :
    ∀ m (hm : n ≤ m), FullRow ((triHom n m hm).mapMatrix A) ((triHom n m hm).mapMatrix E) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have : ∀ B : Matrix (Fin k) (Fin k) (Tri n), (triHom n n le_rfl).mapMatrix B = B := by
      intro B; ext a b; simp [triHom, tower_self]
    rw [this, this]; exact h
  | succ m hm ih =>
    have : ∀ B : Matrix (Fin k) (Fin k) (Tri n),
        (triHom n (m + 1) (hm.trans (Nat.le_succ m))).mapMatrix B =
          (dblUT m).mapMatrix ((triHom n m hm).mapMatrix B) := by
      intro B; ext a b; simp [DartLean.R_181.triHom_succ n m hm]
    rw [this, this]; exact fullRow_dbl ih

/-- Every matrix over `R_181` comes from some level `≥ n`. -/
theorem exists_level_matrix (X : Matrix (Fin k) (Fin k) R_181) (n : ℕ) :
    ∃ m, n ≤ m ∧ ∃ Xm : Matrix (Fin k) (Fin k) (Tri m), X = (R_181.ι m).mapMatrix Xm := by
  choose lvl x hx using fun a b => R_181.exists_ι (X a b)
  set m := n + ∑ a, ∑ b, lvl a b
  have hle : ∀ a b, lvl a b ≤ m := by
    intro a b
    have h1 : lvl a b ≤ ∑ b', lvl a b' :=
      Finset.single_le_sum (f := fun b' => lvl a b') (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have h2 : ∑ b', lvl a b' ≤ ∑ a', ∑ b', lvl a' b' :=
      Finset.single_le_sum (f := fun a' => ∑ b', lvl a' b') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
    omega
  refine ⟨m, Nat.le_add_right _ _, fun a b => triHom (lvl a b) m (hle a b) (x a b), ?_⟩
  refine Matrix.ext fun a b => ?_
  change X a b = R_181.ι m (triHom (lvl a b) m (hle a b) (x a b))
  rw [R_181.ι_triHom]
  exact hx a b

theorem mapMatrix_ι_injective (m : ℕ) {X Y : Matrix (Fin k) (Fin k) (Tri m)}
    (h : (R_181.ι m).mapMatrix X = (R_181.ι m).mapMatrix Y) : X = Y := by
  refine Matrix.ext fun a b => ?_
  exact R_181.ι_injective m (congrFun (congrFun h a) b)

theorem ι_triHom_matrix (n m : ℕ) (h : n ≤ m) (A : Matrix (Fin k) (Fin k) (Tri n)) :
    (R_181.ι m).mapMatrix ((triHom n m h).mapMatrix A) = (R_181.ι n).mapMatrix A := by
  refine Matrix.ext fun a b => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact R_181.ι_triHom n m h _

/-- `T_{2^n}(ℚ)` is left hereditary. -/
theorem P_70_left_Tri (n : ℕ) : P_70.left (Tri n) :=
  P_70.well_defined (R_181.triEquiv n).symm fun I => UpperTri.projective_ideal_UT I

/-- **Every matrix ring over `R_181` is left Rickart.** -/
theorem isLeftRickartRing_matrix_R_181 (k : ℕ) :
    IsLeftRickartRing (Matrix (Fin k) (Fin k) R_181) := by
  intro A
  obtain ⟨n, -, An, rfl⟩ := exists_level_matrix A 0
  have hT : IsLeftSemihereditaryRing (Tri n) := fun I _ => P_70_left_Tri n I
  obtain ⟨En, hEn, hrick⟩ := isLeftRickartRing_matrix hT k An
  have hfull : FullRow An En := fullRow_of_rickart An En hrick
  have hEA : En * An = 0 := (hrick En).mpr hEn.eq
  refine ⟨(R_181.ι n).mapMatrix En, hEn.map _, fun X => ⟨fun hXA => ?_, fun hXE => ?_⟩⟩
  · obtain ⟨m, hm, Xm, rfl⟩ := exists_level_matrix X n
    rw [← ι_triHom_matrix n m hm An] at hXA
    rw [← ι_triHom_matrix n m hm En, ← map_mul]
    rw [← map_mul] at hXA
    have h0 : Xm * (triHom n m hm).mapMatrix An = 0 :=
      mapMatrix_ι_injective m (by rw [hXA, map_zero])
    rw [mul_eq_self_of_fullRow (fullRow_tower hfull m hm) Xm h0]
  · rw [← hXE, mul_assoc, ← map_mul, hEA, map_zero, mul_zero]

end R_181

/-- **`RING_000181` is left semihereditary** (`PROP_000071`, DART side `2`). -/
@[dart_ring_property]
theorem P_71_left_R_181 : P_71.left R_181 :=
  isLeftSemihereditaryRing_of_isLeftRickartRing_matrix
    R_181.isLeftRickartRing_matrix_R_181

/-- **`RING_000181` is right semihereditary** (`PROP_000071`, DART side `3`), via the involution. -/
@[dart_ring_property]
theorem P_71_right_R_181 : P_71.right R_181 := R_181.right_of_left P_71_left_R_181

end DartLean
