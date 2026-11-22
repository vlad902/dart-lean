module

public import DartLean.Slop.Regular.RankCompletion
public import DartLean.Slop.Regular.RankFunctionCompletion
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-!
# The rank-metric completion `RC k E` is von Neumann regular

K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, Theorem 19.6(a), p. 284, for the
concrete regular ring `Lim k E = lim→ M_{n_v}(E)` with its normalized-rank metric
(`DartLean/Slop/Regular/RankCompletion.lean`).

* `isVonNeumannRegular_Lim` — each `M_{n_v}(E)` is semisimple (Wedderburn–Artin, Mathlib), hence
  regular, and every element of the direct limit lives in some `M_{n_v}(E)`.
* `exists_quasiInv_near` — the replacement for Goodearl's Lemma 19.2 (p. 283): if `a₁ g₁ a₁ = a₁`
  then every `a₂` has a quasi-inverse `g₂` with `N(g₁ - g₂) ≤ 3 N(a₁ - a₂)`.  Goodearl gets the
  constant `2` via module-theoretic comparison of principal right ideals; we use instead the
  purely ring-theoretic argument behind "`x - xyx` regular ⟹ `x` regular": with
  `u = a₂ - a₂ g₁ a₂` (so `N u ≤ 3 N(a₁ - a₂)`), `z` a quasi-inverse of `u` and `w = z u z`,
  `g₂ = g₁ + (1 - g₁ a₂) w (1 - a₂ g₁)` works, and `N(g₂ - g₁) ≤ N w ≤ N u`.  Only
  subadditivity and two-sided submultiplicativity of `N` are used.
* `isVonNeumannRegular_RC` — Goodearl 19.6(a): approximate `x` by `aₙ` with `N(aₙ - aₙ₊₁)`
  geometrically small, pick quasi-inverses `gₙ` successively with the lemma above, so `gₙ` is
  Cauchy with limit `y`, and `x y x = lim aₙ gₙ aₙ = lim aₙ = x`.
* The cheap half of Goodearl 19.6(b): `NC` is nonnegative, subadditive, submultiplicative on both
  sides, even, `NC 1 = 1`, and `NC x = 0 ↔ x = 0`.
* Goodearl 19.6(b), additivity: `NC_add_of_orthogonal`, via `rk_add_of_orthogonal` in `M_n(E)`
  and Goodearl's Lemmas 19.3–19.5 (`exists_idempotent_near`, `exists_orthogonal_near`,
  `exists_orthogonal_seq`).  So `NC` is a rank function on `RC k E`.

All of the above except the matrix computations is the abstract theory of
`DartLean/Slop/Regular/RankFunctionCompletion.lean` instantiated at the pseudo-rank function
`NlimRank k E` (the normalized rank `Nlim`) on `Lim k E`, whose metric is the `Nlim`-metric
(`dist_eq`); `NCRank k E` is the extension `NC` as a rank function on `RC k E`, and Goodearl 19.7
gives `injective_RC`, `injective_RC_op` (right and left self-injectivity).
-/

namespace DartLean
namespace RankCompletion

universe u

variable (k : ℕ → ℕ) (E : Type u) [DivisionRing E] [Fact (∀ v, 0 < k v)]

/-! ## The direct limit is regular -/

omit [Fact (∀ v, 0 < k v)] in
theorem isVonNeumannRegular_Mat (v : ℕ) : IsVonNeumannRegular (Mat k E v) :=
  isVonNeumannRegular_of_isSemisimpleRing _

omit [Fact (∀ v, 0 < k v)] in
/-- `lim→ M_{n_v}(E)` is von Neumann regular. -/
theorem isVonNeumannRegular_Lim : IsVonNeumannRegular (Lim k E) := by
  intro z
  obtain ⟨v, A, rfl⟩ := exists_ιL k E z
  obtain ⟨B, hB⟩ := isVonNeumannRegular_Mat k E v A
  exact ⟨ιL k E v B, by rw [← map_mul, ← map_mul, ← hB]⟩

/-! ## Additivity on orthogonal idempotents in `M_n(E)` -/

omit [Fact (∀ v, 0 < k v)] in
/-- `rk (e + f) = rk e + rk f` for orthogonal idempotent square matrices. -/
theorem rk_add_of_orthogonal {m : Type*} [Fintype m] {e f : Matrix m m E}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0) :
    rk (e + f) = rk e + rk f := by
  unfold rk
  have hsup : LinearMap.range (e + f).vecMulLinear =
      LinearMap.range e.vecMulLinear ⊔ LinearMap.range f.vecMulLinear := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_add]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨Matrix.vecMul x e, ?_⟩
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_add, hef, add_zero,
          he.eq]
      · rintro _ ⟨x, rfl⟩
        refine ⟨Matrix.vecMul x f, ?_⟩
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_add, hfe, zero_add,
          hf.eq]
  have hinf : LinearMap.range e.vecMulLinear ⊓ LinearMap.range f.vecMulLinear = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨x, rfl⟩, ⟨x', hx'⟩⟩
    simp only [Matrix.vecMulLinear_apply] at hx' ⊢
    rw [Submodule.mem_bot]
    have h1 : Matrix.vecMul (Matrix.vecMul x e) e = Matrix.vecMul x e := by
      rw [Matrix.vecMul_vecMul, he.eq]
    rw [← h1, ← hx', Matrix.vecMul_vecMul, hfe, Matrix.vecMul_zero]
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.vecMulLinear)
    (LinearMap.range f.vecMulLinear)
  rw [hinf, finrank_bot, add_zero, ← hsup] at this
  exact this

/-- `N (e + f) = N e + N f` for orthogonal idempotents of `lim→ M_{n_v}(E)`. -/
theorem Nlim_add_of_orthogonal {e f : Lim k E} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) : Nlim k E (e + f) = Nlim k E e + Nlim k E f := by
  obtain ⟨v, A, B, rfl, rfl⟩ := exists_ιL₂ k E e f
  have inj := ιL_injective k E v
  have hA : IsIdempotentElem A := inj (by rw [map_mul]; exact he)
  have hB : IsIdempotentElem B := inj (by rw [map_mul]; exact hf)
  have hAB : A * B = 0 := inj (by rw [map_mul, map_zero]; exact hef)
  have hBA : B * A = 0 := inj (by rw [map_mul, map_zero]; exact hfe)
  rw [← map_add, Nlim_ιL, Nlim_ιL, Nlim_ιL]
  unfold Nm
  rw [rk_add_of_orthogonal E hA hB hAB hBA, Nat.cast_add, add_div]

/-! ## `Nlim` is a pseudo-rank function; everything else is the abstract theory -/

/-- The normalized rank `Nlim` as a pseudo-rank function on `lim→ M_{n_v}(E)` (Goodearl ch. 16). -/
noncomputable def NlimRank : PseudoRankFunction (Lim k E) where
  toFun := Nlim k E
  nonneg' := Nlim_nonneg k E
  map_one' := Nlim_one k E
  mul_le_left' := Nlim_mul_le_left k E
  mul_le_right' := Nlim_mul_le_right k E
  add_of_orthogonal' := Nlim_add_of_orthogonal k E
  add_le' := Nlim_add_le k E

@[simp] theorem NlimRank_apply (a : Lim k E) : NlimRank k E a = Nlim k E a := rfl

theorem NlimRank_isRankFunction : (NlimRank k E).IsRankFunction := fun a h ↦
  (Nlim_eq_zero_iff k E a).mp h

/-- If `a₁ g₁ a₁ = a₁`, then `a₂` has a quasi-inverse `g₂` with `N(g₁ - g₂) ≤ 3 N(a₁ - a₂)`. -/
theorem exists_quasiInv_near (a₁ g₁ a₂ : Lim k E) (h : a₁ * g₁ * a₁ = a₁) :
    ∃ g₂, a₂ * g₂ * a₂ = a₂ ∧ Nlim k E (g₁ - g₂) ≤ 3 * Nlim k E (a₁ - a₂) :=
  (NlimRank k E).exists_quasiInv_near (isVonNeumannRegular_Lim k E) a₁ g₁ a₂ h

/-- **Goodearl, Theorem 19.6(a)** (p. 284), for the rank-metric completion of
`lim→ M_{n_v}(E)`: `RC k E` is von Neumann regular. -/
theorem isVonNeumannRegular_RC : IsVonNeumannRegular (RC k E) :=
  (NlimRank k E).isVonNeumannRegular_completion (dist_eq k E) (isVonNeumannRegular_Lim k E)

/-! ## `NC` on the completion (Goodearl 19.6(b)) -/

theorem NC_nonneg (x : RC k E) : 0 ≤ NC k E x := (NlimRank k E).extend_nonneg (dist_eq k E) x

theorem NC_add_le (x y : RC k E) : NC k E (x + y) ≤ NC k E x + NC k E y :=
  (NlimRank k E).extend_add_le (dist_eq k E) x y

theorem NC_mul_le_left (x y : RC k E) : NC k E (x * y) ≤ NC k E x :=
  (NlimRank k E).extend_mul_le_left (dist_eq k E) x y

theorem NC_mul_le_right (x y : RC k E) : NC k E (x * y) ≤ NC k E y :=
  (NlimRank k E).extend_mul_le_right (dist_eq k E) x y

theorem NC_neg (x : RC k E) : NC k E (-x) = NC k E x := (NlimRank k E).extend_neg (dist_eq k E) x

theorem NC_eq_dist (x : RC k E) : NC k E x = dist x 0 := by
  rw [dist_eq_NC, sub_zero]

@[simp] theorem NC_zero : NC k E 0 = 0 := by rw [NC_eq_dist, dist_self]

theorem NC_eq_zero_iff (x : RC k E) : NC k E x = 0 ↔ x = 0 := by
  rw [NC_eq_dist, dist_eq_zero]

theorem NC_le_one (x : RC k E) : NC k E x ≤ 1 := by
  calc NC k E x = NC k E (x * 1) := by rw [mul_one]
    _ ≤ NC k E 1 := NC_mul_le_right k E x 1
    _ = 1 := NC_one k E

/-- **Goodearl, Lemma 19.3** (p. 283), with its rank consequence: every `x` is within
`N(x² - x)` of an idempotent. -/
theorem exists_idempotent_near (x : Lim k E) :
    ∃ g : Lim k E, IsIdempotentElem g ∧ Nlim k E (x - g) ≤ Nlim k E (x * x - x) :=
  (NlimRank k E).exists_idempotent_near (isVonNeumannRegular_Lim k E) x

/-- Inside `g`: an idempotent `e' ≤ g` (`g e' = e' g = e'`) with `e' R = g h R` and
`N e' ≤ N (g h)`. -/
theorem exists_sub_idempotent (g h : Lim k E) (hg : IsIdempotentElem g) :
    ∃ e' : Lim k E, IsIdempotentElem e' ∧ g * e' = e' ∧ e' * g = e' ∧ e' * (g * h) = g * h ∧
      Nlim k E e' ≤ Nlim k E (g * h) :=
  (NlimRank k E).exists_sub_idempotent (isVonNeumannRegular_Lim k E) g h hg

/-- **Goodearl, Lemma 19.4** (p. 284), with its rank consequence. -/
theorem exists_orthogonal_near (g h : Lim k E) (hg : IsIdempotentElem g)
    (hh : IsIdempotentElem h) :
    ∃ e f : Lim k E, IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f = 0 ∧ f * e = 0 ∧
      Nlim k E (g - e) ≤ Nlim k E (g * h) ∧ Nlim k E (h - f) ≤ Nlim k E (h * g) :=
  (NlimRank k E).exists_orthogonal_near (isVonNeumannRegular_Lim k E) g h hg hh

/-- Every point of `RC k E` is a limit of a sequence from `lim→ M_{n_v}(E)`. -/
theorem exists_seq_tendsto_coe (x : RC k E) :
    ∃ a : ℕ → Lim k E, Filter.Tendsto (fun n ↦ (a n : RC k E)) Filter.atTop (nhds x) :=
  exists_seq_tendsto_completion_coe x

/-- If `aₙ → x` and `N(aₙ - bₙ) ≤ cₙ → 0`, then `bₙ → x`. -/
theorem tendsto_of_Nlim_sub_le {a b : ℕ → Lim k E} {c : ℕ → ℝ} {x : RC k E}
    (ha : Filter.Tendsto (fun n ↦ (a n : RC k E)) Filter.atTop (nhds x))
    (hc : Filter.Tendsto c Filter.atTop (nhds 0)) (hab : ∀ n, Nlim k E (a n - b n) ≤ c n) :
    Filter.Tendsto (fun n ↦ (b n : RC k E)) Filter.atTop (nhds x) :=
  (NlimRank k E).tendsto_of_sub_le (dist_eq k E) ha hc hab

/-- `NC` along a convergent sequence from `Lim`. -/
theorem tendsto_Nlim {a : ℕ → Lim k E} {x : RC k E}
    (ha : Filter.Tendsto (fun n ↦ (a n : RC k E)) Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n ↦ Nlim k E (a n)) Filter.atTop (nhds (NC k E x)) :=
  (NlimRank k E).tendsto_extend (dist_eq k E) ha

/-- **Goodearl, Lemma 19.3 in the completion**: an idempotent of `RC k E` is a limit of
idempotents of `Lim k E`. -/
theorem exists_idempotent_seq {e : RC k E} (he : IsIdempotentElem e) :
    ∃ g : ℕ → Lim k E, (∀ n, IsIdempotentElem (g n)) ∧
      Filter.Tendsto (fun n ↦ (g n : RC k E)) Filter.atTop (nhds e) :=
  (NlimRank k E).exists_idempotent_seq (dist_eq k E) (isVonNeumannRegular_Lim k E) he

/-- **Goodearl, Lemma 19.5** (p. 284): orthogonal idempotents of `RC k E` are limits of orthogonal
idempotents of `Lim k E`. -/
theorem exists_orthogonal_seq {e f : RC k E} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) :
    ∃ a b : ℕ → Lim k E, (∀ n, IsIdempotentElem (a n) ∧ IsIdempotentElem (b n) ∧
        a n * b n = 0 ∧ b n * a n = 0) ∧
      Filter.Tendsto (fun n ↦ (a n : RC k E)) Filter.atTop (nhds e) ∧
      Filter.Tendsto (fun n ↦ (b n : RC k E)) Filter.atTop (nhds f) :=
  (NlimRank k E).exists_orthogonal_seq (dist_eq k E) (isVonNeumannRegular_Lim k E) he hf hef hfe

/-- **Goodearl, Theorem 19.6(b)** (p. 284), the additivity axiom: `NC (e + f) = NC e + NC f` for
orthogonal idempotents of `RC k E`. -/
theorem NC_add_of_orthogonal {e f : RC k E} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) : NC k E (e + f) = NC k E e + NC k E f :=
  (NlimRank k E).extend_add_of_orthogonal (dist_eq k E) (isVonNeumannRegular_Lim k E) he hf hef hfe

/-! ## `NC` is a rank function; Goodearl 19.7 -/

/-- **Goodearl 19.6(b)**: `NC` as a pseudo-rank function on `RC k E`. -/
noncomputable def NCRank : PseudoRankFunction (RC k E) :=
  (NlimRank k E).completionRank (dist_eq k E) (isVonNeumannRegular_Lim k E)

@[simp] theorem NCRank_apply (x : RC k E) : NCRank k E x = NC k E x := rfl

theorem NCRank_isRankFunction : (NCRank k E).IsRankFunction :=
  (NlimRank k E).isRankFunction_completionRank (dist_eq k E) (isVonNeumannRegular_Lim k E)

/-- **Goodearl, Theorem 19.7** (p. 285): `RC k E` is left self-injective. -/
theorem injective_RC : Module.Injective (RC k E) (RC k E) :=
  (NlimRank k E).injective_completion (dist_eq k E) (isVonNeumannRegular_Lim k E)

/-- **Goodearl, Theorem 19.7** (p. 285): `RC k E` is right self-injective. -/
theorem injective_RC_op : Module.Injective (RC k E)ᵐᵒᵖ (RC k E)ᵐᵒᵖ :=
  (NlimRank k E).injective_completion_op (dist_eq k E) (isVonNeumannRegular_Lim k E)

end RankCompletion
end DartLean
