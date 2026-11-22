module

public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.Divisibility.AtomicClosureNormal
public import DartLean.Slop.Rings.R_210.Def

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000210` is a normal domain (`PROP_000127`)

DaRT records `has_on_left = true` with citation `CITE_000694` = M. Roitman, *Polynomial
extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993), 187–199, **Example 5.1**
(pp. 196–197) — "A normal atomic domain `A` …".

Roitman gets this from Theorem 3.3(8) (p. 194), "If `R` is normal, then so is `𝒜^∞`", which is
`Roitman.isIntegrallyClosed_atomicClosure` in `DartLean/Slop/Divisibility/AtomicClosureNormal.lean`.  What is
left is the base case, which Roitman leaves to the reader: DaRT's
`T = K[Z, {X/Zⁿ, Y/Zⁿ | n ≥ 0}]` is normal.

## `T` is normal

`T` is the increasing union of `Tₙ = K[X/Zⁿ, Y/Zⁿ, Z]` (`ρₙ` below is `K[a, b, c] → Tₙ`,
`a ↦ X/Zⁿ, b ↦ Y/Zⁿ, c ↦ Z`).  The field endomorphism `Θₙ` of `K(X, Y, Z)` extending the
polynomial map `X ↦ X Zⁿ, Y ↦ Y Zⁿ, Z ↦ Z` satisfies `Θₙ ∘ ρₙ = (K[X,Y,Z] ↪ K(X,Y,Z))`.  If `z`
is integral over `T`, it is integral over some `Tₙ`, so `Θₙ(z)` is integral over `K[X, Y, Z]`,
a UFD, hence `Θₙ(z) = f` is a polynomial, and `z = ρₙ(f) ∈ Tₙ ⊆ T` by injectivity of `Θₙ`. -/

namespace R_210.P127

open MvPolynomial R_210

variable (prm : R_210.Param.{u})

/-- `K[X, Y, Z] → K[X, Y, Z]`, `X ↦ X Zⁿ, Y ↦ Y Zⁿ, Z ↦ Z`. -/
noncomputable def alpha (N : ℕ) : Poly prm →+* Poly prm :=
  eval₂Hom C ![X 0 * X 2 ^ N, X 1 * X 2 ^ N, X 2]

/-- `K[a, b, c] → K(X, Y, Z)`, `a ↦ X/Zⁿ, b ↦ Y/Zⁿ, c ↦ Z`; its image is `Tₙ`. -/
noncomputable def rho (N : ℕ) : Poly prm →+* Frac prm :=
  eval₂Hom (coeHom prm) ![xDiv prm N, yDiv prm N, Zg prm]

theorem xDiv_mul_Zg_pow (N : ℕ) : xDiv prm N * Zg prm ^ N = Xg prm := by
  rw [xDiv, div_mul_cancel₀ _ (pow_ne_zero N (Zg_ne_zero prm))]

theorem yDiv_mul_Zg_pow (N : ℕ) : yDiv prm N * Zg prm ^ N = Yg prm := by
  rw [yDiv, div_mul_cancel₀ _ (pow_ne_zero N (Zg_ne_zero prm))]

theorem rho_comp_alpha (N : ℕ) :
    (rho prm N).comp (alpha prm N) = algebraMap (Poly prm) (Frac prm) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [rho, alpha, coeHom]
  · fin_cases i
    · simp [rho, alpha, xDiv_mul_Zg_pow]; rfl
    · simp [rho, alpha, yDiv_mul_Zg_pow]; rfl
    · simp [rho, alpha]; rfl

theorem alpha_injective (N : ℕ) : Function.Injective (alpha prm N) := by
  refine Function.Injective.of_comp (f := rho prm N) ?_
  rw [← RingHom.coe_comp, rho_comp_alpha]
  exact IsFractionRing.injective _ _

/-- The field endomorphism `Θₙ` of `K(X, Y, Z)` extending `alpha`. -/
noncomputable def theta (N : ℕ) : Frac prm →+* Frac prm :=
  IsFractionRing.lift (g := (algebraMap (Poly prm) (Frac prm)).comp (alpha prm N))
    ((IsFractionRing.injective (Poly prm) (Frac prm)).comp (alpha_injective prm N))

theorem theta_algebraMap (N : ℕ) (f : Poly prm) :
    theta prm N (algebraMap (Poly prm) (Frac prm) f)
      = algebraMap (Poly prm) (Frac prm) (alpha prm N f) :=
  IsFractionRing.lift_algebraMap _ _

theorem theta_comp_rho (N : ℕ) :
    (theta prm N).comp (rho prm N) = algebraMap (Poly prm) (Frac prm) := by
  have hZ : theta prm N (Zg prm) = Zg prm := by
    rw [Zg, gen, theta_algebraMap]
    simp [alpha]
  have hX : theta prm N (Xg prm) = Xg prm * Zg prm ^ N := by
    rw [Xg, gen, theta_algebraMap]
    simp [alpha]
    rfl
  have hY : theta prm N (Yg prm) = Yg prm * Zg prm ^ N := by
    rw [Yg, gen, theta_algebraMap]
    simp [alpha]
    rfl
  have hZN : Zg prm ^ N ≠ 0 := pow_ne_zero N (Zg_ne_zero prm)
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp only [RingHom.comp_apply, rho, eval₂Hom_C, coeHom, theta_algebraMap]
    simp [alpha]
  · fin_cases i
    · simp only [RingHom.comp_apply, rho, eval₂Hom_X']
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [xDiv, map_div₀, map_pow, hX, hZ, mul_div_cancel_right₀ _ hZN]
      rfl
    · simp only [RingHom.comp_apply, rho, eval₂Hom_X']
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [yDiv, map_div₀, map_pow, hY, hZ, mul_div_cancel_right₀ _ hZN]
      rfl
    · simp only [RingHom.comp_apply, rho, eval₂Hom_X']
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      rw [hZ]
      rfl

theorem rho_mem (N : ℕ) (f : Poly prm) : rho prm N f ∈ baseSubring prm := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [rho] using coeHom_mem prm a
  | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subring.mul_mem _ hp ?_
    fin_cases i
    · simpa [rho] using xDiv_mem prm N
    · simpa [rho] using yDiv_mem prm N
    · simpa [rho] using Zg_mem prm

theorem exists_rho {t : Frac prm} (ht : t ∈ baseSubring prm) :
    ∃ N, ∀ M, N ≤ M → ∃ f, rho prm M f = t := by
  have hZN : ∀ n, Zg prm ^ n ≠ 0 := fun n ↦ pow_ne_zero n (Zg_ne_zero prm)
  refine mem_baseSubring_induction prm
    (p := fun t ↦ ∃ N, ∀ M, N ≤ M → ∃ f, rho prm M f = t) ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun c ↦ ⟨0, fun M _ ↦ ⟨C c, by simp [rho]⟩⟩
  · exact ⟨0, fun M _ ↦ ⟨X 2, by simp [rho]⟩⟩
  · intro n
    refine ⟨n, fun M hM ↦ ⟨X 0 * X 2 ^ (M - n), ?_⟩⟩
    simp only [rho, map_mul, map_pow, eval₂Hom_X']
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
    rw [xDiv, xDiv, div_mul_eq_mul_div, div_eq_div_iff (hZN M) (hZN n), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hM]
  · intro n
    refine ⟨n, fun M hM ↦ ⟨X 1 * X 2 ^ (M - n), ?_⟩⟩
    simp only [rho, map_mul, map_pow, eval₂Hom_X']
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    rw [yDiv, yDiv, div_mul_eq_mul_div, div_eq_div_iff (hZN M) (hZN n), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hM]
  · exact ⟨0, fun M _ ↦ ⟨1, map_one _⟩⟩
  · exact ⟨0, fun M _ ↦ ⟨0, map_zero _⟩⟩
  · rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
    obtain ⟨f₁, rfl⟩ := h₁ M (le_of_max_le_left hM)
    obtain ⟨f₂, hf₂⟩ := h₂ M (le_of_max_le_right hM)
    exact ⟨f₁ + f₂, by rw [map_add, hf₂]⟩
  · rintro x ⟨N, h⟩
    refine ⟨N, fun M hM ↦ ?_⟩
    obtain ⟨f, rfl⟩ := h M hM
    exact ⟨-f, map_neg _ _⟩
  · rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
    obtain ⟨f₁, rfl⟩ := h₁ M (le_of_max_le_left hM)
    obtain ⟨f₂, hf₂⟩ := h₂ M (le_of_max_le_right hM)
    exact ⟨f₁ * f₂, by rw [map_mul, hf₂]⟩

/-- A root in `K(X, Y, Z)` of a monic polynomial with coefficients in `T` lies in `T`. -/
theorem mem_baseSubring_of_monic {p : Polynomial (Frac prm)} (hp : p.Monic)
    (hc : ∀ i, p.coeff i ∈ baseSubring prm) {z : Frac prm} (hz : p.eval z = 0) :
    z ∈ baseSubring prm := by
  classical
  choose Nf hNf using fun i ↦ exists_rho prm (hc i)
  set N := (Finset.range (p.natDegree + 1)).sup Nf
  have hcoef : ∀ i, ∃ f, rho prm N f = p.coeff i := by
    intro i
    rcases le_or_gt i p.natDegree with hi | hi
    · exact hNf i N (Finset.le_sup (f := Nf) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi]⟩
  choose f hf using hcoef
  obtain ⟨m, hm, q, hq⟩ := Roitman.exists_mul_eq_algebraMap_of_monic (P := Poly prm) ⊥
    (p := p.map (theta prm N)) (hp.map _) (w := theta prm N z)
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero])
    (fun i ↦ ⟨1, one_mem _, f i, by
      rw [map_one, one_mul, Polynomial.coeff_map, ← hf i, ← RingHom.comp_apply,
        theta_comp_rho]⟩)
  rw [Submonoid.mem_bot.mp hm, map_one, one_mul, ← theta_comp_rho prm N,
    RingHom.comp_apply] at hq
  rw [(theta prm N).injective hq]
  exact rho_mem prm N q

/-- **DaRT's base ring `T = K[Z, {X/Zⁿ, Y/Zⁿ}]` is integrally closed.** -/
theorem isIntegrallyClosed_T : IsIntegrallyClosed (R_210.T prm) :=
  Roitman.isIntegrallyClosed_subring_of_monic (baseSubring prm)
    fun _ hp hc _ hz ↦ mem_baseSubring_of_monic prm hp hc hz

end R_210.P127

@[dart_ring_property]
theorem P_127_R_210 (prm : R_210.Param.{u}) : P_127 (R_210 prm) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have := R_210.P127.isIntegrallyClosed_T prm
  exact Roitman.isIntegrallyClosed_atomicClosure (R_210.T prm)

end DartLean
