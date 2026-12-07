module

public import DartLean.Slop.BiToeplitz.Basic

@[expose] public section

/-! # The bi-Toeplitz model, part 2: blocks, operators, functionals

Continuation of `DartLean/Slop/BiToeplitz/Basic.lean`.

## Representation

The block `V_k = K[t]/(χ_k)` is represented by coefficient vectors `V K k := Fin k → K`, i.e. by
its canonical representatives, the polynomials of degree `< k` (basis `1, t, …, t^(k-1)`):
`toPoly : V K k →ₗ[K] K[X]` (injective, image `degreeLT K k`) and the truncation
`ofPoly k : K[X] →ₗ[K] V K k` (`ofPoly k (toPoly f) = f`, `toPoly (ofPoly k p) = p` if
`deg p < k`).  Advantages: `V K k` does **not** depend on `χ`, so the ambient ring
`B K := ∀ k, End_K (V K k)` is independent of the choice of `ChiData`; the operator `D_g = ⌊·/g⌋`
is literally polynomial division of representatives; and `Fin k → K` carries clean algebraic
instances (the literal subtype `↥(degreeLT K k)` does not — see the note on `V`).  The quotient
map `K[X] → V_k` is `ChiData.toV k p = ofPoly k (p %ₘ χ_k)`.  All statements are phrased through
`toPoly`, e.g. `toPoly (m k g f) = (g * toPoly f) %ₘ χ_k`.

* `ChiData.m k g` — multiplication by `g` modulo `χ_k`;
  `g ↦ m k g` is a ring hom `ChiData.mHom k : K[X] →+* End (V K k)`;
* `D k g` — `f ↦ ⌊f / g⌋` (Euclidean quotient over the field `K`, `f / 0 = 0`); `D` is
  multiplicative, `D k g * D k h = D k (g * h)`;
* `ChiData.res k p = (p %ₘ χ_k).coeff (k - 1)`, the residue functional.  Writing
  `p = χ_k q + r` with `deg r < k`, `p / χ_k = q + r / χ_k` in `K((t⁻¹))` and, `χ_k` being monic of
  degree `k`, `r / χ_k = r_{k-1} t⁻¹ + O(t⁻²)`; so `res k p = [t⁻¹](p / χ_k)` (documented, not
  formalized: we never use Laurent series in `t⁻¹`);
* `ChiData.μ k φ f = res k (φ * toPoly f)` — the "top" functional `μ_φ(f) = [t⁻¹](φ f / χ_k)`;
* `rankOne v ℓ = v ⊗ ℓ : f ↦ ℓ f • v`;
* families in `B K`: `ChiData.mFam`, `DFam`, `N = DFam X`, `ChiData.xFam = (ξ_k ⊗ μ_{ψ_k})_k`.

## Main identities

* `ChiData.m_mul`, `m_add`, `m_one` (packaged as `mHom`, `mFamHom`), `ChiData.m_toV`,
  `ChiData.toPoly_m_of_degree_lt` (`m_g f = g f` if `deg (g f) < k`);
* `D_mul`, `D_one`, `D_pow`, `ChiData.D_m_of_degree_lt` (`D_g (m_g f) = f` if `deg (g f) < k`),
  `ChiData.D_toV_of_degree_lt`;
* `ChiData.μ_comp_m : μ_φ ∘ m_g = μ_{gφ}` (exact) and
  `ChiData.μ_comp_D : deg φ < k → μ_φ ∘ D_g = μ_{⌊φ/g⌋}` (decisive NOTES §1; the degree hypothesis
  is needed and is the one stated there); `ChiData.μ_eq_of_dvd_sub` (`μ_φ` depends only on
  `φ mod χ_k`);
* `N_pow_apply_eq_zero : k ≤ n → (N ^ n) k = 0`, in particular `N^k = 0` on `V_k`.
-/

open Polynomial

namespace DartLean

namespace BiToeplitz

variable {K : Type*} [Field K]

/-! ### Polynomial division over a field -/

/-- **Uniqueness of polynomial division** over a field. -/
theorem div_eq_of_eq_mul_add {f g q r : K[X]} (hg : g ≠ 0) (h : f = g * q + r)
    (hr : r.degree < g.degree) : f / g = q := by
  set c := g.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.2 hg
  have hm : (g * C c⁻¹).Monic := monic_mul_leadingCoeff_inv hg
  have key := (div_modByMonic_unique (f := f) (C c * q) r hm ⟨?_, ?_⟩).1
  · rw [div_def, key, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  · rw [h, mul_assoc, ← mul_assoc (C c⁻¹), ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul, add_comm]
  · rwa [degree_mul_leadingCoeff_inv _ hg]

theorem add_div_poly {p q g : K[X]} : (p + q) / g = p / g + q / g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  refine div_eq_of_eq_mul_add hg (r := p % g + q % g) ?_
    ((degree_add_le _ _).trans_lt (max_lt (degree_mod_lt _ hg) (degree_mod_lt _ hg)))
  have h1 := EuclideanDomain.div_add_mod p g
  have h2 := EuclideanDomain.div_add_mod q g
  linear_combination -h1 - h2

theorem smul_div_poly (c : K) (p g : K[X]) : (c • p) / g = c • (p / g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  refine div_eq_of_eq_mul_add hg (r := c • (p % g)) ?_
    ((degree_smul_le _ _).trans_lt (degree_mod_lt _ hg))
  have h1 := EuclideanDomain.div_add_mod p g
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  linear_combination -(C c) * h1

/-- `· / g` as a `K`-linear map. -/
noncomputable def divHom (g : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := p / g
  map_add' _ _ := add_div_poly
  map_smul' c p := smul_div_poly c p g

theorem degree_mul_lt_degree_mul_left {a b c : K[X]} (hc : c ≠ 0) (hab : a.degree < b.degree) :
    (c * a).degree < (c * b).degree := by
  rw [degree_mul, degree_mul]
  exact WithBot.add_lt_add_left (degree_ne_bot.2 hc) hab

/-- `⌊⌊f/h⌋/g⌋ = ⌊f/(gh)⌋` for polynomials over a field (all `g`, `h`, including `0`). -/
theorem div_div_eq_div_mul (f g h : K[X]) : f / h / g = f / (g * h) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  refine (div_eq_of_eq_mul_add (mul_ne_zero hg hh) (q := f / h / g)
    (r := h * (f / h % g) + f % h) ?_ ?_).symm
  · have h1 := EuclideanDomain.div_add_mod f h
    have h2 := EuclideanDomain.div_add_mod (f / h) g
    linear_combination -h1 - h * h2
  · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [mul_comm g h]
      exact degree_mul_lt_degree_mul_left hh (degree_mod_lt _ hg)
    · exact (degree_mod_lt _ hh).trans_le (by rw [mul_comm g h]; exact degree_le_mul_left _ hg)

/-- `deg (g ⌊p/g⌋) ≤ deg p`. -/
theorem degree_mul_div_le (p g : K[X]) : (g * (p / g)).degree ≤ p.degree := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  by_cases hpg : p.degree < g.degree
  · rw [(Polynomial.div_eq_zero_iff hg).2 hpg, mul_zero, degree_zero]; exact bot_le
  have h1 := EuclideanDomain.div_add_mod p g
  rw [show g * (p / g) = p - p % g by linear_combination h1]
  exact (degree_sub_le _ _).trans
    (max_le le_rfl ((degree_mod_lt _ hg).le.trans (not_lt.1 hpg)))

/-- If `deg b < deg g` and `deg (g q) < n + 1` then `deg (b q) < n`. -/
theorem degree_mul_lt_of {b g q : K[X]} {n : ℕ} (hb : b.degree < g.degree)
    (hgq : (g * q).degree < ↑(n + 1)) : (b * q).degree < n := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hg : g ≠ 0 := by rintro rfl; simp at hb
  have h1 : b.natDegree < g.natDegree := natDegree_lt_natDegree hb0 hb
  have h2 : (g * q).natDegree < n + 1 := (natDegree_lt_iff_degree_lt (mul_ne_zero hg hq)).2 hgq
  rw [natDegree_mul hg hq] at h2
  refine degree_le_natDegree.trans_lt ?_
  rw [natDegree_mul hb0 hq]
  exact_mod_cast (by omega : b.natDegree + q.natDegree < n)

/-! ### Blocks -/

/-- The `k`-th block `V_k`, as coefficient vectors `Fin k → K` (`f ↔ ∑ f i t^i`, a polynomial
of degree `< k`; see `toPoly`, `ofPoly`).

*Design note.*  The subtype `↥(degreeLT K k)` would be the more literal choice, but for it the
ring structure of `Module.End K ↥(degreeLT K k)` is unusable by `rw`/`simp`/`abel`: the
`AddCommGroup` on the submodule (through `Polynomial`'s `AddCommGroup`) and its `AddCommMonoid`
(through `Polynomial.semiring`) do not agree at instance transparency, so `f - f` in the
endomorphism ring does not match `sub_self`.  `Fin k → K` has no such problem. -/
abbrev V (K : Type*) [Field K] (k : ℕ) : Type _ := Fin k → K

/-- The ambient ring `B = ∏_k End_K (V_k)`. -/
abbrev B (K : Type*) [Field K] : Type _ := ∀ k : ℕ, Module.End K (V K k)

/-- The polynomial `∑ f i t^i` of a coefficient vector. -/
noncomputable def toPoly {k : ℕ} : V K k →ₗ[K] K[X] :=
  (degreeLT K k).subtype ∘ₗ (degreeLTEquiv K k).symm.toLinearMap

/-- Truncation `p ↦ (p.coeff i)_{i < k}`. -/
noncomputable def ofPoly (k : ℕ) : K[X] →ₗ[K] V K k := LinearMap.pi fun i => lcoeff K i

@[simp] theorem ofPoly_apply (k : ℕ) (p : K[X]) (i : Fin k) : ofPoly k p i = p.coeff i := rfl

theorem toPoly_mem {k : ℕ} (f : V K k) : toPoly f ∈ degreeLT K k :=
  ((degreeLTEquiv K k).symm f).property

theorem degree_toPoly_lt {k : ℕ} (f : V K k) : (toPoly f).degree < k :=
  mem_degreeLT.1 (toPoly_mem f)

@[simp] theorem ofPoly_toPoly {k : ℕ} (f : V K k) : ofPoly k (toPoly f) = f :=
  (degreeLTEquiv K k).apply_symm_apply f

theorem toPoly_ofPoly {k : ℕ} {p : K[X]} (h : p.degree < k) : toPoly (ofPoly k p) = p := by
  have : ofPoly k p = degreeLTEquiv K k ⟨p, mem_degreeLT.2 h⟩ := rfl
  rw [this, toPoly, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

theorem toPoly_injective {k : ℕ} : Function.Injective (toPoly (K := K) (k := k)) :=
  fun f g h => by rw [← ofPoly_toPoly f, h, ofPoly_toPoly]

theorem toPoly_inj {k : ℕ} {f g : V K k} : toPoly f = toPoly g ↔ f = g :=
  toPoly_injective.eq_iff

theorem coeff_toPoly {k : ℕ} (f : V K k) (i : Fin k) : (toPoly f).coeff i = f i := by
  conv_rhs => rw [← ofPoly_toPoly f]
  rfl

theorem toPoly_eq_iff {k : ℕ} {f : V K k} {p : K[X]} (h : p.degree < k) :
    toPoly f = p ↔ f = ofPoly k p := by
  rw [← toPoly_inj, toPoly_ofPoly h]

/-! ### The operators `D_g` -/

/-- `D_g = ⌊·/g⌋` on `V_k` (well defined since division lowers degree). -/
noncomputable def D (k : ℕ) (g : K[X]) : Module.End K (V K k) :=
  ofPoly k ∘ₗ divHom g ∘ₗ toPoly

theorem D_apply (k : ℕ) (g : K[X]) (f : V K k) : D k g f = ofPoly k (toPoly f / g) := rfl

@[simp] theorem toPoly_D (k : ℕ) (g : K[X]) (f : V K k) : toPoly (D k g f) = toPoly f / g :=
  toPoly_ofPoly ((degree_div_le _ _).trans_lt (degree_toPoly_lt f))

theorem D_mul (k : ℕ) (g h : K[X]) : D k g * D k h = D k (g * h) := by
  refine LinearMap.ext fun f => ?_; rw [← toPoly_inj]
  simp [mul_apply_eq_comp, div_div_eq_div_mul]

@[simp] theorem D_one (k : ℕ) : D k (1 : K[X]) = 1 := by
  refine LinearMap.ext fun f => ?_; rw [← toPoly_inj]; simp

@[simp] theorem D_zero (k : ℕ) : D k (0 : K[X]) = 0 := by
  refine LinearMap.ext fun f => ?_; rw [← toPoly_inj]; simp

theorem D_pow (k : ℕ) (g : K[X]) (n : ℕ) : D k g ^ n = D k (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, D_mul, pow_succ]

/-- `D_{t^n}` kills `V_k` once `k ≤ n`. -/
theorem D_X_pow_eq_zero {k n : ℕ} (hn : k ≤ n) : D k ((X : K[X]) ^ n) = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [← toPoly_inj, toPoly_D, (Polynomial.div_eq_zero_iff (pow_ne_zero _ X_ne_zero)).2]
  · simp
  rw [degree_X_pow]
  exact (degree_toPoly_lt f).trans_le (by exact_mod_cast hn)

/-- The family `D_g = (D_g)_k ∈ B`. -/
noncomputable def DFam (g : K[X]) : B K := fun k => D k g

@[simp] theorem DFam_apply (g : K[X]) (k : ℕ) : DFam g k = D k g := rfl

theorem DFam_mul (g h : K[X]) : DFam g * DFam h = DFam (g * h) :=
  funext fun k => D_mul k g h

@[simp] theorem DFam_one : DFam (1 : K[X]) = 1 := funext fun k => D_one k

@[simp] theorem DFam_zero : DFam (0 : K[X]) = 0 := funext fun k => D_zero k

theorem DFam_pow (g : K[X]) (n : ℕ) : DFam g ^ n = DFam (g ^ n) :=
  funext fun k => by rw [Pi.pow_apply, DFam_apply, D_pow]; rfl

/-- The nilpotent-in-each-block element `N = D_t`. -/
noncomputable def N : B K := DFam X

theorem N_pow (n : ℕ) : (N : B K) ^ n = DFam (X ^ n) := DFam_pow X n

theorem toPoly_N_pow_apply (n k : ℕ) (f : V K k) :
    toPoly (((N : B K) ^ n) k f) = toPoly f / X ^ n := by
  rw [N_pow]; exact toPoly_D _ _ _

/-- `N ^ n` vanishes on block `k` once `k ≤ n`; in particular `N ^ k = 0` on `V_k`, i.e.
`ker N ^ k = V_k`. -/
theorem N_pow_apply_eq_zero {k n : ℕ} (hn : k ≤ n) : ((N : B K) ^ n) k = 0 := by
  rw [N_pow]; exact D_X_pow_eq_zero hn

theorem ker_N_pow_self (k : ℕ) : LinearMap.ker (((N : B K) ^ k) k) = ⊤ := by
  rw [N_pow_apply_eq_zero le_rfl, LinearMap.ker_zero]

/-! ### Rank-one operators -/

/-- The rank-one operator `v ⊗ ℓ : f ↦ ℓ f • v`. -/
noncomputable def rankOne {k : ℕ} (v : V K k) (ℓ : V K k →ₗ[K] K) : Module.End K (V K k) :=
  ℓ.smulRight v

@[simp] theorem rankOne_apply {k : ℕ} (v : V K k) (ℓ : V K k →ₗ[K] K) (f : V K k) :
    rankOne v ℓ f = ℓ f • v := rfl

theorem mul_rankOne {k : ℕ} (q : Module.End K (V K k)) (v : V K k) (ℓ : V K k →ₗ[K] K) :
    q * rankOne v ℓ = rankOne (q v) ℓ := by
  refine LinearMap.ext fun f => ?_; simp [mul_apply_eq_comp]

theorem rankOne_mul {k : ℕ} (v : V K k) (ℓ : V K k →ₗ[K] K) (q : Module.End K (V K k)) :
    rankOne v ℓ * q = rankOne v (ℓ ∘ₗ q) := rfl

theorem rankOne_mul_rankOne {k : ℕ} (v w : V K k) (ℓ ν : V K k →ₗ[K] K) :
    rankOne v ℓ * rankOne w ν = ℓ w • rankOne v ν := by
  refine LinearMap.ext fun f => ?_; simp [mul_apply_eq_comp, smul_smul, mul_comm]

theorem rankOne_add_left {k : ℕ} (v w : V K k) (ℓ : V K k →ₗ[K] K) :
    rankOne (v + w) ℓ = rankOne v ℓ + rankOne w ℓ := by
  refine LinearMap.ext fun f => ?_; simp

theorem rankOne_add_right {k : ℕ} (v : V K k) (ℓ ν : V K k →ₗ[K] K) :
    rankOne v (ℓ + ν) = rankOne v ℓ + rankOne v ν := by
  refine LinearMap.ext fun f => ?_; simp [add_smul]

theorem rankOne_smul_left {k : ℕ} (c : K) (v : V K k) (ℓ : V K k →ₗ[K] K) :
    rankOne (c • v) ℓ = c • rankOne v ℓ := by
  refine LinearMap.ext fun f => ?_; simp [smul_smul, mul_comm]

theorem rankOne_smul_right {k : ℕ} (c : K) (v : V K k) (ℓ : V K k →ₗ[K] K) :
    rankOne v (c • ℓ) = c • rankOne v ℓ := by
  refine LinearMap.ext fun f => ?_; simp [smul_smul]

@[simp] theorem rankOne_zero_left {k : ℕ} (ℓ : V K k →ₗ[K] K) : rankOne (0 : V K k) ℓ = 0 := by
  refine LinearMap.ext fun f => ?_; simp

@[simp] theorem rankOne_zero_right {k : ℕ} (v : V K k) : rankOne v (0 : V K k →ₗ[K] K) = 0 := by
  refine LinearMap.ext fun f => ?_; simp

namespace ChiData

variable (C : ChiData K)

/-! ### The quotient map `K[X] → V_k` -/

theorem degree_modByMonic_χ_lt (k : ℕ) (p : K[X]) : (p %ₘ C.χ k).degree < k := by
  rw [← C.degree_χ k]; exact degree_modByMonic_lt p (C.monic_χ k)

/-- The quotient map `K[X] → V_k = K[X]/(χ_k)`, `p ↦ p %ₘ χ_k`. -/
noncomputable def toV (k : ℕ) : K[X] →ₗ[K] V K k := ofPoly k ∘ₗ modByMonicHom (C.χ k)

theorem toV_apply (k : ℕ) (p : K[X]) : C.toV k p = ofPoly k (p %ₘ C.χ k) := rfl

@[simp] theorem toPoly_toV (k : ℕ) (p : K[X]) : toPoly (C.toV k p) = p %ₘ C.χ k :=
  toPoly_ofPoly (C.degree_modByMonic_χ_lt k p)

theorem toPoly_toV_of_degree_lt {k : ℕ} {p : K[X]} (h : p.degree < k) :
    toPoly (C.toV k p) = p := by
  rw [toPoly_toV, modByMonic_eq_self_iff (C.monic_χ k), C.degree_χ]; exact h

theorem toV_of_degree_lt {k : ℕ} {p : K[X]} (h : p.degree < k) : C.toV k p = ofPoly k p := by
  rw [toV_apply, (modByMonic_eq_self_iff (C.monic_χ k)).2 (by rwa [C.degree_χ])]

@[simp] theorem toV_toPoly {k : ℕ} (f : V K k) : C.toV k (toPoly f) = f := by
  rw [C.toV_of_degree_lt (degree_toPoly_lt f), ofPoly_toPoly]

theorem toV_surjective (k : ℕ) : Function.Surjective (C.toV k) :=
  fun f => ⟨toPoly f, C.toV_toPoly f⟩

theorem toV_eq_of_dvd_sub {k : ℕ} {p q : K[X]} (h : C.χ k ∣ p - q) : C.toV k p = C.toV k q := by
  rw [toV_apply, toV_apply, modByMonic_eq_of_dvd_sub (C.monic_χ k) h]

theorem toV_eq_zero_iff {k : ℕ} {p : K[X]} : C.toV k p = 0 ↔ C.χ k ∣ p := by
  rw [← (modByMonic_eq_zero_iff_dvd (C.monic_χ k)), ← toPoly_toV, ← map_zero (toPoly (k := k)),
    toPoly_inj]

@[simp] theorem toV_χ_mul (k : ℕ) (q : K[X]) : C.toV k (C.χ k * q) = 0 :=
  C.toV_eq_zero_iff.2 (dvd_mul_right _ _)

/-- `toV (p * toV q) = toV (p * q)`. -/
theorem toV_mul_toV (k : ℕ) (p q : K[X]) : C.toV k (p * toPoly (C.toV k q)) = C.toV k (p * q) := by
  refine C.toV_eq_of_dvd_sub ⟨-(p * (q /ₘ C.χ k)), ?_⟩
  have := modByMonic_add_div q (C.χ k)
  rw [toPoly_toV]
  linear_combination p * this

theorem toPoly_toV_ξ {k : ℕ} (hk : 0 < k) : toPoly (C.toV k (C.ξ k)) = C.ξ k :=
  C.toPoly_toV_of_degree_lt (C.degree_ξ_lt hk)

theorem toPoly_toV_ψ {k : ℕ} (hk : 0 < k) : toPoly (C.toV k (C.ψ k)) = C.ψ k :=
  C.toPoly_toV_of_degree_lt (C.degree_ψ_lt hk)

/-! ### The operators `m_g` -/

/-- `m_g` on `V_k`: multiplication by `g` modulo `χ_k`. -/
noncomputable def m (k : ℕ) (g : K[X]) : Module.End K (V K k) :=
  C.toV k ∘ₗ LinearMap.mulLeft K g ∘ₗ toPoly

theorem m_apply (k : ℕ) (g : K[X]) (f : V K k) : C.m k g f = C.toV k (g * toPoly f) := rfl

@[simp] theorem toPoly_m (k : ℕ) (g : K[X]) (f : V K k) :
    toPoly (C.m k g f) = (g * toPoly f) %ₘ C.χ k :=
  C.toPoly_toV k _

/-- `m_g f = g f` (no reduction) when `deg (g f) < k`. -/
theorem toPoly_m_of_degree_lt {k : ℕ} {g : K[X]} {f : V K k} (h : (g * toPoly f).degree < k) :
    toPoly (C.m k g f) = g * toPoly f :=
  C.toPoly_toV_of_degree_lt h

@[simp] theorem m_toV (k : ℕ) (g p : K[X]) : C.m k g (C.toV k p) = C.toV k (g * p) :=
  C.toV_mul_toV k g p

theorem m_mul (k : ℕ) (g h : K[X]) : C.m k (g * h) = C.m k g * C.m k h := by
  refine LinearMap.ext fun f => ?_
  rw [mul_apply_eq_comp, m_apply, m_apply, m_apply, toV_mul_toV, mul_assoc]

@[simp] theorem m_one (k : ℕ) : C.m k 1 = 1 := by
  refine LinearMap.ext fun f => ?_; rw [m_apply, one_mul, toV_toPoly]; rfl

theorem m_add (k : ℕ) (g h : K[X]) : C.m k (g + h) = C.m k g + C.m k h := by
  refine LinearMap.ext fun f => ?_; simp [m_apply, add_mul]

@[simp] theorem m_zero (k : ℕ) : C.m k 0 = 0 := by
  refine LinearMap.ext fun f => ?_; simp [m_apply]

theorem m_C (k : ℕ) (a : K) : C.m k (Polynomial.C a) = a • 1 := by
  refine LinearMap.ext fun f => ?_; simp [m_apply, ← smul_eq_C_mul]

/-- `m_g` depends only on `g mod χ_k`. -/
theorem m_eq_of_dvd_sub {k : ℕ} {g g' : K[X]} (h : C.χ k ∣ g - g') : C.m k g = C.m k g' := by
  refine LinearMap.ext fun f => ?_
  rw [m_apply, m_apply, C.toV_eq_of_dvd_sub (by rw [← sub_mul]; exact h.mul_right _)]

/-- `g ↦ m_g` as a ring hom `K[X] →+* End_K (V_k)`. -/
noncomputable def mHom (k : ℕ) : K[X] →+* Module.End K (V K k) where
  toFun := C.m k
  map_one' := C.m_one k
  map_mul' := C.m_mul k
  map_zero' := C.m_zero k
  map_add' := C.m_add k

@[simp] theorem mHom_apply (k : ℕ) (g : K[X]) : C.mHom k g = C.m k g := rfl

/-- The family `m_g = (m_g)_k ∈ B`. -/
noncomputable def mFam (g : K[X]) : B K := fun k => C.m k g

@[simp] theorem mFam_apply (g : K[X]) (k : ℕ) : C.mFam g k = C.m k g := rfl

/-- `g ↦ (m_g)_k` as a ring hom `K[X] →+* B`. -/
noncomputable def mFamHom : K[X] →+* B K := RingHom.pi fun k => C.mHom k

@[simp] theorem mFamHom_apply (g : K[X]) : C.mFamHom g = C.mFam g := rfl

theorem mFam_mul (g h : K[X]) : C.mFam (g * h) = C.mFam g * C.mFam h := map_mul C.mFamHom g h

theorem mFam_add (g h : K[X]) : C.mFam (g + h) = C.mFam g + C.mFam h := map_add C.mFamHom g h

@[simp] theorem mFam_one : C.mFam 1 = 1 := map_one C.mFamHom

@[simp] theorem mFam_zero : C.mFam 0 = 0 := map_zero C.mFamHom

/-! ### `D` versus `m` and `toV` -/

/-- `D_g (m_g f) = f` when `deg (g f) < k`. -/
theorem D_m_of_degree_lt {k : ℕ} {g : K[X]} (hg : g ≠ 0) {f : V K k}
    (h : (g * toPoly f).degree < k) : D k g (C.m k g f) = f := by
  rw [← toPoly_inj, toPoly_D, C.toPoly_m_of_degree_lt h, mul_div_cancel_left₀ _ hg]

/-- `D_g (toV p) = toV ⌊p/g⌋` when `deg p < k`. -/
theorem D_toV_of_degree_lt {k : ℕ} (g : K[X]) {p : K[X]} (h : p.degree < k) :
    D k g (C.toV k p) = C.toV k (p / g) := by
  rw [← toPoly_inj, toPoly_D, C.toPoly_toV_of_degree_lt h,
    C.toPoly_toV_of_degree_lt ((degree_div_le _ _).trans_lt h)]

/-! ### The residue functional and the top functionals `μ_φ` -/

/-- The residue functional `res_k p = (p %ₘ χ_k).coeff (k - 1) = [t⁻¹](p / χ_k)`. -/
noncomputable def res (k : ℕ) : K[X] →ₗ[K] K :=
  lcoeff K (k - 1) ∘ₗ toPoly ∘ₗ C.toV k

theorem res_apply (k : ℕ) (p : K[X]) : C.res k p = (p %ₘ C.χ k).coeff (k - 1) := by
  simp [res]

theorem res_toV (k : ℕ) (p : K[X]) : C.res k (toPoly (C.toV k p)) = C.res k p := by
  simp only [res, LinearMap.comp_apply, toV_toPoly]

theorem res_mul_toV (k : ℕ) (p q : K[X]) :
    C.res k (p * toPoly (C.toV k q)) = C.res k (p * q) := by
  simp only [res, LinearMap.comp_apply, toV_mul_toV]

theorem res_of_degree_lt {k : ℕ} {p : K[X]} (h : p.degree < k) : C.res k p = p.coeff (k - 1) := by
  simp only [res, LinearMap.comp_apply, C.toPoly_toV_of_degree_lt h, lcoeff_apply]

theorem res_eq_of_dvd_sub {k : ℕ} {p q : K[X]} (h : C.χ k ∣ p - q) : C.res k p = C.res k q := by
  simp only [res, LinearMap.comp_apply, C.toV_eq_of_dvd_sub h]

@[simp] theorem res_χ_mul (k : ℕ) (q : K[X]) : C.res k (C.χ k * q) = 0 := by
  simp [res]

/-- The top functional `μ_φ(f) = [t⁻¹](φ f / χ_k)` on `V_k`. -/
noncomputable def μ (k : ℕ) (φ : K[X]) : V K k →ₗ[K] K :=
  C.res k ∘ₗ LinearMap.mulLeft K φ ∘ₗ toPoly

theorem μ_apply (k : ℕ) (φ : K[X]) (f : V K k) : C.μ k φ f = C.res k (φ * toPoly f) := rfl

theorem μ_toV (k : ℕ) (φ p : K[X]) : C.μ k φ (C.toV k p) = C.res k (φ * p) :=
  C.res_mul_toV k φ p

/-- `μ_φ` depends only on `φ mod χ_k`. -/
theorem μ_eq_of_dvd_sub {k : ℕ} {φ φ' : K[X]} (h : C.χ k ∣ φ - φ') : C.μ k φ = C.μ k φ' := by
  refine LinearMap.ext fun f => ?_
  rw [μ_apply, μ_apply, C.res_eq_of_dvd_sub (by rw [← sub_mul]; exact h.mul_right _)]

theorem μ_add (k : ℕ) (φ φ' : K[X]) : C.μ k (φ + φ') = C.μ k φ + C.μ k φ' := by
  refine LinearMap.ext fun f => ?_; simp [μ_apply, add_mul]

theorem μ_smul (k : ℕ) (c : K) (φ : K[X]) : C.μ k (c • φ) = c • C.μ k φ := by
  refine LinearMap.ext fun f => ?_; simp [μ_apply]

@[simp] theorem μ_zero (k : ℕ) : C.μ k 0 = 0 := by
  refine LinearMap.ext fun f => ?_; simp [μ_apply]

/-- **`μ_φ ∘ m_g = μ_{gφ}`** (exact). -/
theorem μ_comp_m (k : ℕ) (φ g : K[X]) : C.μ k φ ∘ₗ C.m k g = C.μ k (g * φ) := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, μ_apply, m_apply, res_mul_toV, μ_apply, mul_left_comm, mul_assoc]

/-- **`μ_φ ∘ D_g = μ_{⌊φ/g⌋}` for `deg φ < k`** (decisive NOTES §1).  With `φ = g a + b`,
`f = g q + r` one has `φ q − a f = b q − a r`, of degree `≤ k − 2`, which `res_k` kills. -/
theorem μ_comp_D {k : ℕ} {φ : K[X]} (hφ : φ.degree < k) (g : K[X]) :
    C.μ k φ ∘ₗ D k g = C.μ k (φ / g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · refine LinearMap.ext fun f => ?_; simp
  refine LinearMap.ext fun f => ?_
  rcases k with _ | n
  · rw [Subsingleton.elim f 0, map_zero, map_zero]
  rw [LinearMap.comp_apply, μ_apply, μ_apply, toPoly_D, ← sub_eq_zero, ← map_sub]
  have hf := degree_toPoly_lt f
  have h1 := EuclideanDomain.div_add_mod (toPoly f) g
  have h2 := EuclideanDomain.div_add_mod φ g
  have key : φ * (toPoly f / g) - φ / g * toPoly f
      = φ % g * (toPoly f / g) - toPoly f % g * (φ / g) := by
    linear_combination -(toPoly f / g) * h2 + (φ / g) * h1
  have hA : (φ % g * (toPoly f / g)).degree < n :=
    degree_mul_lt_of (degree_mod_lt _ hg) ((degree_mul_div_le _ _).trans_lt hf)
  have hB : (toPoly f % g * (φ / g)).degree < n :=
    degree_mul_lt_of (degree_mod_lt _ hg) ((degree_mul_div_le _ _).trans_lt hφ)
  have hlt := (degree_sub_le _ _).trans_lt (max_lt hA hB)
  rw [key, C.res_of_degree_lt (hlt.trans (by exact_mod_cast Nat.lt_succ_self n)),
    Nat.add_sub_cancel, coeff_eq_zero_of_degree_lt hlt]

/-! ### The bad middle element `x` -/

/-- `x = (ξ_k ⊗ μ_{ψ_k})_k ∈ B`, rank one in each block. -/
noncomputable def xFam : B K := fun k => rankOne (C.toV k (C.ξ k)) (C.μ k (C.ψ k))

theorem xFam_apply (k : ℕ) : C.xFam k = rankOne (C.toV k (C.ξ k)) (C.μ k (C.ψ k)) := rfl

end ChiData

end BiToeplitz

end DartLean
