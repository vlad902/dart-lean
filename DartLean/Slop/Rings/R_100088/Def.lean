module

public import DartLean.Slop.RingProperties.P_155.Def
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-! # An Armendariz ring whose power series ring is not Armendariz

The commutative ring of N. K. Kim, K. H. Lee and Y. Lee, *Power series rings satisfying a zero
divisor property*, Comm. Algebra **34** (2006) 2205–2218, **Example 2.4**:
`R = ℚ[a₀, a₁, …] ⧸ (𝔞³ + (dₙ : n ≥ 0))`, `dₙ = Σ_{i+j=n} aᵢaⱼ`.

We do not build it as a quotient.  Instead `KLLRing = ℚ ⊕ V₁ ⊕ V₂` with `V₁ = ℕ →₀ ℚ` (the span
of the `aᵢ`), `V₂ = ℕ → ℕ → ℚ`, and multiplication
`(a, u, w)(b, v, z) = (ab, av + bu, az + bw + β u v)`, where the symmetric bilinear pairing
`β u v i j = uᵢvⱼ + uⱼvᵢ - u₀v_{i+j} - u_{i+j}v₀`
records a quadratic element `Σ Cᵢⱼ aᵢaⱼ` (`C = u ⊗ v + v ⊗ u`) modulo the matrices `C` that depend
only on `i + j` — exactly the span of the `dₙ`.  (`V₂` is larger than the true degree-2 piece; the
extra elements are annihilated by `V₁ ⊕ V₂` and do no harm.)

* `P_155_KLLRing`: `KLLRing` is Armendariz.  Kim–Lee–Lee state this without proof; the proof here
  is the one sketched in `DartLean/Slop/RingProperties/P_155/Meta.lean` (`MP_14` block).
* `not_P_155_powerSeries_KLLRing`: `KLLRing⟦X⟧` is not.  With `p = Σ aᵢXⁱ` and
  `q = p(-X)` (`PowerSeries.rescale (-1)`), `p² = q² = 0` but the `X²`-coefficient of `pq` is
  `2a₀a₂ - a₁² ≠ 0`, so `(p + qY)(p - qY) = 0` in `R⟦X⟧[Y]` while `p · (-q) ≠ 0`.
-/

namespace DartLean

open Polynomial

namespace R_100088

/-- The symmetric bilinear pairing `V₁ × V₁ → V₂` of the Kim–Lee–Lee ring. -/
def β (u v : ℕ →₀ ℚ) : ℕ → ℕ → ℚ :=
  fun i j => u i * v j + u j * v i - u 0 * v (i + j) - u (i + j) * v 0

theorem β_comm (u v : ℕ →₀ ℚ) : β u v = β v u := by
  funext i j; simp only [β]; ring

/-- `β u v = 0` when `u ∈ ⟨a₀⟩` and either `u = 0` or `v ∈ ⟨a₀, a₁⟩` (i.e. `a₀² = a₀a₁ = 0`). -/
theorem β_eq_zero {u v : ℕ →₀ ℚ} (hu : ∀ i, 1 ≤ i → u i = 0)
    (hv : u 0 = 0 ∨ ∀ n, 2 ≤ n → v n = 0) (i j : ℕ) : β u v i j = 0 := by
  simp only [β]
  rcases hv with h0 | hv
  · have : ∀ i, u i = 0 := fun i => by
      rcases i with _ | i
      · exact h0
      · exact hu _ (by omega)
    simp [this]
  · rcases i with _ | i <;> rcases j with _ | j
    · ring
    · simp [hu (j + 1) (by omega)]
    · simp [hu (i + 1) (by omega)]
    · rw [hu (i + 1) (by omega), hu (j + 1) (by omega), hu (i + 1 + (j + 1)) (by omega),
        hv (i + 1 + (j + 1)) (by omega)]
      ring

end R_100088

open R_100088

/-- The Kim–Lee–Lee ring `ℚ ⊕ V₁ ⊕ V₂` (Comm. Algebra **34** (2006), Example 2.4). -/
structure KLLRing where
  /-- degree-0 component -/
  c : ℚ
  /-- degree-1 component (coefficients of the `aᵢ`) -/
  u : ℕ →₀ ℚ
  /-- degree-2 component -/
  w : ℕ → ℕ → ℚ

namespace KLLRing

@[ext]
theorem ext' {x y : KLLRing} (hc : x.c = y.c) (hu : ∀ i, x.u i = y.u i)
    (hw : ∀ i j, x.w i j = y.w i j) : x = y := by
  obtain ⟨_, _, _⟩ := x
  obtain ⟨_, _, _⟩ := y
  simp only at hc hu hw
  subst hc
  congr
  · exact Finsupp.ext hu
  · funext i j; exact hw i j

instance : Zero KLLRing := ⟨⟨0, 0, 0⟩⟩
instance : One KLLRing := ⟨⟨1, 0, 0⟩⟩
instance : Add KLLRing := ⟨fun x y => ⟨x.c + y.c, x.u + y.u, x.w + y.w⟩⟩
instance : Neg KLLRing := ⟨fun x => ⟨-x.c, -x.u, -x.w⟩⟩
instance : Sub KLLRing := ⟨fun x y => ⟨x.c - y.c, x.u - y.u, x.w - y.w⟩⟩
instance : SMul ℕ KLLRing := ⟨fun n x => ⟨n • x.c, n • x.u, n • x.w⟩⟩
instance : SMul ℤ KLLRing := ⟨fun n x => ⟨n • x.c, n • x.u, n • x.w⟩⟩
instance : Mul KLLRing :=
  ⟨fun x y => ⟨x.c * y.c, x.c • y.u + y.c • x.u, x.c • y.w + y.c • x.w + β x.u y.u⟩⟩

@[simp] theorem zero_c : (0 : KLLRing).c = 0 := rfl
@[simp] theorem zero_u (i : ℕ) : (0 : KLLRing).u i = 0 := rfl
@[simp] theorem zero_w (i j : ℕ) : (0 : KLLRing).w i j = 0 := rfl
@[simp] theorem one_c : (1 : KLLRing).c = 1 := rfl
@[simp] theorem one_u (i : ℕ) : (1 : KLLRing).u i = 0 := rfl
@[simp] theorem one_w (i j : ℕ) : (1 : KLLRing).w i j = 0 := rfl
@[simp] theorem add_c (x y : KLLRing) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_u (x y : KLLRing) (i : ℕ) : (x + y).u i = x.u i + y.u i := rfl
@[simp] theorem add_w (x y : KLLRing) (i j : ℕ) : (x + y).w i j = x.w i j + y.w i j := rfl
@[simp] theorem neg_c (x : KLLRing) : (-x).c = -x.c := rfl
@[simp] theorem neg_u (x : KLLRing) (i : ℕ) : (-x).u i = -x.u i := rfl
@[simp] theorem neg_w (x : KLLRing) (i j : ℕ) : (-x).w i j = -x.w i j := rfl
@[simp] theorem sub_c (x y : KLLRing) : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_u (x y : KLLRing) (i : ℕ) : (x - y).u i = x.u i - y.u i := rfl
@[simp] theorem sub_w (x y : KLLRing) (i j : ℕ) : (x - y).w i j = x.w i j - y.w i j := rfl
@[simp] theorem mul_c (x y : KLLRing) : (x * y).c = x.c * y.c := rfl
@[simp] theorem mul_u (x y : KLLRing) (i : ℕ) : (x * y).u i = x.c * y.u i + y.c * x.u i := rfl
@[simp] theorem mul_w (x y : KLLRing) (i j : ℕ) :
    (x * y).w i j = x.c * y.w i j + y.c * x.w i j + β x.u y.u i j := rfl

/-- The underlying triple. -/
def toProd (x : KLLRing) : ℚ × (ℕ →₀ ℚ) × (ℕ → ℕ → ℚ) := (x.c, x.u, x.w)

theorem toProd_injective : Function.Injective toProd := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [toProd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

instance : AddCommGroup KLLRing :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : CommRing KLLRing where
  __ := (inferInstance : AddCommGroup KLLRing)
  left_distrib x y z := by ext <;> simp [β] <;> ring
  right_distrib x y z := by ext <;> simp [β] <;> ring
  zero_mul x := by ext <;> simp [β]
  mul_zero x := by ext <;> simp [β]
  mul_assoc x y z := by ext <;> simp [β] <;> ring
  one_mul x := by ext <;> simp [β]
  mul_one x := by ext <;> simp [β]
  mul_comm x y := by ext <;> simp [β] <;> ring

/-- Degree-0 projection. -/
def cHom : KLLRing →+ ℚ := ⟨⟨c, rfl⟩, fun _ _ => rfl⟩
/-- Degree-1 coordinate `i`. -/
def uHom (i : ℕ) : KLLRing →+ ℚ := ⟨⟨fun x => x.u i, rfl⟩, fun _ _ => rfl⟩
/-- Degree-2 coordinate `(i, j)`. -/
def wHom (i j : ℕ) : KLLRing →+ ℚ := ⟨⟨fun x => x.w i j, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem cHom_apply (x : KLLRing) : cHom x = x.c := rfl
@[simp] theorem uHom_apply (i : ℕ) (x : KLLRing) : uHom i x = x.u i := rfl
@[simp] theorem wHom_apply (i j : ℕ) (x : KLLRing) : wHom i j x = x.w i j := rfl

/-- Apply a coordinate to each coefficient of a polynomial over `KLLRing`. -/
noncomputable def pmap (φ : KLLRing →+ ℚ) (f : KLLRing[X]) : ℚ[X] :=
  ∑ k ∈ f.support, monomial k (φ (f.coeff k))

@[simp] theorem coeff_pmap (φ : KLLRing →+ ℚ) (f : KLLRing[X]) (k : ℕ) :
    (pmap φ f).coeff k = φ (f.coeff k) := by
  classical
  simp only [pmap, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

theorem pmap_zero (φ : KLLRing →+ ℚ) : pmap φ 0 = 0 := by
  ext k; simp

theorem pmap_mul_c (f g : KLLRing[X]) : pmap cHom (f * g) = pmap cHom f * pmap cHom g := by
  ext m
  simp [coeff_mul, map_sum]

theorem pmap_mul_u (f g : KLLRing[X]) (i : ℕ) :
    pmap (uHom i) (f * g) =
      pmap cHom f * pmap (uHom i) g + pmap (uHom i) f * pmap cHom g := by
  ext m
  simp only [coeff_pmap, coeff_mul, map_sum, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp; ring

theorem pmap_mul_w (f g : KLLRing[X]) (i j : ℕ) :
    pmap (wHom i j) (f * g) =
      pmap cHom f * pmap (wHom i j) g + pmap (wHom i j) f * pmap cHom g +
        (pmap (uHom i) f * pmap (uHom j) g + pmap (uHom j) f * pmap (uHom i) g -
          pmap (uHom 0) f * pmap (uHom (i + j)) g - pmap (uHom (i + j)) f * pmap (uHom 0) g) := by
  ext m
  simp only [coeff_pmap, coeff_mul, map_sum, coeff_add, coeff_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [β]; ring

/-! ### The combinatorial core of the Armendariz proof -/

/-- If `M N ≠ 0` at the top index `N ≥ 1` of the joint support, then `Λ` vanishes in positive
degrees. -/
theorem core_aux {D : Type*} [CommRing D] [IsDomain D] (h2 : (2 : D) ≠ 0) (Λ M : ℕ → D)
    (hB : ∀ i j, Λ i * M j + Λ j * M i = Λ 0 * M (i + j) + Λ (i + j) * M 0)
    (N : ℕ) (hN : 1 ≤ N) (hK : ∀ i, N < i → Λ i = 0 ∧ M i = 0) (hM : M N ≠ 0) :
    ∀ i, 1 ≤ i → Λ i = 0 := by
  have hΛN : Λ N = 0 := by
    have h := hB N N
    rw [(hK (N + N) (by omega)).1, (hK (N + N) (by omega)).2] at h
    have : (2 : D) * (Λ N * M N) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h2
    · exact (mul_eq_zero.mp h).resolve_right hM
  intro i hi
  have h := hB N i
  rw [(hK (N + i) (by omega)).1, (hK (N + i) (by omega)).2, hΛN] at h
  have : Λ i * M N = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_right hM

theorem core {D : Type*} [CommRing D] [IsDomain D] (h2 : (2 : D) ≠ 0) (Λ M : ℕ → D)
    (hB : ∀ i j, Λ i * M j + Λ j * M i = Λ 0 * M (i + j) + Λ (i + j) * M 0)
    (hK : ∃ K, ∀ i, K < i → Λ i = 0 ∧ M i = 0) :
    (∀ i, 1 ≤ i → Λ i = 0) ∨ (∀ i, 1 ≤ i → M i = 0) := by
  classical
  have hB' : ∀ i j, M i * Λ j + M j * Λ i = M 0 * Λ (i + j) + M (i + j) * Λ 0 := fun i j => by
    linear_combination hB i j
  set N := Nat.find hK with hNdef
  have hspec : ∀ i, N < i → Λ i = 0 ∧ M i = 0 := Nat.find_spec hK
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · exact Or.inl fun i hi => (hspec i (by omega)).1
  have hmin := Nat.find_min hK (show N - 1 < N by omega)
  push Not at hmin
  obtain ⟨i, hi, hne⟩ := hmin
  have hiN : i = N := by
    by_contra h
    exact hne (hspec i (by omega)).1 (hspec i (by omega)).2
  rw [hiN] at hne
  by_cases hM : M N = 0
  · have hΛ : Λ N ≠ 0 := fun h => hne h hM
    exact Or.inr (core_aux h2 M Λ hB' N hpos (fun j hj => (hspec j hj).symm) hΛ)
  · exact Or.inl (core_aux h2 Λ M hB N hpos hspec hM)

theorem core_zero {D : Type*} [CommRing D] (Λ M : ℕ → D)
    (hB : ∀ i j, Λ i * M j + Λ j * M i = Λ 0 * M (i + j) + Λ (i + j) * M 0)
    (hΛ : ∀ i, 1 ≤ i → Λ i = 0) (n : ℕ) (hn : 2 ≤ n) : Λ 0 * M n = 0 := by
  have h := hB 1 (n - 1)
  rw [show 1 + (n - 1) = n by omega, hΛ 1 le_rfl, hΛ (n - 1) (by omega), hΛ n (by omega)] at h
  linear_combination -h

/-! ### `KLLRing` is Armendariz -/

/-- A uniform bound on the `V₁`-support of all coefficients of a polynomial. -/
theorem exists_u_bound (f : KLLRing[X]) : ∃ K, ∀ i, K < i → ∀ k, (f.coeff k).u i = 0 := by
  classical
  refine ⟨f.support.sup fun k => (f.coeff k).u.support.sup id, fun i hi k => ?_⟩
  by_cases hk : k ∈ f.support
  · by_contra h
    have h1 : i ≤ (f.coeff k).u.support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
    have h2 := Finset.le_sup (f := fun k => (f.coeff k).u.support.sup id) hk
    exact absurd (h1.trans h2) (not_le.mpr hi)
  · rw [Polynomial.notMem_support_iff.mp hk]; rfl

theorem pmap_eq_zero_iff (φ : KLLRing →+ ℚ) (f : KLLRing[X]) :
    pmap φ f = 0 ↔ ∀ k, φ (f.coeff k) = 0 := by
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]; simp

/-- If the degree-0 polynomial of `g` is zero and that of `f` is not, and `f g = 0`, then
`g = 0` coefficientwise. -/
theorem coeff_eq_zero_of_c {f g : KLLRing[X]} (hfg : f * g = 0) (hA : pmap cHom f ≠ 0)
    (hB : pmap cHom g = 0) (l : ℕ) : g.coeff l = 0 := by
  have hU : ∀ i, pmap (uHom i) g = 0 := fun i => by
    have h := pmap_mul_u f g i
    rw [hfg, pmap_zero, hB, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hA
  have hW : ∀ i j, pmap (wHom i j) g = 0 := fun i j => by
    have h := pmap_mul_w f g i j
    rw [hfg, pmap_zero, hB, hU, hU, hU, hU] at h
    simp only [mul_zero, add_zero, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hA
  ext i j
  · simpa using (pmap_eq_zero_iff _ _).mp hB l
  · simpa using (pmap_eq_zero_iff _ _).mp (hU i) l
  · simpa using (pmap_eq_zero_iff _ _).mp (hW i j) l

theorem mul_eq_zero_of_β {x y : KLLRing} (hx : x.c = 0) (hy : y.c = 0)
    (h : ∀ i j, β x.u y.u i j = 0) : x * y = 0 := by
  ext i j <;> simp [hx, hy, h]

/-- **`KLLRing` is Armendariz.** -/
theorem P_155_KLLRing : P_155 KLLRing := by
  intro f g hfg k l
  have hAB := pmap_mul_c f g
  rw [hfg, pmap_zero] at hAB
  by_cases hA : pmap cHom f = 0
  · by_cases hB : pmap cHom g = 0
    · -- main case: both degree-0 parts vanish
      have hfc := (pmap_eq_zero_iff _ _).mp hA
      have hgc := (pmap_eq_zero_iff _ _).mp hB
      set Λ : ℕ → ℚ[X] := fun i => pmap (uHom i) f
      set M : ℕ → ℚ[X] := fun i => pmap (uHom i) g
      have hBij : ∀ i j, Λ i * M j + Λ j * M i = Λ 0 * M (i + j) + Λ (i + j) * M 0 := by
        intro i j
        have h := pmap_mul_w f g i j
        rw [hfg, pmap_zero, hA, hB] at h
        simp only [Λ, M]
        linear_combination -h
      have hK : ∃ K, ∀ i, K < i → Λ i = 0 ∧ M i = 0 := by
        obtain ⟨K₁, hK₁⟩ := exists_u_bound f
        obtain ⟨K₂, hK₂⟩ := exists_u_bound g
        refine ⟨max K₁ K₂, fun i hi => ⟨?_, ?_⟩⟩
        · exact (pmap_eq_zero_iff _ _).mpr (hK₁ i (by omega))
        · exact (pmap_eq_zero_iff _ _).mpr (hK₂ i (by omega))
      have h2 : (2 : ℚ[X]) ≠ 0 := two_ne_zero
      have hΛc : ∀ i, Λ i = 0 → (f.coeff k).u i = 0 := fun i h =>
        by simpa using (pmap_eq_zero_iff _ _).mp h k
      have hMc : ∀ i, M i = 0 → (g.coeff l).u i = 0 := fun i h =>
        by simpa using (pmap_eq_zero_iff _ _).mp h l
      refine mul_eq_zero_of_β (by simpa using hfc k) (by simpa using hgc l) ?_
      rcases core h2 Λ M hBij hK with hΛ | hM
      · refine β_eq_zero (fun i hi => hΛc i (hΛ i hi)) ?_
        by_cases h0 : Λ 0 = 0
        · exact Or.inl (hΛc 0 h0)
        · exact Or.inr fun n hn =>
            hMc n ((mul_eq_zero.mp (core_zero Λ M hBij hΛ n hn)).resolve_left h0)
      · intro i j
        rw [β_comm]
        have hBij' : ∀ i j, M i * Λ j + M j * Λ i = M 0 * Λ (i + j) + M (i + j) * Λ 0 :=
          fun i j => by linear_combination hBij i j
        refine β_eq_zero (fun i hi => hMc i (hM i hi)) ?_ i j
        by_cases h0 : M 0 = 0
        · exact Or.inl (hMc 0 h0)
        · exact Or.inr fun n hn =>
            hΛc n ((mul_eq_zero.mp (core_zero M Λ hBij' hM n hn)).resolve_left h0)
    · -- `f` has zero degree-0 part, `g` does not: `f = 0`
      have hgf : g * f = 0 := by rw [mul_comm, hfg]
      rw [coeff_eq_zero_of_c hgf hB hA k, zero_mul]
  · have hB : pmap cHom g = 0 := (mul_eq_zero.mp hAB.symm).resolve_left hA
    rw [coeff_eq_zero_of_c hfg hA hB l, mul_zero]

/-! ### `KLLRing⟦X⟧` is not Armendariz -/

/-- The generator `aₙ`. -/
noncomputable def gen (n : ℕ) : KLLRing := ⟨0, Finsupp.single n 1, 0⟩

@[simp] theorem gen_c (n : ℕ) : (gen n).c = 0 := rfl
@[simp] theorem gen_u (n i : ℕ) : (gen n).u i = if n = i then 1 else 0 := by
  simp [gen, Finsupp.single_apply]
@[simp] theorem gen_w (n i j : ℕ) : (gen n).w i j = 0 := rfl

theorem sum_antidiagonal_ite (n a b : ℕ) :
    (∑ x ∈ Finset.antidiagonal n,
      (if x.1 = a then (1 : ℚ) else 0) * (if x.2 = b then 1 else 0)) =
      if a + b = n then 1 else 0 := by
  classical
  have : ∀ x : ℕ × ℕ, (if x.1 = a then (1 : ℚ) else 0) * (if x.2 = b then 1 else 0) =
      if x = (a, b) then 1 else 0 := by
    rintro ⟨x₁, x₂⟩
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  simp_rw [this, Finset.sum_ite_eq', Finset.mem_antidiagonal]

theorem sum_c {ι : Type*} (s : Finset ι) (F : ι → KLLRing) :
    (∑ x ∈ s, F x).c = ∑ x ∈ s, (F x).c := map_sum cHom F s
theorem sum_u {ι : Type*} (s : Finset ι) (F : ι → KLLRing) (i : ℕ) :
    (∑ x ∈ s, F x).u i = ∑ x ∈ s, (F x).u i := map_sum (uHom i) F s
theorem sum_w {ι : Type*} (s : Finset ι) (F : ι → KLLRing) (i j : ℕ) :
    (∑ x ∈ s, F x).w i j = ∑ x ∈ s, (F x).w i j := map_sum (wHom i j) F s

/-- `p = Σ aᵢXⁱ`. -/
noncomputable def pKLL : PowerSeries KLLRing := PowerSeries.mk gen

theorem pKLL_sq : pKLL * pKLL = 0 := by
  ext n : 1
  rw [PowerSeries.coeff_mul, map_zero]
  ext i j
  · simp [pKLL, sum_c]
  · simp [pKLL, sum_u]
  · simp only [pKLL, PowerSeries.coeff_mk, sum_w]
    simp only [mul_w, gen_c, gen_w, zero_mul, add_zero, β, gen_u, zero_w]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_antidiagonal_ite]
    rw [add_comm j i, zero_add, add_zero, Finset.sum_const_zero]
    ring

/-- **`KLLRing⟦X⟧` is not Armendariz.** -/
theorem not_P_155_powerSeries_KLLRing : ¬ P_155 (PowerSeries KLLRing) := by
  intro h
  set q := PowerSeries.rescale (-1 : KLLRing) pKLL
  have hq : q * q = 0 := by rw [← map_mul, pKLL_sq, map_zero]
  have hfg : (C pKLL + C q * X) * (C pKLL - C q * X) = 0 := by
    have : (C pKLL + C q * X) * (C pKLL - C q * X) = C (pKLL * pKLL) - C (q * q) * X ^ 2 := by
      simp only [map_mul]; ring
    rw [this, pKLL_sq, hq]; simp
  have h01 := h _ _ hfg 0 1
  simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X, ite_true, ite_false,
    one_ne_zero, mul_one, mul_zero, add_zero, zero_sub] at h01
  have h2 := congrArg (fun s => ((PowerSeries.coeff 2 s).w 1 1)) h01
  simp only [mul_neg, map_neg, neg_w, PowerSeries.coeff_mul, q, PowerSeries.coeff_rescale,
    pKLL, PowerSeries.coeff_mk, map_zero, zero_w, neg_eq_zero, sum_w] at h2
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h2
  norm_num [β] at h2

end KLLRing

end DartLean
