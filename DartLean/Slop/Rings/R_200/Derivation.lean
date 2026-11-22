module

public import DartLean.Slop.Rings.R_200.Group
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Tactic.Ring.RingNF

@[expose] public noncomputable section

/-! # `RING_000200`: Makar-Limanov's derivations `∂/∂p₁`, `∂/∂q₁`

L. Makar-Limanov, *Algebraically closed skew fields*, J. Algebra **93** (1985) 117–135, §1,
p. 118, defines two derivations of `A` "in an indirect way, regarding `p_{i+1}, q_{i+1}` as
functions of `p_i, q_i`":

  (1)  `∂p_{i+1}/∂p_i = p_i⁻¹`, `∂p_{i+1}/∂q_i = 0`, `∂q_{i+1}/∂p_i = p_i⁻¹`,
       `∂q_{i+1}/∂q_i = q_i⁻¹`,

then by the chain rule (2) gets `∂p_i/∂p₁, ∂q_i/∂p₁, ∂p_i/∂q₁, ∂q_i/∂q₁`, "extend[s] `∂/∂p₁`,
`∂/∂q₁` to `G` by the ordinary rules for derivatives of product and inverse and to `A` by
linearity".  (P. S. Kolesnikov, *The Makar-Limanov algebraically closed skew field*, Algebra and
Logic **39** (2000) 378–395, §1 (1.1), writes the same derivations out and proves they are well
defined, Lemma 1.1.)

We transcribe this literally:

* `dPQ b i = (∂p_{i+1}/∂z, ∂q_{i+1}/∂z)` for `z = q₁` (`b = true`) or `z = p₁` (`b = false`), by
  the chain rule from (1);
* `monoD b g` is the derivative of the monomial `g = ∏ x_k^{e_k}` by the product/inverse (and
  rational power) rules: `∑_k e_k · g · x_k⁻¹ · ∂x_k/∂z`;
* `D b a` is `∑_g a(g) · monoD b g`, the extension "by linearity", as the sum of a summable family
  (it is `0` when that family is not summable, which never happens on `A`).

The working form is the *Euler-operator* decomposition `DN b N = ∑_{k<N} w b k · E k`, where
`E k` multiplies the coefficient of `g` by the `k`-th exponent of `g` and `w b k = x_k⁻¹ ∂x_k/∂z`;
`D_eq_DN` (`Support.lean`) shows `D b a = DN b N a` whenever `supp a ⊆ S N`.  On all Hahn
series, `DN b N` is a
derivation (`DN_mul`), and `DN true N`, `DN false N` commute (`DN_comm`).
-/

namespace DartLean.R_200

open HahnSeries Finset

variable {F : Type*} [Field F]

/-! ### Chain-rule values of the generator derivatives -/

/-- `dPQ b i = (∂p_{i+1}/∂z, ∂q_{i+1}/∂z)`, with `z = q₁` for `b = true` and `z = p₁` for
`b = false`, computed from Makar-Limanov's (1) by the chain rule
`∂x_{i+1}/∂z = (∂x_{i+1}/∂p_i)(∂p_i/∂z) + (∂x_{i+1}/∂q_i)(∂q_i/∂z)`
(the term with `∂p_{i+1}/∂q_i = 0` is dropped). -/
def dPQ (F : Type*) [Field F] (b : Bool) : ℕ → F⟦Γ⟧ × F⟦Γ⟧
  | 0 => if b then (0, 1) else (1, 0)
  | i + 1 => (single (-P i) (1 : F) * (dPQ F b i).1,
      single (-P i) (1 : F) * (dPQ F b i).1 + single (-Q i) (1 : F) * (dPQ F b i).2)

/-- `x⁻¹ ∂x/∂z` for `x = p_{i+1}`. -/
def wP (F : Type*) [Field F] (b : Bool) (i : ℕ) : F⟦Γ⟧ := single (-P i) (1 : F) * (dPQ F b i).1

/-- `x⁻¹ ∂x/∂z` for `x = q_{i+1}`. -/
def wQ (F : Type*) [Field F] (b : Bool) (i : ℕ) : F⟦Γ⟧ := single (-Q i) (1 : F) * (dPQ F b i).2

/-- `x_k⁻¹ ∂x_k/∂z` for the `k`-th generator `x_k`. -/
def w (F : Type*) [Field F] (b : Bool) (k : ℕ) : F⟦Γ⟧ :=
  if k % 2 = 0 then wP F b (k / 2) else wQ F b (k / 2)

theorem w_even (b : Bool) (i : ℕ) : w F b (2 * i) = wP F b i := by simp [w]

theorem w_odd (b : Bool) (i : ℕ) : w F b (2 * i + 1) = wQ F b i := by
  simp [w, Nat.add_mod, show (2 * i + 1) / 2 = i by omega]

theorem wP_zero (b : Bool) : wP F b 0 = if b then 0 else single (-P 0) (1 : F) := by
  cases b <;> simp [wP, dPQ]

theorem wQ_zero (b : Bool) : wQ F b 0 = if b then single (-Q 0) (1 : F) else 0 := by
  cases b <;> simp [wQ, dPQ]

theorem wP_succ (b : Bool) (i : ℕ) : wP F b (i + 1) = single (-P (i + 1)) (1 : F) * wP F b i := by
  simp only [wP, dPQ]

theorem wQ_succ (b : Bool) (i : ℕ) :
    wQ F b (i + 1) = single (-Q (i + 1)) (1 : F) * (wP F b i + wQ F b i) := by
  simp only [wQ, wP, dPQ]

/-! ### The faithful derivative -/

/-- The derivative of a monomial `g = ∏ x_k^{e_k}` by the product/inverse rules:
`∑_k e_k · g · (x_k⁻¹ ∂x_k/∂z)`. -/
def monoD (F : Type*) [Field F] (b : Bool) (g : Γ) : F⟦Γ⟧ :=
  ∑ k ∈ (exps g).support, ((exps g k : ℚ) : F) • (single g (1 : F) * w F b k)

open Classical in
/-- Makar-Limanov's `∂a/∂q₁` (`b = true`) resp. `∂a/∂p₁` (`b = false`): the extension of `monoD`
to series "by linearity", i.e. the sum of the family `g ↦ a(g) · monoD b g` when summable. -/
def D (b : Bool) (a : F⟦Γ⟧) : F⟦Γ⟧ :=
  if h : ∃ s : SummableFamily Γ F Γ, ∀ g, s g = a.coeff g • monoD F b g then h.choose.hsum else 0

/-! ### Euler operators -/

/-- The Euler operator `E k`: multiply the coefficient of `g` by the `k`-th exponent of `g`. -/
def E (k : ℕ) : F⟦Γ⟧ →ₗ[F] F⟦Γ⟧ where
  toFun a := ⟨fun g => ((exps g k : ℚ) : F) * a.coeff g,
    a.isPWO_support.mono fun _ hg => right_ne_zero_of_mul hg⟩
  map_add' a b := by ext g; simp [mul_add]
  map_smul' c a := by ext g; simp; ring

@[simp] theorem coeff_E (k : ℕ) (a : F⟦Γ⟧) (g : Γ) :
    (E k a).coeff g = ((exps g k : ℚ) : F) * a.coeff g := rfl

theorem support_E_subset (k : ℕ) (a : F⟦Γ⟧) : (E k a).support ⊆ a.support :=
  fun _ hg => right_ne_zero_of_mul hg

theorem E_single (k : ℕ) (g : Γ) (r : F) :
    E k (single g r) = single g (((exps g k : ℚ) : F) * r) := by
  ext h
  by_cases hh : h = g
  · subst hh; simp
  · simp [coeff_single_of_ne hh]

variable [CharZero F]

theorem E_mul (k : ℕ) (a b : F⟦Γ⟧) : E k (a * b) = E k a * b + a * E k b := by
  ext g
  rw [coeff_E, coeff_add, coeff_mul, coeff_mul_left' a.isPWO_support (support_E_subset k a),
    coeff_mul_right' b.isPWO_support (support_E_subset k b), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.1 hij
  rw [← h, coeff_E, coeff_E, exps_add, Finsupp.add_apply]
  push_cast
  ring

omit [CharZero F] in
theorem E_comm (k l : ℕ) (a : F⟦Γ⟧) : E k (E l a) = E l (E k a) := by
  ext g; simp only [coeff_E]; ring

/-! ### The Euler form -/

/-- The Euler form of the derivative, truncated at `N` generators:
`DN b N a = ∑_{k<N} w b k · E k a`. -/
def DN (F : Type*) [Field F] (b : Bool) (N : ℕ) : Module.End F F⟦Γ⟧ :=
  ∑ k ∈ range N, LinearMap.mulLeft F (w F b k) ∘ₗ E k

omit [CharZero F] in
theorem DN_apply (b : Bool) (N : ℕ) (a : F⟦Γ⟧) :
    DN F b N a = ∑ k ∈ range N, w F b k * E k a := by
  simp [DN, LinearMap.sum_apply]

/-- `DN b N` is a derivation of the (commutative) Hahn-series product. -/
theorem DN_mul (b : Bool) (N : ℕ) (x y : F⟦Γ⟧) :
    DN F b N (x * y) = DN F b N x * y + x * DN F b N y := by
  simp only [DN_apply, E_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

omit [CharZero F] in
theorem DN_single (b : Bool) (N : ℕ) (g : Γ) (r : F) :
    DN F b N (single g r) =
      single g r * ∑ k ∈ range N, ((exps g k : ℚ) : F) • w F b k := by
  rw [DN_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [E_single, mul_comm, mul_smul_comm, ← smul_mul_assoc]
  congr 1
  ext h; by_cases hh : h = g
  · subst hh; simp [mul_comm]
  · simp [coeff_single_of_ne hh]

omit [CharZero F] in
/-- The derivative of `x_j⁻¹` for a generator `x_j`, `j < N`. -/
theorem DN_single_neg_gen (b : Bool) {N j : ℕ} (hj : j < N) :
    DN F b N (single (-gen j) (1 : F)) = -(single (-gen j) (1 : F) * w F b j) := by
  rw [DN_single, Finset.sum_eq_single j]
  · simp [gen]
  · intro k _ hk; simp [gen, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

omit [CharZero F] in
theorem DN_one (b : Bool) (N : ℕ) : DN F b N 1 = 0 := by
  rw [← single_zero_one, DN_single]; simp

/-! ### Commutation of `∂/∂q₁` and `∂/∂p₁` -/

theorem DN_wP_wQ_comm {N : ℕ} :
    ∀ i, 2 * i + 1 < N →
      DN F true N (wP F false i) = DN F false N (wP F true i) ∧
        DN F true N (wQ F false i) = DN F false N (wQ F true i)
  | 0, h => by
    refine ⟨?_, ?_⟩
    · rw [wP_zero, wP_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      rw [P, DN_single_neg_gen (j := 2 * 0) true (by omega), w_even, wP_zero]; simp
    · rw [wQ_zero, wQ_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      rw [Q, DN_single_neg_gen (j := 2 * 0 + 1) false h, w_odd, wQ_zero]; simp
  | i + 1, h => by
    have h' : 2 * i + 1 < N := by omega
    obtain ⟨ihP, ihQ⟩ := DN_wP_wQ_comm i h'
    have hP : 2 * (i + 1) < N := by omega
    refine ⟨?_, ?_⟩
    · rw [wP_succ, wP_succ, DN_mul, DN_mul, P, DN_single_neg_gen _ hP, DN_single_neg_gen _ hP,
        w_even, w_even, wP_succ, wP_succ, ihP]
      ring
    · rw [wQ_succ, wQ_succ, DN_mul, DN_mul, Q, DN_single_neg_gen _ h, DN_single_neg_gen _ h,
        w_odd, w_odd, wQ_succ, wQ_succ, map_add, map_add, ihP, ihQ]
      ring

theorem DN_w_comm {N k : ℕ} (hk : k < N) :
    DN F true N (w F false k) = DN F false N (w F true k) := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · rcases Nat.lt_or_ge (2 * i + 1) N with h | h
    · rw [w_even, w_even]; exact (DN_wP_wQ_comm i h).1
    · -- `2 * i + 1 = N`: then `E (2 * i + 1)` is not in range; use the recursion directly.
      obtain rfl : N = 2 * i + 1 := by omega
      cases i with
      | zero =>
        rw [w_even, w_even, wP_zero, wP_zero]
        simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
        rw [P, DN_single_neg_gen (j := 2 * 0) true (by omega), w_even, wP_zero]; simp
      | succ i =>
        have := (DN_wP_wQ_comm (F := F) (N := 2 * (i + 1) + 1) i (by omega)).1
        rw [w_even, w_even, wP_succ, wP_succ, DN_mul, DN_mul, P,
          DN_single_neg_gen (j := 2 * (i + 1)) _ (by omega),
          DN_single_neg_gen (j := 2 * (i + 1)) _ (by omega), w_even, w_even,
          wP_succ, wP_succ, this]
        ring
  · rw [w_odd, w_odd]; exact (DN_wP_wQ_comm i hk).2

/-- `∂/∂q₁` and `∂/∂p₁` commute (Kolesnikov p. 380 uses this for associativity). -/
theorem DN_comm (N : ℕ) (a : F⟦Γ⟧) :
    DN F true N (DN F false N a) = DN F false N (DN F true N a) := by
  have key : ∀ (b : Bool) (x : F⟦Γ⟧), DN F b N (DN F (!b) N x) =
      ∑ k ∈ range N, DN F b N (w F (!b) k) * E k x +
        ∑ l ∈ range N, ∑ k ∈ range N, w F b l * w F (!b) k * E l (E k x) := by
    intro b x
    rw [DN_apply (!b), map_sum]
    simp only [DN_mul, DN_apply b N (E _ x), Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := range N) (t := range N)]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key true a
  have h2 := key false a
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [h1, h2]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [DN_w_comm (F := F) (Finset.mem_range.1 hk)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [E_comm]; ring

end DartLean.R_200
