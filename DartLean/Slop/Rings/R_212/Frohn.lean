module

public import DartLean.Slop.Divisibility.ACCPOrder
public import DartLean.Slop.Rings.R_212.P_23
public import DartLean.Slop.Rings.R_212.Separation
public import DartLean.Slop.Polynomial.MvPolynomialEvalKernel

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # Frohn's primary decomposition for `RING_000212`

Write `R₀ = K[A, B]/I`, `I = (A_k(B_n − 1) : n ≥ k)`.  After the translation `T : B_n ↦ B_n + 1`
(`translateHom (φ_212 prm)`) the ideal `I` becomes the monomial ideal `(A_k B_n : n ≥ k)`, and
every set of variables `W` that meets each pair `{A_k, B_n}` (`n ≥ k`) — a `Good` set — gives a
prime `𝔓 W = π(T⁻¹(X_W))` of `R₀` (`isPrime_frohnPrime`).  Frohn's primes are
`P_i = 𝔓 (V i)` with `V i = {A_n : n < i} ∪ {B_n : n ≥ i}`, i.e.
`P_i = (a_n : n < i; b_n − 1 : n ≥ i)`, and

  **`I = ⋂ᵢ P_i`** (`eq_zero_of_forall_mem_frohnPrime`):

a monomial meeting every `V i` contains some `A_k` (take `i` beyond its `B`-indices), and with `k`
minimal, meeting `V k` forces some `B_n` with `n ≥ k`.  Consequences: `R₀` (hence `R_212`) is
reduced, and an element outside every `P_i` is a nonzerodivisor.

Independently, every element of `R₀` not killed by the `Q`-point is a nonzerodivisor
(`mem_nonZeroDivisors_of_evQ_ne_zero`, from `⋂ Qⁿ = 0`), and the same holds in `R_212`. -/

namespace R_212

variable (prm : R_212.Param.{u})

/-! ### Nonzerodivisors from the `Q`-adic separation -/

/-- Elements of `R₀` not in `Q` are nonzerodivisors (Frohn: `Z(R₀) ⊆ Q/I`). -/
theorem mem_nonZeroDivisors_of_evQ_ne_zero {s : R_212Base prm} (hev : evQ_212 prm s ≠ 0) :
    s ∈ nonZeroDivisors (R_212Base prm) := by
  have key : ∀ z : R_212Base prm, s * z = 0 → z = 0 := by
    intro z hz
    refine sepQ_base prm z fun n => ?_
    rw [Q_212_eq_ker]
    refine mem_pow_ker_of_mul_mem (evQ_212 prm) (secBase prm) (evQ_secBase prm) hev z n ?_
    rw [hz]
    exact Ideal.zero_mem _
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

/-- Nonzerodivisors of `R₀` stay nonzerodivisors in `R_212`. -/
theorem algebraMap_mem_nonZeroDivisors {a : R_212Base prm}
    (ha : a ∈ nonZeroDivisors (R_212Base prm)) :
    algebraMap (R_212Base prm) (R_212 prm) a ∈ nonZeroDivisors (R_212 prm) :=
  IsLocalization.nonZeroDivisors_le_comap (S_212 prm) (R_212 prm) ha

/-- Elements of `R_212` outside `Q·R` are nonzerodivisors. -/
theorem mem_nonZeroDivisors_of_evQ'_ne_zero {r : R_212 prm} (hev : evQ_212' prm r ≠ 0) :
    r ∈ nonZeroDivisors (R_212 prm) := by
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) r
  have hspec := IsLocalization.mk'_spec (R_212 prm) a t
  have ha : evQ_212 prm a ≠ 0 := by
    intro h0
    have hc := congrArg (evQ_212' prm) hspec
    rw [map_mul, evQ_212'_algebraMap, evQ_212'_algebraMap, h0] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact hev h
    · exact evQ_212_ne_zero_of_mem_S prm t.property h
  have hna := algebraMap_mem_nonZeroDivisors prm (mem_nonZeroDivisors_of_evQ_ne_zero prm ha)
  rw [mem_nonZeroDivisors_iff_right] at hna ⊢
  intro z hz
  apply hna
  rw [← hspec, ← mul_assoc, hz, zero_mul]

/-! ### The primes `𝔓 W` -/

/-- The translation `B_n ↦ B_n + 1`, as a ring hom. -/
noncomputable abbrev trans212 : R_212Poly prm →+* R_212Poly prm :=
  (translateHom (φ_212 prm) : R_212Poly prm →ₐ[prm.K] R_212Poly prm)

theorem trans212_bijective : Function.Bijective (trans212 prm) :=
  translateHom_bijective (φ_212 prm)

@[simp] theorem trans212_X_inl (k : ℕ) : trans212 prm (X (Sum.inl k)) = X (Sum.inl k) := by
  simp [trans212, φ_212]

@[simp] theorem trans212_X_inr_sub_one (n : ℕ) :
    trans212 prm (X (Sum.inr n) - 1) = X (Sum.inr n) := by
  simp [trans212, φ_212]

theorem trans212_gen (k n : ℕ) :
    trans212 prm (X (Sum.inl k) * (X (Sum.inr n) - 1)) = X (Sum.inl k) * X (Sum.inr n) := by
  rw [map_mul, trans212_X_inl, trans212_X_inr_sub_one]

/-- `eval 0 ∘ T = eval φ`: the translation moves the `Q`-point to the origin. -/
theorem eval_zero_trans212 (F : R_212Poly prm) :
    eval (0 : ℕ ⊕ ℕ → prm.K) (trans212 prm F) = eval (φ_212 prm) F := by
  have : (eval (0 : ℕ ⊕ ℕ → prm.K)).comp (trans212 prm) = eval (φ_212 prm) :=
    MvPolynomial.ringHom_ext (fun c => by simp [trans212]) (fun j => by simp [trans212])
  exact RingHom.congr_fun this F

/-- A set of variables meeting every pair `{A_k, B_n}` with `k ≤ n`. -/
def Good (W : Set (ℕ ⊕ ℕ)) : Prop := ∀ k n : ℕ, k ≤ n → Sum.inl k ∈ W ∨ Sum.inr n ∈ W

theorem X_mem_span_X_iff {W : Set (ℕ ⊕ ℕ)} (j : ℕ ⊕ ℕ) :
    (X j : R_212Poly prm) ∈ Ideal.span (X '' W) ↔ j ∈ W := by
  rw [mem_ideal_span_X_image]
  constructor
  · intro h
    obtain ⟨i, hi, hne⟩ := h (Finsupp.single j 1) (by simp [support_X])
    by_cases hij : i = j
    · exact hij ▸ hi
    · simp [Ne.symm hij] at hne
  · intro hj m hm
    rw [support_X, Finset.mem_singleton] at hm
    exact ⟨j, hj, by simp [hm]⟩

theorem I_le_comap_span {W : Set (ℕ ⊕ ℕ)} (hW : Good W) :
    I_212 prm ≤ Ideal.comap (trans212 prm) (Ideal.span (X '' W)) := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨k, n, hkn, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, trans212_gen]
  rcases hW k n hkn with h | h
  · exact Ideal.mul_mem_right _ _ ((X_mem_span_X_iff prm _).mpr h)
  · exact Ideal.mul_mem_left _ _ ((X_mem_span_X_iff prm _).mpr h)

/-- The prime `𝔓 W = π(T⁻¹(X_W))` of `R₀`. -/
noncomputable def frohnPrime (W : Set (ℕ ⊕ ℕ)) : Ideal (R_212Base prm) :=
  Ideal.map (π_212 prm) (Ideal.comap (trans212 prm) (Ideal.span (X '' W)))

theorem mem_frohnPrime_iff {W : Set (ℕ ⊕ ℕ)} (hW : Good W) (F : R_212Poly prm) :
    π_212 prm F ∈ frohnPrime prm W ↔ trans212 prm F ∈ Ideal.span (X '' W) := by
  rw [frohnPrime, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (π_212_surjective prm)]
  have hk : RingHom.ker (π_212 prm) = I_212 prm := Ideal.mk_ker
  rw [hk, sup_eq_left.mpr (I_le_comap_span prm hW), Ideal.mem_comap]

instance isPrime_frohnPrime {W : Set (ℕ ⊕ ℕ)} [Fact (Good W)] :
    (frohnPrime prm W).IsPrime := by
  have hW : Good W := Fact.out
  have : (Ideal.comap (trans212 prm) (Ideal.span (X '' W) : Ideal (R_212Poly prm))).IsPrime :=
    have := isPrime_span_X_image (R := prm.K) W
    Ideal.comap_isPrime _ _
  refine Ideal.map_isPrime_of_surjective (π_212_surjective prm) ?_
  have hk : RingHom.ker (π_212 prm) = I_212 prm := Ideal.mk_ker
  rw [hk]
  exact I_le_comap_span prm hW

theorem x_mem_frohnPrime_iff {W : Set (ℕ ⊕ ℕ)} (hW : Good W) (k : ℕ) :
    x_212 prm k ∈ frohnPrime prm W ↔ Sum.inl k ∈ W := by
  rw [x_212, mem_frohnPrime_iff prm hW, trans212_X_inl, X_mem_span_X_iff]

theorem y_sub_one_mem_frohnPrime_iff {W : Set (ℕ ⊕ ℕ)} (hW : Good W) (n : ℕ) :
    y_212 prm n - 1 ∈ frohnPrime prm W ↔ Sum.inr n ∈ W := by
  have : y_212 prm n - 1 = π_212 prm (X (Sum.inr n) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [this, mem_frohnPrime_iff prm hW, trans212_X_inr_sub_one, X_mem_span_X_iff]

/-- Every `𝔓 W` lies in `Q`. -/
theorem frohnPrime_le_Q {W : Set (ℕ ⊕ ℕ)} (hW : Good W) : frohnPrime prm W ≤ Q_212 prm := by
  intro f hf
  obtain ⟨F, rfl⟩ := π_212_surjective prm f
  rw [mem_frohnPrime_iff prm hW] at hf
  rw [Q_212_eq_ker, RingHom.mem_ker, evQ_212_π, ← eval_zero_trans212]
  have hle : Ideal.span (X '' W) ≤ RingHom.ker (eval (0 : ℕ ⊕ ℕ → prm.K)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    simp
  exact hle hf

theorem disjoint_S_frohnPrime {W : Set (ℕ ⊕ ℕ)} (hW : Good W) :
    Disjoint (S_212 prm : Set (R_212Base prm)) (frohnPrime prm W) := by
  rw [Set.disjoint_left]
  intro s hs hsP
  exact (mem_pairPrimeCompl.mp hs).2 (frohnPrime_le_Q prm hW hsP)

/-! ### Frohn's primes `P_i` and `I = ⋂ P_i` -/

/-- `V i = {A_n : n < i} ∪ {B_n : n ≥ i}`. -/
def V (i : ℕ) : Set (ℕ ⊕ ℕ) := {j | Sum.elim (· < i) (i ≤ ·) j}

@[simp] theorem inl_mem_V {i k : ℕ} : Sum.inl k ∈ V i ↔ k < i := Iff.rfl
@[simp] theorem inr_mem_V {i n : ℕ} : Sum.inr n ∈ V i ↔ i ≤ n := Iff.rfl

theorem good_V (i : ℕ) : Good (V i) := by
  intro k n hkn
  by_cases h : k < i
  · exact Or.inl h
  · exact Or.inr (show i ≤ n by omega)

instance (i : ℕ) : Fact (Good (V i)) := ⟨good_V i⟩

/-- The combinatorial core: a polynomial lying in every `X_{V i}` lies in the translated `I`. -/
theorem mem_map_I_of_forall (G : R_212Poly prm)
    (h : ∀ i, G ∈ Ideal.span (X '' V i : Set (R_212Poly prm))) :
    G ∈ Ideal.map (trans212 prm) (I_212 prm) := by
  have hmap : Ideal.map (trans212 prm) (I_212 prm) = Ideal.span
      ((fun s => monomial s (1 : prm.K)) ''
        {s | ∃ k n : ℕ, k ≤ n ∧ s = Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr n) 1}) := by
    rw [I_212, Ideal.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨k, n, hkn, rfl⟩, rfl⟩
      refine ⟨_, ⟨k, n, hkn, rfl⟩, ?_⟩
      rw [trans212_gen, X, X, monomial_mul_monomial, one_mul]
    · rintro ⟨_, ⟨k, n, hkn, rfl⟩, rfl⟩
      refine ⟨_, ⟨k, n, hkn, rfl⟩, ?_⟩
      rw [trans212_gen, X, X, monomial_mul_monomial, one_mul]
  rw [hmap, mem_ideal_span_monomial_image]
  intro m hm
  have hV : ∀ i, ∃ j ∈ V i, m j ≠ 0 := fun i =>
    (mem_ideal_span_X_image.mp (h i)) m hm
  -- some `A` occurs in `m`
  have hA : ∃ k, m (Sum.inl k) ≠ 0 := by
    by_contra hno
    push Not at hno
    set B := m.support.sup (Sum.elim id id) with hB
    obtain ⟨j, hj, hjm⟩ := hV (B + 1)
    rcases j with k | n
    · exact hjm (hno k)
    · have hmem : Sum.inr n ∈ m.support := Finsupp.mem_support_iff.mpr hjm
      have := Finset.le_sup (f := Sum.elim id id) hmem
      simp only [inr_mem_V] at hj
      simp only [Sum.elim_inr, id] at this
      omega
  classical
  let k := Nat.find hA
  have hk : m (Sum.inl k) ≠ 0 := Nat.find_spec hA
  obtain ⟨j, hj, hjm⟩ := hV k
  rcases j with k' | n
  · exact absurd hjm (not_not.mpr (by
      by_contra hc
      exact Nat.find_min hA (show k' < k from hj) hc))
  · refine ⟨_, ⟨k, n, hj, rfl⟩, ?_⟩
    intro c
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    rcases c with c | c
    · simp only [reduceCtorEq, ite_false, add_zero]
      split_ifs with hc
      · cases hc; omega
      · omega
    · simp only [reduceCtorEq, ite_false, zero_add]
      split_ifs with hc
      · cases hc; omega
      · omega

/-- **Frohn: `I = ⋂ᵢ P_i`.** -/
theorem eq_zero_of_forall_mem_frohnPrime (f : R_212Base prm)
    (h : ∀ i, f ∈ frohnPrime prm (V i)) : f = 0 := by
  obtain ⟨F, rfl⟩ := π_212_surjective prm f
  have hT := mem_map_I_of_forall prm _ fun i =>
    (mem_frohnPrime_iff prm (good_V i) F).mp (h i)
  rw [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ (trans212_bijective prm)] at hT
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hT

/-- An element outside every `P_i` is a nonzerodivisor of `R₀`. -/
theorem mem_nonZeroDivisors_of_forall_notMem {a : R_212Base prm}
    (h : ∀ i, a ∉ frohnPrime prm (V i)) : a ∈ nonZeroDivisors (R_212Base prm) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  refine eq_zero_of_forall_mem_frohnPrime prm z fun i => ?_
  have h0 : z * a ∈ frohnPrime prm (V i) := hz ▸ Ideal.zero_mem _
  exact ((isPrime_frohnPrime prm).mem_or_mem h0).resolve_right (h i)

/-- `R₀` is reduced. -/
theorem isReduced_base : IsReduced (R_212Base prm) := by
  refine ⟨fun f ⟨n, hn⟩ => eq_zero_of_forall_mem_frohnPrime prm f fun i => ?_⟩
  exact (isPrime_frohnPrime prm).mem_of_pow_mem n (hn ▸ Ideal.zero_mem _)

/-! ### Transport to `R_212` -/

/-- The prime `𝔓 W · R_212`. -/
noncomputable def frohnPrime' (W : Set (ℕ ⊕ ℕ)) : Ideal (R_212 prm) :=
  Ideal.map (algebraMap (R_212Base prm) (R_212 prm)) (frohnPrime prm W)

instance isPrime_frohnPrime' {W : Set (ℕ ⊕ ℕ)} [Fact (Good W)] :
    (frohnPrime' prm W).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (S_212 prm) (R_212 prm) _ inferInstance
    (disjoint_S_frohnPrime prm Fact.out)

theorem comap_frohnPrime' {W : Set (ℕ ⊕ ℕ)} [Fact (Good W)] :
    Ideal.comap (algebraMap (R_212Base prm) (R_212 prm)) (frohnPrime' prm W)
      = frohnPrime prm W :=
  IsLocalization.under_map_of_isPrime_disjoint (S_212 prm) (R_212 prm) inferInstance
    (disjoint_S_frohnPrime prm Fact.out)

/-- The defining relation `x_k (y_n − 1) = 0` for `k ≤ n`. -/
theorem x_mul_y_sub_one {k n : ℕ} (h : k ≤ n) : x_212 prm k * (y_212 prm n - 1) = 0 := by
  have hmem : (X (Sum.inl k) * (X (Sum.inr n) - 1) : R_212Poly prm) ∈ I_212 prm :=
    Ideal.subset_span ⟨k, n, h, rfl⟩
  have hz := (Ideal.Quotient.eq_zero_iff_mem (I := I_212 prm)).mpr hmem
  simpa [x_212, y_212, π_212, map_mul, map_sub] using hz

end R_212

end DartLean
