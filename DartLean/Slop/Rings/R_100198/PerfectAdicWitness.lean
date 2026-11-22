module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingProperties.P_82.Def

@[expose] public section

/-! # A perfect ring whose completion is not perfect (`MP_13` for `P_82`)

`R = ℚ[x₀, x₁, …] ⧸ (xᵢxⱼ (i ≠ j), xᵢ^{Nᵢ})` with `Nᵢ = i(i+1)+1` is local with maximal ideal
`𝔪 = (xᵢ)`, and `𝔪` is **T-nilpotent**: `xᵢ 𝔪ⁿ ⊆ (xᵢⁿ⁺¹)`, so each `a ∈ 𝔪` (a combination of
finitely many `xᵢ`) has `a 𝔪ⁿ = 0` for large `n`, which kills `f₀ f₁ ⋯ fₙ`.  So `R` is perfect.

In the `𝔪`-adic completion, `z = ∑ᵢ xᵢ^{i+1}` (the limit of the partial sums) lies in the radical
but is not nilpotent: the map `R → ℚ[t]/(t^M)`, `x_k ↦ t`, `xᵢ ↦ 0` (`i ≠ k`), `M = k(k+1)+1`,
kills `𝔪^M` and sends `zᵏ` to `t^{k(k+1)} ≠ 0`.  So the constant sequence `z` violates
T-nilpotence of `J(R̂)`. -/

universe u

namespace DartLean

namespace R_100198

open MvPolynomial

/-- Nilpotency bounds `Nᵢ = i(i+1)+1`. -/
def N (i : ℕ) : ℕ := i * (i + 1) + 1

/-- The relations. -/
noncomputable def rel : Ideal (MvPolynomial (ULift.{u} ℕ) ℚ) :=
  Ideal.span ({p | ∃ i j : ℕ, i ≠ j ∧ p = X (ULift.up i) * X (ULift.up j)} ∪
    {p | ∃ i : ℕ, p = X (ULift.up i) ^ N i})

/-- The witness ring. -/
abbrev R : Type u := MvPolynomial (ULift.{u} ℕ) ℚ ⧸ rel.{u}

/-- The generators. -/
noncomputable def x (i : ℕ) : R.{u} := Ideal.Quotient.mk rel (X (ULift.up i))

theorem x_mul_x {i j : ℕ} (h : i ≠ j) : x.{u} i * x j = 0 := by
  rw [x, x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨i, j, h, rfl⟩)

theorem x_pow_N (i : ℕ) : x.{u} i ^ N i = 0 := by
  rw [x, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

/-- The maximal ideal. -/
noncomputable def m : Ideal R.{u} := Ideal.span (Set.range x)

theorem x_mem_m (i : ℕ) : x.{u} i ∈ m := Ideal.subset_span ⟨i, rfl⟩

theorem x_mul_mem (i : ℕ) : ∀ b ∈ m.{u}, x i * b ∈ Ideal.span {x i ^ 2} := by
  intro b hb
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    by_cases hij : i = j
    · subst hij; rw [← pow_two]; exact Ideal.mem_span_singleton_self _
    · rw [x_mul_x hij]; exact Ideal.zero_mem _
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Ideal.add_mem _ hy hz
  | smul r y _ hy =>
    rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r hy

theorem x_mul_pow_mem (i : ℕ) :
    ∀ n, ∀ b ∈ m.{u} ^ n, x i * b ∈ Ideal.span {x i ^ (n + 1)} := by
  intro n
  induction n with
  | zero =>
    intro b _
    rw [zero_add, pow_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  | succ n ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro c hc d hd
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (ih c hc)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (x_mul_mem i d hd)
      rw [← mul_assoc, ← hs, Ideal.mem_span_singleton']
      refine ⟨s * t, ?_⟩
      calc s * t * x i ^ (n + 1 + 1) = s * x i ^ n * (t * x i ^ 2) := by ring
        _ = s * x i ^ n * (x i * d) := by rw [ht]
        _ = s * x i ^ (n + 1) * d := by ring
    · intro y z hy hz; rw [mul_add]; exact Ideal.add_mem _ hy hz

theorem exists_mul_pow_eq_zero : ∀ a ∈ m.{u}, ∃ n, ∀ b ∈ m.{u} ^ n, a * b = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨N i, fun b hb => ?_⟩
    have hle : m.{u} ^ N i ≤ m ^ (i * (i + 1)) := Ideal.pow_le_pow_right (by simp [N])
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (x_mul_pow_mem i _ b (hle hb))
    rw [← hs, show i * (i + 1) + 1 = N i from rfl, x_pow_N, mul_zero]
  | zero => exact ⟨0, fun b _ => zero_mul b⟩
  | add y z _ _ hy hz =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨n', hn'⟩ := hz
    refine ⟨max n n', fun b hb => ?_⟩
    rw [add_mul, hn b (Ideal.pow_le_pow_right (le_max_left _ _) hb),
      hn' b (Ideal.pow_le_pow_right (le_max_right _ _) hb), add_zero]
  | smul r y _ hy =>
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, fun b hb => by rw [smul_eq_mul, mul_assoc, hn b hb, mul_zero]⟩

theorem isNilpotent_of_mem {a : R.{u}} (ha : a ∈ m) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := exists_mul_pow_eq_zero a ha
  exact ⟨n + 1, by rw [pow_succ']; exact hn _ (Ideal.pow_mem_pow ha n)⟩

/-- Evaluation at `0`. -/
noncomputable def ε : R.{u} →+* ℚ :=
  Ideal.Quotient.lift rel (MvPolynomial.eval fun _ => 0) fun a ha => by
    have hle : rel.{u} ≤ RingHom.ker (MvPolynomial.eval fun _ : ULift.{u} ℕ => (0 : ℚ)) := by
      rw [rel, Ideal.span_le]
      rintro p (⟨i, j, _, rfl⟩ | ⟨i, rfl⟩) <;> simp [N]
    exact hle ha

theorem ε_x (i : ℕ) : ε.{u} (x i) = 0 := by simp [ε, x]

theorem m_le_ker : m.{u} ≤ RingHom.ker ε := by
  rw [m, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact ε_x i

theorem mk_C (a : ℚ) : (Ideal.Quotient.mk rel.{u} (C a) : R.{u}) = algebraMap ℚ R a := by
  rw [← MvPolynomial.algebraMap_eq]; rfl

theorem ε_algebraMap (c : ℚ) : ε.{u} (algebraMap ℚ R c) = c := by
  rw [← mk_C]; simp [ε]

theorem exists_const (r : R.{u}) : ∃ c : ℚ, r - algebraMap ℚ R c ∈ m := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, by rw [mk_C, sub_self]; exact Ideal.zero_mem _⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    refine ⟨c + d, ?_⟩
    rw [map_add, map_add]
    convert Ideal.add_mem _ hc hd using 1
    ring
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, map_mul]
    exact Ideal.mul_mem_left _ _ (x_mem_m i.down)

theorem ker_eq_m : RingHom.ker ε.{u} = m := by
  refine le_antisymm (fun r hr => ?_) m_le_ker
  obtain ⟨c, hc⟩ := exists_const r
  have h1 := m_le_ker hc
  rw [RingHom.mem_ker, map_sub, RingHom.mem_ker.mp hr, zero_sub, neg_eq_zero] at h1
  have hc0 : c = 0 := by rwa [ε_algebraMap] at h1
  rwa [hc0, map_zero, sub_zero] at hc

theorem ε_surjective : Function.Surjective ε.{u} := fun c =>
  ⟨algebraMap ℚ R c, ε_algebraMap c⟩

instance m_isMaximal : m.{u}.IsMaximal := ker_eq_m ▸ RingHom.ker_isMaximal_of_surjective _ ε_surjective

theorem jacobson_eq : Ring.jacobson R.{u} = m := by
  refine le_antisymm (Ring.jacobson_le_of_isMaximal m) fun a ha => ?_
  rw [Ring.mem_jacobson_iff]
  intro y
  have : IsNilpotent (a * y) := (Commute.all a y).isNilpotent_mul_right (isNilpotent_of_mem ha)
  simpa [add_comm] using this.isUnit_one_add

theorem prod_mem_pow (f : ℕ → R.{u}) (hf : ∀ i, f i ∈ m) (n : ℕ) :
    ∏ i : Fin n, f (i + 1) ∈ m ^ n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Submodule.pow_zero, Ideal.one_eq_top,
      Submodule.mem_top]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, pow_succ m n]
    refine Ideal.mul_mem_mul ?_ (hf _)
    convert ih using 2 with i
    simp

/-- **`R` is (left) perfect.** -/
theorem P_82_left_R : P_82.left R.{u} := by
  refine ⟨?_, fun f hf => ?_⟩
  · change IsArtinianRing (R ⧸ Ring.jacobson R)
    rw [jacobson_eq]
    let := Ideal.Quotient.field m.{u}
    infer_instance
  · rw [jacobson_eq] at hf
    obtain ⟨n, hn⟩ := exists_mul_pow_eq_zero (f 0) (hf 0)
    refine ⟨n, ?_⟩
    rw [List.prod_ofFn, Fin.prod_univ_succ]
    convert hn _ (prod_mem_pow f hf n) using 2
    · simp
    · exact Finset.prod_congr rfl fun i _ => by simp

/-! ### The completion -/

/-- Partial sums `sₙ = ∑_{i<n} xᵢ^{i+1}`. -/
noncomputable def s (n : ℕ) : R.{u} := ∑ i ∈ Finset.range n, x i ^ (i + 1)

theorem x_pow_mem (i n : ℕ) (h : n ≤ i + 1) : x.{u} i ^ (i + 1) ∈ m ^ n :=
  Ideal.pow_le_pow_right h (Ideal.pow_mem_pow (x_mem_m i) _)

/-- The Cauchy sequence of partial sums. -/
noncomputable def sSeq : AdicCompletion.AdicCauchySequence m.{u} R.{u} :=
  AdicCompletion.AdicCauchySequence.mk m R s fun n => by
    rw [SModEq.sub_mem, s, s, Finset.sum_range_succ, sub_add_cancel_left, neg_mem_iff]
    simpa using x_pow_mem n n (Nat.le_succ n)

/-- The limit `z = ∑ᵢ xᵢ^{i+1}`. -/
noncomputable def z : AdicCompletion m.{u} R.{u} := AdicCompletion.mkₐ m sSeq

theorem z_mem_jacobson : z.{u} ∈ Ring.jacobson (AdicCompletion m.{u} R.{u}) := by
  refine AdicCompletionEngines.ker_le_jacobson m ?_
  change AdicCompletion.evalOneₐ m z = 0
  rw [AdicCompletionEngines.evalOneₐ_eq_mk m z (s 1) rfl, Ideal.Quotient.eq_zero_iff_mem]
  simpa [s] using x_mem_m.{u} 0

/-- The detector `R → ℚ[t]/(t^M)`, `x_k ↦ t`, other `xᵢ ↦ 0`. -/
noncomputable def ψ (k : ℕ) :
    R.{u} →+* Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ N k} :=
  Ideal.Quotient.lift rel
    ((MvPolynomial.aeval fun i : ULift.{u} ℕ =>
      if i.down = k then Ideal.Quotient.mk _ Polynomial.X else 0).toRingHom) fun a ha => by
    refine (show rel.{u} ≤ RingHom.ker _ from ?_) ha
    rw [rel, Ideal.span_le]
    rintro p (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_mul, MvPolynomial.aeval_X]
      split_ifs <;> simp_all
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_pow, MvPolynomial.aeval_X]
      split_ifs with h
      · subst h
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      · exact zero_pow (Nat.succ_ne_zero _)

theorem ψ_x (k i : ℕ) :
    ψ.{u} k (x i) = if i = k then Ideal.Quotient.mk _ Polynomial.X else 0 := by
  simp [ψ, x]

theorem ψ_pow_m (k : ℕ) : ∀ a ∈ m.{u} ^ N k, ψ k a = 0 := by
  have h1 : Ideal.map (ψ.{u} k) m ≤ Ideal.span {Ideal.Quotient.mk _ Polynomial.X} := by
    rw [m, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [ψ_x]
    split_ifs
    · exact Ideal.mem_span_singleton_self _
    · exact Ideal.zero_mem _
  intro a ha
  have h2 : ψ k a ∈ Ideal.map (ψ.{u} k) (m ^ N k) := Ideal.mem_map_of_mem _ ha
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 (N k) h2
  rw [Ideal.span_singleton_pow, ← map_pow, Ideal.mem_span_singleton] at h3
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_dvd_iff] at h3
  exact h3

theorem ψ_s (k : ℕ) : ψ.{u} k (s (N k)) = Ideal.Quotient.mk _ (Polynomial.X ^ (k + 1)) := by
  rw [s, map_sum, Finset.sum_eq_single k]
  · simp only [map_pow, ψ_x, ↓reduceIte]
  · intro i _ hik; simp [ψ_x, hik]
  · intro hk; exact absurd (Finset.mem_range.mpr (by simp [N]; nlinarith)) hk

theorem z_pow_ne_zero (k : ℕ) : z.{u} ^ k ≠ 0 := by
  intro h
  have h1 := congrArg (AdicCompletion.evalₐ m (N k)) h
  rw [map_pow, z, AdicCompletion.evalₐ_mkₐ, map_zero, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 := ψ_pow_m k _ h1
  rw [map_pow, show sSeq.{u}.val (N k) = s (N k) from rfl, ψ_s, ← map_pow, ← pow_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
  have := h2 ((k + 1) * k) (by simp [N]; nlinarith)
  simp at this

/-- **The completion is not perfect.** -/
theorem not_P_82_left_completion : ¬ P_82.left (AdicCompletion m.{u} R.{u}) := by
  rintro ⟨_, ht⟩
  obtain ⟨n, hn⟩ := ht (fun _ => z) fun _ => z_mem_jacobson
  rw [List.prod_ofFn, Fin.prod_const] at hn
  exact z_pow_ne_zero (n + 1) hn

theorem m_ne_top : m.{u} ≠ ⊤ := m_isMaximal.ne_top

end R_100198

end DartLean
