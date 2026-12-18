module

public import DartLean.Slop.FPF.NISemilocalFPF.Sequence
public import DartLean.Slop.FPF.NISemilocalFPF.Singular
public import DartLean.Slop.Annihilators.Annihilator
public import TauCeti.LinearAlgebra.Submodule.DirectedUnion
public import DartLean.Slop.FPF.SqFreeIdealBasics

@[expose] public section

/-! # The growth graph and its forbidden multiplier

From the growth sequence of `Sequence.lean`, define the left ideals `ℓ(Cᵢ)`, their union `V`,
the left-linear map `F : V → R` given by `F(x) = x Tᵢ` on `ℓ(Cᵢ)`, and prove the forbidden
multiplier statement: no nilpotent `B` satisfies `x B = F(x) a` on `V`.

No published source is known; the proof is this project's own.
-/

namespace DartLean.NISemilocalFPF

universe u

variable {R : Type u} [Ring R]

abbrev lann (c : R) : Submodule R R := leftAnnihilator {c}

theorem mem_lann {c x : R} : x ∈ lann c ↔ x * c = 0 :=
  mem_leftAnnihilator_singleton

/-- Near-zero exponent `eᵢ` of `yᵢ`. -/
noncomputable def seqE (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (seqY_nil h33 hP s0 i)

theorem seqE_spec (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) :
    (seqY h33 hP s0 i) ^ seqE h33 hP s0 i = 0 := by
  classical
  unfold seqE
  exact Nat.find_spec (seqY_nil h33 hP s0 i)

theorem seqE_min (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) {k : ℕ} (hk : k < seqE h33 hP s0 i) :
    (seqY h33 hP s0 i) ^ k ≠ 0 := by
  classical
  unfold seqE at hk
  exact Nat.find_min (seqY_nil h33 hP s0 i) hk

theorem seqY_pow_ne_zero_of_le (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) {k : ℕ} (hk : k ≤ seqN h33 hP s0 i) :
    (seqY h33 hP s0 i) ^ k ≠ 0 := by
  intro hzero
  have hmem : (seqY h33 hP s0 i) ^ seqN h33 hP s0 i ∈ P := by
    have hEq : seqN h33 hP s0 i = k + (seqN h33 hP s0 i - k) := by omega
    rw [hEq, pow_add, hzero, zero_mul]
    exact P.zero_mem
  exact seq_last h33 hP s0 i hmem

theorem seqN_lt_seqE (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) :
    seqN h33 hP s0 i < seqE h33 hP s0 i := by
  by_contra h
  push Not at h
  have hzero : (seqY h33 hP s0 i) ^ seqE h33 hP s0 i = 0 :=
    seqE_spec h33 hP s0 i
  have hpow : (seqY h33 hP s0 i) ^ seqN h33 hP s0 i = 0 := by
    have hEq : seqN h33 hP s0 i = seqE h33 hP s0 i +
        (seqN h33 hP s0 i - seqE h33 hP s0 i) := by omega
    rw [hEq, pow_add, hzero, zero_mul]
  exact seqY_pow_ne_zero_of_le h33 hP s0 i le_rfl hpow

/-- The denominator `Dᵢ = yᵢ^(eᵢ - nᵢ)`. -/
noncomputable abbrev seqD (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) : R :=
  (seqY h33 hP s0 i) ^ (seqE h33 hP s0 i - seqN h33 hP s0 i)

theorem seqT_mul_seqC (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) :
    a * seqC h33 hP s0 i = (seqY h33 hP s0 i) ^ seqN h33 hP s0 i := by
  have hn_eq : seqN h33 hP s0 i - 1 + 1 = seqN h33 hP s0 i :=
    Nat.sub_add_cancel (seqN_pos h33 hP s0 i)
  change a * (seqT h33 hP s0 i * (seqY h33 hP s0 i) ^ (seqN h33 hP s0 i - 1)) =
    (seqY h33 hP s0 i) ^ seqN h33 hP s0 i
  rw [← mul_assoc]
  change seqY h33 hP s0 i * (seqY h33 hP s0 i) ^ (seqN h33 hP s0 i - 1) =
    (seqY h33 hP s0 i) ^ seqN h33 hP s0 i
  rw [← pow_succ', hn_eq]

/-- The left ideals `Vᵢ = ℓ(Cᵢ)`. -/
noncomputable abbrev seqV (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) : Submodule R R :=
  lann (seqC h33 hP s0 i)

theorem seqV_succ_le (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) :
    seqV h33 hP s0 i ≤ seqV h33 hP s0 (i + 1) := by
  intro x hx
  obtain ⟨s, hs⟩ := seqC_succ_mul h33 hP s0 i
  rw [mem_lann] at hx ⊢
  rw [hs, ← mul_assoc, hx, zero_mul]

theorem seqV_mono (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) {i j : ℕ} (hij : i ≤ j) :
    seqV h33 hP s0 i ≤ seqV h33 hP s0 j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ih.trans (seqV_succ_le h33 hP s0 j)

theorem seqV_directed (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) : Directed (· ≤ ·) (seqV h33 hP s0) :=
  fun i j => ⟨max i j, seqV_mono h33 hP s0 (le_max_left i j),
    seqV_mono h33 hP s0 (le_max_right i j)⟩

noncomputable abbrev graphV (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) : Submodule R R :=
  ⨆ i, seqV h33 hP s0 i

theorem mem_graphV_iff (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) {x : R} :
    x ∈ graphV h33 hP s0 ↔ ∃ i, x ∈ seqV h33 hP s0 i :=
  Submodule.mem_iSup_of_directed _ (seqV_directed h33 hP s0)

theorem mul_seqT_eq_of_mem_seqV (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) {x : R} {i : ℕ} (hx : x ∈ seqV h33 hP s0 i) :
    ∀ {j : ℕ}, i ≤ j → x * seqT h33 hP s0 j = x * seqT h33 hP s0 i := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hj : x * seqC h33 hP s0 j = 0 := mem_lann.mp (seqV_mono h33 hP s0 hij hx)
    rw [seqT_succ, mul_add, ← mul_assoc _ (seqC h33 hP s0 j), hj, zero_mul, add_zero, ih]

/-- The graph map `F(x) = x Tᵢ` on `V = ⋃ ℓ(Cᵢ)`. -/
noncomputable def graphF (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) : graphV h33 hP s0 →ₗ[R] R :=
  Submodule.iSupLift (seqV h33 hP s0) (seqV_directed h33 hP s0)
    (fun i => (LinearMap.mulRight R (seqT h33 hP s0 i)).comp (seqV h33 hP s0 i).subtype)
    (fun i j h => by
      ext x
      change (x : R) * seqT h33 hP s0 i = (x : R) * seqT h33 hP s0 j
      rcases le_total i j with hij | hji
      · exact (mul_seqT_eq_of_mem_seqV h33 hP s0 x.property hij).symm
      · exact mul_seqT_eq_of_mem_seqV h33 hP s0 (h x.property) hji)
    _ le_rfl

theorem graphF_eq (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (x : graphV h33 hP s0) {i : ℕ}
    (hxi : (x : R) ∈ seqV h33 hP s0 i) :
    graphF h33 hP s0 x = (x : R) * seqT h33 hP s0 i :=
  Submodule.iSupLift_of_mem x hxi

/-- `F` kills the left annihilator of the initial `T₀`. -/
theorem graphF_eq_zero_of_mul_T0 (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (x : graphV h33 hP s0)
    (hx : (x : R) * s0.T = 0) : graphF h33 hP s0 x = 0 := by
  have hxV0 : (x : R) ∈ seqV h33 hP s0 0 := by
    rw [mem_lann]
    change (x : R) * (s0.T * (seqY h33 hP s0 0) ^ (seqN h33 hP s0 0 - 1)) = 0
    rw [← mul_assoc, hx, zero_mul]
  rw [graphF_eq h33 hP s0 x hxV0]
  change (x : R) * s0.T = 0
  exact hx

/-- The denominator rows lie in `Vᵢ`. -/
theorem seqD_row_mem_seqV (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i m : ℕ) :
    seqD h33 hP s0 i * (seqY h33 hP s0 i) ^ m * a ∈ seqV h33 hP s0 i := by
  rw [mem_lann, mul_assoc _ a, seqT_mul_seqC, ← pow_add, ← pow_add]
  have hlt := seqN_lt_seqE h33 hP s0 i
  rw [show seqE h33 hP s0 i - seqN h33 hP s0 i + m + seqN h33 hP s0 i =
    seqE h33 hP s0 i + m by omega, pow_add, seqE_spec, zero_mul]

theorem seqD_row_mem_graphV (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i m : ℕ) :
    seqD h33 hP s0 i * (seqY h33 hP s0 i) ^ m * a ∈ graphV h33 hP s0 :=
  (mem_graphV_iff h33 hP s0).mpr
    ⟨i, seqD_row_mem_seqV h33 hP s0 i m⟩

theorem graphF_row (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i m : ℕ) :
    graphF h33 hP s0 ⟨seqD h33 hP s0 i * (seqY h33 hP s0 i) ^ m * a,
        seqD_row_mem_graphV h33 hP s0 i m⟩ =
      seqD h33 hP s0 i * (seqY h33 hP s0 i) ^ (m + 1) := by
  rw [graphF_eq h33 hP s0 _ (seqD_row_mem_seqV h33 hP s0 i m)]
  rw [mul_assoc _ a, show a * seqT h33 hP s0 i = seqY h33 hP s0 i from rfl,
    mul_assoc, ← pow_succ]

/-- **Forbidden multiplier.** No nilpotent `B` satisfies `x B = F(x) a` on `V`. -/
theorem forbidden_multiplier (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) {B : R} (hBnil : IsNilpotent B)
    (hB : ∀ x : graphV h33 hP s0, (x : R) * B = graphF h33 hP s0 x * a) : False := by
  obtain ⟨M, hM⟩ := hBnil
  let i := M + 2
  let y := seqY h33 hP s0 i
  let n := seqN h33 hP s0 i
  let e := seqE h33 hP s0 i
  let D := seqD h33 hP s0 i
  have hn : n = seqN h33 hP s0 0 + i := seqN_eq h33 hP s0 i
  have he : n < e := seqN_lt_seqE h33 hP s0 i
  have hiter (m : ℕ) : D * a * B ^ m = D * y ^ m * a := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hB ⟨_, seqD_row_mem_graphV h33 hP s0 i m⟩
      rw [graphF_row] at hm
      rw [pow_succ B, ← mul_assoc, ih]
      exact hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show M ≤ n - 2 by dsimp [i] at hn; omega)
  have hz : D * y ^ (n - 2) * a = 0 := by
    rw [← hiter, hk, pow_add, hM, zero_mul, mul_zero]
  have hz' := congrArg (· * seqT h33 hP s0 i) hz
  change D * y ^ (n - 2) * a * seqT h33 hP s0 i = 0 * seqT h33 hP s0 i at hz'
  rw [zero_mul, mul_assoc _ a, show a * seqT h33 hP s0 i = y from rfl] at hz'
  change y ^ (e - n) * y ^ (n - 2) * y = 0 at hz'
  rw [← pow_add, ← pow_succ, show e - n + (n - 2) + 1 = e - 1 by dsimp [i] at hn; omega] at hz'
  exact seqE_min h33 hP s0 i (show e - 1 < e by omega) hz'

/-- The growth graph has singular first coefficients in every trace relation,
and no nilpotent multiplier realizes the graph multiplied on the right by `a`. -/
theorem exists_growth_graph (h33 : P_33 R) (h79 : P_79.left R)
    {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {a t : R} (ht : IsNilpotent t)
    (hat : a * t ∉ P) :
    ∃ (V : Submodule R R) (F : V →ₗ[R] R),
      (∀ {r u v : R}, (∀ x : V, (x : R) * u = F x * r * v) → u ∈ singularIdeal R) ∧
      (∀ {B : R}, IsNilpotent B → (∀ x : V, (x : R) * B = F x * a) → False) := by
  classical
  have hex : ∃ n : ℕ, (a * t) ^ n ∈ P := by
    obtain ⟨n, hn⟩ := h33.2.1 t a ht
    exact ⟨n, hn ▸ P.zero_mem⟩
  have hfind : 1 < Nat.find hex := by
    by_contra h
    have hcases : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    rcases hcases with he | he
    · exact hP.1 ((TwoSidedIdeal.one_mem_iff P).mp (by simpa [he] using Nat.find_spec hex))
    · exact hat (by simpa [he] using Nat.find_spec hex)
  let s : Stage a P :=
    ⟨t, ht, Nat.find hex - 1, by omega, Nat.find_min hex (by omega),
      by simpa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] using Nat.find_spec hex⟩
  let F := graphF h33 hP s
  refine ⟨_, F, ?_, fun hB => forbidden_multiplier h33 hP s hB⟩
  intro r u v hu
  apply mem_singularIdeal.mpr
  refine IsEssential.mono ?_ (mem_singularIdeal.mp (nilpotent_mem_singularIdeal h33 h79 ht))
  intro y hy
  rw [mem_leftAnnihilator_singleton] at hy ⊢
  have hyV : y ∈ seqV h33 hP s 0 := by
    rw [mem_lann]
    change y * (t * (a * t) ^ (s.n - 1)) = 0
    rw [← mul_assoc, hy, zero_mul]
  let yV : graphV h33 hP s := ⟨y, (mem_graphV_iff h33 hP s).mpr ⟨0, hyV⟩⟩
  have hFy : F yV = 0 := graphF_eq_zero_of_mul_T0 h33 hP s yV hy
  simpa [hFy] using hu yV

end DartLean.NISemilocalFPF
