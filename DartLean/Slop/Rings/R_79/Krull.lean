module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import DartLean.Slop.Rings.R_79.Def
public import DartLean.Slop.RingProperties.P_34.Def

@[expose] public section

/-! # `RING_000079` has infinite classical Krull dimension

`S = ℤ⟨A, B⟩/(AB - I₂, BA - I₃)`.  For a commutative ring `D` and a sequence `d : ℕ → D` with
`d 0 = 1`, let `S` act on `W = D^{(ℕ)}` (basis `v_m`) by

  `A = [[1 + N, 0, 0], [0, ι₁, ι₂]]`,   `B = [[1 - N, 0], [0, π₁], [0, π₂]]`,

where `ι₁ v_m = v_{2m}`, `ι₂ v_m = v_{2m+1}` and `π₁, π₂` are their left inverses (so
`ι₁π₁ + ι₂π₂ = 1`), and `N v_m = c_m v_0` with `c_{2^i} = d i` and `c_m = 0` otherwise
(`N² = 0`, as `c_0 = 0`).  Then:

* `N ι₂ = E₀₀` (the matrix unit `v_m ↦ [m = 0] v_0`) and `N ι₁ⁱ ι₂ = d i · E₀₀`
  (since `2ⁱ(2m+1)` is a power of `2` only for `m = 0`);
* hence every matrix unit `E_{ij}` is in the image (`E_{2k,0} = ι₁ E_{k0}`, `E_{0,2k} = E_{0k} π₁`,
  …), so if `D` is a domain the image is a prime ring and the kernel `P_d` is a prime ideal;
* a ring map `f : D → D'` with `f ∘ d = d'` intertwines the two actions, so `P_d ⊆ P_{d'}`.

With `D = ℤ[X₀, X₁, …]` and `d_k = (1, 0, …, 0, X_k, X_{k+1}, …)` (`k` zeros) the kernels
`P_{d_0} ⊊ P_{d_1} ⊊ ⋯` form an infinite strictly increasing chain of primes: the element
`(a₁₁ - 1) a₂₂ᵏ a₂₃` acts as `d_j (k) · E₀₀`, which is `0` exactly from `j = k + 1` on.

The point of the construction is that the `(1,1)`-entry `1 + N` of `A` may be *any* unit; the rest
of `A`, `B` is the standard `V ≅ V²` splitting. -/

namespace DartLean

namespace R_79.Krull

open Finsupp

variable {D : Type} [CommRing D]

/-- `D^{(ℕ)}`. -/
abbrev W (D : Type) [CommRing D] : Type := ℕ →₀ D

/-- The endomorphism with prescribed images of the basis vectors. -/
noncomputable def op (v : ℕ → W D) : Module.End D (W D) := Finsupp.linearCombination D v

theorem op_single (v : ℕ → W D) (m : ℕ) (a : D) : op v (single m a) = a • v m :=
  Finsupp.linearCombination_single _ _ _

theorem ext_single {L L' : Module.End D (W D)} (h : ∀ m, L (single m 1) = L' (single m 1)) :
    L = L' :=
  Finsupp.lhom_ext' fun m => LinearMap.ext_ring (h m)

/-- `ι₁ v_m = v_{2m}`. -/
noncomputable def i1 : Module.End D (W D) := op fun m => single (2 * m) 1
/-- `ι₂ v_m = v_{2m+1}`. -/
noncomputable def i2 : Module.End D (W D) := op fun m => single (2 * m + 1) 1
/-- `π₁ v_{2m} = v_m`, `π₁ v_{2m+1} = 0`. -/
noncomputable def p1 : Module.End D (W D) := op fun m => if m % 2 = 0 then single (m / 2) 1 else 0
/-- `π₂ v_{2m+1} = v_m`, `π₂ v_{2m} = 0`. -/
noncomputable def p2 : Module.End D (W D) := op fun m => if m % 2 = 1 then single (m / 2) 1 else 0

theorem i1_single (m : ℕ) : i1 (single m (1 : D)) = single (2 * m) 1 := by
  rw [i1, op_single, one_smul]
theorem i2_single (m : ℕ) : i2 (single m (1 : D)) = single (2 * m + 1) 1 := by
  rw [i2, op_single, one_smul]
theorem p1_single (m : ℕ) :
    p1 (single m (1 : D)) = if m % 2 = 0 then single (m / 2) 1 else 0 := by
  rw [p1, op_single, one_smul]
theorem p2_single (m : ℕ) :
    p2 (single m (1 : D)) = if m % 2 = 1 then single (m / 2) 1 else 0 := by
  rw [p2, op_single, one_smul]

theorem p1_mul_i1 : (p1 : Module.End D (W D)) * i1 = 1 := ext_single fun m => by
  rw [mul_apply_eq_comp, i1_single, p1_single, ite_eq_left (by omega),
    show 2 * m / 2 = m by omega, one_apply_eq_self]
theorem p2_mul_i2 : (p2 : Module.End D (W D)) * i2 = 1 := ext_single fun m => by
  rw [mul_apply_eq_comp, i2_single, p2_single, ite_eq_left (by omega),
    show (2 * m + 1) / 2 = m by omega, one_apply_eq_self]
theorem p1_mul_i2 : (p1 : Module.End D (W D)) * i2 = 0 := ext_single fun m => by
  rw [mul_apply_eq_comp, i2_single, p1_single, ite_eq_right (by omega), LinearMap.zero_apply]
theorem p2_mul_i1 : (p2 : Module.End D (W D)) * i1 = 0 := ext_single fun m => by
  rw [mul_apply_eq_comp, i1_single, p2_single, ite_eq_right (by omega), LinearMap.zero_apply]
theorem i1p1_add_i2p2 : (i1 : Module.End D (W D)) * p1 + i2 * p2 = 1 := ext_single fun m => by
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, p1_single, p2_single,
    one_apply_eq_self]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), map_zero, add_zero, i1_single,
      show 2 * (m / 2) = m by omega]
  · rw [ite_eq_right (by omega), ite_eq_left h, map_zero, zero_add, i2_single,
      show 2 * (m / 2) + 1 = m by omega]

/-! ### The nilpotent `N` -/

open Classical in
/-- `c_m = d i` if `m = 2^i`, and `0` otherwise. -/
noncomputable def coef (d : ℕ → D) (m : ℕ) : D :=
  if ∃ i, 2 ^ i = m then d (Nat.log 2 m) else 0

theorem pow_mul_odd_eq_pow {i j m : ℕ} (h : 2 ^ i * (2 * m + 1) = 2 ^ j) : m = 0 ∧ i = j := by
  have hdvd : 2 * m + 1 ∣ 2 ^ j := ⟨2 ^ i, by rw [← h, mul_comm]⟩
  have hcop : Nat.Coprime (2 * m + 1) (2 ^ j) :=
    Nat.Coprime.pow_right _ (by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega)
  have h1 : 2 * m + 1 = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
  have hm : m = 0 := by omega
  refine ⟨hm, ?_⟩
  have h' : 2 ^ i = 2 ^ j := by simpa [hm] using h
  exact Nat.pow_right_injective le_rfl h'

theorem coef_pow_mul (d : ℕ → D) (i m : ℕ) :
    coef d (2 ^ i * (2 * m + 1)) = if m = 0 then d i else 0 := by
  unfold coef
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left (show ∃ k, 2 ^ k = 2 ^ i * (2 * 0 + 1) from ⟨i, by ring⟩), ite_eq_left rfl,
      show 2 ^ i * (2 * 0 + 1) = 2 ^ i by ring, Nat.log_pow (by norm_num)]
  · rw [ite_eq_right hm, ite_eq_right]
    rintro ⟨j, hj⟩
    exact hm (pow_mul_odd_eq_pow hj.symm).1

theorem coef_zero (d : ℕ → D) : coef d 0 = 0 := by
  unfold coef
  rw [ite_eq_right]
  rintro ⟨j, hj⟩
  exact pow_ne_zero j two_ne_zero hj

/-- `N v_m = c_m v_0`. -/
noncomputable def N (d : ℕ → D) : Module.End D (W D) := op fun m => coef d m • single 0 1

theorem N_single (d : ℕ → D) (m : ℕ) : N d (single m 1) = coef d m • single 0 1 := by
  rw [N, op_single, one_smul]

theorem N_mul_N (d : ℕ → D) : N d * N d = 0 := ext_single fun m => by
  rw [mul_apply_eq_comp, N_single, map_smul, N_single, coef_zero, zero_smul, smul_zero,
    LinearMap.zero_apply]

/-! ### The representation -/

/-- The matrix `A`. -/
noncomputable def Amat (d : ℕ → D) : Matrix (Fin 2) (Fin 3) (Module.End D (W D)) :=
  !![1 + N d, 0, 0; 0, i1, i2]

/-- The matrix `B`. -/
noncomputable def Bmat (d : ℕ → D) : Matrix (Fin 3) (Fin 2) (Module.End D (W D)) :=
  !![1 - N d, 0; 0, p1; 0, p2]

theorem one_add_mul_one_sub (d : ℕ → D) : (1 + N d) * (1 - N d) = 1 := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun L : Module.End D (W D) => L x) (N_mul_N d)
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at h
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    map_sub, h]
  abel

theorem one_sub_mul_one_add (d : ℕ → D) : (1 - N d) * (1 + N d) = 1 := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun L : Module.End D (W D) => L x) (N_mul_N d)
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at h
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    map_add, h]
  abel

theorem Amat_mul_Bmat (d : ℕ → D) : Amat d * Bmat d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_three, i1p1_add_i2p2, one_add_mul_one_sub]

theorem Bmat_mul_Amat (d : ℕ → D) : Bmat d * Amat d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two, p1_mul_i1, p1_mul_i2, p2_mul_i1,
      p2_mul_i2, one_sub_mul_one_add]

/-- The images of the generators. -/
noncomputable def gen (d : ℕ → D) : Gen_79 → Module.End D (W D)
  | .inl (i, j) => Amat d i j
  | .inr (k, l) => Bmat d k l

/-- The free-algebra map. -/
noncomputable def φ0 (d : ℕ → D) : F_79 →ₐ[ℤ] Module.End D (W D) := FreeAlgebra.lift ℤ (gen d)

theorem map_A_free (d : ℕ → D) : A_free.map (φ0 d : F_79 →+* Module.End D (W D)) = Amat d := by
  ext i j
  simp [A_free, φ0, gen, Matrix.map_apply]

theorem map_B_free (d : ℕ → D) : B_free.map (φ0 d : F_79 →+* Module.End D (W D)) = Bmat d := by
  ext i j
  simp [B_free, φ0, gen, Matrix.map_apply]

theorem rel_map (d : ℕ → D) : ∀ ⦃x y : F_79⦄, Rel_79 x y →
    (φ0 d : F_79 →+* Module.End D (W D)) x = (φ0 d : F_79 →+* Module.End D (W D)) y := by
  rintro _ _ (⟨i, j⟩ | ⟨i, j⟩)
  · have h : ((A_free * B_free).map (φ0 d : F_79 →+* Module.End D (W D))) i j =
        (1 : Matrix (Fin 2) (Fin 2) (Module.End D (W D))) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, Amat_mul_Bmat]
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have h : ((B_free * A_free).map (φ0 d : F_79 →+* Module.End D (W D))) i j =
        (1 : Matrix (Fin 3) (Fin 3) (Module.End D (W D))) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, Bmat_mul_Amat]
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The representation `R_79 → End_D(D^{(ℕ)})`. -/
noncomputable def φ (d : ℕ → D) : R_79 →+* Module.End D (W D) :=
  RingQuot.lift ⟨(φ0 d : F_79 →+* Module.End D (W D)), rel_map d⟩

theorem φ_π (d : ℕ → D) (f : F_79) : φ d (π_79 f) = φ0 d f :=
  RingQuot.lift_mkRingHom_apply _ _ _

theorem φ_A (d : ℕ → D) (i : Fin 2) (j : Fin 3) : φ d (A_79 i j) = Amat d i j := by
  change φ d (π_79 (A_free i j)) = _
  rw [φ_π, ← map_A_free d]; rfl

theorem φ_B (d : ℕ → D) (k : Fin 3) (l : Fin 2) : φ d (B_79 k l) = Bmat d k l := by
  change φ d (π_79 (B_free k l)) = _
  rw [φ_π, ← map_B_free d]; rfl

/-! ### Matrix units in the image -/

/-- The matrix unit `E_{ij} : v_m ↦ [m = j] v_i`. -/
noncomputable def Eop (i j : ℕ) : Module.End D (W D) := op fun m => if m = j then single i 1 else 0

theorem Eop_single (i j m : ℕ) :
    Eop i j (single m (1 : D)) = if m = j then single i 1 else 0 := by
  rw [Eop, op_single, one_smul]

theorem Eop_apply (i j : ℕ) (x : W D) : Eop i j x = single i (x j) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.add_apply, single_add]
  | single m a =>
    rw [← smul_single_one, map_smul, Eop_single, smul_ite, smul_single_one, smul_zero,
      Finsupp.smul_apply, single_apply, smul_eq_mul]
    by_cases h : m = j
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, single_zero]

/-- The image of `R_79`. -/
def InIm (d : ℕ → D) (L : Module.End D (W D)) : Prop := ∃ s : R_79, φ d s = L

theorem InIm.mul {d : ℕ → D} {L L' : Module.End D (W D)} (h : InIm d L) (h' : InIm d L') :
    InIm d (L * L') := by
  obtain ⟨s, rfl⟩ := h; obtain ⟨t, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _⟩

theorem inIm_i1 (d : ℕ → D) : InIm d i1 := ⟨A_79 1 1, by rw [φ_A]; rfl⟩
theorem inIm_i2 (d : ℕ → D) : InIm d i2 := ⟨A_79 1 2, by rw [φ_A]; rfl⟩
theorem inIm_p1 (d : ℕ → D) : InIm d p1 := ⟨B_79 1 1, by rw [φ_B]; rfl⟩
theorem inIm_p2 (d : ℕ → D) : InIm d p2 := ⟨B_79 2 1, by rw [φ_B]; rfl⟩
theorem inIm_N (d : ℕ → D) : InIm d (N d) :=
  ⟨A_79 0 0 - 1, by rw [map_sub, φ_A, map_one]; simp only [Amat]; simp; abel⟩

theorem i1_pow_single (i m : ℕ) : (i1 ^ i : Module.End D (W D)) (single m 1) =
    single (2 ^ i * m) 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, i1_single]
    congr 1
    ring

/-- `N ι₁ⁱ ι₂ = d i · E₀₀`. -/
theorem N_i1_pow_i2 (d : ℕ → D) (i : ℕ) : N d * i1 ^ i * i2 = d i • Eop 0 0 :=
  ext_single fun m => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, i2_single, i1_pow_single, N_single,
      coef_pow_mul, LinearMap.smul_apply, Eop_single]
    by_cases hm : m = 0
    · rw [ite_eq_left hm, ite_eq_left hm]
    · rw [ite_eq_right hm, ite_eq_right hm, zero_smul, smul_zero]

theorem inIm_E00 (d : ℕ → D) (hd : d 0 = 1) : InIm d (Eop 0 0) := by
  have h := N_i1_pow_i2 d 0
  rw [hd, one_smul] at h
  rw [← h]
  exact ((inIm_N d).mul ⟨1, by rw [map_one, pow_zero]⟩).mul (inIm_i2 d)

theorem inIm_Ei0 (d : ℕ → D) (hd : d 0 = 1) (i : ℕ) : InIm d (Eop i 0) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact inIm_E00 d hd
      · have : (i1 : Module.End D (W D)) * Eop k 0 = Eop (2 * k) 0 := ext_single fun m => by
          rw [mul_apply_eq_comp, Eop_single, Eop_single]
          split_ifs
          · exact i1_single k
          · exact map_zero _
        rw [← this]
        exact (inIm_i1 d).mul (ih k (by omega))
    · have : (i2 : Module.End D (W D)) * Eop k 0 = Eop (2 * k + 1) 0 := ext_single fun m => by
        rw [mul_apply_eq_comp, Eop_single, Eop_single]
        split_ifs
        · exact i2_single k
        · exact map_zero _
      rw [← this]
      exact (inIm_i2 d).mul (ih k (by omega))

theorem inIm_E0j (d : ℕ → D) (hd : d 0 = 1) (j : ℕ) : InIm d (Eop 0 j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact inIm_E00 d hd
      · have : Eop 0 k * (p1 : Module.End D (W D)) = Eop 0 (2 * k) := ext_single fun m => by
          rw [mul_apply_eq_comp, p1_single, Eop_single]
          rcases Nat.mod_two_eq_zero_or_one m with h | h
          · rw [ite_eq_left h, Eop_single]
            by_cases hmk : m = 2 * k
            · rw [ite_eq_left (by omega), ite_eq_left hmk]
            · rw [ite_eq_right (by omega), ite_eq_right hmk]
          · rw [ite_eq_right (by omega), map_zero, ite_eq_right (by omega)]
        rw [← this]
        exact (ih k (by omega)).mul (inIm_p1 d)
    · have : Eop 0 k * (p2 : Module.End D (W D)) = Eop 0 (2 * k + 1) := ext_single fun m => by
        rw [mul_apply_eq_comp, p2_single, Eop_single]
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · rw [ite_eq_right (by omega), map_zero, ite_eq_right (by omega)]
        · rw [ite_eq_left h, Eop_single]
          by_cases hmk : m = 2 * k + 1
          · rw [ite_eq_left (by omega), ite_eq_left hmk]
          · rw [ite_eq_right (by omega), ite_eq_right hmk]
      rw [← this]
      exact (ih k (by omega)).mul (inIm_p2 d)

theorem inIm_Eij (d : ℕ → D) (hd : d 0 = 1) (i j : ℕ) : InIm d (Eop i j) := by
  have : Eop i 0 * Eop 0 j = (Eop i j : Module.End D (W D)) := ext_single fun m => by
    rw [mul_apply_eq_comp, Eop_single, Eop_single]
    split_ifs
    · rw [Eop_single, ite_eq_left rfl]
    · exact map_zero _
  rw [← this]
  exact (inIm_Ei0 d hd i).mul (inIm_E0j d hd j)

/-! ### The kernel is prime -/

theorem exists_single_ne_zero {L : Module.End D (W D)} (hL : L ≠ 0) :
    ∃ i, L (single i 1) ≠ 0 := by
  by_contra h
  push Not at h
  exact hL (ext_single fun m => by rw [h m, LinearMap.zero_apply])

theorem isPrimeIdeal_ker [IsDomain D] (d : ℕ → D) (hd : d 0 = 1) :
    IsPrimeIdeal (TwoSidedIdeal.ker (φ d)) := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have : (1 : R_79) ∈ TwoSidedIdeal.ker (φ d) := h ▸ TwoSidedIdeal.mem_top (x := (1 : R_79))
    rw [TwoSidedIdeal.mem_ker, map_one] at this
    have h1 := congrArg (fun L : Module.End D (W D) => L (single 0 1)) this
    simp at h1
  · simp only [TwoSidedIdeal.mem_ker] at hab ⊢
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := exists_single_ne_zero hne.1
    obtain ⟨m, hm⟩ := exists_single_ne_zero hne.2
    obtain ⟨j, hj⟩ : ∃ j, (φ d b (single m 1)) j ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finsupp.ext h)
    obtain ⟨r, hr⟩ := inIm_Eij d hd i j
    have h0 := congrArg (fun L : Module.End D (W D) => L (single m 1)) (hab r)
    simp only [map_mul, mul_apply_eq_comp, hr, Eop_apply, LinearMap.zero_apply] at h0
    rw [← smul_single_one, map_smul] at h0
    exact smul_ne_zero hj hi h0

/-! ### Changing the coefficients -/

/-- `L` and `L'` are intertwined by `mapRange f`. -/
def Inter {D' : Type} [CommRing D'] (f : D →+* D') (L : Module.End D (W D))
    (L' : Module.End D' (W D')) : Prop :=
  ∀ x : W D, Finsupp.mapRange f f.map_zero (L x) = L' (Finsupp.mapRange f f.map_zero x)

variable {D' : Type} [CommRing D'] (f : D →+* D')

theorem inter_op (v : ℕ → W D) (v' : ℕ → W D')
    (hv : ∀ m, Finsupp.mapRange f f.map_zero (v m) = v' m) : Inter f (op v) (op v') := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.mapRange_add f.map_add, hx, hy,
      Finsupp.mapRange_add f.map_add, map_add]
  | single m a =>
    rw [op_single, Finsupp.mapRange_single, op_single, ← hv m]
    ext k
    simp

theorem Inter.add {L₁ L₂ : Module.End D (W D)} {L₁' L₂' : Module.End D' (W D')}
    (h₁ : Inter f L₁ L₁') (h₂ : Inter f L₂ L₂') : Inter f (L₁ + L₂) (L₁' + L₂') := fun x => by
  rw [LinearMap.add_apply, Finsupp.mapRange_add f.map_add, h₁, h₂, LinearMap.add_apply]

theorem Inter.mul {L₁ L₂ : Module.End D (W D)} {L₁' L₂' : Module.End D' (W D')}
    (h₁ : Inter f L₁ L₁') (h₂ : Inter f L₂ L₂') : Inter f (L₁ * L₂) (L₁' * L₂') := fun x => by
  rw [mul_apply_eq_comp, h₁, h₂, mul_apply_eq_comp]

theorem inter_intCast (r : ℤ) : Inter f (r : Module.End D (W D)) (r : Module.End D' (W D')) :=
  fun x => by
    ext k
    simp []

theorem inter_one : Inter f (1 : Module.End D (W D)) (1 : Module.End D' (W D')) := by
  simpa using inter_intCast f 1

theorem inter_zero : Inter f (0 : Module.End D (W D)) (0 : Module.End D' (W D')) := by
  simpa using inter_intCast f 0

theorem Inter.neg {L : Module.End D (W D)} {L' : Module.End D' (W D')} (h : Inter f L L') :
    Inter f (-L) (-L') := by
  intro x
  rw [LinearMap.neg_apply, Finsupp.mapRange_neg f.map_neg, h, LinearMap.neg_apply]

theorem Inter.sub {L₁ L₂ : Module.End D (W D)} {L₁' L₂' : Module.End D' (W D')}
    (h₁ : Inter f L₁ L₁') (h₂ : Inter f L₂ L₂') : Inter f (L₁ - L₂) (L₁' - L₂') := fun x => by
  rw [LinearMap.sub_apply, Finsupp.mapRange_sub f.map_sub, h₁, h₂, LinearMap.sub_apply]

theorem inter_gen (d : ℕ → D) (d' : ℕ → D') (hd : ∀ i, f (d i) = d' i) (g : Gen_79) :
    Inter f (gen d g) (gen d' g) := by
  have hN : Inter f (N d) (N d') := inter_op f _ _ fun m => by
    ext k
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, single_apply, smul_eq_mul, map_mul,
      coef]
    split_ifs <;> simp [hd]
  have hi1 : Inter f (i1 : Module.End D (W D)) i1 := inter_op f _ _ fun m => by simp
  have hi2 : Inter f (i2 : Module.End D (W D)) i2 := inter_op f _ _ fun m => by simp
  have hp1 : Inter f (p1 : Module.End D (W D)) p1 := inter_op f _ _ fun m => by
    split_ifs <;> simp
  have hp2 : Inter f (p2 : Module.End D (W D)) p2 := inter_op f _ _ fun m => by
    split_ifs <;> simp
  rcases g with ⟨i, j⟩ | ⟨k, l⟩
  · fin_cases i <;> fin_cases j
    · exact (inter_one f).add f hN
    all_goals first | exact inter_zero f | exact hi1 | exact hi2
  · fin_cases k <;> fin_cases l
    · exact (inter_one f).sub f hN
    all_goals first | exact inter_zero f | exact hp1 | exact hp2

theorem inter_φ (d : ℕ → D) (d' : ℕ → D') (hd : ∀ i, f (d i) = d' i) (s : R_79) :
    Inter f (φ d s) (φ d' s) := by
  obtain ⟨x, rfl⟩ := π_79_surjective s
  rw [φ_π, φ_π]
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    intro x
    ext k
    simp
  | grade1 g =>
    rw [φ0, φ0, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact inter_gen f d d' hd g
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul f hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add f hb

theorem ker_le (d : ℕ → D) (d' : ℕ → D') (hd : ∀ i, f (d i) = d' i) :
    TwoSidedIdeal.ker (φ d) ≤ TwoSidedIdeal.ker (φ d') := fun s hs => by
  rw [TwoSidedIdeal.mem_ker] at hs ⊢
  refine ext_single fun m => ?_
  have h := inter_φ f d d' hd s (single m 1)
  rw [hs, LinearMap.zero_apply, Finsupp.mapRange_single, map_one, Finsupp.mapRange_zero] at h
  rw [← h, LinearMap.zero_apply]

/-- `(a₁₁ - 1) a₂₂ⁱ a₂₃`, acting as `d i · E₀₀`. -/
noncomputable def tElt (i : ℕ) : R_79 := (A_79 0 0 - 1) * A_79 1 1 ^ i * A_79 1 2

theorem φ_tElt (d : ℕ → D) (i : ℕ) : φ d (tElt i) = d i • Eop 0 0 := by
  rw [tElt, map_mul, map_mul, map_pow, map_sub, map_one, φ_A, φ_A, φ_A, ← N_i1_pow_i2]
  have h : (1 + N d - 1 : Module.End D (W D)) = N d := by abel
  simp only [Amat]
  simp [h]

theorem tElt_mem_iff (d : ℕ → D) (i : ℕ) : tElt i ∈ TwoSidedIdeal.ker (φ d) ↔ d i = 0 := by
  rw [TwoSidedIdeal.mem_ker, φ_tElt]
  constructor
  · intro h
    have := congrArg (fun L : Module.End D (W D) => L (single 0 1) 0) h
    simpa [Eop_single] using this
  · intro h; rw [h, zero_smul]

/-! ### The chain -/

/-- `ℤ[X₀, X₁, …]`. -/
abbrev Dp : Type := MvPolynomial ℕ ℤ

/-- `d_k = (1, 0, …, 0, X_k, X_{k+1}, …)` (`k` zeros). -/
noncomputable def dk (k : ℕ) : ℕ → Dp
  | 0 => 1
  | i + 1 => if i < k then 0 else MvPolynomial.X i

/-- `X_i ↦ 0` for `i ≤ k`. -/
noncomputable def kill (k : ℕ) : Dp →+* Dp :=
  MvPolynomial.eval₂Hom (Int.castRingHom Dp) fun i => if i < k + 1 then 0 else MvPolynomial.X i

theorem kill_dk (k i : ℕ) : kill k (dk k i) = dk (k + 1) i := by
  cases i with
  | zero => simp only [dk, map_one]
  | succ i =>
    simp only [dk]
    by_cases h : i < k
    · rw [ite_eq_left h, ite_eq_left (by omega), map_zero]
    · rw [ite_eq_right h, kill, MvPolynomial.eval₂Hom_X']

/-- The prime ideals `P_k = ker φ_{d_k}`. -/
noncomputable def P (k : ℕ) : {Q : TwoSidedIdeal R_79 // IsPrimeIdeal Q} :=
  ⟨TwoSidedIdeal.ker (φ (dk k)), isPrimeIdeal_ker (dk k) rfl⟩

theorem P_strictMono : StrictMono P := strictMono_nat_of_lt_succ fun k => by
  refine lt_of_le_of_ne (ker_le (kill k) (dk k) (dk (k + 1)) (kill_dk k)) fun h => ?_
  have h1 : tElt (k + 1) ∈ TwoSidedIdeal.ker (φ (dk (k + 1))) :=
    (tElt_mem_iff _ _).mpr (by simp [dk])
  have h2 : tElt (k + 1) ∉ TwoSidedIdeal.ker (φ (dk k)) := by
    rw [tElt_mem_iff]
    simp [dk, MvPolynomial.X_ne_zero]
  exact h2 (by
    have := congrArg Subtype.val h
    change TwoSidedIdeal.ker (φ (dk k)) = TwoSidedIdeal.ker (φ (dk (k + 1))) at this
    rwa [this])

end R_79.Krull

end DartLean
