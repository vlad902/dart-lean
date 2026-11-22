module

public import DartLean.Slop.EventuallyToeplitz.SterSElementary
public import DartLean.Slop.Regular.MatrixSemiregular

@[expose] public section

namespace DartLean

namespace SterS

universe u

/-! # Finite blocks inside `M_ℕ(A)`, and regularity of `T + A·1`

A matrix in `M_ℕ(A) = E A` with only finitely many nonzero entries lives in a finite block
`[0, n)²`, and that block is a copy of `Mₙ(A)` inside `E A` — not a unital subring, but a
*corner*: `block n` is additive and multiplicative, and `P = block n 1` is an idempotent that
acts as the identity on its image.

That is exactly what DaRT's reason for `RING_000067 × PROP_000014` asks for:

> Each element can be thought of as coming from `M_n(R_70) × k` for some `n` depending on the
> element (and that ring is clearly VNR)

Combining the corner with the unit `a·1` on the complement gives
`exists_quasiInverse_diag_add_finEntries`: over a von Neumann regular `A`, every
`diag a + N` with `a` invertible and `N` of finite entries has a quasi-inverse of the same
shape `diag a⁻¹ + (finite entries)`.  `Rings/R_67/P_14.lean` is that theorem plus the case
`a = 0`.
-/

variable {A : Type u} [Ring A]

/-! ### Ring-theoretic scaffolding

Three identities used below, isolated as statements about an abstract ring so that they can be
applied to `E A` without `rw`-ing inside its `LinearMap` instances. -/

section RingLemmas

variable {R : Type*} [Ring R]

/-- **The corner patch.**  If `p` is an idempotent with complement `q`, `m` lives in the corner
at `p` and `z` is a quasi-inverse of `p + m` inside that corner, then `q + z` is a quasi-inverse
of `1 + m`. -/
theorem mul_add_quasiInverse {q p m z : R} (hqp : q + p = 1) (hq : q * q = q)
    (hqm : q * m = 0) (hmq : m * q = 0) (hqz : q * z = 0) (hzq : z * q = 0)
    (hz : (p + m) * z * (p + m) = p + m) :
    (1 + m) * (q + z) * (1 + m) = 1 + m := by
  have hqp0 : q * p = 0 := by
    have h : q * (q + p) = q * 1 := by rw [hqp]
    rw [mul_add, hq, mul_one] at h
    simpa using h
  have hpq0 : p * q = 0 := by
    have h : (q + p) * q = 1 * q := by rw [hqp]
    rw [add_mul, hq, one_mul] at h
    simpa using h
  obtain ⟨w, hw⟩ : ∃ w : R, w = p + m := ⟨p + m, rfl⟩
  have h1m : (1 : R) + m = q + w := by rw [hw, ← hqp]; abel
  have hqw : q * w = 0 := by rw [hw, mul_add, hqm, hqp0, add_zero]
  have hwq : w * q = 0 := by rw [hw, add_mul, hmq, hpq0, add_zero]
  have hwzw : w * z * w = w := by rw [hw]; exact hz
  have step1 : (q + w) * (q + z) = q + w * z := by
    rw [add_mul, mul_add, mul_add, hq, hqz, hwq, add_zero, zero_add]
  have step2 : (q + w * z) * (q + w) = q + w := by
    rw [add_mul, mul_add, mul_add, hq, hqw, add_zero, mul_assoc w z q, hzq, mul_zero, zero_add,
      hwzw]
  calc (1 + m) * (q + z) * (1 + m) = (q + w) * (q + z) * (q + w) := by rw [h1m]
    _ = (q + w * z) * (q + w) := by rw [step1]
    _ = q + w := step2
    _ = 1 + m := h1m.symm

/-- Conjugating a quasi-inverse by an invertible element. -/
theorem quasiInverse_conj {d e u v : R} (hed : e * d = 1) (h : u * v * u = u) :
    (d * u) * (v * e) * (d * u) = d * u := by
  calc (d * u) * (v * e) * (d * u) = d * (u * v * (e * d) * u) := by noncomm_ring
    _ = d * (u * v * u) := by rw [hed, mul_one]
    _ = d * u := by rw [h]

/-- The complement of an idempotent is an idempotent. -/
theorem one_sub_mul_one_sub {p : R} (h : p * p = p) : (1 - p) * (1 - p) = 1 - p := by
  calc (1 - p) * (1 - p) = 1 - p - p + p * p := by noncomm_ring
    _ = 1 - p := by rw [h]; abel

/-- The complement of `p` kills everything `p` fixes on the left. -/
theorem one_sub_mul_eq_zero {p m : R} (h : p * m = m) : (1 - p) * m = 0 := by
  calc (1 - p) * m = m - p * m := by noncomm_ring
    _ = 0 := by rw [h]; exact sub_self m

/-- …and on the right. -/
theorem mul_one_sub_eq_zero {p m : R} (h : m * p = m) : m * (1 - p) = 0 := by
  calc m * (1 - p) = m - m * p := by noncomm_ring
    _ = 0 := by rw [h]; exact sub_self m

/-- Factoring out an invertible scalar: `d + n = d (1 + e n)` when `d e = 1`. -/
theorem eq_mul_one_add {d e n : R} (h : d * e = 1) : d + n = d * (1 + e * n) := by
  rw [mul_add, mul_one, ← mul_assoc, h, one_mul]

/-- The shape of the patched quasi-inverse: `(q + z) d = d + (z d - p d)`. -/
theorem add_mul_eq_add_sub {q p : R} (hqp : q + p = 1) (z d : R) :
    (q + z) * d = d + (z * d - p * d) := by
  have hq : q = 1 - p := by rw [← hqp]; noncomm_ring
  rw [hq]
  noncomm_ring

end RingLemmas

/-! ### Matrices are determined by their entries -/

theorem single_eq_op_smul_e (j : ℕ) (c : A) :
    (Finsupp.single j c : W A) = (MulOpposite.op c) • e j := by
  rw [e, Finsupp.smul_single]
  simp

theorem apply_single (f : E A) (j : ℕ) (c : A) (i : ℕ) :
    f (Finsupp.single j c) i = entry f i j * c := by
  rw [single_eq_op_smul_e, map_smul]
  rfl

/-- Two elements of `M_ℕ(A)` with the same entries are equal. -/
theorem ext_entry {f g : E A} (h : ∀ i j, entry f i j = entry g i j) : f = g :=
  ext_of_single fun j c => Finsupp.ext fun i => by
    rw [apply_single, apply_single, h i j]

theorem entry_sum {ι : Type*} (s : Finset ι) (f : ι → E A) (i j : ℕ) :
    entry (∑ k ∈ s, f k) i j = ∑ k ∈ s, entry (f k) i j := by
  classical
  induction s using Finset.induction with
  | empty => simp [entry_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

/-! ### The matrix unit `a·E_{ij}` -/

/-- The matrix with `a` in position `(i, j)` and zeros elsewhere. -/
noncomputable def muAt (a : A) (i j : ℕ) : E A := diag a * elemAt i j

theorem muAt_apply (a : A) (i j : ℕ) (v : W A) :
    muAt a i j v = Finsupp.single i (a * v j) := by
  change diag a (elemAt i j v) = _
  rw [elemAt_apply, diag_single]

@[simp] theorem entry_muAt (a : A) (i j p q : ℕ) :
    entry (muAt a i j) p q = if p = i then (if q = j then a else 0) else 0 := by
  rw [entry_def, muAt_apply, Finsupp.single_apply, e, Finsupp.single_apply]
  by_cases hq : q = j
  · subst hq
    by_cases hp : p = i
    · subst hp; simp
    · simp [hp, Ne.symm hp]
  · simp [hq]

theorem muAt_add (a b : A) (i j : ℕ) : muAt (a + b) i j = muAt a i j + muAt b i j := by
  refine ext_entry fun p q => ?_
  rw [entry_add, entry_muAt, entry_muAt, entry_muAt]
  by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq]

theorem muAt_zero (i j : ℕ) : muAt (0 : A) i j = 0 := by
  refine ext_entry fun p q => ?_
  rw [entry_muAt, entry_zero]
  by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq]

theorem muAt_sum {ι : Type*} (s : Finset ι) (a : ι → A) (i j : ℕ) :
    muAt (∑ k ∈ s, a k) i j = ∑ k ∈ s, muAt (a k) i j := by
  classical
  induction s using Finset.induction with
  | empty => simp [muAt_zero]
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, muAt_add, ih]

/-- **The matrix-unit product law with coefficients.** -/
theorem muAt_mul (a b : A) (i j k l : ℕ) :
    muAt a i j * muAt b k l = if j = k then muAt (a * b) i l else 0 := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, muAt_apply, muAt_apply, Finsupp.single_apply]
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, muAt_apply, mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, Finsupp.single_zero, LinearMap.zero_apply]

theorem finEntries_muAt (a : A) (i j : ℕ) : FinEntries (muAt a i j) := by
  classical
  refine ⟨{i, j}, fun q hq => ?_, fun q p hp => ?_⟩
  · rw [muAt_apply, e, Finsupp.single_apply,
      ite_eq_right (fun h : q = j => hq (by simp [h])), mul_zero, Finsupp.single_zero]
  · rw [muAt_apply, Finsupp.single_apply, ite_eq_right (fun h : i = p => hp (by simp [h]))]

/-! ### The corner `Mₙ(A) ⊆ M_ℕ(A)` -/

/-- The `n × n` block of `M_ℕ(A)` in the top-left corner, as a (non-unital) copy of `Mₙ(A)`. -/
noncomputable def block (n : ℕ) (m : Matrix (Fin n) (Fin n) A) : E A :=
  ∑ i : Fin n, ∑ j : Fin n, muAt (m i j) (i : ℕ) (j : ℕ)

theorem entry_block {n : ℕ} (m : Matrix (Fin n) (Fin n) A) (p q : ℕ) :
    entry (block n m) p q =
      if hp : p < n then (if hq : q < n then m ⟨p, hp⟩ ⟨q, hq⟩ else 0) else 0 := by
  classical
  rw [block, entry_sum]
  have hinner : ∀ i : Fin n, entry (∑ j : Fin n, muAt (m i j) (i : ℕ) (j : ℕ)) p q
      = if p = (i : ℕ) then (if hq : q < n then m i ⟨q, hq⟩ else 0) else 0 := by
    intro i
    rw [entry_sum]
    by_cases hp : p = (i : ℕ)
    · rw [ite_eq_left hp]
      by_cases hq : q < n
      · rw [dite_eq_left hq, Finset.sum_eq_single (⟨q, hq⟩ : Fin n)]
        · rw [entry_muAt, ite_eq_left hp, ite_eq_left rfl]
        · intro j _ hj
          rw [entry_muAt, ite_eq_left hp, ite_eq_right (fun h : q = (j : ℕ) => hj (Fin.ext h.symm))]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · rw [dite_eq_right hq]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [entry_muAt, ite_eq_left hp, ite_eq_right (fun h : q = (j : ℕ) => hq (h ▸ j.isLt))]
    · rw [ite_eq_right hp]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [entry_muAt, ite_eq_right hp]
  rw [Finset.sum_congr rfl fun i _ => hinner i]
  by_cases hp : p < n
  · rw [dite_eq_left hp, Finset.sum_eq_single (⟨p, hp⟩ : Fin n)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right (fun h : p = (i : ℕ) => hi (Fin.ext h.symm))]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [dite_eq_right hp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right (fun h : p = (i : ℕ) => hp (h ▸ i.isLt))]

theorem block_add {n : ℕ} (m m' : Matrix (Fin n) (Fin n) A) :
    block n (m + m') = block n m + block n m' := by
  refine ext_entry fun p q => ?_
  rw [entry_add, entry_block, entry_block, entry_block]
  by_cases hp : p < n
  · by_cases hq : q < n
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hq]
      rfl
    · rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hq, add_zero]
  · rw [dite_eq_right hp, dite_eq_right hp, dite_eq_right hp, add_zero]

/-- **The corner is a ring**: `block n` is multiplicative. -/
theorem block_mul {n : ℕ} (m m' : Matrix (Fin n) (Fin n) A) :
    block n m * block n m' = block n (m * m') := by
  classical
  rw [block, block, Finset.sum_mul_sum]
  have hstep : ∀ i : Fin n, ∀ k : Fin n,
      (∑ j : Fin n, muAt (m i j) (i : ℕ) (j : ℕ)) * (∑ l : Fin n, muAt (m' k l) (k : ℕ) (l : ℕ))
        = ∑ l : Fin n, muAt (m i k * m' k l) (i : ℕ) (l : ℕ) := by
    intro i k
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [muAt_mul, ite_eq_left rfl]
    · intro j _ hj
      rw [muAt_mul, ite_eq_right (fun h : (j : ℕ) = (k : ℕ) => hj (Fin.ext h))]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hstep i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, muAt_sum]

theorem finEntries_block {n : ℕ} (m : Matrix (Fin n) (Fin n) A) : FinEntries (block n m) := by
  refine Finset.sum_induction _ FinEntries (fun _ _ => FinEntries.add) finEntries_zero ?_
  intro i _
  refine Finset.sum_induction _ FinEntries (fun _ _ => FinEntries.add) finEntries_zero ?_
  intro j _
  exact finEntries_muAt _ _ _

/-- A matrix with only finitely many nonzero entries **is** a block. -/
theorem exists_block_of_finEntries {x : E A} (hx : FinEntries x) :
    ∃ (n : ℕ) (m : Matrix (Fin n) (Fin n) A), 0 < n ∧ x = block n m := by
  classical
  obtain ⟨S, h1, h2⟩ := hx
  set n : ℕ := S.sup id + 1 with hn
  have hlt : ∀ s ∈ S, s < n := fun s hs => by
    have : s ≤ S.sup id := Finset.le_sup (f := id) hs
    omega
  have hzero : ∀ p q : ℕ, (n ≤ p ∨ n ≤ q) → entry x p q = 0 := by
    rintro p q (hp | hq)
    · exact h2 q p (fun hmem => by have := hlt p hmem; omega)
    · rw [entry_def, h1 q (fun hmem => by have := hlt q hmem; omega)]
      rfl
  refine ⟨n, Matrix.of fun i j => entry x (i : ℕ) (j : ℕ), by omega, ext_entry fun p q => ?_⟩
  rw [entry_block]
  by_cases hp : p < n
  · by_cases hq : q < n
    · rw [dite_eq_left hp, dite_eq_left hq]
      rfl
    · rw [dite_eq_left hp, dite_eq_right hq]
      exact hzero p q (Or.inr (by omega))
  · rw [dite_eq_right hp]
    exact hzero p q (Or.inl (by omega))

/-! ### Regularity of the corner plus a scalar -/

/-- **Every matrix with finitely many nonzero entries is regular inside `M_ℕ(A)`**, with a
quasi-inverse that again has finitely many nonzero entries. -/
theorem exists_quasiInverse_finEntries (hA : IsVonNeumannRegular A) {x : E A}
    (hx : FinEntries x) : ∃ y : E A, FinEntries y ∧ x * y * x = x := by
  classical
  obtain ⟨n, m, hn, rfl⟩ := exists_block_of_finEntries hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m', hm'⟩ := isVonNeumannRegular_matrix (R := A) hA m
  refine ⟨block n m', finEntries_block m', ?_⟩
  rw [block_mul, block_mul, ← hm']

/-- **DaRT's reason for `RING_000067 × PROP_000014`, in `M_ℕ(A)`.**  If `A` is von Neumann
regular and `a` is invertible in `A`, then `diag a + N` with `N` of finite entries has a
quasi-inverse of the form `diag b + (finite entries)`, `b = a⁻¹`. -/
theorem exists_quasiInverse_diag_add_finEntries (hA : IsVonNeumannRegular A) {N : E A}
    (hN : FinEntries N) {a b : A} (hab : a * b = 1) (hba : b * a = 1) :
    ∃ M : E A, FinEntries M ∧ (diag a + N) * (diag b + M) * (diag a + N) = diag a + N := by
  classical
  have hdiag_mul : ∀ c d : A, (diag c : E A) * diag d = diag (c * d) :=
    fun c d => (map_mul (diagHom : A →+* E A) c d).symm
  have hone : (diag (1 : A) : E A) = 1 := map_one (diagHom : A →+* E A)
  have hdb : (diag a : E A) * diag b = 1 := by rw [hdiag_mul, hab, hone]
  have hbd : (diag b : E A) * diag a = 1 := by rw [hdiag_mul, hba, hone]
  -- normalise: `diag a + N = diag a * (1 + M₀)` with `M₀ = diag b * N` of finite entries
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : E A, M₀ = diag b * N := ⟨_, rfl⟩
  have hM₀fin : FinEntries M₀ := by rw [hM₀]; exact hN.diag_mul b
  have hx : (diag a : E A) + N = diag a * (1 + M₀) := by
    rw [hM₀]; exact eq_mul_one_add (R := E A) hdb
  obtain ⟨n, m, hn, hM₀eq⟩ := exists_block_of_finEntries hM₀fin
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m', hm'⟩ := isVonNeumannRegular_matrix (R := A) hA (1 + m)
  -- the corner at `P = block n 1` and its complement
  obtain ⟨P, hP⟩ : ∃ P : E A, P = block n 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : E A, z = block n m' := ⟨_, rfl⟩
  have hPP : P * P = P := by rw [hP, block_mul, one_mul]
  have hPM : P * M₀ = M₀ := by rw [hM₀eq, hP, block_mul, one_mul]
  have hMP : M₀ * P = M₀ := by rw [hM₀eq, hP, block_mul, mul_one]
  have hPz : P * z = z := by rw [hP, hz, block_mul, one_mul]
  have hzP : z * P = z := by rw [hP, hz, block_mul, mul_one]
  have hcorner : (P + M₀) * z * (P + M₀) = P + M₀ := by
    rw [hP, hM₀eq, hz, ← block_add, block_mul, block_mul, ← hm']
  have hQP : (1 : E A) - P + P = 1 := sub_add_cancel 1 P
  have hpatch : (1 + M₀) * ((1 - P) + z) * (1 + M₀) = 1 + M₀ :=
    mul_add_quasiInverse (R := E A) hQP (one_sub_mul_one_sub (R := E A) hPP)
      (one_sub_mul_eq_zero (R := E A) hPM) (mul_one_sub_eq_zero (R := E A) hMP)
      (one_sub_mul_eq_zero (R := E A) hPz) (mul_one_sub_eq_zero (R := E A) hzP) hcorner
  refine ⟨z * diag b - P * diag b, ?_, ?_⟩
  · have hsub : z * diag b - P * diag b = z * diag b + -(P * diag b) :=
      sub_eq_add_neg (G := E A) _ _
    rw [hsub, hP, hz]
    exact ((finEntries_block m').mul_diag b).add
      (((finEntries_block (1 : Matrix (Fin n) (Fin n) A)).mul_diag b).neg)
  · have hshape : (diag b : E A) + (z * diag b - P * diag b) = ((1 - P) + z) * diag b :=
      (add_mul_eq_add_sub (R := E A) hQP z (diag b)).symm
    rw [hx, hshape]
    exact quasiInverse_conj (R := E A) hbd hpatch

end SterS

end DartLean
