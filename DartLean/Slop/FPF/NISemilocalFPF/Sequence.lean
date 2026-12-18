module

public import DartLean.Slop.FPF.NISemilocalFPF.Growth

@[expose] public section

/-! # The lifted growth sequence

This constructs the sequence `Tᵢ`, `yᵢ = a Tᵢ`, `nᵢ` (last surviving exponent modulo `P`) and
`Cᵢ = Tᵢ yᵢ^(nᵢ-1)`, together with the nesting `Cᵢ₊₁ ∈ Cᵢ R`.

No published source is known; the proof is this project's own.
-/

namespace DartLean.NISemilocalFPF

universe u

variable {R : Type u} [Ring R]

/-- A state of the growth sequence. -/
structure Stage (a : R) (P : TwoSidedIdeal R) where
  T : R
  hT : IsNilpotent T
  n : ℕ
  hn : 1 ≤ n
  hlast : (a * T) ^ n ∉ P
  hnext : (a * T) ^ (n + 1) ∈ P

/-- One step of the growth sequence, including the nilpotent correction `r`. -/
structure NextStage {a : R} {P : TwoSidedIdeal R} (s : Stage a P) where
  t : Stage a P
  r : R
  hr : IsNilpotent r
  hT : t.T = s.T + (s.T * (a * s.T) ^ (s.n - 1)) * r
  hy : a * t.T = a * s.T + (a * s.T) ^ s.n * r
  hn : t.n = s.n + 1

/-- One step exists. -/
theorem Stage.exists_next (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s : Stage a P) : ∃ _o : NextStage s, True := by
  classical
  let y : R := a * s.T
  have hynil : IsNilpotent y := h33.2.1 s.T a s.hT
  obtain ⟨r, hr, hlast', hnext'⟩ :=
    prime_growth_step h33 hP hynil s.hn s.hlast s.hnext
  let C : R := s.T * y ^ (s.n - 1)
  let T' : R := s.T + C * r
  have hn_eq : s.n - 1 + 1 = s.n := Nat.sub_add_cancel s.hn
  have hay : a * C = y ^ s.n := by
    change a * (s.T * y ^ (s.n - 1)) = y ^ s.n
    rw [← mul_assoc a s.T]
    change y * y ^ (s.n - 1) = y ^ s.n
    rw [← pow_succ', hn_eq]
  have hy' : a * T' = y + y ^ s.n * r := by
    change a * (s.T + C * r) = y + y ^ s.n * r
    rw [mul_add, ← mul_assoc a C r, hay]
  have hCnil : IsNilpotent C := by
    by_cases hcase : s.n - 1 = 0
    · simp only [C, hcase, pow_zero, mul_one]
      exact s.hT
    · have hpos : 1 ≤ s.n - 1 := by omega
      have hpow : IsNilpotent (y ^ (s.n - 1)) := hynil.pow_of_pos (by omega)
      exact h33.2.1 (y ^ (s.n - 1)) s.T hpow
  have hCrmem : IsNilpotent (C * r) := h33.2.2 C r hCnil
  have hT'nil : IsNilpotent T' := by
    dsimp [T']
    exact h33.1 s.T (C * r) s.hT hCrmem
  let t : Stage a P :=
    { T := T'
      hT := hT'nil
      n := s.n + 1
      hn := by omega
      hlast := by simpa [hy'] using hlast'
      hnext := by simpa [hy'] using hnext' }
  refine ⟨⟨t, r, hr, by rfl, ?_, rfl⟩, trivial⟩
  -- `a * T' = y + y^s.n * r`
  simpa [t, T', y] using hy'

noncomputable def Stage.next (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s : Stage a P) : NextStage s :=
  Classical.choose (s.exists_next h33 hP)

/-- The recursively defined growth sequence. -/
noncomputable def seq (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {a : R} (s0 : Stage a P) (i : ℕ) : Stage a P :=
  Nat.rec s0 (fun _ s => (Stage.next h33 hP s).t) i

noncomputable section

section SequenceProps

variable (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {a : R} (s0 : Stage a P)

abbrev seqT (i : ℕ) : R := (seq h33 hP s0 i).T
abbrev seqN (i : ℕ) : ℕ := (seq h33 hP s0 i).n
abbrev seqY (i : ℕ) : R := a * seqT h33 hP s0 i
abbrev seqC (i : ℕ) : R :=
  seqT h33 hP s0 i * (seqY h33 hP s0 i) ^ (seqN h33 hP s0 i - 1)
abbrev seqR (i : ℕ) : R :=
  (Stage.next h33 hP (seq h33 hP s0 i)).r

theorem seq_succ_eq (i : ℕ) :
    seq h33 hP s0 (i + 1) = (Stage.next h33 hP (seq h33 hP s0 i)).t := rfl

theorem seqT_succ (i : ℕ) :
    seqT h33 hP s0 (i + 1) =
      seqT h33 hP s0 i + seqC h33 hP s0 i * seqR h33 hP s0 i := by
  simpa only [seqT, seqC, seqY, seqR, seq_succ_eq] using
    (Stage.next h33 hP (seq h33 hP s0 i)).hT

theorem seqY_succ (i : ℕ) :
    seqY h33 hP s0 (i + 1) =
      seqY h33 hP s0 i + (seqY h33 hP s0 i) ^ seqN h33 hP s0 i * seqR h33 hP s0 i := by
  simpa only [seqY, seqT, seqN, seqR, seq_succ_eq] using
    (Stage.next h33 hP (seq h33 hP s0 i)).hy

theorem seqN_succ (i : ℕ) :
    seqN h33 hP s0 (i + 1) = seqN h33 hP s0 i + 1 := by
  simpa only [seqN, seq_succ_eq] using
    (Stage.next h33 hP (seq h33 hP s0 i)).hn

theorem seqN_eq (i : ℕ) : seqN h33 hP s0 i = seqN h33 hP s0 0 + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [seqN_succ, ih]; omega

theorem seqN_pos (i : ℕ) : 1 ≤ seqN h33 hP s0 i := (seq h33 hP s0 i).hn

theorem seqT_nil (i : ℕ) : IsNilpotent (seqT h33 hP s0 i) := (seq h33 hP s0 i).hT
theorem seqR_nil (i : ℕ) : IsNilpotent (seqR h33 hP s0 i) :=
  (Stage.next h33 hP (seq h33 hP s0 i)).hr
theorem seqY_nil (i : ℕ) : IsNilpotent (seqY h33 hP s0 i) :=
  h33.2.1 (seqT h33 hP s0 i) a (seqT_nil h33 hP s0 i)
theorem seq_last (i : ℕ) : (seqY h33 hP s0 i) ^ seqN h33 hP s0 i ∉ P :=
  (seq h33 hP s0 i).hlast
theorem seq_next (i : ℕ) : (seqY h33 hP s0 i) ^ (seqN h33 hP s0 i + 1) ∈ P :=
  (seq h33 hP s0 i).hnext

/-- The factor on the right persists under each successive multiplication. -/
private lemma next_C_mul {T y r C : R} {n : ℕ} (hn : 1 ≤ n)
    (hC : C = T * y ^ (n - 1)) :
    ∃ s : R, (T + C * r) * (y + y ^ n * r) ^ n = C * s := by
  let y' := y + y ^ n * r
  have step (k : ℕ) : T * y ^ k * (y ^ n * r) = C * (y ^ (k + 1) * r) := by
    rw [hC, mul_assoc _ (_ ^ k), ← mul_assoc (_ ^ k), ← pow_add,
      mul_assoc _ (_ ^ (n - 1)), ← mul_assoc (_ ^ (n - 1)), ← pow_add]
    congr 3
    omega
  have factor (k : ℕ) : ∃ s : R, (T + C * r) * y' ^ k = T * y ^ k + C * s := by
    induction k with
    | zero => exact ⟨r, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨y ^ (k + 1) * r + s * y', ?_⟩
      rw [pow_succ y', ← mul_assoc, hs, add_mul, mul_add, step, mul_add, pow_succ y]
      simp only [y']
      noncomm_ring
  obtain ⟨s, hs⟩ := factor n
  refine ⟨y + s, ?_⟩
  change (T + C * r) * y' ^ n = _
  have hT : T * y ^ n = C * y := by
    rw [hC, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  rw [hs, hT, mul_add]

theorem seqC_succ_mul (i : ℕ) :
    ∃ s : R, seqC h33 hP s0 (i + 1) = seqC h33 hP s0 i * s := by
  have hn := seqN_pos h33 hP s0 i
  have hC : seqC h33 hP s0 i =
      seqT h33 hP s0 i * (seqY h33 hP s0 i) ^ (seqN h33 hP s0 i - 1) := rfl
  obtain ⟨s, hs⟩ := next_C_mul (T := seqT h33 hP s0 i) (y := seqY h33 hP s0 i)
    (r := seqR h33 hP s0 i) (C := seqC h33 hP s0 i) hn hC
  refine ⟨s, ?_⟩
  have hCsucc : seqC h33 hP s0 (i + 1) =
      (seqT h33 hP s0 i + seqC h33 hP s0 i * seqR h33 hP s0 i) *
        (seqY h33 hP s0 i + (seqY h33 hP s0 i) ^ seqN h33 hP s0 i * seqR h33 hP s0 i) ^
          seqN h33 hP s0 i := by
    simp only [seqC]
    rw [seqT_succ, seqY_succ, seqN_succ]
    simp only [Nat.add_sub_cancel]
  rw [hCsucc]
  exact hs

theorem seqC_mul_of_le {i j : ℕ} (hij : i ≤ j) :
    ∃ s : R, seqC h33 hP s0 j = seqC h33 hP s0 i * s := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨1, by simp⟩
  | succ j hij ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨r, hr⟩ := seqC_succ_mul h33 hP s0 j
      exact ⟨s * r, by rw [hr, hs, mul_assoc]⟩

end SequenceProps

end

end DartLean.NISemilocalFPF
