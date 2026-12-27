module

public import DartLean.Slop.Rings.R_174.Def
public import DartLean.Slop.Rings.R_176.Def
public import DartLean.Slop.Rings.R_181.Def
public import DartLean.Slop.Rings.R_183.Def
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Block-diagonal embeddings of `lim M_{2^n}(ℚ)` and `lim T_{2^n}(ℚ)` into `ω × ω` matrices

Fix a bijection `σ : ℕ ≃ ℕ × ι` with `ι` finite. A matrix `A ∈ M_ι(ℚ)` acts on `ℕ →₀ ℚ` as the
block-diagonal matrix `diag(A, A, A, …)`, blocks indexed by the first coordinate of `σ`
(`blockHom σ`, a unital ring hom, injective). Its `(k, l)` entry is
`[σ(k).1 = σ(l).1] · A_{σ(k).2, σ(l).2}` (`blockHom_single`), so it is row-and-column finite.

For the doubling tower `M_{2^n}(ℚ)` (`BlockDoubling.Mat n`, with `A ↦ [[A,0],[0,A]]`) the
bijections `sig n : ℕ ≃ ℕ × I n` are chosen compatibly (`sig (n+1)` splits the block number of
`sig n` into its quotient and remainder mod 2), which makes `blockHom (sig (n+1)) ∘ dbl n =
blockHom (sig n)`; also `k = (sig n k).1 * 2^n + rk n (sig n k).2`, so upper-triangular blocks
give upper-triangular matrices. Hence the maps assemble to injective ring homs
`R_183 →+* End ℚ (ℕ →₀ ℚ)` with image in `RCFM_ω(ℚ)` and `R_181 →+* End ℚ (ℕ →₀ ℚ)` with image
in `T_ω(ℚ)`.
-/

@[expose] public section

namespace DartLean

open EndFinsupp BlockDoubling

namespace BlockDiagEmb

/-! ### Generic block-diagonal amplification -/

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ℕ ≃ ℕ × ι)

/-- `ℕ →₀ ℚ ≃ ℕ →₀ (ι → ℚ)` along `σ`. -/
noncomputable def eqv : (ℕ →₀ ℚ) ≃ₗ[ℚ] (ℕ →₀ (ι → ℚ)) :=
  (Finsupp.domLCongr σ).trans ((Finsupp.curryLinearEquiv ℚ).trans
    (Finsupp.mapRange.linearEquiv (Finsupp.linearEquivFunOnFinite ℚ ℚ ι)))

/-- Apply an endomorphism of `ι → ℚ` in every block. -/
noncomputable def ampl : Module.End ℚ (ι → ℚ) →+* Module.End ℚ (ℕ →₀ (ι → ℚ)) where
  toFun f := Finsupp.mapRange.linearMap f
  map_one' := Finsupp.mapRange.linearMap_id
  map_mul' f g := Finsupp.mapRange.linearMap_comp f g
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

/-- The block-diagonal matrix `diag(A, A, …)` along `σ`. -/
noncomputable def blockHom : Matrix ι ι ℚ →+* Module.End ℚ (ℕ →₀ ℚ) :=
  ((LinearEquiv.conjRingEquiv (eqv σ).symm : _ ≃+* _) : _ →+* _).comp
    (ampl.comp (Matrix.toLinAlgEquiv' : Matrix ι ι ℚ ≃ₐ[ℚ] _).toRingEquiv.toRingHom)

theorem blockHom_apply (A : Matrix ι ι ℚ) (v : ℕ →₀ ℚ) (k : ℕ) :
    blockHom σ A v k = ∑ j, A (σ k).2 j * v (σ.symm ((σ k).1, j)) := by
  simp [blockHom, eqv, ampl, Finsupp.uncurry_apply, Finsupp.mapRange_apply, Finsupp.curry_apply,
    Finsupp.equivMapDomain_apply, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]

theorem blockHom_single (A : Matrix ι ι ℚ) (l k : ℕ) :
    blockHom σ A (Finsupp.single l 1) k =
      if (σ k).1 = (σ l).1 then A (σ k).2 (σ l).2 else 0 := by
  rw [blockHom_apply]
  by_cases hq : (σ k).1 = (σ l).1
  · rw [ite_eq_left hq, Finset.sum_eq_single (σ l).2]
    · rw [hq, Prod.mk.eta, Equiv.symm_apply_apply, Finsupp.single_eq_same, mul_one]
    · intro j _ hj
      rw [Finsupp.single_apply, ite_eq_right, mul_zero]
      intro h
      exact hj (by rw [← h, Equiv.apply_symm_apply])
    · simp
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.single_apply, ite_eq_right, mul_zero]
    intro h
    exact hq (by rw [← h, Equiv.apply_symm_apply])

theorem entry_blockHom (A : Matrix ι ι ℚ) (k l : ℕ) :
    entry (blockHom σ A) k l = if (σ k).1 = (σ l).1 then A (σ k).2 (σ l).2 else 0 :=
  blockHom_single σ A l k

theorem blockHom_injective [Nonempty ι] : Function.Injective (blockHom σ) := by
  intro A B h
  ext i j
  have := congrArg (fun f => entry f (σ.symm (0, i)) (σ.symm (0, j))) h
  simpa [entry_blockHom] using this

/-- `diag(A, A, …)` is row-and-column finite. -/
theorem blockHom_mem_R_174Sub (A : Matrix ι ι ℚ) : blockHom σ A ∈ R_174Sub := fun k =>
  (((Set.finite_singleton (σ k).1).prod (Set.finite_univ (α := ι))).preimage
      σ.injective.injOn).subset fun l hl => by
    by_contra h
    apply hl
    rw [entry_blockHom, ite_eq_right]
    intro hq
    exact h ⟨hq.symm, Set.mem_univ _⟩

end Generic

/-! ### The compatible bijections `ℕ ≃ ℕ × I n` -/

/-- `sig n : ℕ ≃ ℕ × I n`, `k ↦ (block number, position in the block)`. -/
def sig : ∀ n : ℕ, ℕ ≃ ℕ × I n
  | 0 => (Equiv.prodPUnit ℕ).symm
  | n + 1 => (sig n).trans
      { toFun := fun p => (p.1 / 2, (p.2, ⟨p.1 % 2, Nat.mod_lt _ two_pos⟩))
        invFun := fun p => (2 * p.1 + p.2.2.val, p.2.1)
        left_inv := fun p => by
          ext
          · simp only; omega
          · rfl
        right_inv := fun p => by
          obtain ⟨q, x, b⟩ := p
          have hb := b.isLt
          ext
          · simp only; omega
          · rfl
          · simp only; omega }

theorem sig_succ_fst (n k : ℕ) : (sig (n + 1) k).1 = (sig n k).1 / 2 := rfl

theorem sig_succ_snd (n k : ℕ) :
    (sig (n + 1) k).2 = ((sig n k).2, ⟨(sig n k).1 % 2, Nat.mod_lt _ two_pos⟩) := rfl

theorem sig_spec : ∀ (n k : ℕ), k = (sig n k).1 * 2 ^ n + rk n (sig n k).2
  | 0, k => by simp [sig, rk]
  | n + 1, k => by
    change k = (sig n k).1 / 2 * 2 ^ (n + 1) + ((sig n k).1 % 2 * 2 ^ n + rk n (sig n k).2)
    conv_lhs => rw [sig_spec n k]
    generalize (sig n k).1 = q
    have h := Nat.div_add_mod q 2
    generalize q / 2 = a at *
    generalize q % 2 = b at *
    subst h
    ring

/-! ### The tower maps -/

/-- The block-diagonal embedding of the `n`-th stage `M_{2^n}(ℚ)`. -/
noncomputable def Ψ (n : ℕ) : Mat n →+* Module.End ℚ (ℕ →₀ ℚ) := blockHom (sig n)

theorem Ψ_dbl (n : ℕ) (A : Mat n) : Ψ (n + 1) (dbl n A) = Ψ n A := by
  refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring (Finsupp.ext fun k => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  rw [Ψ, Ψ, blockHom_single, blockHom_single, sig_succ_fst, sig_succ_fst, sig_succ_snd,
    sig_succ_snd, dbl_apply]
  simp only [Fin.mk.injEq]
  by_cases h : (sig n k).1 = (sig n l).1
  · simp [h]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (by omega : (sig n k).1 = (sig n l).1) h
    · rfl
    · rfl

theorem Ψ_matHom (n m : ℕ) (h : n ≤ m) (A : Mat n) : Ψ m (matHom n m h A) = Ψ n A := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [matHom, tower_succ dbl n m hm, RingHom.comp_apply, Ψ_dbl, ← ih]

theorem triHom_val (n m : ℕ) (h : n ≤ m) (x : Tri n) :
    (triHom n m h x).val = matHom n m h x.val := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [triHom, tower_succ dblUT n m hm, RingHom.comp_apply, matHom, tower_succ dbl n m hm,
      RingHom.comp_apply, ← ih]
    rfl

theorem Ψ_mem_R_176Sub (n : ℕ) {A : Mat n} (hA : A ∈ UT n) : Ψ n A ∈ R_176Sub := by
  intro k l hlk
  rw [Ψ, entry_blockHom]
  split_ifs with h
  · refine hA _ _ ?_
    have hk := sig_spec n k
    have hl := sig_spec n l
    rw [h] at hk
    generalize (sig n l).1 * 2 ^ n = M at hk hl
    omega
  · rfl

/-! ### The direct limits -/

/-- `lim M_{2^n}(ℚ) →+* End ℚ (ℕ →₀ ℚ)`. -/
noncomputable def Φ183 : R_183 →+* Module.End ℚ (ℕ →₀ ℚ) :=
  DirectLimit.Ring.lift Mat (fun i j h ↦ matHom i j h) _ Ψ fun n m h A => Ψ_matHom n m h A

theorem Φ183_ι (n : ℕ) (A : Mat n) : Φ183 (R_183.ι n A) = Ψ n A := rfl

theorem Φ183_injective : Function.Injective Φ183 := by
  intro z w h
  obtain ⟨n, A, B, rfl, rfl⟩ := R_183.exists_ι₂ z w
  rw [Φ183_ι, Φ183_ι] at h
  rw [blockHom_injective (sig n) h]

theorem Φ183_mem (z : R_183) : Φ183 z ∈ R_174Sub := by
  obtain ⟨n, A, rfl⟩ := R_183.exists_ι z
  exact blockHom_mem_R_174Sub _ A

/-- `lim T_{2^n}(ℚ) →+* End ℚ (ℕ →₀ ℚ)`. -/
noncomputable def Φ181 : R_181 →+* Module.End ℚ (ℕ →₀ ℚ) :=
  DirectLimit.Ring.lift Tri (fun i j h ↦ triHom i j h) _
    (fun n => (Ψ n).comp (UT n).val.toRingHom) fun n m h x => by
      simp only [RingHom.comp_apply]
      exact (congrArg (Ψ m) (triHom_val n m h x)).trans (Ψ_matHom n m h x.val)

theorem Φ181_ι (n : ℕ) (x : Tri n) : Φ181 (R_181.ι n x) = Ψ n x.val := rfl

theorem Φ181_injective : Function.Injective Φ181 := by
  intro z w h
  obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (f := fun i j h ↦ triHom i j h) z w
  change Ψ n x.val = Ψ n y.val at h
  rw [Subtype.val_injective (blockHom_injective (sig n) h)]

theorem Φ181_mem (z : R_181) : Φ181 z ∈ R_176Sub := by
  obtain ⟨n, x, rfl⟩ := R_181.exists_ι z
  exact Ψ_mem_R_176Sub n x.property

end BlockDiagEmb

end DartLean
