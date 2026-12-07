module

public import DartLean.Slop.FreeAlgebra.CoproductHereditary
public import DartLean.Slop.Matrix.CornerCenterScalar
public import Mathlib.Data.Matrix.Basis
public import Aesop.BuiltinRules

@[expose] public section

/-! # Principal left ideals `Tg` of a coproduct split into factor projectives

G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer. Math. Soc. **200** (1974) 1–32,
Prop. 8.2 / Cor. 8.4 (isomorphism form), left-ideal version over `R₀ = k^ι`.

Suppose every factor `A_μ` of the coproduct `T` (`Bergman.Str`, `μ : Option Λ`, `none` = `R₀`)
carries a *matrix-unit system* (`MUS`): blocks `b` with "corner" idempotents `p_b`, and for each
position `p` a row `row p ∈ A_μ` and column `col p` with `row p · col p' = δ p_{blk p}`,
`Σ col p · row p = 1` and `row p · a · col p' ∈ k p_b` (zero across blocks).  Then every
`A_μ`-module `V` is `⊕_b ⊕_{basis of p_b V} A_μ p_b`, and feeding this into Bergman's
universal property (`Bergman.Str.sigma`) shows that for every idempotent `g` the left ideal `Tg`
is a finite direct sum `⊕ T p_{b_j}` of factor projectives
(`Bergman.Str.exists_isDecomp`, in the elementwise form `CornerScalar.IsDecomp`).

`AMU` is the algebra-level version (matrix algebras `AMU.matrix`, products `AMU.prod`), and
`CoprodWords.NF.exists_isDecomp` packages everything for the normal-form coproducts of
`CoproductHereditary`.
-/

namespace DartLean

open CornerScalar

namespace Bergman

/-! ### Algebra-level matrix-unit systems -/

/-- A matrix-unit system in a `k`-algebra `A` (as in `Str.MUS`, with `A_μ = A`). -/
structure AMU (k A : Type*) [Field k] [Ring A] [Algebra k A] where
  /-- Blocks. -/
  B : Type
  /-- Positions. -/
  P : Type
  [fB : Fintype B]
  [dB : DecidableEq B]
  [fP : Fintype P]
  [dP : DecidableEq P]
  /-- The block of a position. -/
  blk : P → B
  /-- The first position of a block. -/
  fst : B → P
  /-- The corner idempotent of a block. -/
  pb : B → A
  /-- `E_{1i}`. -/
  row : P → A
  /-- `E_{i1}`. -/
  col : P → A
  blk_fst : ∀ b, blk (fst b) = b
  col_fst : ∀ b, col (fst b) = pb b
  row_col : ∀ p p', row p * col p' = if p = p' then pb (blk p) else 0
  sum_col_row : ∑ p, col p * row p = 1
  scalar : ∀ a : A, ∀ p p', ∃ c : k,
    row p * a * col p' = if blk p = blk p' then c • pb (blk p) else 0

attribute [instance] AMU.fB AMU.dB AMU.fP AMU.dP

namespace AMU

variable {k : Type*} [Field k]

open Matrix in
/-- The matrix units of `M_{m+1}(k)`. -/
def matrix (m : ℕ) : AMU k (Matrix (Fin (m + 1)) (Fin (m + 1)) k) where
  B := Unit
  P := Fin (m + 1)
  blk _ := ()
  fst _ := 0
  pb _ := single 0 0 1
  row i := single 0 i 1
  col i := single i 0 1
  blk_fst _ := rfl
  col_fst _ := rfl
  row_col p p' := by
    by_cases h : p = p'
    · subst h; simp
    · simp [h, single_mul_single_of_ne]
  sum_col_row := by simp [sum_single_one]
  scalar a p p' := ⟨a p p', by simp [smul_single]⟩

variable {A A' : Type*} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']

/-- Matrix-unit systems on a product. -/
def prod (U : AMU k A) (U' : AMU k A') : AMU k (A × A') where
  B := U.B ⊕ U'.B
  P := U.P ⊕ U'.P
  blk := Sum.map U.blk U'.blk
  fst := Sum.map U.fst U'.fst
  pb := Sum.elim (fun b => (U.pb b, 0)) (fun b => (0, U'.pb b))
  row := Sum.elim (fun p => (U.row p, 0)) (fun p => (0, U'.row p))
  col := Sum.elim (fun p => (U.col p, 0)) (fun p => (0, U'.col p))
  blk_fst b := by cases b <;> simp [U.blk_fst, U'.blk_fst]
  col_fst b := by cases b <;> simp [U.col_fst, U'.col_fst]
  row_col p p' := by
    rcases p with p | p <;> rcases p' with p' | p' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk_mul_mk, mul_zero, zero_mul, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Prod.mk_zero_zero]
    · rw [U.row_col]; split_ifs <;> simp
    · rw [U'.row_col]; split_ifs <;> simp
  sum_col_row := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk_mul_mk, mul_zero]
    rw [Prod.ext_iff]
    simp [Prod.fst_sum, Prod.snd_sum, U.sum_col_row, U'.sum_col_row]
  scalar a p p' := by
    obtain ⟨a₁, a₂⟩ := a
    rcases p with p | p <;> rcases p' with p' | p'
    · obtain ⟨c, hc⟩ := U.scalar a₁ p p'
      refine ⟨c, ?_⟩
      simp only [Sum.elim_inl, Sum.map_inl, Prod.mk_mul_mk, mul_zero, zero_mul, Sum.inl.injEq, hc]
      split_ifs <;> simp
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨c, hc⟩ := U'.scalar a₂ p p'
      refine ⟨c, ?_⟩
      simp only [Sum.elim_inr, Sum.map_inr, Prod.mk_mul_mk, mul_zero, zero_mul, Sum.inr.injEq, hc]
      split_ifs <;> simp

end AMU

namespace Str

open CoprodWords

variable {ι Λ X : Type*} [DecidableEq ι] [Fintype ι]
  {α : Alph ι Λ X} {k T : Type*} [Field k] [Ring T] [Algebra k T] (S : Str α k T)

/-- A matrix-unit system on the factor `A_μ`. -/
structure MUS (μ : Option Λ) where
  /-- Blocks. -/
  B : Type
  /-- Positions. -/
  P : Type
  [fB : Fintype B]
  [dB : DecidableEq B]
  [fP : Fintype P]
  [dP : DecidableEq P]
  /-- The block of a position. -/
  blk : P → B
  /-- The first position of a block. -/
  fst : B → P
  /-- The corner idempotent of a block. -/
  pb : B → T
  /-- `E_{1i}`. -/
  row : P → T
  /-- `E_{i1}`. -/
  col : P → T
  row_mem : ∀ p, row p ∈ S.AO μ
  blk_fst : ∀ b, blk (fst b) = b
  col_fst : ∀ b, col (fst b) = pb b
  row_col : ∀ p p', row p * col p' = if p = p' then pb (blk p) else 0
  sum_col_row : ∑ p, col p * row p = 1
  scalar : ∀ a ∈ S.AO μ, ∀ p p', ∃ c : k,
    row p * a * col p' = if blk p = blk p' then c • pb (blk p) else 0

attribute [instance] MUS.fB MUS.dB MUS.fP MUS.dP

namespace MUS

variable {S} {μ : Option Λ} (M : S.MUS μ)

theorem col_pb (p : M.P) : M.col p * M.pb (M.blk p) = M.col p := by
  have h : ∑ q, M.col q * (M.row q * M.col p) = M.col p * M.pb (M.blk p) := by
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [M.row_col, hq]) (by simp)]
    simp [M.row_col]
  calc M.col p * M.pb (M.blk p) = ∑ q, M.col q * (M.row q * M.col p) := h.symm
    _ = (∑ q, M.col q * M.row q) * M.col p := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ = M.col p := by rw [M.sum_col_row, one_mul]

theorem pb_row (p : M.P) : M.pb (M.blk p) * M.row p = M.row p := by
  have h : ∑ q, (M.row p * M.col q) * M.row q = M.pb (M.blk p) * M.row p := by
    rw [Finset.sum_eq_single p (fun q _ hq => by simp [M.row_col, Ne.symm hq]) (by simp)]
    simp [M.row_col]
  calc M.pb (M.blk p) * M.row p = ∑ q, (M.row p * M.col q) * M.row q := h.symm
    _ = M.row p * ∑ q, M.col q * M.row q := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = M.row p := by rw [M.sum_col_row, mul_one]

theorem pb_idem (b : M.B) : M.pb b * M.pb b = M.pb b := by
  have h := M.col_pb (M.fst b)
  rwa [M.col_fst, M.blk_fst] at h

/-- `row p · p_b = δ_{p, fst b} p_b`. -/
theorem row_mul_pb (p : M.P) (b : M.B) :
    M.row p * M.pb b = if p = M.fst b then M.pb b else 0 := by
  have h := M.row_col p (M.fst b)
  rw [M.col_fst] at h
  rw [h]
  by_cases hp : p = M.fst b
  · subst hp; simp [M.blk_fst]
  · simp [hp]

end MUS

/-! ### The decomposition of a left ideal -/

section Decomp

variable [DecidableEq Λ] [DecidableEq X] (M : ∀ μ, S.MUS μ) (L : Submodule T T)

/-- `p_b · L_μ`, as a `k`-subspace. -/
def W (μ : Option Λ) (b : (M μ).B) : Submodule k T where
  carrier := {v | v ∈ S.Lsub L μ ∧ (M μ).pb b * v = v}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by rw [mul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, mul_zero _⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, by rw [mul_smul_comm, hv.2]⟩

/-- Basis index of `W μ b`. -/
abbrev Ix (μ : Option Λ) (b : (M μ).B) : Type _ := Module.Basis.ofVectorSpaceIndex k (S.W M L μ b)

/-- The chosen basis of `W μ b`. -/
noncomputable def bW (μ : Option Λ) (b : (M μ).B) : Module.Basis (S.Ix M L μ b) k (S.W M L μ b) :=
  Module.Basis.ofVectorSpace k _

/-- Basis vectors, in `T`. -/
noncomputable def ell (μ : Option Λ) (b : (M μ).B) (t : S.Ix M L μ b) : T := (S.bW M L μ b t : T)

theorem ell_mem (μ : Option Λ) (b : (M μ).B) (t : S.Ix M L μ b) :
    S.ell M L μ b t ∈ S.W M L μ b := (S.bW M L μ b t).property

theorem ell_ne_zero (μ : Option Λ) (b : (M μ).B) (t : S.Ix M L μ b) : S.ell M L μ b t ≠ 0 := by
  intro h
  exact (S.bW M L μ b).ne_zero t (Subtype.ext h)

/-- Coordinates in `W μ b` (extended by a projection to all of `T`). -/
noncomputable def kap (μ : Option Λ) (b : (M μ).B) : T →ₗ[k] (S.Ix M L μ b →₀ k) :=
  (S.bW M L μ b).repr.toLinearMap ∘ₗ
    Submodule.projectionOnto _ _ (Classical.choose_spec (Submodule.exists_isCompl (S.W M L μ b)))

theorem kap_of_mem {μ : Option Λ} {b : (M μ).B} {w : T} (hw : w ∈ S.W M L μ b) :
    S.kap M L μ b w = (S.bW M L μ b).repr ⟨w, hw⟩ := by
  simp only [kap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  congr 1
  exact Submodule.projectionOnto_apply_left _ ⟨w, hw⟩

theorem sum_kap {μ : Option Λ} {b : (M μ).B} {w : T} (hw : w ∈ S.W M L μ b) :
    Finsupp.linearCombination k (S.ell M L μ b) (S.kap M L μ b w) = w := by
  rw [S.kap_of_mem M L hw]
  have h2 := congrArg Subtype.val ((S.bW M L μ b).linearCombination_repr ⟨w, hw⟩)
  rw [Finsupp.linearCombination_apply] at h2 ⊢
  simpa [Finsupp.sum, ell] using h2

/-- `x ⊗ c`, for `x : I →₀ k`. -/
noncomputable def tens {I : Type*} (x : I →₀ k) (c : T) : I →₀ T := x.mapRange (fun r => r • c) (zero_smul k c)

@[simp] theorem tens_apply {I : Type*} (x : I →₀ k) (c : T) (t : I) : tens x c t = x t • c := rfl

/-- The target module `⊕_{μ,b} (Ix μ b →₀ T)`. -/
abbrev NT : Type _ := (μ : Option Λ) → (b : (M μ).B) → (S.Ix M L μ b →₀ T)

/-- The `μ`-component of `s_μ`. -/
noncomputable def sComp (μ : Option Λ) (v : T) : (b : (M μ).B) → (S.Ix M L μ b →₀ T) :=
  fun b => ∑ p, if (M μ).blk p = b then tens (S.kap M L μ b ((M μ).row p * v)) ((M μ).col p) else 0

theorem sComp_apply (μ : Option Λ) (v : T) (b : (M μ).B) (t : S.Ix M L μ b) :
    S.sComp M L μ v b t =
      ∑ p, if (M μ).blk p = b then S.kap M L μ b ((M μ).row p * v) t • (M μ).col p else 0 := by
  simp only [sComp, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem sComp_add (μ : Option Λ) (v w : T) :
    S.sComp M L μ (v + w) = S.sComp M L μ v + S.sComp M L μ w := by
  funext b; ext t
  simp only [Pi.add_apply, Finsupp.add_apply, sComp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [mul_add, add_smul]

/-- Bergman's `s_μ : L_μ → ⊕ T p_b`. -/
noncomputable def sMap (μ : Option Λ) : T →+ S.NT M L where
  toFun v := Pi.single μ (S.sComp M L μ v)
  map_zero' := by
    have : S.sComp M L μ 0 = 0 := by
      funext b; ext t; simp [sComp_apply]
    rw [this, Pi.single_zero]
  map_add' v w := by rw [sComp_add, Pi.single_add]

omit [DecidableEq Λ] [DecidableEq X] in
/-- The scalars of `a` in the matrix-unit system. -/
theorem exists_coef (μ : Option Λ) {a : T} (ha : a ∈ S.AO μ) :
    ∃ c : (M μ).P → (M μ).P → k, ∀ p p', (M μ).row p * a * (M μ).col p' =
      if (M μ).blk p = (M μ).blk p' then c p p' • (M μ).pb ((M μ).blk p) else 0 := by
  choose c hc using (M μ).scalar a ha
  exact ⟨c, hc⟩

omit [DecidableEq Λ] [DecidableEq X] in
theorem a_mul_col (μ : Option Λ) {a : T} {c : (M μ).P → (M μ).P → k}
    (hc : ∀ p p', (M μ).row p * a * (M μ).col p' =
      if (M μ).blk p = (M μ).blk p' then c p p' • (M μ).pb ((M μ).blk p) else 0) (p' : (M μ).P) :
    a * (M μ).col p' = ∑ p, if (M μ).blk p = (M μ).blk p' then c p p' • (M μ).col p else 0 := by
  rw [← one_mul (a * _), ← (M μ).sum_col_row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (M μ).col p * (M μ).row p * (a * (M μ).col p') =
    (M μ).col p * ((M μ).row p * a * (M μ).col p') by simp only [mul_assoc], hc]
  split_ifs
  · rw [mul_smul_comm, (M μ).col_pb]
  · rw [mul_zero]

omit [DecidableEq Λ] [DecidableEq X] in
theorem row_mul_a (μ : Option Λ) {a : T} {c : (M μ).P → (M μ).P → k}
    (hc : ∀ p p', (M μ).row p * a * (M μ).col p' =
      if (M μ).blk p = (M μ).blk p' then c p p' • (M μ).pb ((M μ).blk p) else 0) (p : (M μ).P)
    (v : T) :
    (M μ).row p * (a * v) =
      ∑ p', if (M μ).blk p = (M μ).blk p' then c p p' • ((M μ).row p' * v) else 0 := by
  have : a * v = ∑ p', a * (M μ).col p' * ((M μ).row p' * v) := by
    calc a * v = a * ((∑ p', (M μ).col p' * (M μ).row p') * v) := by
          rw [(M μ).sum_col_row, one_mul]
      _ = _ := by rw [Finset.sum_mul, Finset.mul_sum]; simp only [mul_assoc]
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [show (M μ).row p * (a * (M μ).col p' * ((M μ).row p' * v)) =
    (M μ).row p * a * (M μ).col p' * ((M μ).row p' * v) by simp only [mul_assoc], hc]
  split_ifs with h
  · rw [smul_mul_assoc, h, ← mul_assoc, (M μ).pb_row]
  · rw [zero_mul]

theorem sComp_smul (μ : Option Λ) {a : T} (ha : a ∈ S.AO μ) {v : T} :
    S.sComp M L μ (a * v) = a • S.sComp M L μ v := by
  obtain ⟨c, hc⟩ := S.exists_coef M μ ha
  funext b; ext t
  rw [Pi.smul_apply, Finsupp.smul_apply, sComp_apply, sComp_apply, smul_eq_mul, Finset.mul_sum]
  have hk : ∀ p, S.kap M L μ b ((M μ).row p * (a * v)) t = ∑ p', if (M μ).blk p = (M μ).blk p'
      then c p p' * S.kap M L μ b ((M μ).row p' * v) t else 0 := by
    intro p
    rw [S.row_mul_a M μ hc, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p' _ => ?_
    split_ifs <;> simp
  set F : (M μ).P → (M μ).P → T := fun p p' => if (M μ).blk p = b ∧ (M μ).blk p' = b then
    (c p p' * S.kap M L μ b ((M μ).row p' * v) t) • (M μ).col p else 0
  calc _ = ∑ p, ∑ p', F p p' := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hk]
        by_cases h : (M μ).blk p = b
        · simp only [h, ite_true, Finset.sum_smul]
          refine Finset.sum_congr rfl fun p' _ => ?_
          by_cases h' : (M μ).blk p' = b
          · simp [F, h, h']
          · have : ¬ b = (M μ).blk p' := fun e => h' e.symm
            simp [F, h, h', this]
        · simp [F, h]
    _ = ∑ p', ∑ p, F p p' := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun p' _ => ?_
        by_cases h' : (M μ).blk p' = b
        · simp only [h', ite_true, mul_smul_comm, S.a_mul_col M μ hc, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : (M μ).blk p = b
          · simp [F, h, h', smul_smul, mul_comm]
          · simp [F, h, h']
        · simp [F, h']

theorem sMap_smul (μ : Option Λ) {a : T} (ha : a ∈ S.AO μ) {v : T} :
    S.sMap M L μ (a * v) = a • S.sMap M L μ v := by
  change Pi.single μ _ = a • Pi.single μ _
  rw [S.sComp_smul M L μ ha]
  funext μ'
  by_cases h : μ' = μ
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem lc_tens {I : Type*} (f : I → T) (x : I →₀ k) (c : T) :
    Finsupp.linearCombination T f (tens x c) = c * Finsupp.linearCombination k f x := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, tens,
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_eq_mul, smul_mul_assoc, mul_smul_comm]

theorem row_mul_mem_W {μ : Option Λ} {v : T} (hv : v ∈ S.Lsub L μ) (p : (M μ).P) :
    (M μ).row p * v ∈ S.W M L μ ((M μ).blk p) :=
  ⟨S.AO_mul_mem_Lsub L ((M μ).row_mem p) hv, by rw [← mul_assoc, (M μ).pb_row]⟩

/-- The index set of the decomposition. -/
abbrev J : Type _ := Σ μ : Option Λ, Σ b : (M μ).B, S.Ix M L μ b

/-- The `j`-th coordinate. -/
def ev (D : S.NT M L) (j : S.J M L) : T := D j.1 j.2.1 j.2.2

theorem ev_smul (t : T) (D : S.NT M L) (j : S.J M L) : S.ev M L (t • D) j = t * S.ev M L D j :=
  rfl

/-- The basis vector of index `j`. -/
noncomputable def ellJ (j : S.J M L) : T := S.ell M L j.1 j.2.1 j.2.2

theorem pb_mul_ell (μ : Option Λ) (b : (M μ).B) (t : S.Ix M L μ b) :
    (M μ).pb b * S.ell M L μ b t = S.ell M L μ b t := (S.ell_mem M L μ b t).2

open scoped Classical in
theorem ev_sMap_ell (j j' : S.J M L) :
    S.ev M L (S.sMap M L j.1 (S.ellJ M L j)) j' =
      if j' = j then (M j.1).pb j.2.1 else 0 := by
  obtain ⟨μ, b, t⟩ := j
  obtain ⟨μ', b', t'⟩ := j'
  by_cases hμ : μ' = μ
  · subst hμ
    simp only [ev, sMap, ellJ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_eq_same, sComp_apply]
    have hrow : ∀ p, (M μ').row p * S.ell M L μ' b t =
        if p = (M μ').fst b then S.ell M L μ' b t else 0 := by
      intro p
      rw [← S.pb_mul_ell M L μ' b t, ← mul_assoc, (M μ').row_mul_pb]
      split_ifs <;> simp [S.pb_mul_ell]
    simp only [hrow]
    rw [Finset.sum_eq_single ((M μ').fst b) (fun p _ hp => by simp [hp]) (by simp)]
    simp only [↓reduceIte, (M μ').blk_fst, (M μ').col_fst]
    by_cases hb : b = b'
    · subst hb
      simp only [↓reduceIte]
      rw [S.kap_of_mem M L (S.ell_mem M L μ' b t)]
      have : (⟨S.ell M L μ' b t, S.ell_mem M L μ' b t⟩ : S.W M L μ' b) = S.bW M L μ' b t := rfl
      rw [this, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases ht : t = t'
      · subst ht; simp
      · simp [ht, Ne.symm ht]
    · simp [hb, Ne.symm hb]
  · simp [ev, sMap, hμ]

section Fin

variable [Fintype Λ]

/-- `Φ : ⊕ T p_b → T`, `(xⱼ) ↦ Σ xⱼ ℓⱼ`. -/
noncomputable def Phi : S.NT M L →ₗ[T] T :=
  ∑ μ, ∑ b, Finsupp.linearCombination T (S.ell M L μ b) ∘ₗ
    (LinearMap.proj (R := T) (φ := fun b : (M μ).B => S.Ix M L μ b →₀ T) b) ∘ₗ
    (LinearMap.proj (R := T) (φ := fun μ : Option Λ => (b : (M μ).B) → (S.Ix M L μ b →₀ T)) μ)

theorem Phi_apply (D : S.NT M L) :
    S.Phi M L D = ∑ μ, ∑ b, Finsupp.linearCombination T (S.ell M L μ b) (D μ b) := by
  simp [Phi, LinearMap.sum_apply]

theorem Phi_sMap {μ : Option Λ} {v : T} (hv : v ∈ S.Lsub L μ) : S.Phi M L (S.sMap M L μ v) = v := by
  rw [Phi_apply, Finset.sum_eq_single μ (fun μ' _ h => by
    simp [sMap, Pi.single_eq_of_ne h]) (by simp)]
  simp only [sMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_eq_same]
  simp only [sComp, map_sum, apply_ite (Finsupp.linearCombination T (S.ell M L μ _)), map_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [← one_mul v, ← (M μ).sum_col_row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [lc_tens, S.sum_kap M L (S.row_mul_mem_W M L hv p),
    mul_assoc]


end Fin

end Decomp

/-- **Bergman's decomposition of `Tg`**: for an idempotent `g`, `Tg ≅ ⊕ⱼ T p_{bⱼ}` (finitely many
factor projectives), elementwise. -/
theorem exists_isDecomp [Finite Λ] (M : ∀ μ, S.MUS μ) (g : T)
    (hg : IsIdempotentElem g) :
    ∃ (n : ℕ) (u v : Fin n → T) (q : Fin n → Σ μ, (M μ).B),
      IsDecomp g u v (fun j => (M (q j).1).pb (q j).2) := by
  classical
  have := Fintype.ofFinite Λ
  set L : Submodule T T := Submodule.span T {g}
  have hs : ∀ μ, ∀ a ∈ S.AO μ, ∀ ℓ ∈ S.Lsub L μ, S.sMap M L μ (a * ℓ) = a • S.sMap M L μ ℓ :=
    fun μ a ha _ _ => S.sMap_smul M L μ ha
  set σ := S.sigma L (S.sMap M L) hs
  have hgM : g ∈ S.Msub L := by rw [S.Msub_eq L]; exact Submodule.mem_span_singleton_self g
  set D := σ ⟨g, hgM⟩ with hD
  have hmemL : ∀ j : S.J M L, S.ellJ M L j * g = S.ellJ M L j := by
    intro j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (S.ell_mem M L j.1 j.2.1 j.2.2).1.1
    change S.ell M L j.1 j.2.1 j.2.2 * g = S.ell M L j.1 j.2.1 j.2.2
    rw [← ha, smul_eq_mul, mul_assoc, hg.eq]
  have hmemLsub : ∀ j : S.J M L, S.ellJ M L j ∈ S.Lsub L j.1 :=
    fun j => (S.ell_mem M L j.1 j.2.1 j.2.2).1
  have key : ∀ j j' : S.J M L, S.ellJ M L j * S.ev M L D j' =
      if j' = j then (M j.1).pb j.2.1 else 0 := by
    intro j j'
    rw [← ev_smul, ← map_smul]
    have : S.ellJ M L j • (⟨g, hgM⟩ : S.Msub L) =
        ⟨S.ellJ M L j, S.Lsub_le_Msub L j.1 (hmemLsub j)⟩ :=
      Subtype.ext (by simp [smul_eq_mul, hmemL])
    rw [this, S.sigma_apply_of_mem L (S.sMap M L) hs (hmemLsub j), ev_sMap_ell]
  have hne : ∀ j : S.J M L, S.ev M L D j ≠ 0 := by
    intro j h0
    have := key j j
    rw [h0, mul_zero] at this
    simp only [↓reduceIte] at this
    apply S.ell_ne_zero M L j.1 j.2.1 j.2.2
    rw [← S.pb_mul_ell, ← this, zero_mul]
  have hfin : ∀ μ b, Finite (S.Ix M L μ b) := by
    intro μ b
    refine Finite.of_injective (fun t => (⟨t, Finsupp.mem_support_iff.2 (hne ⟨μ, b, t⟩)⟩ :
      (D μ b).support)) ?_
    intro t t' h
    exact congrArg Subtype.val h
  have : ∀ μ b, Fintype (S.Ix M L μ b) := fun μ b => Fintype.ofFinite _
  -- `Φ ∘ σ = id`
  have hPhi : ∀ x (hx : x ∈ S.Msub L), S.Phi M L (σ ⟨x, hx⟩) = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 hx
        rw [S.sigma_apply_of_mem L (S.sMap M L) hs hμ]
        exact S.Phi_sMap M L hμ
    | zero => change S.Phi M L (σ 0) = 0; simp
    | add x y hx hy ihx ihy =>
        change S.Phi M L (σ (⟨x, hx⟩ + ⟨y, hy⟩)) = x + y
        rw [map_add, map_add, ihx, ihy]
    | smul a x hx ih =>
        change S.Phi M L (σ (a • ⟨x, hx⟩)) = a • x
        rw [map_smul, map_smul, ih]
  have hsum : ∑ j : S.J M L, S.ev M L D j * S.ellJ M L j = g := by
    rw [← hPhi g hgM, Phi_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    rfl
  have hgD : g • D = D := by
    rw [hD, ← map_smul]
    congr 1
    exact Subtype.ext (by simp [hg.eq])
  set e := Fintype.equivFin (S.J M L)
  refine ⟨Fintype.card (S.J M L), fun i => S.ev M L D (e.symm i) * (M (e.symm i).1).pb (e.symm i).2.1,
    fun i => S.ellJ M L (e.symm i), fun i => ⟨(e.symm i).1, (e.symm i).2.1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rw [← mul_assoc, ← ev_smul, hgD]
  · intro i
    rw [mul_assoc, (M _).pb_idem]
  · intro i
    exact S.pb_mul_ell M L _ _ _
  · intro i
    exact hmemL _
  · intro i j
    rw [← mul_assoc, key]
    by_cases hij : i = j
    · subst hij; simp [(M _).pb_idem]
    · have : e.symm j ≠ e.symm i := fun h => hij (e.symm.injective h).symm
      simp [this, hij]
  · rw [← hsum, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    congr 1
    exact S.pb_mul_ell M L _ _ _


/-! ### Constructing matrix-unit systems -/

section Build

variable {S}

/-- The matrix-unit system of `R₀ = span E` (`μ = none`): one block per idempotent. -/
def MUS.ofE {ι' : Type} [DecidableEq ι'] [Fintype ι'] {α' : Alph ι' Λ X} (S' : Str α' k T) :
    S'.MUS none where
  B := ι'
  P := ι'
  blk := id
  fst := id
  pb := S'.E
  row := S'.E
  col := S'.E
  row_mem p := Submodule.subset_span ⟨p, rfl⟩
  blk_fst _ := rfl
  col_fst _ := rfl
  row_col p p' := by rw [S'.E_mul_E]; rfl
  sum_col_row := by simp only [S'.E_mul_E, ↓reduceIte, S'.sum_E]
  scalar a ha p p' := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine ⟨if p = i then 1 else 0, ?_⟩
        simp only [S'.E_mul_E, id]
        by_cases h1 : p = i <;> by_cases h2 : i = p' <;> simp [h1, h2, S'.E_mul_E]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
        refine ⟨c + d, ?_⟩
        rw [mul_add, add_mul, hc, hd]; split_ifs <;> simp [add_smul]
    | smul r x _ hx =>
        obtain ⟨c, hc⟩ := hx
        refine ⟨r * c, ?_⟩
        rw [mul_smul_comm, smul_mul_assoc, hc]; split_ifs <;> simp [smul_smul]

/-- Transport an algebra-level system along `β : A → T` with image `A_μ`. -/
def MUS.ofAMU {μ : Option Λ} {A : Type*} [Ring A] [Algebra k A] (β : A →ₐ[k] T)
    (hAO : ∀ a, a ∈ S.AO μ ↔ ∃ x, β x = a) (U : AMU k A) : S.MUS μ where
  B := U.B
  P := U.P
  blk := U.blk
  fst := U.fst
  pb b := β (U.pb b)
  row p := β (U.row p)
  col p := β (U.col p)
  row_mem p := (hAO _).2 ⟨_, rfl⟩
  blk_fst := U.blk_fst
  col_fst b := by rw [U.col_fst]
  row_col p p' := by rw [← map_mul, U.row_col]; split_ifs <;> simp
  sum_col_row := by simp only [← map_mul, ← map_sum, U.sum_col_row, map_one]
  scalar a ha p p' := by
    obtain ⟨x, rfl⟩ := (hAO a).1 ha
    obtain ⟨c, hc⟩ := U.scalar x p p'
    refine ⟨c, ?_⟩
    rw [← map_mul, ← map_mul, hc]; split_ifs <;> simp

end Build

end Str

end Bergman

namespace CoprodWords

namespace NF

open Bergman

variable {ι : Type} {Λ X : Type*} [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι]
  [Fintype X] {α : Alph ι Λ X} {k : Type*} [Field k] {A : Λ → Type*} [∀ l, Ring (A l)]
  [∀ l, Algebra k (A l)] (H : HomBasis α k A) {S : Type*} [Ring S] [Algebra k S] [Nonempty Λ]
  (β : ∀ l, A l →ₐ[k] S) (E : ι → S) (hE : ∀ l i, β l (H.B l (.inl i)) = E i)
  (γ : S →ₐ[k] Module.End k (N α k)) (hγ : ∀ l a, γ (β l a) = rho H l a)
  (hgen : Algebra.adjoin k (⋃ l, Set.range (β l)) = ⊤)

omit [DecidableEq X] in
theorem mem_AO_some (l : Λ) (a : S) :
    a ∈ (toStr H β E hE γ hγ hgen).AO (some l) ↔ ∃ x, β l x = a := by
  change a ∈ Bergman.gensOf (k := k) α E (lv H β) l ↔ _
  rw [gensOf_eq_range H β E hE l]
  simp

/-- The matrix-unit systems of the coproduct, from systems on the factors. -/
noncomputable def mus (hA : ∀ l, AMU k (A l)) :
    ∀ μ, (toStr H β E hE γ hγ hgen).MUS μ
  | none => Str.MUS.ofE _
  | some l => Str.MUS.ofAMU (β l) (mem_AO_some H β E hE γ hγ hgen l) (hA l)

/-- The type of a basic summand: `E i` or `β l (p_b)`. -/
def pieceOf (hA : ∀ l, AMU k (A l)) :
    (Σ μ, ((mus H β E hE γ hγ hgen hA) μ).B) → ι ⊕ Σ l, (hA l).B
  | ⟨none, i⟩ => .inl i
  | ⟨some l, b⟩ => .inr ⟨l, b⟩

omit [DecidableEq X] [Fintype X] in
include hE hγ hgen in
/-- **Every principal left ideal `Sg` (`g` idempotent) of the coproduct is a finite direct sum of
copies of `S Eᵢ` and `S β_l(p_b)`** (Bergman). -/
theorem exists_isDecomp [Finite Λ] [Finite X] (hA : ∀ l, AMU k (A l)) (g : S)
    (hg : IsIdempotentElem g) :
    ∃ (n : ℕ) (u v : Fin n → S) (q : Fin n → ι ⊕ Σ l, (hA l).B),
      CornerScalar.IsDecomp g u v (fun j => Sum.elim E (fun x => β x.1 ((hA x.1).pb x.2)) (q j)) := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨n, u, v, q, hd⟩ := (toStr H β E hE γ hγ hgen).exists_isDecomp
    (mus H β E hE γ hγ hgen hA) g hg
  refine ⟨n, u, v, fun j => pieceOf H β E hE γ hγ hgen hA (q j), ?_⟩
  convert hd using 1
  funext j
  dsimp only
  generalize q j = x
  obtain ⟨_ | l, b⟩ := x <;> rfl

end NF

end CoprodWords

end DartLean
