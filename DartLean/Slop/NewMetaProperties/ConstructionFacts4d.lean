module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # Construction facts, matrix rings and column-finite matrices (C9, I1)

* **C9** `P_77_left_matrix`, `P_77_right_matrix`: `R` left (right) serial `⟹` `Mₙ(R)` left
  (right) serial. If `R = ⊕ᵢ fᵢ` with uniserial left ideals `fᵢ`, then `Mₙ(R) = ⊕_{i,j} Lᵢⱼ` with
  `Lᵢⱼ` the matrices supported on column `j` with entries in `fᵢ`; the left ideals inside `Lᵢⱼ`
  are exactly the `L(W)ⱼ` for left ideals `W ≤ fᵢ`, so `Lᵢⱼ` is uniserial.
* **I1** `not_P_79_left_end`, `not_P_79_right_end`, `not_P_79_left_CFM`, `not_P_79_right_CFM`:
  for a nontrivial ring `A` and an infinite index set `ι`, `E = End_A(A^{(ι)})` is neither left
  nor right FPF. `End_A(_A A^{(ι)}) ≅ CFM_ι(Aᵐᵒᵖ)`, so with `A = Rᵐᵒᵖ` this is DaRT's
  `CFM(R)` (`ConstructionFacts4.CFM R`). The f.g. faithful left module `A^{(ι)}` (the first
  column) and the f.g. faithful right module `Hom_A(A^{(ι)}, A)` (the first row) are not
  generators: a surjection onto `E` would write `1` as a finite sum of maps factoring through
  `A`, i.e. of finite rank.
-/

namespace DartLean

namespace ConstructionFacts4

universe u

open Matrix

/-! ### C9: serial rings and matrix rings -/

section C9

variable {R : Type u} [Ring R] {n : ℕ}

/-- The left ideal of `Mₙ(R)` of matrices supported on column `j` with entries in `I`. -/
def colIdeal (I : Ideal R) (j : Fin n) : Ideal (Matrix (Fin n) (Fin n) R) where
  carrier := {X | (∀ a, X a j ∈ I) ∧ ∀ a b, b ≠ j → X a b = 0}
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    exact ⟨fun a => I.add_mem (hX1 a) (hY1 a), fun a b hb => by simp [hX2 a b hb, hY2 a b hb]⟩
  zero_mem' := ⟨fun a => I.zero_mem, fun a b _ => rfl⟩
  smul_mem' := by
    rintro Y X ⟨hX1, hX2⟩
    refine ⟨fun a => ?_, fun a b hb => ?_⟩
    · simp only [smul_eq_mul, Matrix.mul_apply]
      exact Submodule.sum_mem _ fun c _ => I.smul_mem _ (hX1 c)
    · simp [smul_eq_mul, Matrix.mul_apply, hX2 _ b hb]

theorem colIdeal_mono {I I' : Ideal R} (h : I ≤ I') (j : Fin n) : colIdeal I j ≤ colIdeal I' j :=
  fun _ hX => ⟨fun a => h (hX.1 a), hX.2⟩

theorem single_mem_colIdeal {I : Ideal R} {r : R} (hr : r ∈ I) (a j : Fin n) :
    single a j r ∈ colIdeal I j := by
  refine ⟨fun c => ?_, fun c b hb => ?_⟩
  · by_cases hc : a = c
    · subst hc; simpa using hr
    · simp [hc]
  · simp [Ne.symm hb]

/-- The column-`j` entries of a left ideal `J`, as a left ideal of `R`. -/
def colEntries (J : Ideal (Matrix (Fin n) (Fin n) R)) (j : Fin n) : Ideal R :=
  Ideal.span {r | ∃ X ∈ J, ∃ a, X a j = r}

/-- A left ideal inside `colIdeal I j` is `colIdeal W j` for `W` its column entries. -/
theorem eq_colIdeal_of_le {J : Ideal (Matrix (Fin n) (Fin n) R)} {I : Ideal R} {j : Fin n}
    (hJ : J ≤ colIdeal I j) : J = colIdeal (colEntries J j) j ∧ colEntries J j ≤ I := by
  classical
  -- the entries `w` with every `single a j w ∈ J`
  let V : Ideal R :=
    { carrier := {w | ∀ a, single a j w ∈ J}
      add_mem' := fun {w w'} hw hw' a => by simpa [single_add] using J.add_mem (hw a) (hw' a)
      zero_mem' := fun a => by simp
      smul_mem' := fun r w hw a => by
        have := J.smul_mem (single a a r) (hw a)
        rwa [smul_eq_mul, single_mul_single_same] at this }
  have hWV : colEntries J j ≤ V := by
    rw [colEntries, Ideal.span_le]
    rintro _ ⟨X, hX, a0, rfl⟩ a
    have hmem := J.smul_mem (single a a0 1) hX
    have : single a a0 (1 : R) * X = single a j (X a0 j) := by
      ext c b
      rw [Matrix.mul_apply, Finset.sum_eq_single a0 (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
      by_cases hc : a = c
      · subst hc
        by_cases hb : b = j
        · subst hb; simp
        · simp [(hJ hX).2 a0 b hb, Ne.symm hb]
      · simp [hc]
    rwa [smul_eq_mul, this] at hmem
  refine ⟨le_antisymm (fun X hX => ⟨fun a => Ideal.subset_span ⟨X, hX, a, rfl⟩,
    (hJ hX).2⟩) (fun X hX => ?_), ?_⟩
  · rw [matrix_eq_sum_single X]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : b = j
    · subst hb; exact hWV (hX.1 a) a
    · rw [hX.2 a b hb, single_zero]; exact J.zero_mem
  · rw [colEntries, Ideal.span_le]
    rintro _ ⟨X, hX, a, rfl⟩
    exact (hJ hX).1 a

/-- **C9 (left).** `R` left serial `⟹` `Mₙ(R)` left serial. -/
theorem P_77_left_matrix (h : P_77.left R) :
    P_77.left (Matrix (Fin n) (Fin n) R) := by
  classical
  obtain ⟨ι, f, hind, hsup, hchain⟩ := h
  refine ⟨ι × Fin n, fun p => colIdeal (f p.1) p.2, ?_, ?_, ?_⟩
  · -- independence
    rw [iSupIndep_def]
    rintro ⟨i, j⟩
    let P : Ideal (Matrix (Fin n) (Fin n) R) :=
      { carrier := {X | ∀ c, X c j ∈ ⨆ (i' : ι) (_ : i' ≠ i), f i'}
        add_mem' := fun hX hY c => Submodule.add_mem _ (hX c) (hY c)
        zero_mem' := fun c => Submodule.zero_mem _
        smul_mem' := fun Y X hX c => by
          simp only [smul_eq_mul, Matrix.mul_apply]
          exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (hX d) }
    have hle : (⨆ (q : ι × Fin n) (_ : q ≠ (i, j)), colIdeal (f q.1) q.2) ≤ P := by
      refine iSup₂_le fun ⟨i', j'⟩ hq X hX c => ?_
      by_cases hj : j' = j
      · subst hj
        have hi : i' ≠ i := fun hi => hq (by rw [hi])
        exact (le_iSup₂ (f := fun (i'' : ι) (_ : i'' ≠ i) => f i'') i' hi) (hX.1 c)
      · rw [hX.2 c j (Ne.symm hj)]; exact Submodule.zero_mem _
    refine Disjoint.mono_right hle ?_
    rw [Submodule.disjoint_def]
    intro X hX hXP
    ext a b
    by_cases hb : b = j
    · subst hb
      have hd := (iSupIndep_def.mp hind i)
      exact (Submodule.disjoint_def.mp hd) _ (hX.1 a) (hXP a)
    · exact hX.2 a b hb
  · -- the sum is everything
    rw [eq_top_iff]
    let V : Ideal R :=
      { carrier := {r | ∀ a j, single a j r ∈ ⨆ p : ι × Fin n, colIdeal (f p.1) p.2}
        add_mem' := fun {r s} hr hs a j => by
          simpa [single_add] using Submodule.add_mem _ (hr a j) (hs a j)
        zero_mem' := fun a j => by simp
        smul_mem' := fun s r hr a j => by
          have := Submodule.smul_mem _ (single a a s) (hr a j)
          rwa [smul_eq_mul, single_mul_single_same] at this }
    have hV : (⊤ : Ideal R) ≤ V := by
      rw [← hsup]
      refine iSup_le fun i r hr a j => ?_
      exact (le_iSup (fun p : ι × Fin n => colIdeal (f p.1) p.2) (i, j))
        (single_mem_colIdeal hr a j)
    intro X _
    rw [matrix_eq_sum_single X]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      hV Submodule.mem_top a b
  · -- uniseriality
    rintro ⟨i, j⟩ J K hJ hK
    obtain ⟨hJe, hJle⟩ := eq_colIdeal_of_le hJ
    obtain ⟨hKe, hKle⟩ := eq_colIdeal_of_le hK
    rcases hchain i _ _ hJle hKle with h | h
    · left; rw [hJe, hKe]; exact colIdeal_mono h j
    · right; rw [hJe, hKe]; exact colIdeal_mono h j

/-- **C9 (right).** `R` right serial `⟹` `Mₙ(R)` right serial, via
`Mₙ(Rᵐᵒᵖ) ≃+* Mₙ(R)ᵐᵒᵖ`. -/
theorem P_77_right_matrix (h : P_77.right R) :
    P_77.right (Matrix (Fin n) (Fin n) R) :=
  P_77.well_defined RingEquiv.mopMatrix (P_77_left_matrix (R := Rᵐᵒᵖ) h)

end C9

/-! ### I1: column-finite matrices are never FPF -/

section I1

variable (A : Type u) [Ring A] (ι : Type u)

/-- `Hom_A(A^{(ι)}, A)`, the "first row" right module over `End_A(A^{(ι)})` (a type synonym,
so that the right action `φ · f = φ ∘ f` is the only scalar action in sight). -/
def RowMod : Type u := (ι →₀ A) →ₗ[A] A

noncomputable instance : AddCommGroup (RowMod A ι) :=
  inferInstanceAs (AddCommGroup ((ι →₀ A) →ₗ[A] A))

variable {A ι}

local notation "𝔼" => Module.End A (ι →₀ A)

/-- The underlying linear functional. -/
def RowMod.toLin (φ : RowMod A ι) : (ι →₀ A) →ₗ[A] A := φ

/-- A linear functional as an element of `RowMod`. -/
def RowMod.ofLin (φ : (ι →₀ A) →ₗ[A] A) : RowMod A ι := φ

@[simp] theorem RowMod.toLin_ofLin (φ : (ι →₀ A) →ₗ[A] A) : (RowMod.ofLin φ).toLin = φ := rfl

theorem RowMod.ext {φ ψ : RowMod A ι} (h : ∀ v, φ.toLin v = ψ.toLin v) : φ = ψ :=
  LinearMap.ext h

noncomputable instance : Module (Module.End A (ι →₀ A))ᵐᵒᵖ (RowMod A ι) where
  smul f φ := RowMod.ofLin (φ.toLin.comp f.unop)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ φ := RowMod.ext fun _ => map_add φ.toLin _ _
  zero_smul φ := RowMod.ext fun _ => map_zero φ.toLin

@[simp] theorem RowMod.toLin_smul (f : (Module.End A (ι →₀ A))ᵐᵒᵖ) (φ : RowMod A ι)
    (v : ι →₀ A) : (f • φ).toLin v = φ.toLin (f.unop v) := rfl

/-- The finite-rank obstruction: over an infinite index set, the identity of `A^{(ι)}` is not a
finite sum `v ↦ Σₖ cₖ(v) • wₖ`. -/
theorem not_finite_rank_identity [Nontrivial A] [Infinite ι] {n : ℕ}
    (c : Fin n → (ι →₀ A) →ₗ[A] A) (w : Fin n → ι →₀ A) (h : ∀ v, v = ∑ k, c k v • w k) :
    False := by
  classical
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (Finset.univ.biUnion fun k => (w k).support)
  have := congrArg (fun v => v j) (h (Finsupp.single j 1))
  simp only [Finsupp.single_eq_same, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  rw [Finset.sum_eq_zero fun k _ => ?_] at this
  · exact one_ne_zero this
  · have : j ∉ (w k).support := fun hk => hj (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩)
    rw [Finsupp.notMem_support_iff.mp this, mul_zero]

/-- **I1 (left).** `End_A(A^{(ι)})` (`A` nontrivial, `ι` infinite) is not left FPF: `A^{(ι)}` is
a f.g. faithful left module that is not a generator. -/
theorem not_P_79_left_end [Nontrivial A] [Infinite ι] (i₀ : ι) :
    ¬ P_79.left (Module.End A (ι →₀ A)) := by
  classical
  intro hP
  let e₀ : ι →₀ A := Finsupp.single i₀ 1
  -- `r w` sends `e₀` to `w`
  let r : (ι →₀ A) → 𝔼 := fun w => (FunLike.evalLinearMap A (ι →₀ A) i₀).smulRight w
  have hr : ∀ w x, r w x = x i₀ • w := fun w x => rfl
  have hre : ∀ w, r w • e₀ = w := fun w => by
    change r w e₀ = w; rw [hr]; simp [e₀]
  have hfin : Module.Finite 𝔼 (ι →₀ A) :=
    ⟨⟨{e₀}, by
      rw [eq_top_iff]; intro v _
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨r v, hre v⟩⟩⟩
  have hfaith : FaithfulSMul 𝔼 (ι →₀ A) := ⟨fun h => LinearMap.ext h⟩
  obtain ⟨n, F, hF⟩ := hP (ι →₀ A) hfin hfaith
  obtain ⟨w, hw⟩ := hF 1
  let c : Fin n → 𝔼 := fun k => F (LinearMap.single 𝔼 (fun _ => ι →₀ A) k e₀)
  have hsum : (1 : 𝔼) = ∑ k, r (w k) * c k := by
    rw [← hw]
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Pi.single k (w k) = r (w k) • LinearMap.single 𝔼 (fun _ => ι →₀ A) k e₀ := by
      rw [← map_smul, hre]; rfl
    rw [this, map_smul, smul_eq_mul]
  refine not_finite_rank_identity
    (fun k => FunLike.evalLinearMap A (ι →₀ A) i₀ ∘ₗ c k) w fun v => ?_
  have := congrArg (fun g : 𝔼 => g v) hsum
  simp only [one_apply_eq_self, LinearMap.coe_sum, Finset.sum_apply,
    mul_apply_eq_comp] at this
  exact this

/-- **I1 (right).** `End_A(A^{(ι)})` (`A` nontrivial, `ι` infinite) is not right FPF:
`Hom_A(A^{(ι)}, A)` is a f.g. faithful right module that is not a generator. -/
theorem not_P_79_right_end [Nontrivial A] [Infinite ι] (i₀ : ι) :
    ¬ P_79.right (Module.End A (ι →₀ A)) := by
  classical
  intro hP
  let e₀ : ι →₀ A := Finsupp.single i₀ 1
  let π₀ : RowMod A ι := RowMod.ofLin (FunLike.evalLinearMap A (ι →₀ A) i₀)
  -- `s φ = v ↦ φ v • e₀`, so `π₀ ∘ s φ = φ`
  let s : RowMod A ι → 𝔼 := fun φ => LinearMap.smulRight φ.toLin e₀
  have hs : ∀ φ : RowMod A ι, MulOpposite.op (s φ) • π₀ = φ := fun φ =>
    RowMod.ext fun v => by rw [RowMod.toLin_smul]; simp [s, e₀, π₀]
  have hfin : Module.Finite 𝔼ᵐᵒᵖ (RowMod A ι) :=
    ⟨⟨{π₀}, by
      rw [eq_top_iff]; intro φ _
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨MulOpposite.op (s φ), hs φ⟩⟩⟩
  have hfaith : FaithfulSMul 𝔼ᵐᵒᵖ (RowMod A ι) := ⟨fun {f g} h => by
    apply MulOpposite.unop_injective
    apply LinearMap.ext; intro v
    ext i
    simpa using congrArg (fun φ : RowMod A ι => φ.toLin v)
      (h (RowMod.ofLin (FunLike.evalLinearMap A (ι →₀ A) i)))⟩
  obtain ⟨n, F, hF⟩ := hP (RowMod A ι) hfin hfaith
  obtain ⟨w, hw⟩ := hF (MulOpposite.op 1)
  let d : Fin n → 𝔼 := fun k => (F (LinearMap.single 𝔼ᵐᵒᵖ (fun _ => RowMod A ι) k π₀)).unop
  have hsum : (1 : 𝔼) = ∑ k, d k * s (w k) := by
    apply MulOpposite.op_injective
    rw [← hw]
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum, Finset.op_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Pi.single k (w k) =
        MulOpposite.op (s (w k)) • LinearMap.single 𝔼ᵐᵒᵖ (fun _ => RowMod A ι) k π₀ := by
      rw [← map_smul, hs]; rfl
    rw [this, map_smul, smul_eq_mul, MulOpposite.op_mul, MulOpposite.op_unop]
  refine not_finite_rank_identity (fun k => (w k).toLin) (fun k => d k e₀) fun v => ?_
  have := congrArg (fun g : 𝔼 => g v) hsum
  simp only [one_apply_eq_self, LinearMap.coe_sum, Finset.sum_apply,
    mul_apply_eq_comp] at this
  refine this.trans (Finset.sum_congr rfl fun k _ => ?_)
  change d k ((w k).toLin v • e₀) = _
  rw [map_smul]

/-- DaRT's column-finite matrix ring `CFM(R)` over `ℕ`: `End_{Rᵐᵒᵖ}((Rᵐᵒᵖ)^{(ℕ)}) ≅ CFM_ℕ(R)`
(an endomorphism of the left `Rᵐᵒᵖ`-module `(Rᵐᵒᵖ)^{(ℕ)}` is a column-finite matrix, composition
being matrix multiplication over `(Rᵐᵒᵖ)ᵐᵒᵖ = R`). For `R = ℚ` this is `RING_000015`. -/
abbrev CFM (R : Type u) [Ring R] : Type u := Module.End Rᵐᵒᵖ (ULift.{u} ℕ →₀ Rᵐᵒᵖ)

/-- **I1.** `CFM(R)` is not left FPF for any nontrivial ring `R`. -/
theorem not_P_79_left_CFM (R : Type u) [Ring R] [Nontrivial R] : ¬ P_79.left (CFM R) :=
  not_P_79_left_end (ULift.up 0)

/-- **I1.** `CFM(R)` is not right FPF for any nontrivial ring `R`. -/
theorem not_P_79_right_CFM (R : Type u) [Ring R] [Nontrivial R] : ¬ P_79.right (CFM R) :=
  not_P_79_right_end (ULift.up 0)

end I1

end ConstructionFacts4

end DartLean
