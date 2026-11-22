module

public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Jensen: a countably presented flat module has projective dimension `≤ 1`

C. U. Jensen, *On homological dimensions of rings with countably generated ideals*, Math. Scand.
**18** (1966) 97–105, **Lemma 2** (p. 98–100): if `0 → B → F → A → 0` is exact with `F` free on a
countable basis, `B` countably generated and `A` flat, then `l.dh A ≤ 1`.  Consequently
(**Theorem 1**, case `w.gl.dim R ≤ 1`) a ring whose left ideals are countably generated — in
particular a countable ring — with weak global dimension `≤ 1` has left global dimension `≤ 2`.

The proof follows Jensen's.  Write `F = ℕ →₀ R`, `φ : F → A`, `B = ker φ = span {b n}`.

* `exists_step` (Jensen's use of Bourbaki, *Algèbre* Ch. I §2 Ex. 23): for a finitely generated
  `C ≤ B`, flatness of `A` (the multi-relation equational criterion `IsFlat.exists_matrix`) gives
  an endomorphism `α` of `F` with `φ ∘ α = φ`, `α C = 0`, and `α - 1` landing in a finitely
  generated `D ≤ B` containing `C`.
* `stage` / `alpha`: iterating, `C₀ = 0`, `Cₙ₊₁ = Dₙ + R bₙ`, gives endomorphisms `αₙ` with
  `φ αₙ = φ`, `αₙ αₘ = αₙ` (`m < n`) and every `b ∈ B` killed by all late `αₙ`.
* `hasProjectiveDimensionLE_one_of_telescope`: then
  `0 → ⊕ₙ F --χ--> ⊕ₙ F --Ψ--> A → 0`, `χ(x)ₙ = xₙ - αₙ₋₁ xₙ₋₁`, `Ψ(x) = φ(∑ xₙ)`, is exact
  with free terms.
-/

namespace CountablyPresentedFlat

variable {R : Type u} [Ring R]

/-! ## The telescope -/

section Telescope

variable {M : Type u} [AddCommGroup M] [Module R M] {F : Type u} [AddCommGroup F] [Module R F]
  (φ : F →ₗ[R] M) (α : ℕ → F →ₗ[R] F)

/-- The shift `(xₙ)ₙ ↦ (0, α₀ x₀, α₁ x₁, …)`. -/
noncomputable def shift : (ℕ →₀ F) →ₗ[R] (ℕ →₀ F) :=
  Finsupp.lsum ℕ fun n ↦ Finsupp.lsingle (n + 1) ∘ₗ α n

/-- Jensen's `χ = 1 - shift`. -/
noncomputable def chi : (ℕ →₀ F) →ₗ[R] (ℕ →₀ F) := LinearMap.id - shift α

/-- Jensen's `Φ`, `(xₙ)ₙ ↦ φ (∑ xₙ)`. -/
noncomputable def psi : (ℕ →₀ F) →ₗ[R] M := Finsupp.lsum ℕ fun _ ↦ φ

theorem shift_single (n : ℕ) (v : F) :
    shift α (Finsupp.single n v) = Finsupp.single (n + 1) (α n v) := by
  simp [shift, Finsupp.lsum_single]

theorem chi_single (n : ℕ) (v : F) :
    chi α (Finsupp.single n v) = Finsupp.single n v - Finsupp.single (n + 1) (α n v) := by
  simp [chi, shift_single]

theorem psi_single (n : ℕ) (v : F) : psi φ (Finsupp.single n v) = φ v := by
  simp [psi, Finsupp.lsum_single]

theorem shift_apply_zero (x : ℕ →₀ F) : shift α x 0 = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m v => simp [shift_single]

theorem shift_apply_succ (x : ℕ →₀ F) (n : ℕ) : shift α x (n + 1) = α n (x n) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m v =>
    rw [shift_single]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

theorem chi_injective : Function.Injective (chi α) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : x = shift α x := by
    have := hx
    simp only [chi, LinearMap.sub_apply, LinearMap.id_apply] at this
    exact sub_eq_zero.mp this
  ext n
  induction n with
  | zero => rw [hx', shift_apply_zero]; rfl
  | succ n ih => rw [hx', shift_apply_succ, ih]; simp

theorem psi_surjective : Function.Surjective (psi φ) ↔ Function.Surjective φ := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := h m
    refine ⟨x.sum fun _ v ↦ v, ?_⟩
    simp [psi, Finsupp.lsum_apply, map_finsuppSum]
  · obtain ⟨v, rfl⟩ := h m
    exact ⟨Finsupp.single 0 v, psi_single φ 0 v⟩

theorem psi_apply (x : ℕ →₀ F) : psi φ x = φ (x.sum fun _ v ↦ v) := by
  simp [psi, Finsupp.lsum_apply, map_finsuppSum]

variable {φ α}

theorem psi_chi (hφα : ∀ n x, φ (α n x) = φ x) (x : ℕ →₀ F) : psi φ (chi α x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n v => simp [chi_single, psi_single, hφα]

/-- Pushing `v` from copy `n` to copy `n + k + 1` (using `αₙ₊ₖ ⋯ αₙ = αₙ₊ₖ`). -/
theorem single_sub_mem_range (hcomp : ∀ m n, m < n → ∀ x, α n (α m x) = α n x)
    (n k : ℕ) (v : F) :
    Finsupp.single n v - Finsupp.single (n + k + 1) (α (n + k) v) ∈ LinearMap.range (chi α) := by
  induction k with
  | zero => exact ⟨Finsupp.single n v, by simp [chi_single]⟩
  | succ k ih =>
    have h2 : Finsupp.single (n + k + 1) (α (n + k) v) -
        Finsupp.single (n + (k + 1) + 1) (α (n + (k + 1)) v) ∈ LinearMap.range (chi α) := by
      refine ⟨Finsupp.single (n + k + 1) (α (n + k) v), ?_⟩
      rw [chi_single, hcomp (n + k) (n + k + 1) (by omega)]
      congr 2
    have := add_mem ih h2
    simpa using this

theorem sub_single_mem_range (hcomp : ∀ m n, m < n → ∀ x, α n (α m x) = α n x)
    (s : ℕ) (x : ℕ →₀ F) (hs : ∀ n ∈ x.support, n ≤ s) :
    x - Finsupp.single (s + 1) (α s (x.sum fun _ v ↦ v)) ∈ LinearMap.range (chi α) := by
  classical
  have key : x - Finsupp.single (s + 1) (α s (x.sum fun _ v ↦ v)) =
      ∑ n ∈ x.support, (Finsupp.single n (x n) - Finsupp.single (s + 1) (α s (x n))) := by
    have h1 : Finsupp.single (s + 1) (α s (x.sum fun _ v ↦ v)) =
        x.sum fun _ v ↦ Finsupp.single (s + 1) (α s v) := by
      have := map_finsuppSum (Finsupp.lsingle (R := R) (s + 1) ∘ₗ α s) x fun _ v ↦ v
      simpa using this
    have h2 := Finsupp.sum_sub (f := x) (h₁ := fun n v ↦ Finsupp.single n v)
      (h₂ := fun _ v ↦ Finsupp.single (s + 1) (α s v))
    rw [h1, Finsupp.sum_single] at *
    rw [← h2]
    rfl
  rw [key]
  refine Submodule.sum_mem _ fun n hn ↦ ?_
  have h := single_sub_mem_range hcomp n (s - n) (x n)
  rwa [show n + (s - n) = s by have := hs n hn; omega] at h

/-- **Jensen's telescope.**  If `φ : F → M` is onto, the `αₙ` fix `φ`, satisfy `αₙ αₘ = αₙ` for
`m < n`, and eventually kill every element of `ker φ`, then `χ, Ψ` form an exact sequence
`0 → ⊕ F → ⊕ F → M → 0`. -/
theorem exact_chi_psi (hφα : ∀ n x, φ (α n x) = φ x)
    (hcomp : ∀ m n, m < n → ∀ x, α n (α m x) = α n x)
    (hkill : ∀ b ∈ LinearMap.ker φ, ∃ N, ∀ n, N ≤ n → α n b = 0) :
    Function.Exact (chi α) (psi φ) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · set s := y.support.sup id
    have hs : ∀ n ∈ y.support, n ≤ s := fun n hn ↦ Finset.le_sup (f := id) hn
    have h1 := sub_single_mem_range hcomp s y hs
    set w := α s (y.sum fun _ v ↦ v)
    have hw : w ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, hφα, ← psi_apply]; exact hy
    obtain ⟨N, hN⟩ := hkill w hw
    have h2 := single_sub_mem_range hcomp (s + 1) N w
    rw [hN _ (by omega), Finsupp.single_zero, sub_zero] at h2
    have := add_mem h1 h2
    simpa using this
  · rintro ⟨x, rfl⟩
    exact psi_chi hφα x

/-- **Jensen's Lemma 2, abstract form.** -/
theorem hasProjectiveDimensionLE_one_of_telescope [Module.Projective R (ℕ →₀ F)]
    (hφ : Function.Surjective φ) (hφα : ∀ n x, φ (α n x) = φ x)
    (hcomp : ∀ m n, m < n → ∀ x, α n (α m x) = α n x)
    (hkill : ∀ b ∈ LinearMap.ker φ, ∃ N, ∀ n, N ≤ n → α n b = 0) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 :=
  hasProjectiveDimensionLE_one_of_exact (chi α) (psi φ) (exact_chi_psi hφα hcomp hkill)
    (chi_injective α) ((psi_surjective φ).mpr hφ)

end Telescope

/-! ## The flatness step -/

section Step

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- The data produced by one flatness step. -/
def StepSpec (φ : (ℕ →₀ R) →ₗ[R] M) (C : Submodule R (ℕ →₀ R))
    (p : ((ℕ →₀ R) →ₗ[R] (ℕ →₀ R)) × Submodule R (ℕ →₀ R)) : Prop :=
  p.2.FG ∧ p.2 ≤ LinearMap.ker φ ∧ C ≤ p.2 ∧ (∀ x, φ (p.1 x) = φ x) ∧ (∀ c ∈ C, p.1 c = 0) ∧
    ∀ x, p.1 x - x ∈ p.2

/-- **The flatness step** (Jensen, proof of Lemma 2, via Bourbaki *Algèbre* I §2 Ex. 23): for a
finitely generated `C ≤ ker φ` with `M` flat there is an endomorphism `α` of `F = ℕ →₀ R` with
`φ ∘ α = φ`, `α C = 0`, and `α - 1` landing in a finitely generated `D` with `C ≤ D ≤ ker φ`. -/
theorem exists_step (hM : IsFlat R M) (φ : (ℕ →₀ R) →ₗ[R] M) (hφ : Function.Surjective φ)
    (C : Submodule R (ℕ →₀ R)) (hC : C.FG) (hCk : C ≤ LinearMap.ker φ) :
    ∃ p, StepSpec φ C p := by
  classical
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hC
  obtain ⟨μ, hμ⟩ := Finset.exists_nat_subset_range (Finset.univ.biUnion fun i ↦ (s i).support)
  set e : ℕ → (ℕ →₀ R) := fun j ↦ Finsupp.single j 1 with he
  have hsum : ∀ i, s i = ∑ j : Fin μ, s i j • e j := by
    intro i
    have hsub : (s i).support ⊆ Finset.range μ := fun j hj ↦
      hμ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
    conv_lhs => rw [← Finsupp.sum_single (s i)]
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ Finsupp.single_zero _),
      Finset.sum_range (fun j ↦ Finsupp.single j (s i j))]
    simp [he]
  have hrel : ∀ i, ∑ j : Fin μ, s i j • φ (e j) = 0 := by
    intro i
    have : φ (s i) = 0 := hCk (hs ▸ Submodule.subset_span ⟨i, rfl⟩)
    rw [hsum i, map_sum] at this
    simpa using this
  obtain ⟨k, B, z, hyB, hAB⟩ := hM.exists_matrix (fun i (j : Fin μ) ↦ s i j)
    (fun j ↦ φ (e j)) hrel
  choose zz hzz using fun l ↦ hφ (z l)
  set v : ℕ → (ℕ →₀ R) := fun j ↦
    if h : j < μ then ∑ l, B ⟨j, h⟩ l • zz l else e j with hv
  set α := Finsupp.linearCombination R v with hα
  set w : ℕ → (ℕ →₀ R) := fun j ↦ v j - e j with hw
  set D : Submodule R (ℕ →₀ R) := Submodule.span R (Set.range fun j : Fin μ ↦ w j) with hD
  have hve : ∀ j, φ (v j) = φ (e j) := by
    intro j
    by_cases h : j < μ
    · simp only [hv, h, ↓reduceDIte, map_sum, map_smul, hzz]
      exact (hyB ⟨j, h⟩).symm
    · simp only [hv, h, ↓reduceDIte]
  have hφα : ∀ x, φ (α x) = φ x := by
    intro x
    have : φ ∘ₗ α = φ := by
      refine Finsupp.lhom_ext fun a b ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, hα, Finsupp.linearCombination_single,
        map_smul, hve, he]
      rw [← map_smul, Finsupp.smul_single_one]
    exact congrArg (fun f ↦ f x) this
  have hαw : ∀ x, α x - x = Finsupp.linearCombination R w x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; abel
    | single a b =>
      simp only [hα, Finsupp.linearCombination_single, hw, smul_sub, he, Finsupp.smul_single_one]
  have hwD : ∀ j, w j ∈ D := by
    intro j
    by_cases h : j < μ
    · exact Submodule.subset_span ⟨⟨j, h⟩, rfl⟩
    · simp [hw, hv, h, ↓reduceDIte]
  have hαD : ∀ x, α x - x ∈ D := by
    intro x
    rw [hαw]
    have : Finsupp.linearCombination R w x ∈ LinearMap.range (Finsupp.linearCombination R w) :=
      ⟨x, rfl⟩
    rw [Finsupp.range_linearCombination] at this
    exact (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hwD j)) this
  have hkill : ∀ c ∈ C, α c = 0 := by
    intro c hc
    rw [← hs] at hc
    refine Submodule.span_induction (p := fun c _ ↦ α c = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hc
    rintro _ ⟨i, rfl⟩
    rw [hsum i, map_sum]
    have hvj : ∀ j : Fin μ, α (s i j • e j) = ∑ l, (s i j * B j l) • zz l := by
      intro j
      simp only [hα, he, Finsupp.smul_single_one, Finsupp.linearCombination_single, hv,
        j.isLt, ↓reduceDIte, Fin.eta, Finset.smul_sum, smul_smul]
    simp_rw [hvj]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_smul, hAB i l, zero_smul]
  refine ⟨(α, D), Submodule.fg_span (Set.finite_range _), ?_, ?_, hφα, hkill, hαD⟩
  · rw [hD, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp [hw, hve]
  · intro c hc
    have h := hαD c
    rw [hkill c hc, zero_sub] at h
    simpa using neg_mem h

end Step

/-! ## Iterating the step -/

section Construction

variable {M : Type u} [AddCommGroup M] [Module R M] (hM : IsFlat R M)
  (φ : (ℕ →₀ R) →ₗ[R] M) (hφ : Function.Surjective φ) (b : ℕ → (ℕ →₀ R))
  (hb : ∀ n, b n ∈ LinearMap.ker φ)

/-- The finitely generated stages `C₀ = 0`, `Cₙ₊₁ = Dₙ + R bₙ`. -/
noncomputable def stage : ℕ → {C : Submodule R (ℕ →₀ R) // C.FG ∧ C ≤ LinearMap.ker φ}
  | 0 => ⟨⊥, Submodule.fg_bot, bot_le⟩
  | n + 1 =>
    let p := Classical.choose (exists_step hM φ hφ (stage n).val (stage n).property.1 (stage n).property.2)
    ⟨p.2 ⊔ Submodule.span R {b n},
      (Classical.choose_spec (exists_step hM φ hφ (stage n).val (stage n).property.1 (stage n).property.2)).1.sup
        (Submodule.fg_span_singleton _),
      sup_le (Classical.choose_spec
        (exists_step hM φ hφ (stage n).val (stage n).property.1 (stage n).property.2)).2.1
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hb n))⟩

/-- The step data at stage `n`. -/
noncomputable def stepData (n : ℕ) :
    ((ℕ →₀ R) →ₗ[R] (ℕ →₀ R)) × Submodule R (ℕ →₀ R) :=
  Classical.choose (exists_step hM φ hφ (stage hM φ hφ b hb n).val (stage hM φ hφ b hb n).property.1
    (stage hM φ hφ b hb n).property.2)

theorem stepData_spec (n : ℕ) :
    StepSpec φ (stage hM φ hφ b hb n).val (stepData hM φ hφ b hb n) :=
  Classical.choose_spec (exists_step hM φ hφ (stage hM φ hφ b hb n).val
    (stage hM φ hφ b hb n).property.1 (stage hM φ hφ b hb n).property.2)

theorem stage_succ (n : ℕ) : (stage hM φ hφ b hb (n + 1)).val =
    (stepData hM φ hφ b hb n).2 ⊔ Submodule.span R {b n} := rfl

theorem stepData_le (n : ℕ) :
    (stepData hM φ hφ b hb n).2 ≤ (stage hM φ hφ b hb (n + 1)).val := by
  rw [stage_succ]; exact le_sup_left

theorem stage_mono : Monotone fun n ↦ (stage hM φ hφ b hb n).val :=
  monotone_nat_of_le_succ fun n ↦
    ((stepData_spec hM φ hφ b hb n).2.2.1).trans (stepData_le hM φ hφ b hb n)

theorem b_mem_stage (n : ℕ) : b n ∈ (stage hM φ hφ b hb (n + 1)).val := by
  rw [stage_succ]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

end Construction

/-- **Jensen's Lemma 2.**  If `φ : (ℕ →₀ R) → M` is onto, `ker φ` is spanned by a sequence and
`M` is flat, then `M` has projective dimension `≤ 1`. -/
theorem hasProjectiveDimensionLE_one_of_isFlat {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsFlat R M) (φ : (ℕ →₀ R) →ₗ[R] M) (hφ : Function.Surjective φ) (b : ℕ → (ℕ →₀ R))
    (hspan : Submodule.span R (Set.range b) = LinearMap.ker φ) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  have hb : ∀ n, b n ∈ LinearMap.ker φ := fun n ↦ hspan ▸ Submodule.subset_span ⟨n, rfl⟩
  set α : ℕ → (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := fun n ↦ (stepData hM φ hφ b hb n).1 with hα
  have hspec := stepData_spec hM φ hφ b hb
  refine hasProjectiveDimensionLE_one_of_telescope (F := ℕ →₀ R) (φ := φ) (α := α) hφ
    (fun n x ↦ (hspec n).2.2.2.1 x) ?_ ?_
  · intro m n hmn x
    have hmem : α m x - x ∈ (stage hM φ hφ b hb n).val :=
      stage_mono hM φ hφ b hb (show m + 1 ≤ n by omega)
        (stepData_le hM φ hφ b hb m ((hspec m).2.2.2.2.2 x))
    have := (hspec n).2.2.2.2.1 _ hmem
    rw [map_sub, sub_eq_zero] at this
    exact this
  · intro y hy
    have hy' : y ∈ ⨆ n, (stage hM φ hφ b hb n).val := by
      rw [← hspan] at hy
      refine (Submodule.span_le.mpr ?_) hy
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_iSup_of_mem (n + 1) (b_mem_stage hM φ hφ b hb n)
    obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed _
      (stage_mono hM φ hφ b hb).directed_le).mp hy'
    exact ⟨N, fun n hn ↦ (hspec n).2.2.2.2.1 y (stage_mono hM φ hφ b hb hn hN)⟩

/-- **A countable flat module over a countable ring has projective dimension `≤ 1`** (Jensen,
Lemma 2: over a countable ring a countable module is countably presented). -/
theorem hasProjectiveDimensionLE_one_of_isFlat_of_countable [Countable R] (M : Type u)
    [AddCommGroup M] [Module R M] [Countable M] (hM : IsFlat R M) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  obtain ⟨m, hm⟩ := exists_surjective_nat M
  set φ : (ℕ →₀ R) →ₗ[R] M := Finsupp.linearCombination R m
  have hφ : Function.Surjective φ := fun y ↦ by
    obtain ⟨n, rfl⟩ := hm y
    exact ⟨Finsupp.single n 1, by simp [φ]⟩
  have : Countable (LinearMap.ker φ) := Subtype.countable
  obtain ⟨c, hc⟩ := exists_surjective_nat (LinearMap.ker φ)
  refine hasProjectiveDimensionLE_one_of_isFlat hM φ hφ (fun n ↦ (c n : ℕ →₀ R)) ?_
  have : Set.range (fun n ↦ (c n : ℕ →₀ R)) = (LinearMap.ker φ : Set (ℕ →₀ R)) := by
    ext x
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ (c n).property, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := hc ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  rw [this, Submodule.span_eq]

/-- **Jensen's Theorem 1 at weak dimension `≤ 1`, countable case**: a countable ring of weak global
dimension `≤ 1` has left global dimension `≤ 2`. -/
theorem globalDimension_le_two_of_countable_of_weakGlobalDim_le_one [Countable R]
    (h : weakGlobalDim R ≤ 1) : globalDimension.{u} R ≤ 2 := by
  have := globalDimension_le_succ_of_forall_ideal R 1 fun I ↦
    hasProjectiveDimensionLE_one_of_isFlat_of_countable (I : Type u)
      (isFlat_ideal_of_weakGlobalDim_le_one h I)
  simpa using this

end CountablyPresentedFlat

end DartLean
