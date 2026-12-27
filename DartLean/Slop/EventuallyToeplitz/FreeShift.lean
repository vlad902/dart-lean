module

public import DartLean.Slop.Rings.R_83.FreeRank
public import DartLean.Slop.Rings.R_83.Corner

@[expose] public section

namespace DartLean

namespace Ster2014

universe u

/-! # Stage 3: `C_C ≅ C_C^{n+1}` for `RING_000083`'s corner ring, `n = [F' : F]`

Stage **S3**.  This replaces **all** of Šter's `K`-theory (Props. 3.3–3.5, 4.1–4.4, 6.1,
Lemma 2.3 and Perera's Theorem 2.2): the only use of `K₀`/separativity in the "if" half of
Theorem 6.2 is to produce a unit `u₀ ∈ U(S(C, F))` with `ψ(u₀) = X^{−n}` and `h(u₀) = n + 1`, and
such a unit exists iff the first column block `K : C → C^{n+1}` is an isomorphism of right
`C`-modules (block-triangular form; `UnitCriterion.lean`).  So what is needed is exactly
`C ≅ C^{n+1}`, which is consistent with Šter's `K₀(C) = ℤ/n · [C]` and is proved by hand.

**Construction.**  `V = ℕ →₀ F'`, `f₁ V = L ⊕ U` with `L = range eₙ ⊆ F' δ₀` an `F`-line
(`R_83.finrank_range_ee`) and `U = {v | v 0 = 0} = ⊕_{m ≥ 1} F' δ_m`.  Fix an `F`-basis
`β₁, …, βₙ` of `F'` (`R_83.basisF`), `ℓ₀ ∈ L` nonzero, and injections
`σᵢ : ℕ_{≥1} → ℕ_{≥2}`, `σᵢ(m) = 2 + (n+1)(m−1) + i` (`i = 0, …, n`), with disjoint images
covering `ℕ_{≥2}`.  Put `P₀ = L ⊕ span_{F'}{δ_{σ₀(m)}}`, `Pᵢ = F βᵢ δ₁ ⊕ span_{F'}{δ_{σᵢ(m)}}`
(`i ≥ 1`); then `f₁ V = P₀ ⊕ ⋯ ⊕ Pₙ`.  `bᵢ : f₁V ≅ Pᵢ` is `ℓ₀ ↦ ℓ₀` (resp. `ℓ₀ ↦ βᵢ δ₁`) on `L`
(finite rank) and `δ_m ↦ δ_{σᵢ(m)}` on `U` (`F'`-linear), so `bᵢ ∈ S' + I = T`; `aᵢ` is its inverse
on `Pᵢ` and `0` on the other `Pⱼ` and on `(e − eₙ) V`.  Both are fixed by `f₁` on both sides.
Then `aᵢ bⱼ = δᵢⱼ f₁` and `∑ bᵢ aᵢ = f₁`, checked on the vectors `single m c`.

**Formalization.**  Every map is given coordinatewise as `Finsupp.lsum F (φ m)`; membership in
`T` is `FreeShift.lsum_mem_T` (coordinate maps `F'`-linear from some index on), and all identities
are checked on `single m c`, splitting `m = 0`, `m = 1`, `m = k + 2` (`k = (n+1) q + i`).  The
line `L` is handled through a basis `bL` of `range eₙ` and its coordinate `piL`.
-/

namespace FreeShift

open R_83 Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-! ### Generic tools -/

/-- An `F`-linear map `V → V` given coordinatewise, whose coordinate maps are `F'`-linear from
some index on, lies in `T = S' + I`. -/
theorem lsum_mem_T (φ : ℕ → F' →ₗ[F] V F') (ψ : ℕ → F' →ₗ[F'] V F') (N : ℕ)
    (h : ∀ m, N ≤ m → φ m = (ψ m).restrictScalars F) :
    Finsupp.lsum F φ ∈ T F F' := by
  classical
  refine ⟨Finsupp.lsum F' (fun m => if N ≤ m then ψ m else 0),
    ∑ m ∈ Finset.range N, φ m ∘ₗ FunLike.evalLinearMap F (ℕ →₀ F') m, ?_, ?_⟩
  · refine Finset.sum_induction _ IsFinRank (fun _ _ => IsFinRank.add) isFinRank_zero ?_
    intro m _
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  · refine Finsupp.lhom_ext fun m c => ?_
    rw [Finsupp.lsum_single, LinearMap.add_apply, incl_apply, Finsupp.lsum_single,
      LinearMap.sum_apply]
    have hs : ∀ k, (φ k ∘ₗ FunLike.evalLinearMap F (ℕ →₀ F') k) (Finsupp.single m c) =
        if k = m then φ m c else 0 := by
      intro k
      rw [LinearMap.comp_apply, FunLike.evalLinearMap_apply, Finsupp.single_apply]
      by_cases hk : k = m
      · subst hk; simp
      · rw [ite_eq_right hk, ite_eq_right hk, map_zero]
    simp_rw [hs]
    rw [Finset.sum_ite_eq']
    by_cases hm : N ≤ m
    · rw [ite_eq_left hm, ite_eq_right (by simp; omega), add_zero, h m hm]
      rfl
    · rw [ite_eq_right hm, ite_eq_left (by simp; omega), LinearMap.zero_apply, zero_add]

/-- Build an element of `C` from an endomorphism in `T` fixed by `f₁` on both sides. -/
noncomputable def mkC (x : S F F') (hT : x ∈ T F F') (hl : DartLean.Ster2014.CornerRingClean.fS * x = x) (hr : x * DartLean.Ster2014.CornerRingClean.fS = x) :
    C F F' :=
  ⟨⟨x, hT⟩, (Subsemigroup.mem_corner_iff (f1_idem (F := F) (F' := F'))).2
    ⟨Subtype.ext hl, Subtype.ext hr⟩⟩

theorem cEnd_mkC (x : S F F') (hT : x ∈ T F F') (hl : DartLean.Ster2014.CornerRingClean.fS * x = x) (hr : x * DartLean.Ster2014.CornerRingClean.fS = x) :
    cEnd (mkC x hT hl hr) = x := rfl

/-! ### `eₙ` and `f₁` on coordinates -/

theorem eLast_single_succ (m : ℕ) (c : F') :
    eLast F F' (Finsupp.single (m + 1) c) = 0 := by
  rw [← eLast_mul_eS, mul_apply_eq_comp, eS_apply, Finsupp.single_eq_of_ne (by omega),
    Finsupp.single_zero, map_zero]

theorem eLast_apply_eq (u : V F') : eLast F F' u = Finsupp.single 0 (eLast F F' u 0) := by
  conv_lhs => rw [← eS_mul_eLast, mul_apply_eq_comp, eS_apply]

theorem eLast_eLast (u : V F') : eLast F F' (eLast F F' u) = eLast F F' u := by
  rw [← mul_apply_eq_comp, eLast_idem]

theorem f1S_apply (w : V F') : DartLean.Ster2014.CornerRingClean.fS (F := F) w = eLast F F' w + w - eS F F' w := by
  rw [DartLean.Ster2014.CornerRingClean.fS_eq]
  rfl

theorem f1S_of_zero (w : V F') (hw : w 0 = 0) : DartLean.Ster2014.CornerRingClean.fS (F := F) w = w := by
  have h1 : eS F F' w = 0 := by rw [eS_apply, hw, Finsupp.single_zero]
  have h2 : eLast F F' w = 0 := by rw [← eLast_mul_eS, mul_apply_eq_comp, h1, map_zero]
  rw [f1S_apply, h1, h2]
  abel

theorem f1S_of_eLast (w : V F') (hw : eLast F F' w = w) : DartLean.Ster2014.CornerRingClean.fS (F := F) w = w := by
  have h1 : eS F F' w = w := by
    conv_lhs => rw [← hw]
    rw [← mul_apply_eq_comp, eS_mul_eLast, hw]
  rw [f1S_apply, h1, hw]
  abel

theorem f1S_single_zero (c : F') :
    DartLean.Ster2014.CornerRingClean.fS (F := F) (Finsupp.single 0 c) = eLast F F' (Finsupp.single 0 c) := by
  rw [f1S_apply, eS_apply, Finsupp.single_eq_same]
  abel

theorem f1S_single_succ (m : ℕ) (c : F') :
    DartLean.Ster2014.CornerRingClean.fS (F := F) (Finsupp.single (m + 1) c) = Finsupp.single (m + 1) c :=
  f1S_of_zero _ (Finsupp.single_eq_of_ne (by omega))

/-! ### The line `L = range eₙ` -/

instance : FiniteDimensional F (range (eLast F F')) :=
  finiteDimensional_range_of_eS_mul eS_mul_eLast

variable (F F') in
/-- A basis of the `F`-line `L = range eₙ`. -/
noncomputable def bL : Basis (Fin 1) F (range (eLast F F')) :=
  haveI := Module.Free.of_divisionRing F (range (eLast F F'))
  Module.finBasisOfFinrankEq F _ (finrank_range_ee (lastIdx F F'))

variable (F F') in
/-- `ℓ₀`, spanning `L`. -/
noncomputable def ell : V F' := (bL F F' 0 : V F')

variable (F F') in
/-- The coordinate of the `L`-component: `eₙ v = π v • ℓ₀`. -/
noncomputable def piL : V F' →ₗ[F] F := (bL F F').coord 0 ∘ₗ (eLast F F').rangeRestrict

theorem piL_smul_ell (v : V F') : piL F F' v • ell F F' = eLast F F' v := by
  have h := (bL F F').sum_repr ((eLast F F').rangeRestrict v)
  rw [Fin.sum_univ_one] at h
  exact congrArg Subtype.val h

theorem eLast_ell : eLast F F' (ell F F') = ell F F' := by
  obtain ⟨u, hu⟩ := (bL F F' 0).property
  rw [ell, ← hu, eLast_eLast]

theorem piL_ell : piL F F' (ell F F') = 1 := by
  have h : (eLast F F').rangeRestrict (ell F F') = bL F F' 0 := Subtype.ext eLast_ell
  rw [piL, LinearMap.comp_apply, h, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]

theorem piL_eLast (v : V F') : piL F F' (eLast F F' v) = piL F F' v := by
  have h : (eLast F F').rangeRestrict (eLast F F' v) = (eLast F F').rangeRestrict v :=
    Subtype.ext (eLast_eLast v)
  rw [piL, LinearMap.comp_apply, h]
  rfl

theorem ell_eq_single : ell F F' = Finsupp.single 0 (ell F F' 0) := by
  conv_lhs => rw [← eLast_ell, eLast_apply_eq, eLast_ell]

/-! ### The maps `bᵢ` and `aᵢ` -/

local notation "NN" => Module.finrank F F'

/-- `σᵢ(m + 1) = (n+1) m + i + 2`: the slots of `Pᵢ` in `{δ_k | k ≥ 2}`. -/
def tt (N : ℕ) (i : Fin (N + 1)) (m : ℕ) : ℕ := (N + 1) * m + i + 2

variable (F F') in
/-- `bᵢ` on the `δ₀`-coordinate. -/
noncomputable def bZero (i : Fin (NN + 1)) : F' →ₗ[F] V F' :=
  Fin.cases (eLast F F' ∘ₗ Finsupp.lsingle 0)
    (fun k => Finsupp.lsingle 1 ∘ₗ (piL F F' ∘ₗ Finsupp.lsingle 0).smulRight (basisF F F' k)) i

variable (F F') in
/-- `bᵢ` coordinatewise. -/
noncomputable def bCoord (i : Fin (NN + 1)) : ℕ → F' →ₗ[F] V F'
  | 0 => bZero F F' i
  | m + 1 => Finsupp.lsingle (tt NN i m)

variable (F F') in
/-- `bᵢ : f₁V ≅ Pᵢ`. -/
noncomputable def bb (i : Fin (NN + 1)) : S F F' := Finsupp.lsum F (bCoord F F' i)

variable (F F') in
/-- `aᵢ` on the `δ₀`-coordinate. -/
noncomputable def aZero (i : Fin (NN + 1)) : F' →ₗ[F] V F' :=
  Fin.cases (eLast F F' ∘ₗ Finsupp.lsingle 0) (fun _ => 0) i

variable (F F') in
/-- `aᵢ` on the `δ₁`-coordinate. -/
noncomputable def aOne (i : Fin (NN + 1)) : F' →ₗ[F] V F' :=
  Fin.cases 0 (fun k => ((basisF F F').coord k).smulRight (ell F F')) i

variable (F F') in
/-- `aᵢ` coordinatewise. -/
noncomputable def aCoord (i : Fin (NN + 1)) : ℕ → F' →ₗ[F] V F'
  | 0 => aZero F F' i
  | 1 => aOne F F' i
  | k + 2 => if k % (NN + 1) = i then Finsupp.lsingle (k / (NN + 1) + 1) else 0

variable (F F') in
/-- `aᵢ`, inverse of `bᵢ` on `Pᵢ`, zero on the other pieces. -/
noncomputable def aa (i : Fin (NN + 1)) : S F F' := Finsupp.lsum F (aCoord F F' i)

theorem bb_single (i : Fin (NN + 1)) (m : ℕ) (c : F') :
    bb F F' i (Finsupp.single m c) = bCoord F F' i m c := Finsupp.lsum_single _ _ _ _

theorem aa_single (i : Fin (NN + 1)) (m : ℕ) (c : F') :
    aa F F' i (Finsupp.single m c) = aCoord F F' i m c := Finsupp.lsum_single _ _ _ _

/-! ### Membership in `C` -/

theorem bb_mem_T (i : Fin (NN + 1)) : bb F F' i ∈ T F F' :=
  lsum_mem_T _ (fun m => Finsupp.lsingle (tt NN i (m - 1))) 1 fun m hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact LinearMap.ext fun c => by simp [bCoord]

theorem aa_mem_T (i : Fin (NN + 1)) : aa F F' i ∈ T F F' :=
  lsum_mem_T _ (fun m => if (m - 2) % (NN + 1) = i then
    Finsupp.lsingle ((m - 2) / (NN + 1) + 1) else 0) 2 fun m hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    refine LinearMap.ext fun c => ?_
    simp only [aCoord, Nat.add_sub_cancel]
    split_ifs <;> rfl

theorem bb_mul_f1S (i : Fin (NN + 1)) : bb F F' i * DartLean.Ster2014.CornerRingClean.fS = bb F F' i := by
  refine Finsupp.lhom_ext fun m c => ?_
  rw [mul_apply_eq_comp]
  rcases m with _ | m
  · rw [f1S_single_zero, eLast_apply_eq, bb_single, bb_single]
    induction i using Fin.cases with
    | zero =>
      simp only [bCoord, bZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [← eLast_apply_eq, eLast_eLast]
    | succ k =>
      simp only [bCoord, bZero, Fin.cases_succ, LinearMap.comp_apply, Finsupp.lsingle_apply,
        LinearMap.smulRight_apply]
      rw [← eLast_apply_eq, piL_eLast]
  · rw [f1S_single_succ]

theorem aa_mul_f1S (i : Fin (NN + 1)) : aa F F' i * DartLean.Ster2014.CornerRingClean.fS = aa F F' i := by
  refine Finsupp.lhom_ext fun m c => ?_
  rw [mul_apply_eq_comp]
  rcases m with _ | m
  · rw [f1S_single_zero, eLast_apply_eq, aa_single, aa_single]
    induction i using Fin.cases with
    | zero =>
      simp only [aCoord, aZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [← eLast_apply_eq, eLast_eLast]
    | succ k =>
      simp [aCoord, aZero]
  · rw [f1S_single_succ]

theorem f1S_mul_bb (i : Fin (NN + 1)) : DartLean.Ster2014.CornerRingClean.fS * bb F F' i = bb F F' i := by
  refine Finsupp.lhom_ext fun m c => ?_
  rw [mul_apply_eq_comp, bb_single]
  rcases m with _ | m
  · induction i using Fin.cases with
    | zero =>
      simp only [bCoord, bZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply]
      exact f1S_of_eLast _ (eLast_eLast _)
    | succ k =>
      simp only [bCoord, bZero, Fin.cases_succ, LinearMap.comp_apply, Finsupp.lsingle_apply,
        LinearMap.smulRight_apply]
      exact f1S_of_zero _ (Finsupp.single_eq_of_ne (by omega))
  · simp only [bCoord, Finsupp.lsingle_apply]
    exact f1S_of_zero _ (Finsupp.single_eq_of_ne (by simp [tt]))

theorem f1S_mul_aa (i : Fin (NN + 1)) : DartLean.Ster2014.CornerRingClean.fS * aa F F' i = aa F F' i := by
  refine Finsupp.lhom_ext fun m c => ?_
  rw [mul_apply_eq_comp, aa_single]
  rcases m with _ | _ | k
  · induction i using Fin.cases with
    | zero =>
      simp only [aCoord, aZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply]
      exact f1S_of_eLast _ (eLast_eLast _)
    | succ k => simp [aCoord, aZero]
  · induction i using Fin.cases with
    | zero => simp [aCoord, aOne]
    | succ k =>
      simp only [aCoord, aOne, Fin.cases_succ, LinearMap.smulRight_apply]
      exact f1S_of_eLast _ (by rw [map_smul, eLast_ell])
  · simp only [aCoord]
    split_ifs
    · rw [Finsupp.lsingle_apply, f1S_single_succ]
    · simp

/-! ### The identities `aᵢ bⱼ = δᵢⱼ f₁` and `∑ bᵢ aᵢ = f₁` -/

omit [FiniteDimensional F F'] in
theorem tt_mod (i : Fin (NN + 1)) (m : ℕ) :
    ((NN + 1) * m + i) % (NN + 1) = i := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

omit [FiniteDimensional F F'] in
theorem tt_div (i : Fin (NN + 1)) (m : ℕ) :
    ((NN + 1) * m + i) / (NN + 1) = m := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.isLt, add_zero]

theorem aa_mul_bb (i j : Fin (NN + 1)) :
    aa F F' i * bb F F' j = if i = j then DartLean.Ster2014.CornerRingClean.fS else 0 := by
  refine Finsupp.lhom_ext fun m c => ?_
  rw [mul_apply_eq_comp, bb_single]
  rcases m with _ | m
  · induction j using Fin.cases with
    | zero =>
      simp only [bCoord, bZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [eLast_apply_eq, aa_single]
      induction i using Fin.cases with
      | zero =>
        simp only [aCoord, aZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply,
          ite_true]
        rw [← eLast_apply_eq, eLast_eLast, f1S_single_zero]
      | succ k => simp [aCoord, aZero, Fin.succ_ne_zero]
    | succ k =>
      simp only [bCoord, bZero, Fin.cases_succ, LinearMap.comp_apply, Finsupp.lsingle_apply,
        LinearMap.smulRight_apply]
      rw [aa_single]
      induction i using Fin.cases with
      | zero => simp [aCoord, aOne, (Fin.succ_ne_zero k).symm]
      | succ k' =>
        simp only [aCoord, aOne, Fin.cases_succ, LinearMap.smulRight_apply, map_smul,
          Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
          Fin.succ_inj]
        by_cases hk : k = k'
        · subst hk
          simp only [ite_true]
          rw [one_smul, piL_smul_ell, f1S_single_zero]
        · simp [Ne.symm hk]
  · simp only [bCoord, Finsupp.lsingle_apply]
    rw [aa_single, tt]
    simp only [aCoord, tt_mod, tt_div]
    by_cases hij : i = j
    · subst hij
      simp [f1S_single_succ]
    · have h : ¬ ((j : ℕ) = i) := fun h => hij (Fin.ext h.symm)
      simp [h, hij]

theorem bb_ell (k : Fin NN) : bb F F' k.succ (ell F F') = Finsupp.single 1 (basisF F F' k) := by
  rw [ell_eq_single, bb_single]
  simp only [bCoord, bZero, Fin.cases_succ, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearMap.smulRight_apply]
  rw [← ell_eq_single, piL_ell, one_smul]

theorem sum_bb_mul_aa : ∑ i, bb F F' i * aa F F' i = DartLean.Ster2014.CornerRingClean.fS := by
  classical
  refine Finsupp.lhom_ext fun m c => ?_
  rw [LinearMap.sum_apply]
  simp only [mul_apply_eq_comp, aa_single]
  rcases m with _ | _ | k
  · rw [Fin.sum_univ_succ]
    simp only [aCoord, aZero, Fin.cases_zero, Fin.cases_succ, LinearMap.comp_apply,
      Finsupp.lsingle_apply, LinearMap.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
    rw [eLast_apply_eq, bb_single, f1S_single_zero]
    simp only [bCoord, bZero, Fin.cases_zero, LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [← eLast_apply_eq, eLast_eLast]
  · rw [Fin.sum_univ_succ]
    simp only [aCoord, aOne, Fin.cases_zero, Fin.cases_succ, LinearMap.zero_apply, map_zero,
      zero_add, LinearMap.smulRight_apply, map_smul, bb_ell, Basis.coord_apply]
    rw [f1S_single_succ 0]
    simp_rw [Finsupp.smul_single, ← Finsupp.single_finsetSum]
    rw [(basisF F F').sum_repr]
  · have hk : k % (NN + 1) < NN + 1 := Nat.mod_lt _ (by omega)
    rw [Finset.sum_eq_single ⟨k % (NN + 1), hk⟩]
    · simp only [aCoord, ite_true, Finsupp.lsingle_apply]
      rw [bb_single]
      simp only [bCoord, Finsupp.lsingle_apply, tt]
      rw [Nat.div_add_mod, f1S_single_succ]
    · intro b _ hb
      have : ¬ (k % (NN + 1) = b) := fun h => hb (Fin.ext h.symm)
      simp [aCoord, this]
    · simp

end FreeShift

open FreeShift in
/-- **`C ≅ C^{n+1}` as right `C`-modules**, `n = [F' : F]`: a column `a` and a row `b` of length
`n + 1` over `C` with `a b = 1` (as an `(n+1) × (n+1)` matrix) and `b a = 1`. -/
theorem exists_C_iso_pow_succ (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] :
    ∃ a b : Fin (Module.finrank F F' + 1) → R_83.C F F',
      (∀ i j, a i * b j = if i = j then 1 else 0) ∧ ∑ i, b i * a i = 1 := by
  refine ⟨fun i => mkC (aa F F' i) (aa_mem_T i) (f1S_mul_aa i) (aa_mul_f1S i),
    fun i => mkC (bb F F' i) (bb_mem_T i) (f1S_mul_bb i) (bb_mul_f1S i), fun i j => ?_, ?_⟩
  · apply DartLean.R_83.cEnd_injective
    rw [R_83.cEnd_mul, cEnd_mkC, cEnd_mkC, aa_mul_bb]
    split_ifs
    · rfl
    · rfl
  · apply DartLean.R_83.cEnd_injective
    rw [map_sum, R_83.cEnd_one]
    simp only [R_83.cEnd_mul, cEnd_mkC]
    exact sum_bb_mul_aa

end Ster2014

end DartLean
