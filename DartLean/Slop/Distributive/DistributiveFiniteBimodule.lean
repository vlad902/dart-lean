module

public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers

@[expose] public section

universe u

namespace DartLean

/-! # Left distributive rings acting on finite-dimensional vector spaces

Let `R` be a left distributive ring, `D` a division ring, `V` a finite-dimensional `D`-vector
space and `φ : R →+* End_D V` (a "bimodule" `V` on which `R` acts `D`-linearly).  Then the set of
`y : R` acting non-injectively on `V` is covered by finitely many **completely prime ideals**, each
of which consists of elements acting non-injectively (`exists_cover`).

The ideals are the *singular sets* `Σ(U, W) = {y | ∃ x ∈ W ∖ U, φ y x ∈ U}` of the factors
`W / U` of a composition series of `V` by `φ(R)`-stable subspaces (left-handed):

* `Σ` is a left ideal trivially, a right ideal because on the finite-dimensional factor
  non-injective means non-surjective, and completely prime because `W / U` is a factor.
* It is closed under addition because some maximal left ideal `M` of `R` has all `t ∉ M` acting
  injectively on `W / U` (the `M`-torsion of `W / U` is a stable subspace — `R ∖ M` is left
  permutable, `isCP_of_isMaximal` + `exists_avoid` — hence `0` or everything, and it cannot be
  everything for all `M`), and Stephenson's `α y ∈ R z`, `(1 - α) z ∈ R y` has `α ∉ M` or
  `1 - α ∉ M`.
-/

namespace DistributiveUniformDim

open Module

variable {R : Type u} [Ring R] {D : Type*} [DivisionRing D] {V : Type*} [AddCommGroup V]
  [Module D V] (φ : R →+* Module.End D V)

/-- A `D`-subspace stable under the action of `R`. -/
def IsStable (W : Submodule D V) : Prop := ∀ y : R, ∀ x ∈ W, φ y x ∈ W

/-- The singular set of the factor `W / U`: elements acting non-injectively on it. -/
def sig (U W : Submodule D V) : Set R := {y | ∃ x ∈ W, x ∉ U ∧ φ y x ∈ U}

variable {φ}

/-- The action of `y` on the factor `W / U`. -/
noncomputable def psi {U W : Submodule D V} (hU : IsStable φ U) (hW : IsStable φ W) (y : R) :
    (↥W ⧸ U.comap W.subtype) →ₗ[D] (↥W ⧸ U.comap W.subtype) :=
  Submodule.mapQ _ _ ((φ y).restrict fun x hx => hW y x hx) fun x hx => hU y x hx

theorem psi_mk {U W : Submodule D V} (hU : IsStable φ U) (hW : IsStable φ W) (y : R) (x : W) :
    psi hU hW y (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨φ y x, hW y x x.property⟩ := rfl

theorem psi_injective_iff {U W : Submodule D V} (hU : IsStable φ U) (hW : IsStable φ W) (y : R) :
    Function.Injective (psi hU hW y) ↔ ∀ x ∈ W, φ y x ∈ U → x ∈ U := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h x hx hyx
    have := h (Submodule.Quotient.mk ⟨x, hx⟩) (by
      rw [LinearMap.mem_ker, psi_mk, Submodule.Quotient.mk_eq_zero]; exact hyx)
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro h q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
    rw [LinearMap.mem_ker, psi_mk, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact h x x.property hq

theorem psi_mul {U W : Submodule D V} (hU : IsStable φ U) (hW : IsStable φ W) (y z : R) :
    psi hU hW (y * z) = psi hU hW y ∘ₗ psi hU hW z := by
  apply Submodule.linearMap_qext
  ext x
  simp only [psi, map_mul]
  rfl

theorem mem_sig_iff {U W : Submodule D V} (hU : IsStable φ U) (hW : IsStable φ W) (y : R) :
    y ∈ sig φ U W ↔ ¬ Function.Injective (psi hU hW y) := by
  rw [psi_injective_iff]
  simp only [sig, Set.mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨x, hx, hxU, hy⟩; exact ⟨x, hx, hy, hxU⟩
  · rintro ⟨x, hx, hy, hxU⟩; exact ⟨x, hx, hxU, hy⟩

/-- If `y` acts injectively on `V`, it acts injectively on every stable factor. -/
theorem not_mem_sig_of_injective [FiniteDimensional D V] {U : Submodule D V} (hU : IsStable φ U)
    (W : Submodule D V) {y : R} (hy : Function.Injective (φ y)) : y ∉ sig φ U W := by
  rintro ⟨x, -, hxU, hyx⟩
  let f : U →ₗ[D] U := (φ y).restrict fun x hx => hU y x hx
  have hf : Function.Injective f := fun a b hab => Subtype.ext (hy (congrArg Subtype.val hab))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨φ y x, hyx⟩
  have : (u : V) = x := hy (congrArg Subtype.val hu)
  exact hxU (this ▸ u.property)

variable (hd : P_104.left R)
include hd

/-- **Some maximal left ideal acts by non-zero-divisors on a stable factor without intermediate
stable subspaces.** -/
theorem exists_maximal_torsionFree {U W : Submodule D V} (hU : IsStable φ U) (hW : IsStable φ W)
    (hlt : U < W) (hcov : ∀ X : Submodule D V, IsStable φ X → U ≤ X → X ≤ W → X = U ∨ X = W) :
    ∃ M : Ideal R, M.IsMaximal ∧ ∀ t ∉ M, ∀ x ∈ W, φ t x ∈ U → x ∈ U := by
  obtain ⟨x₀, hx₀W, hx₀U⟩ := IsConcreteLE.exists_of_lt hlt
  let L : Ideal R :=
    { carrier := {t | φ t x₀ ∈ U}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at ha hb ⊢
        exact U.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c t ht => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_apply_eq_comp] at ht ⊢
        exact hU c _ ht }
  have hL : L ≠ ⊤ := fun h => hx₀U (by
    have : (1 : R) ∈ L := h ▸ Submodule.mem_top
    simpa [L] using this)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  have hcp := isCP_of_isMaximal hd hM
  refine ⟨M, hM, ?_⟩
  let WM : Submodule D V :=
    { carrier := {x | x ∈ W ∧ ∃ t ∉ M, φ t x ∈ U}
      add_mem' := fun {x x'} ⟨hx, t, ht, htx⟩ ⟨hx', t', ht', htx'⟩ => by
        obtain ⟨u₀, hu₀, r', hr'⟩ := exists_avoid hd {(M : Set R)} (by simpa using hcp)
          (by simpa using ht) t'
        have hu₀M : u₀ ∉ M := by simpa using hu₀
        refine ⟨W.add_mem hx hx', u₀ * t', fun h => ?_, ?_⟩
        · rcases hcp.mem_or_mem h with h | h
          · exact hu₀M h
          · exact ht' h
        · rw [map_add]
          refine U.add_mem ?_ ?_
          · rw [hr', map_mul, mul_apply_eq_comp]; exact hU r' _ htx
          · rw [map_mul, mul_apply_eq_comp]; exact hU u₀ _ htx'
      zero_mem' := ⟨W.zero_mem, 1, hcp.one_not_mem, by simp⟩
      smul_mem' := fun d x ⟨hx, t, ht, htx⟩ =>
        ⟨W.smul_mem d hx, t, ht, by rw [map_smul]; exact U.smul_mem d htx⟩ }
  have hWMs : IsStable φ WM := by
    rintro y x ⟨hx, t, ht, htx⟩
    obtain ⟨u₀, hu₀, r', hr'⟩ := exists_avoid hd {(M : Set R)} (by simpa using hcp)
      (by simpa using ht) y
    refine ⟨hW y x hx, u₀, by simpa using hu₀, ?_⟩
    rw [← mul_apply_eq_comp, ← map_mul, hr', map_mul, mul_apply_eq_comp]
    exact hU r' _ htx
  have hUWM : U ≤ WM := fun x hx => ⟨hlt.le hx, 1, hcp.one_not_mem, by simpa using hx⟩
  have hWMW : WM ≤ W := fun x hx => hx.1
  rcases hcov WM hWMs hUWM hWMW with h | h
  · intro t ht x hx htx
    have : x ∈ WM := ⟨hx, t, ht, htx⟩
    rwa [h] at this
  · exfalso
    have : x₀ ∈ WM := h ▸ hx₀W
    obtain ⟨-, t, ht, htx⟩ := this
    exact ht (hLM htx)

/-- The singular set of a stable factor with no intermediate stable subspace is a
completely prime ideal. -/
theorem isCP_sig [FiniteDimensional D V] {U W : Submodule D V} (hU : IsStable φ U)
    (hW : IsStable φ W) (hlt : U < W)
    (hcov : ∀ X : Submodule D V, IsStable φ X → U ≤ X → X ≤ W → X = U ∨ X = W) :
    IsCP (sig φ U W) := by
  obtain ⟨x₀, hx₀W, hx₀U⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨M, hM, hMt⟩ := exists_maximal_torsionFree hd hU hW hlt hcov
  refine
    { zero_mem := ⟨x₀, hx₀W, hx₀U, by simp⟩
      add_mem := ?_
      mul_left := ?_
      mul_right := ?_
      one_not_mem := ?_
      mem_or_mem := ?_ }
  · rintro y z ⟨x, hx, hxU, hyx⟩ ⟨x', hx', hx'U, hzx'⟩
    obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd y z
    by_cases hα : 1 - α ∈ M
    · have hαM : α ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
        simpa using M.add_mem h hα))
      have : φ y x' ∈ U := hMt α hαM _ (hW y x' hx') (by
        rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp]
        exact hU c _ hzx')
      exact ⟨x', hx', hx'U, by rw [map_add, LinearMap.add_apply]; exact U.add_mem this hzx'⟩
    · have : φ z x ∈ U := hMt (1 - α) hα _ (hW z x hx) (by
        rw [← mul_apply_eq_comp, ← map_mul, h2, map_mul, mul_apply_eq_comp]
        exact hU d _ hyx)
      exact ⟨x, hx, hxU, by rw [map_add, LinearMap.add_apply]; exact U.add_mem hyx this⟩
  · rintro r y ⟨x, hx, hxU, hyx⟩
    exact ⟨x, hx, hxU, by rw [map_mul, mul_apply_eq_comp]; exact hU r _ hyx⟩
  · intro y r hy
    rw [mem_sig_iff hU hW] at hy ⊢
    intro hinj
    rw [psi_mul, LinearMap.injective_iff_surjective] at hinj
    apply hy
    rw [LinearMap.injective_iff_surjective]
    intro q
    obtain ⟨p, hp⟩ := hinj q
    exact ⟨_, hp⟩
  · rintro ⟨x, -, hxU, h1x⟩
    exact hxU (by simpa using h1x)
  · rintro y z ⟨x, hx, hxU, hyzx⟩
    by_cases hzx : φ z x ∈ U
    · exact Or.inr ⟨x, hx, hxU, hzx⟩
    · exact Or.inl ⟨φ z x, hW z x hx, hzx, by rwa [map_mul, mul_apply_eq_comp] at hyzx⟩

theorem exists_cover_aux [FiniteDimensional D V] (n : ℕ) :
    ∀ U W : Submodule D V, IsStable φ U → IsStable φ W → U ≤ W →
      finrank D W - finrank D U = n →
      ∃ F : Finset (Set R), (∀ P ∈ F, IsCP P) ∧
        (∀ P ∈ F, ∀ y, Function.Injective (φ y) → y ∉ P) ∧
        ∀ y, (∀ P ∈ F, y ∉ P) → ∀ x ∈ W, φ y x ∈ U → x ∈ U := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U W hU hW hUW hn
  rcases eq_or_lt_of_le hUW with rfl | hlt
  · exact ⟨∅, by simp, by simp, fun y _ x hx _ => hx⟩
  let S : Set (Submodule D V) := {X | IsStable φ X ∧ U < X ∧ X ≤ W}
  obtain ⟨X, ⟨hXs, hUX, hXW⟩, hXmin⟩ :=
    (measure fun X : Submodule D V => finrank D X).wf.has_min S ⟨W, hW, hlt, le_rfl⟩
  have hcov : ∀ Y : Submodule D V, IsStable φ Y → U ≤ Y → Y ≤ X → Y = U ∨ Y = X := by
    intro Y hY hUY hYX
    rcases eq_or_lt_of_le hUY with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hYX with h' | h'
      · exact Or.inr h'
      · exact absurd (Submodule.finrank_lt_finrank_of_lt h')
          (hXmin Y ⟨hY, h, h'.le.trans hXW⟩)
  have hrk1 := Submodule.finrank_lt_finrank_of_lt hUX
  have hrk2 := Submodule.finrank_mono hXW
  obtain ⟨F, hFcp, hFinj, hFcov⟩ :=
    ih (finrank D W - finrank D X) (by omega) X W hXs hW hXW rfl
  refine ⟨insert (sig φ U X) F, ?_, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact isCP_sig hd hU hXs hUX hcov
    · exact hFcp P hP
  · intro P hP y hy
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact not_mem_sig_of_injective hU X hy
    · exact hFinj P hP y hy
  · intro y hy x hx hyx
    have hxX : x ∈ X := hFcov y (fun P hP => hy P (Finset.mem_insert_of_mem hP)) x hx
      (hUX.le hyx)
    by_contra hxU
    exact hy _ (Finset.mem_insert_self _ _) ⟨x, hxX, hxU, hyx⟩

/-- **Completely prime cover of the non-injective elements.** -/
theorem exists_cover [FiniteDimensional D V] :
    ∃ F : Finset (Set R), (∀ P ∈ F, IsCP P) ∧
      (∀ P ∈ F, ∀ y, Function.Injective (φ y) → y ∉ P) ∧
      ∀ y, (∀ P ∈ F, y ∉ P) → Function.Injective (φ y) := by
  obtain ⟨F, h1, h2, h3⟩ := exists_cover_aux (φ := φ) hd _ ⊥ ⊤
    (fun y x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    (fun _ _ _ => Submodule.mem_top) bot_le rfl
  refine ⟨F, h1, h2, fun y hy => ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have := h3 y hy x Submodule.mem_top (by rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _)
  simpa using this

end DistributiveUniformDim

end DartLean
