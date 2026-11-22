module

public import DartLean.Slop.Rings.R_80.RankOne
public import DartLean.Slop.Socle.SocleSingularConstructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace DartLean

universe u

/-! # The socles of `RING_000080` (`SUB_7`, `SUB_8`)

O'Meara's algebra `B ⊆ End_F(Z)`, `Z = X × Y`.  Both socles are the ideal of finite-rank elements
of `B`.  The admissible functionals are the `ψ : Z → F` whose restriction to `X` only reads
finitely many coordinates ("continuous" ones): `ψ ⊗ t ∈ B` for every `t`.  A finite-rank
`x ∈ B` composed with any functional on its range is admissible: finitely many `X`-rows of the
finite-dimensional range `W = x(Z)` already separate the vectors of `W` with zero `Y`-part, each
such row of `x` reads finitely many columns (row-finiteness), and the `Y`-part of `x(u, 0)` reads
finitely many columns too (finitely many nonzero entries).  `B` acts transitively on `Z ∖ {0}`
(`R_80.exists_mem_sub_apply_eq`), and the rank-one `rX`/`rY` give the remaining hypotheses of the
general `EndSocle` criteria. -/

namespace R_80

variable (prm : R_80.Param.{u})

/-- `R_80` as a ring of endomorphisms of `Z`. -/
noncomputable def toEnd : R_80 prm →+* E_80 prm := (sub prm).subtype

theorem toEnd_injective : Function.Injective (toEnd prm) := Subtype.val_injective

/-- Admissible functionals: their restriction to `X` reads finitely many coordinates. -/
def Admissible (ψ : Z_80 prm →ₗ[F_80 prm] F_80 prm) : Prop :=
  ∃ S : Finset ℕ, ∀ u : X_80 prm, (∀ j ∈ S, u j = 0) → ψ (u, 0) = 0

variable {prm}

theorem smulRight_mem_sub {ψ : Z_80 prm →ₗ[F_80 prm] F_80 prm} (hψ : Admissible prm ψ)
    (t : Z_80 prm) : ψ.smulRight t ∈ sub prm := by
  classical
  obtain ⟨S, hS⟩ := hψ
  refine ⟨fun i => ⟨S, fun u hu => ?_⟩, S, t.2.support, fun u hu => ?_, fun u i hi => ?_⟩
  · rw [LinearMap.smulRight_apply, hS u hu, zero_smul]; rfl
  · rw [LinearMap.smulRight_apply, hS u hu, zero_smul]; rfl
  · rw [LinearMap.smulRight_apply]
    simp [Finsupp.notMem_support_iff.mp hi]

theorem range_smulRight_fg (ψ : Z_80 prm →ₗ[F_80 prm] F_80 prm) (t : Z_80 prm) :
    (LinearMap.range (ψ.smulRight t)).FG :=
  (Submodule.fg_span_singleton t).of_le (by
    rintro _ ⟨v, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t))

/-- The vectors of `W` with zero `Y`-part and zero `X`-coordinates in `A`. -/
noncomputable def cut (W : Submodule (F_80 prm) (Z_80 prm)) (A : Finset ℕ) : Submodule (F_80 prm) (Z_80 prm) :=
  W ⊓ LinearMap.ker (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)) ⊓
    ⨅ i ∈ A, LinearMap.ker ((LinearMap.proj i).comp
      (LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm)))

theorem mem_cut {W : Submodule (F_80 prm) (Z_80 prm)} {A : Finset ℕ} {z : Z_80 prm} :
    z ∈ cut W A ↔ z ∈ W ∧ z.2 = 0 ∧ ∀ i ∈ A, z.1 i = 0 := by
  simp [cut, and_assoc]

/-- **Finitely many `X`-rows separate a finite-dimensional `W` on the vectors with zero
`Y`-part.** -/
theorem exists_cut_eq_bot (W : Submodule (F_80 prm) (Z_80 prm)) (hW : W.FG) :
    ∃ A : Finset ℕ, cut W A = ⊥ := by
  classical
  have hfd : FiniteDimensional (F_80 prm) W := Module.Finite.iff_fg.mpr hW
  suffices key : ∀ n : ℕ, ∀ A : Finset ℕ, Module.finrank (F_80 prm) (cut W A) = n →
      ∃ A' : Finset ℕ, cut W A' = ⊥ from key _ ∅ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA
    by_cases hbot : cut W A = ⊥
    · exact ⟨A, hbot⟩
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨hwW, hw2, hwA⟩ := mem_cut.mp hw
    obtain ⟨i, hi⟩ : ∃ i, w.1 i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hw0 (Prod.ext (funext hc) hw2)
    have hlt : cut W (insert i A) < cut W A := by
      refine lt_of_le_of_ne (fun z hz => ?_) (fun h => ?_)
      · obtain ⟨h1, h2, h3⟩ := mem_cut.mp hz
        exact mem_cut.mpr ⟨h1, h2, fun j hj => h3 j (Finset.mem_insert_of_mem hj)⟩
      · have : w ∈ cut W (insert i A) := h ▸ hw
        exact hi ((mem_cut.mp this).2.2 i (Finset.mem_insert_self i A))
    have hfdA : FiniteDimensional (F_80 prm) (cut W A) :=
      Submodule.finiteDimensional_of_le (le_trans inf_le_left inf_le_left)
    exact ih _ (by rw [← hA]; exact Submodule.finrank_lt_finrank_of_lt hlt) _ rfl

/-- A finite-rank element of `B` kills every `(u, 0)` with `u` vanishing on a finite set. -/
theorem exists_finset_of_fg {x : E_80 prm} (hx : x ∈ sub prm) (hfg : (LinearMap.range x).FG) :
    ∃ S : Finset ℕ, ∀ u : X_80 prm, (∀ j ∈ S, u j = 0) → x (u, 0) = 0 := by
  classical
  obtain ⟨A, hA⟩ := exists_cut_eq_bot _ hfg
  obtain ⟨hrow, hfin⟩ := hx
  choose Srow hSrow using hrow
  obtain ⟨SN, -, hSN, -⟩ := hfin
  refine ⟨SN ∪ A.biUnion Srow, fun u hu => ?_⟩
  have hmem : x (u, 0) ∈ cut (LinearMap.range x) A := by
    refine mem_cut.mpr ⟨LinearMap.mem_range_self _ _, hSN u fun j hj =>
      hu j (Finset.mem_union_left _ hj), fun i hi => hSrow i u fun j hj =>
      hu j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))⟩
  rw [hA] at hmem
  exact (Submodule.mem_bot _).mp hmem

theorem admissible_comp (x : R_80 prm) (hx : (LinearMap.range (toEnd prm x)).FG)
    (χ : LinearMap.range (toEnd prm x) →ₗ[F_80 prm] F_80 prm) :
    Admissible prm (χ.comp (toEnd prm x).rangeRestrict) := by
  obtain ⟨S, hS⟩ := exists_finset_of_fg x.property hx
  refine ⟨S, fun u hu => ?_⟩
  have : (toEnd prm x).rangeRestrict (u, 0) = 0 := Subtype.ext (hS u hu)
  rw [LinearMap.comp_apply, this, map_zero]

theorem admissible_rX (j : ℕ) :
    Admissible prm ((LinearMap.proj j).comp (LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm))) :=
  ⟨{j}, fun u hu => by simpa using hu j (Finset.mem_singleton_self j)⟩

theorem admissible_rY (j : ℕ) :
    Admissible prm ((Finsupp.lapply j).comp (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm))) :=
  ⟨∅, fun u _ => by simp⟩

end R_80

open R_80 in
/-- **`SUB_8` (left socle) for `RING_000080`**: the finite-rank elements of `B`. -/
theorem R_80_mem_socle_iff (prm : R_80.Param.{u}) (x : R_80 prm) :
    x ∈ Ring.socle (R_80 prm) ↔ (LinearMap.range (toEnd prm x)).FG := by
  refine ⟨fun hx => EndSocle.fg_range_of_mem_socle (toEnd prm) (toEnd_injective prm)
    (fun w hw => ?_) hx, fun hx => EndSocle.mem_socle_of_fg_range' (toEnd prm) (Admissible prm)
    (toEnd_injective prm) (fun _ hψ u => ⟨⟨_, smulRight_mem_sub hψ u⟩, rfl⟩) (admissible_comp)
    (fun w hw t => by
      obtain ⟨f, hf, hft⟩ := exists_mem_sub_apply_eq hw t
      exact ⟨⟨f, hf⟩, hft⟩) hx⟩
  by_cases h1 : w.1 = 0
  · obtain ⟨j, hj⟩ : ∃ j, w.2 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hw (Prod.ext h1 (Finsupp.ext hc))
    refine ⟨⟨_, smulRight_mem_sub (admissible_rY j) w⟩, ?_, range_smulRight_fg _ _⟩
    change ((Finsupp.lapply j).comp (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm))).smulRight w w
      ≠ 0
    simpa [hj] using hw
  · obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 (funext hc)
    refine ⟨⟨_, smulRight_mem_sub (admissible_rX j) w⟩, ?_, range_smulRight_fg _ _⟩
    change ((LinearMap.proj j).comp (LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm))).smulRight w w
      ≠ 0
    simpa [hj] using hw

open R_80 in
/-- **`SUB_7` (right socle) for `RING_000080`**: again the finite-rank elements of `B`. -/
theorem R_80_mem_socle_op_iff (prm : R_80.Param.{u}) (x : (R_80 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_80 prm)ᵐᵒᵖ ↔ (LinearMap.range (toEnd prm x.unop)).FG := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [MulOpposite.unop_op]
  refine ⟨fun hx => EndSocle.fg_range_of_op_mem_socle (toEnd prm) (toEnd_injective prm)
    (fun w => ?_) hx, fun hx => EndSocle.op_mem_socle_of_fg_range' (toEnd prm) (Admissible prm)
    (toEnd_injective prm) (fun _ hψ u => ⟨⟨_, smulRight_mem_sub hψ u⟩, rfl⟩) admissible_comp hx⟩
  refine ⟨⟨_, smulRight_mem_sub (admissible_rY 0) w⟩, ⟨(0, Finsupp.single 0 1), ?_⟩,
    range_smulRight_fg _ _⟩
  change ((Finsupp.lapply 0).comp (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm))).smulRight w
    (0, Finsupp.single 0 1) = w
  simp

end DartLean
