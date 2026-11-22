module

public import DartLean.Slop.Rings.R_197.Def
public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.Rings.R_197.FstMatrix
public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.Rings.R_196.P_generated
public import DartLean.Slop.ChainConditions.FirPanACC
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

/-! # `R_197`: ring-property facts

Proofs of `P_m` facts about `R_197` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

/-! ### `M₂(C)` is not left Bézout when `C` has three "independent" elements

If a ring hom `π : C →+* K` to a ring with the rank condition sends `g₁, g₂, g₃ ∈ C` to left
linearly independent elements of `K`, then `M₂(C)` is not left Bézout.

By the row-space criterion (`IsBezout.exists_generating_family_pi_of_matrix`), Bézout-ness of
`M₂(C)` would make the f.g. submodule `C(g₁,0) + C(g₂,0) + C(g₃,0) ⊆ C²` 2-generated, say by
`v₀, v₁`. Writing `(gᵢ, 0) = Σⱼ cᵢⱼ vⱼ` and `vⱼ = Σₗ dⱼₗ (gₗ, 0)` and pushing the first
coordinates through `π`, independence gives `(π c)(π d) = 1₃` for a `3 × 2` times a `2 × 3`
matrix, contradicting the rank condition. -/

namespace DartLean

namespace R_197

theorem not_isBezout_matrix_two {C K : Type*} [Ring C] [Ring K] [RankCondition K]
    (π : C →+* K) (g : Fin 3 → C) (hind : ∀ k : Fin 3 → K, ∑ i, k i * π (g i) = 0 → k = 0) :
    ¬ IsBezout (Matrix (Fin 2) (Fin 2) C) := by
  intro hB
  classical
  obtain ⟨v, hv⟩ := IsBezout.exists_generating_family_pi_of_matrix 2
    (Submodule.span C (Set.range fun i => (Pi.single 0 (g i) : Fin 2 → C)))
    (Submodule.fg_span (Set.finite_range _))
  have hc : ∀ i, ∃ c : Fin 2 → C, ∑ j, c j • v j = Pi.single 0 (g i) := fun i =>
    (Submodule.mem_span_range_iff_exists_fun C).mp
      (by rw [hv]; exact Submodule.subset_span ⟨i, rfl⟩)
  have hd : ∀ j, ∃ d : Fin 3 → C, ∑ l, d l • (Pi.single 0 (g l) : Fin 2 → C) = v j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun C).mp
      (by rw [← hv]; exact Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using hc
  choose d hd using hd
  have key : ∀ i, g i = ∑ j, c i j * ∑ l, d j l * g l := by
    intro i
    have h1 := congrFun (hc i) 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := congrFun (hd j) 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h2
    rw [← h2]
  let X : Matrix (Fin 3) (Fin 2) K := Matrix.of fun i j => π (c i j)
  let Y : Matrix (Fin 2) (Fin 3) K := Matrix.of fun j l => π (d j l)
  have hXY : X * Y = 1 := by
    ext i l
    have h := hind (fun l => (X * Y) i l - (1 : Matrix (Fin 3) (Fin 3) K) i l) ?_
    · exact sub_eq_zero.mp (congrFun h l)
    · have hg := congrArg π (key i)
      simp only [map_sum, map_mul] at hg
      simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mul_apply, X, Y, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum, mul_assoc] at hg ⊢
      rw [Finset.sum_comm, ← hg, sub_self]
  exact absurd ((rankCondition_iff_matrix (R := K)).mp ‹_› 2 3 Y X hXY) (by norm_num)

end R_197

end DartLean

namespace DartLean

section

open R_196 TrivSqZeroExt _root_.Matrix

/-- `PROP_000011` for `RING_000197`: not semiprime — the scalar matrix `inr m · I` (`m ≠ 0` in
`D/W`) has `a r a = 0` for every `r`, entrywise because `(0 ⋉ D/W)·R·(0 ⋉ D/W) = 0`. -/
@[dart_ring_property]
theorem not_P_11_R_197 (prm : R_197.Param) : ¬ P_11 (R_197 prm) := by
  intro h
  change ∀ a : Matrix (Fin 2) (Fin 2) (T prm), (∀ r : Matrix (Fin 2) (Fin 2) (T prm), a * r * a = 0) → a = 0 at h
  obtain ⟨m, hm⟩ := exists_ne_zero (prm := prm)
  have := h (diagonal fun _ => inr m) fun r => by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul]
    exact mul_eq_zero_of_fst (by simp) (by simp)
  exact hm (by simpa using congrArg snd (congrFun (congrFun this 0) 0))

end

section

open _root_.Matrix

/-- `PROP_000033` for `RING_000197`: not NI — `E₀₁` and `E₁₀` are nilpotent but their sum squares
to `1`. -/
@[dart_ring_property]
theorem not_P_33_R_197 (prm : R_197.Param) : ¬ P_33 (R_197 prm) := by
  rintro ⟨hadd, -, -⟩
  change ∀ a b : Matrix (Fin 2) (Fin 2) (R_196 prm),
    IsNilpotent a → IsNilpotent b → IsNilpotent (a + b) at hadd
  have hn : ∀ i j : Fin 2, i ≠ j →
      IsNilpotent (single i j (1 : R_196 prm) : Matrix (Fin 2) (Fin 2) (R_196 prm)) := by
    intro i j hij
    refine ⟨2, ?_⟩
    rw [pow_two]
    refine Matrix.ext fun a b => ?_
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all [Matrix.mul_apply, single_apply]
  have hs := hadd _ _ (hn 0 1 (by decide)) (hn 1 0 (by decide))
  set s : Matrix (Fin 2) (Fin 2) (R_196 prm) := single 0 1 1 + single 1 0 1
  have hss : s * s = 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [s, Matrix.mul_apply, single_apply]
  exact hs.not_isUnit ⟨⟨s, s, hss, hss⟩, rfl⟩

end

section

universe u

open FreeField R196 R_196 TrivSqZeroExt

namespace R_197

/-- `M₂(D)` is orthogonally finite for a division ring `D` (Noetherian, so ACC on principal left
ideals, `T_117`). -/
theorem P_39_matrix (D : Type*) [DivisionRing D] : P_39 (Matrix (Fin 2) (Fin 2) D) := by
  refine T_117 (Or.inl ?_)
  change WellFoundedGT {I : Ideal (Matrix (Fin 2) (Fin 2) D) // I.IsPrincipal}
  exact inferInstance

theorem sq_zero_of_fst {prm : R_196.Param.{u}} (X : Matrix (Fin 2) (Fin 2) (T prm))
    (h : ∀ i j, (X i j).fst = 0) : X * X = 0 := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_fst (h i j) (h j k)

end R_197

/-- `PROP_000039` for `RING_000197 = M₂(R_196)`: orthogonally finite.  Orthogonal nonzero
idempotents stay nonzero in `M₂(D)` (the kernel of the reduction is square-zero), where there are
only finitely many. -/
@[dart_ring_property]
theorem P_39_R_197 (prm : R_197.Param.{u}) : P_39 (R_197 prm) := by
  rintro ⟨e, he, hne⟩
  let ψ : T prm →+* prm.D := (φ prm).comp
    { toFun := fun x => x.fst, map_one' := fst_one, map_mul' := fun x y => fst_mul x y,
      map_zero' := fst_zero, map_add' := fun x y => fst_add x y }
  have hψ : ∀ x : T prm, ψ x = φ prm x.fst := fun x => rfl
  let Ψ : Matrix (Fin 2) (Fin 2) (T prm) →+* Matrix (Fin 2) (Fin 2) prm.D := ψ.mapMatrix
  refine R_197.P_39_matrix prm.D
    ⟨fun n => Ψ (e n), he.map Ψ, fun n h0 => hne n ?_⟩
  have hfst : ∀ i j, ((e n : Matrix (Fin 2) (Fin 2) (T prm)) i j).fst = 0 := by
    intro i j
    have h3 := congrFun (congrFun h0 i) j
    simp only [Ψ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, hψ] at h3
    exact φ_injective (by rw [h3, map_zero])
  have hsq : (e n) * (e n) = 0 := R_197.sq_zero_of_fst (e n) hfst
  exact (he.idem n).eq.symm.trans hsq

end

section

open _root_.Matrix

/-- `PROP_000040` for `RING_000197`: not Abelian — `E₀₀` is an idempotent not commuting with
`E₀₁` (DaRT: "because it is a proper matrix ring"). -/
@[dart_ring_property]
theorem not_P_40_R_197 (prm : R_197.Param) : ¬ P_40 (R_197 prm) := by
  intro h
  change ∀ e : Matrix (Fin 2) (Fin 2) (R_196 prm), IsIdempotentElem e → ∀ x : Matrix (Fin 2) (Fin 2) (R_196 prm), e * x = x * e at h
  have := congrFun (congrFun (h (single 0 0 1) (by simp [IsIdempotentElem, single_mul_single_same])
    (single 0 1 1)) 0) 1
  simp [Matrix.mul_apply, single_apply] at this

end

section

/-- `PROP_000044` for `RING_000197`: IBN, as a matrix ring over the IBN ring `R_196`
(`invariantBasisNumber_matrix`; DaRT's reason is the map onto `M₂(ℚ)`). -/
@[dart_ring_property]
theorem P_44_R_197 (prm : R_197.Param) : P_44 (R_197 prm) := by
  have : InvariantBasisNumber (R_196 prm) := P_44_R_196 prm
  change InvariantBasisNumber (Matrix (Fin 2) (Fin 2) (R_196 prm))
  exact invariantBasisNumber_matrix (by norm_num)

end

section

/-! ### `R_197 = M₂(R_196)` is neither left nor right Bézout

`fst : R_196 → A8` sends `x₁₁, x₁₂, x₂₁` (as `inl`) to free generators, which are left (and
right) linearly independent in the free algebra `A8`; `A8` has the rank condition (augmentation
to `ℚ`). `R_197.not_isBezout_matrix_two` then refutes Bézout for `M₂(R_196)`, and for
the right side for `M₂(R_196ᵒᵖ) ≅ M₂(R_196)ᵒᵖ`. -/



universe u

open FreeField R196 R_196 TrivSqZeroExt MulOpposite

namespace R_197

/-- `x₁₁, x₁₂, x₂₁` are left linearly independent in `A8`. -/
theorem left_indep (k : Fin 3 → A8) (h : ∑ i, k i * gen (![0, 1, 2] i) = 0) : k = 0 := by
  rw [Fin.sum_univ_three] at h
  have h' : k 0 * gen 0 + k 1 * gen 1 = (-k 2) * gen 2 + 0 * gen 3 := by
    rw [zero_mul, add_zero, neg_mul, eq_neg_iff_add_eq_zero]; exact h
  obtain ⟨h0, h1, h2, -⟩ := mul_gen_pair_eq (a := 0) (b := 1) (a' := 2) (b' := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h'
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact neg_eq_zero.mp h2

/-- `x₁₁, x₁₂, x₂₁` are right linearly independent in `A8`. -/
theorem right_indep (k : Fin 3 → A8) (h : ∑ i, gen (![0, 1, 2] i) * k i = 0) : k = 0 := by
  rw [Fin.sum_univ_three] at h
  have h' : gen 0 * k 0 + gen 1 * k 1 = gen 2 * (-k 2) + gen 3 * 0 := by
    rw [mul_zero, add_zero, mul_neg, eq_neg_iff_add_eq_zero]; exact h
  obtain ⟨h0, h1, h2, -⟩ := gen_mul_pair_eq (a := 0) (b := 1) (a' := 2) (b' := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h'
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact neg_eq_zero.mp h2

theorem rankCondition_A8 : RankCondition A8 :=
  rankCondition_of_ringHom (eps0 : A8 →ₐ[ℚ] ℚ).toRingHom

theorem rankCondition_A8_op : RankCondition A8ᵐᵒᵖ :=
  rankCondition_of_ringHom
    (RingHom.fromOpposite (eps0 : A8 →ₐ[ℚ] ℚ).toRingHom fun _ _ => Commute.all _ _)

end R_197

/-- **`RING_000197` is not left Bézout** (`PROP_000067`): the left ideal of matrices with first
column in `Sx₁₁ + Sx₁₂ + Sx₂₁` and zero second column is f.g. but not principal. -/
@[dart_ring_property]
theorem not_P_67_left_R_197 (prm : R_197.Param.{u}) : ¬ P_67.left (R_197 prm) := by
  have := R_197.rankCondition_A8
  refine R_197.not_isBezout_matrix_two (R_197.fstHom prm)
    (fun i => (inl (M := M prm) (gen (![0, 1, 2] i)) : R_196 prm)) fun k hk => ?_
  exact R_197.left_indep k (by simpa [R_197.fstHom_inl] using hk)

/-- **`RING_000197` is not right Bézout** (`PROP_000067`), via `M₂(Sᵒᵖ) ≅ M₂(S)ᵒᵖ`: columns
`x₁₁F + x₁₂F + x₂₁F`. -/
@[dart_ring_property]
theorem not_P_67_right_R_197 (prm : R_197.Param.{u}) : ¬ P_67.right (R_197 prm) := fun h => by
  have := R_197.rankCondition_A8_op
  refine R_197.not_isBezout_matrix_two (R_197.fstHom prm).op
    (fun i => op (inl (M := M prm) (gen (![0, 1, 2] i)) : R_196 prm)) (fun k hk => ?_)
    (P_67.well_defined (RingEquiv.mopMatrix (m := Fin 2) (α := R_196 prm)).symm h)
  have hk' := congrArg unop hk
  simp only [Fin.sum_univ_three, unop_add, unop_mul, unop_zero] at hk'
  have := R_197.right_indep (fun i => unop (k i))
    (by simpa [Fin.sum_univ_three, R_197.fstHom_inl] using hk')
  funext i
  exact unop_injective (congrFun this i)

end

section

universe u

/-! ### `R_197 = M₂(R_196)` has no simple socle

For any ring `C`, the left socle of `M₂(C)` is two-sided, so if it were simple, right
multiplication by `E₁₁` and by `E₂₂` would be injective on it, contradicting `E₁₁ E₂₂ = 0`. -/

namespace R_197

open _root_.Matrix

/-- A simple (atomic) two-sided ideal `S` with a "matrix-unit" configuration is impossible. -/
theorem false_of_isAtom {R : Type*} [Ring R] {S : Ideal R} (hS : IsAtom S)
    (h2 : ∀ x ∈ S, ∀ c : R, x * c ∈ S) {a b u v : R}
    (hva : v * a = v) (hvu : v * u = b) (hub : u * b = u) (huv : u * v = a)
    (hab : a + b = 1) (hab0 : a * b = 0) : False := by
  have inj : ∀ e : R, ((∀ x ∈ S, x * e = 0) → S = ⊥) → ∀ x ∈ S, x * e = 0 → x = 0 := by
    intro e H x hx hxe
    have hle : S ⊓ LinearMap.ker (LinearMap.mulRight R e) ≤ S := inf_le_left
    rcases hS.le_iff.mp hle with h | h
    · have : x ∈ S ⊓ LinearMap.ker (LinearMap.mulRight R e) := ⟨hx, by simpa using hxe⟩
      rw [h] at this
      simpa using this
    · exfalso
      refine hS.1 (H fun y hy => ?_)
      have hy' : y ∈ S := hy
      rw [← h] at hy'
      have := hy'
      simpa using this.2
  have ha : ∀ x ∈ S, x * a = 0 → x = 0 := by
    refine inj a fun H => ?_
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h1 : x * v = 0 := by
      have := H _ (h2 x hx v)
      rwa [mul_assoc, hva] at this
    have h3 : x * b = 0 := by rw [← hvu, ← mul_assoc, h1, zero_mul]
    have := H x hx
    calc x = x * (a + b) := by rw [hab, mul_one]
      _ = 0 := by rw [mul_add, this, h3, add_zero]
  have hb : ∀ x ∈ S, x * b = 0 → x = 0 := by
    refine inj b fun H => ?_
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h1 : x * u = 0 := by
      have := H _ (h2 x hx u)
      rwa [mul_assoc, hub] at this
    have h3 : x * a = 0 := by rw [← huv, ← mul_assoc, h1, zero_mul]
    have := H x hx
    calc x = x * (a + b) := by rw [hab, mul_one]
      _ = 0 := by rw [mul_add, this, h3, add_zero]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.1
  refine hx0 (ha x hx (hb _ (h2 x hx a) ?_))
  rw [mul_assoc, hab0, mul_zero]

/-- The left socle of `M₂(C)` is never simple. -/
theorem not_P_98_left (C : Type*) [Ring C] : ¬ P_98.left (Matrix (Fin 2) (Fin 2) C) := by
  intro h
  have hs : IsAtom (Ring.socle (Matrix (Fin 2) (Fin 2) C)) := isSimpleModule_iff_isAtom.mp h
  refine false_of_isAtom hs (fun x hx c => ?_)
    (a := single 0 0 1) (b := single 1 1 1) (u := single 0 1 1) (v := single 1 0 1) ?_ ?_ ?_ ?_ ?_ ?_
  · have := (socle_isTwoSided (Matrix (Fin 2) (Fin 2) C)).mul_mem_of_left c hx
    exact this
  all_goals
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single_apply]

end R_197

/-- **`RING_000197` has no simple left socle** (`PROP_000098`). -/
@[dart_ring_property]
theorem not_P_98_left_R_197 (prm : R_197.Param.{u}) : ¬ P_98.left (R_197 prm) :=
  R_197.not_P_98_left (R_196 prm)

/-- **`RING_000197` has no simple right socle** (`PROP_000098`), via `M₂(Cᵒᵖ) ≅ M₂(C)ᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_98_right_R_197 (prm : R_197.Param.{u}) : ¬ P_98.right (R_197 prm) := fun h =>
  R_197.not_P_98_left (R_196 prm)ᵐᵒᵖ
    (P_98.well_defined (RingEquiv.mopMatrix (m := Fin 2) (α := R_196 prm)).symm h)

end

section

/-! ### `R_197 = M₂(R_196)` is compressible

Every nonzero idempotent `e` of `M₂(R_196)` is full: `π e ≠ 0` (the kernel of
`π : M₂(R_196) ↠ M₂(A8)` squares to zero), `π e` is full in `M₂(A8)` because `A8` is a fir
(`R_197.exists_sum_eq_one_A8`), and a lift `Σ aⱼ e bⱼ ≡ 1 mod ker π` is a unit. Then
`p144_of_forall_full`. -/



universe u

namespace R_197

theorem exists_sum_eq_one {prm : R_196.Param.{u}} {e : Matrix (Fin 2) (Fin 2) (R_196 prm)}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ a b : Fin 2 → Matrix (Fin 2) (Fin 2) (R_196 prm), ∑ j, a j * e * b j = 1 := by
  have hpe : piMat prm e ≠ 0 := fun h => he0 (by rw [← he.eq]; exact mul_eq_zero_of_piMat h h)
  obtain ⟨a, b, hab⟩ := exists_sum_eq_one_A8 (he.map (piMat prm)) hpe
  set x := ∑ j, lift prm (a j) * e * lift prm (b j) with hx
  have hpx : piMat prm x = 1 := by
    simp only [hx, map_sum, map_mul, piMat_lift]
    exact hab
  have hn : piMat prm (x - 1) = 0 := by rw [map_sub, hpx, map_one, sub_self]
  have hu : IsUnit x := by
    have hJ := mem_jacobson_of_piMat hn
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ) 1
    rwa [one_mul, add_sub_cancel] at this
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun j => lift prm (a j),
    fun j => lift prm (b j) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) (R_196 prm)), ?_⟩
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← hx, ← hu, Units.mul_inv]

end R_197

/-- **`RING_000197` is compressible** (`PROP_000144`): every nonzero idempotent is full. -/
@[dart_ring_property]
theorem P_144_R_197 (prm : R_197.Param.{u}) : P_144 (R_197 prm) :=
  p144_of_forall_full fun e he he0 => by
    obtain ⟨a, b, hab⟩ := R_197.exists_sum_eq_one (prm := prm) he he0
    exact ⟨2, a, b, hab⟩

end

section

universe u

namespace R_197

open _root_.Matrix

/-- **`M₂(C)` is not left McCoy** (`PROP_000156`) for any nontrivial ring `C` (Camillo–Nielsen
Prop. 10.2); no commutativity needed. -/
theorem not_P_156_left (C : Type*) [Ring C] [Nontrivial C] :
    ¬ P_156.left (Matrix (Fin 2) (Fin 2) C) := by
  refine ExchangeMcCoy.not_P_156_left_of_matrixUnit (E := single 0 0 1) (u := single 0 1 1)
    (v := single 1 0 1) ?_ ?_ ?_ ?_ ?_
  · change single 0 0 (1 : C) * single 0 0 1 = single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  · rw [Matrix.single_mul_single_same, mul_one]
  · simp
  · rw [Matrix.single_mul_single_same, mul_one]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this

end R_197

/-- **`RING_000197` is not left McCoy** (`PROP_000156`). -/
@[dart_ring_property]
theorem not_P_156_left_R_197 (prm : R_197.Param.{u}) : ¬ P_156.left (R_197 prm) :=
  R_197.not_P_156_left (R_196 prm)

/-- **`RING_000197` is not right McCoy** (`PROP_000156`), via `M₂(Cᵒᵖ) ≅ M₂(C)ᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_156_right_R_197 (prm : R_197.Param.{u}) : ¬ P_156.right (R_197 prm) := fun h =>
  R_197.not_P_156_left (R_196 prm)ᵐᵒᵖ
    (P_156.well_defined (RingEquiv.mopMatrix (m := Fin 2) (α := R_196 prm)).symm h)

end

section

/-! ### `R_197 = M₂(R_196)` is an IC ring

`M₂(A8)` is IC (`R_197.ic_A8`: over the fir `A8` every summand of `A8²` is free, of a rank fixed
by IBN), and IC descends along `π : M₂(R_196) ↠ M₂(A8)`, whose kernel lies in the Jacobson radical
(`RegUReg.of_ker_le_jacobson`, Khurana–Lam Prop. 5.2(1)). -/



universe u

open P158

/-- **`RING_000197` is an IC ring** (`PROP_000158`). -/
@[dart_ring_property]
theorem P_158_R_197 (prm : R_197.Param.{u}) : P_158 (R_197 prm) :=
  ic_iff_regUReg.2 (RegUReg.of_ker_le_jacobson (R_197.piMat prm) (R_197.piMat_surjective prm)
    (fun _ h => R_197.mem_jacobson_of_piMat h) (ic_iff_regUReg.1 R_197.ic_A8))

end

end DartLean
