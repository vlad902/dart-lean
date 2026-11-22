module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_142.Structure
public import DartLean.Slop.Rings.R_93.ScalarFR
public import DartLean.Slop.Endomorphism.ScalarPlusFiniteRank
public import DartLean.Slop.Rings.R_142.MaxChain
public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Rings.R_143.P_45

@[expose] public section

/-! # `R_142`: ring-property facts

Proofs of `P_m` facts about `R_142` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000014` (von Neumann regular) as **true** for `RING_000142`
(`R_93 ⊗_ℚ R_93`), and it is: this is Kaplansky's Lemma 4 in *On the dimension of modules and
algebras X*, Nagoya Math. J. **13** (1958), 85–88.

The proof is `R_142.isVonNeumannRegular_R_142` (`Rings/R_142/RightIdeals.lean`): regularity climbs
the chain of two-sided ideals `C ⊗ C ⊆ B ⊗ C ⊆ ker(ε ⊗ ε) ⊆ A` by the Brown–McCoy identity
(*The maximal regular ideal of a ring*, Proc. Amer. Math. Soc. **1** (1950) 165–171), the base case
being that every element of `C ⊗ C` lies in a corner `(f_n ⊗ f_n)A` which is a **semisimple** right
`A`-module, so the right ideal it generates is a direct summand. -/
@[dart_ring_property]
theorem P_14_R_142 : P_14 R_142 := R_142.isVonNeumannRegular_R_142

end

section

/-- **`PROP_000016` (fully semiprime) holds for `RING_000142`** (`R_93 ⊗_ℚ R_93`), a cell DART
leaves blank.

A von Neumann regular ring is fully semiprime: if `a r a ∈ I` for every `r`, write `a = a x a`
(`P_14_R_142`), so `a ∈ I`. -/
@[dart_ring_property]
theorem P_16_R_142 : P_16 R_142 := by
  intro I _
  rw [semiprime_quotient_iff]
  intro a ha
  obtain ⟨x, hx⟩ := P_14_R_142 a
  rw [hx]
  exact ha x

end

section

/-- **`PROP_000017` (fully prime) fails for `RING_000142`** (`R_93 ⊗_ℚ R_93`).  DART leaves
this cell blank.

With the two counits `counit : a ⊗ b ↦ a·toQ(b)` and `counit' : a ⊗ b ↦ toQ(a)·b`, the proper
two-sided ideal `P = ker counit ∩ ker counit'` (`= S ⊗ S`) is not prime: `a = E₀₀ ⊗ 1` and
`b = 1 ⊗ E₀₀` lie outside `P`, yet `a r b ∈ P` for every `r`, since `counit b = 0` and
`counit' a = 0`. -/
@[dart_ring_property]
theorem not_P_17_R_142 : ¬ P_17 R_142 := by
  intro h
  set f := (R_142.counit : R_142 →ₐ[ℚ] R_93).toRingHom
  set g := (R_142.counit' : R_142 →ₐ[ℚ] R_93).toRingHom
  set P : TwoSidedIdeal R_142 := TwoSidedIdeal.ker f ⊓ TwoSidedIdeal.ker g
  have hmem : ∀ z, z ∈ P ↔ f z = 0 ∧ g z = 0 := fun z => by
    simp [P, TwoSidedIdeal.mem_inf, TwoSidedIdeal.mem_ker]
  have hP : P ≠ ⊤ := by
    intro hc
    have h1 : (1 : R_142) ∈ P := hc ▸ TwoSidedIdeal.mem_top _
    have := ((hmem 1).mp h1).1
    rw [map_one] at this
    exact one_ne_zero this
  have hq := (prime_quotient_iff P).mp (h P hP)
  set e : R_93 := R_93.coordElt 0
  have he : e ≠ 0 := R_93.coordElt_ne_zero 0
  have hqe : R_93.toQ e = 0 := R_93.toQ_coordElt 0
  have fa : f (e ⊗ₜ[ℚ] (1 : R_93)) = e := by
    simp [f, R_142.counit_tmul]
  have ga : g (e ⊗ₜ[ℚ] (1 : R_93)) = 0 := by
    simp [g, R_142.counit'_tmul, hqe]
  have fb : f ((1 : R_93) ⊗ₜ[ℚ] e) = 0 := by
    simp [f, R_142.counit_tmul, hqe]
  have gb : g ((1 : R_93) ⊗ₜ[ℚ] e) = e := by
    simp [g, R_142.counit'_tmul]
  rcases hq (e ⊗ₜ[ℚ] (1 : R_93)) ((1 : R_93) ⊗ₜ[ℚ] e) (fun r => by
      rw [hmem, map_mul, map_mul, map_mul, map_mul, fb, ga]; simp) with ha | hb
  · exact he (fa ▸ ((hmem _).mp ha).1)
  · exact he (gb ▸ ((hmem _).mp hb).2)

end

section

/-! ### `RING_000142` is strongly π-regular (`PROP_000045`)

Every `x ∈ R_142 = R_93 ⊗ R_93` lies in a finite-dimensional subalgebra, so it is algebraic over
`ℚ` and hence strongly π-regular; this is `R_142Local.stronglyPiRegular`
(`DartLean/Slop/Rings/R_143/P_45.lean`). -/

/-- **`PROP_000045` (strongly π-regular) for `RING_000142`.** -/
@[dart_ring_property]
theorem P_45_R_142 : P_45 R_142 := R_142Local.stronglyPiRegular

end

section

open scoped TensorProduct
open TensorProduct EndFinsupp

/-! ### `RING_000142` is compressible (`PROP_000144`)

The rank-one argument: `R_142 = R_93 ⊗_ℚ R_93` acts faithfully on
`V ⊗ V ≅ ℚ^{(ℕ × ℕ)}` (`V = ℚ^{(ℕ)}`), and its image contains every rank-one column map
`v ↦ v(i,j) • w`, since `e_{(i,j)}^* • e_{(a,b)} = (e_i^* • e_a) ⊗ (e_j^* • e_b)`.  Then
`ScalarFR.p144` applies.

* `R_142.toEnd2`: the action `R_142 →ₐ[ℚ] End_ℚ(ℚ^{(ℕ×ℕ)})`;
* `R_142.toEnd2_apply_single`: its matrix coefficients are the `coef2` of `Structure.lean`,
  which separate points, so `toEnd2` is injective. -/

namespace R_142

/-- `R_142 = R_93 ⊗ R_93` acting on `ℚ^{(ℕ × ℕ)} ≅ V ⊗ V`. -/
noncomputable def toEnd2 : R_142 →ₐ[ℚ] Module.End ℚ ((ℕ × ℕ) →₀ ℚ) :=
  ((finsuppTensorFinsupp' ℚ ℕ ℕ).conjAlgEquiv ℚ).toAlgHom.comp
    ((Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)).comp
      (Algebra.TensorProduct.map R_93.toEndAlg R_93.toEndAlg))

theorem toEnd2_tmul_apply (a b : R_93) (v : ℕ →₀ ℚ) (w : ℕ →₀ ℚ) :
    toEnd2 ((a ⊗ₜ[ℚ] b : TensorProduct ℚ R_93 R_93) : R_142)
        (finsuppTensorFinsupp' ℚ ℕ ℕ (v ⊗ₜ w)) =
      finsuppTensorFinsupp' ℚ ℕ ℕ (R_93.toEndAlg a v ⊗ₜ R_93.toEndAlg b w) := by
  rw [toEnd2, AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  change (finsuppTensorFinsupp' ℚ ℕ ℕ).conjAlgEquiv ℚ _ _ = _
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- The matrix coefficients of `toEnd2` are the tensor coefficients `coef2`. -/
theorem toEnd2_apply_single (x : R_142) (i j k l : ℕ) :
    toEnd2 x (Finsupp.single (k, l) 1) (i, j) = coef2 i j k l x := by
  have hs : (Finsupp.single (k, l) (1 : ℚ)) =
      finsuppTensorFinsupp' ℚ ℕ ℕ (Finsupp.single k 1 ⊗ₜ Finsupp.single l 1) := by
    rw [finsuppTensorFinsupp'_single_tmul_single, mul_one]
  rw [hs]
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [toEnd2_tmul_apply, finsuppTensorFinsupp'_apply_apply, coef2_tmul, R_93.coef_apply,
        R_93.coef_apply]
      rfl
  | add x y hx hy => rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hx, hy, map_add]

theorem toEnd2_injective : Function.Injective toEnd2 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨⟨i, k⟩, ⟨j, l⟩, h⟩ := exists_map_tensor_ne_zero (K := ℚ)
    (fun p : ℕ × ℕ => R_93.coef p.1 p.2) (fun r hr => R_93.eq_zero_of_coef r hr)
    (fun p : ℕ × ℕ => R_93.coef p.1 p.2) (fun r hr => R_93.eq_zero_of_coef r hr)
    (t := (x : TensorProduct ℚ R_93 R_93)) hx0
  refine h ?_
  have := toEnd2_apply_single x i j k l
  rw [hx] at this
  exact this.symm

theorem toEnd2_rankOne_single (i j a b : ℕ) (c : ℚ) :
    toEnd2 ((R_93.rankOneElt (Finsupp.lapply i) (Finsupp.single a c) ⊗ₜ[ℚ]
        R_93.rankOneElt (Finsupp.lapply j) (Finsupp.single b 1) : TensorProduct ℚ R_93 R_93) :
        R_142) = rankOne (i, j) (Finsupp.single (a, b) c) := by
  refine Finsupp.lhom_ext fun p r => ?_
  obtain ⟨k, l⟩ := p
  have hs : (Finsupp.single (k, l) r) =
      finsuppTensorFinsupp' ℚ ℕ ℕ (Finsupp.single k r ⊗ₜ Finsupp.single l 1) := by
    rw [finsuppTensorFinsupp'_single_tmul_single, mul_one]
  have h1 : R_93.toEndAlg (R_93.rankOneElt (Finsupp.lapply i) (Finsupp.single a c))
      (Finsupp.single k r) = Finsupp.single k r i • Finsupp.single a c := rfl
  have h2 : R_93.toEndAlg (R_93.rankOneElt (Finsupp.lapply j) (Finsupp.single b 1))
      (Finsupp.single l 1) = Finsupp.single l (1 : ℚ) j • Finsupp.single b 1 := rfl
  rw [hs, toEnd2_tmul_apply, h1, h2, rankOne_apply, finsuppTensorFinsupp'_apply_apply, smul_tmul_smul, map_smul,
    finsuppTensorFinsupp'_single_tmul_single, mul_one]

theorem toEnd2_rankOne (p : ℕ × ℕ) (w : (ℕ × ℕ) →₀ ℚ) : ∃ x : R_142, toEnd2 x = rankOne p w := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero]; exact (rankOne_eq_zero_iff.mpr rfl).symm⟩
  | add f g hf hg =>
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      refine ⟨x + y, ?_⟩
      rw [map_add, hx, hy]
      ext v
      simp [smul_add]
  | single q c => exact ⟨_, toEnd2_rankOne_single p.1 p.2 q.1 q.2 c⟩

end R_142

/-- **`PROP_000144` (compressible) for `RING_000142`** (rank-one argument). -/
@[dart_ring_property]
theorem P_144_R_142 : P_144 R_142 :=
  ScalarFR.p144 R_142.toEnd2 R_142.toEnd2_injective R_142.toEnd2_rankOne

end

section

/-! ### `RING_000142` is a max ring on both sides (`PROP_000148`)

Both sides come from the ideal chain with division-ring corners, proved in
`DartLean/Slop/Rings/R_142/MaxChain.lean`. -/

/-- **`PROP_000148` (max ring) on the left for `RING_000142`.** -/
@[dart_ring_property]
theorem P_148_left_R_142 : P_148.left R_142 := R_142.P_148_left_chain

/-- **`PROP_000148` (max ring) on the right for `RING_000142`.** -/
@[dart_ring_property]
theorem P_148_right_R_142 : P_148.right R_142 := R_142.P_148_right_chain

end

end DartLean
