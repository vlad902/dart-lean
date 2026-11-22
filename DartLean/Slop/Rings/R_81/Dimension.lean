module

public import DartLean.Slop.Rings.R_81.Properties
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_81.Def
public import DartLean.Slop.Socle.LoewyLeftovers
public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

namespace R_81

open GoodearlBergman

variable {F : Type u} [Field F]

/-- Every Laurent series agrees, modulo `tⁿT`, with a finite combination of powers of `t`. -/
theorem exists_trunc (y : K F) (n : ℤ) :
    ∃ s : Finset ℤ, y - ∑ i ∈ s, y.coeff i • HahnSeries.single i (1 : F) ∈ Tge F n := by
  classical
  obtain ⟨d, hd⟩ := exists_mem_Tge y
  refine ⟨Finset.Ico d n, fun j hj => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases hdj : d ≤ j
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨hdj, hj⟩) h
  · rw [hd j (lt_of_not_ge hdj), Finset.sum_eq_zero]
    · simp
    · intro b hb
      have : b ≠ j := by have := (Finset.mem_Ico.mp hb).1; omega
      simp [Ne.symm this]

/-- An element of `R₂` with witness `(a, n)` is determined by `a` and its values on the powers
of `t`: modulo `tⁿT` every series is a finite combination of powers of `t`, and on `tⁿT` the
element acts as multiplication by `a`. -/
theorem eq_of_isR2At {x x' : E F} {a : K F} {n : ℤ} (h : IsR2At x a n) (h' : IsR2At x' a n)
    (hs : ∀ i, x (HahnSeries.single i 1) = x' (HahnSeries.single i 1)) : x = x' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨s, hz⟩ := exists_trunc y n
  set z := y - ∑ i ∈ s, y.coeff i • HahnSeries.single i (1 : F)
  have hy : y = z + ∑ i ∈ s, y.coeff i • HahnSeries.single i (1 : F) := by
    simp [z]
  rw [hy, map_add, map_add, h.2.1 z hz, h'.2.1 z hz, map_sum, map_sum]
  simp only [map_smul, hs]

/-- `#R₂ ≤ #F ^ ℵ₀`. -/
theorem mk_R2_le : #(R2 F) ≤ #F ^ ℵ₀ := by
  set κ := #F ^ ℵ₀
  have hκ0 : ℵ₀ ≤ κ := CardFam.aleph0_le_power_aleph0 F
  have hK : #(K F) = κ := CardFam.mk_laurentSeries F
  have hex : ∀ x : R2 F, ∃ p : K F × ℤ, IsR2At x.val p.1 p.2 := fun x => by
    obtain ⟨a, n, h⟩ := (x.property : IsR2 x.val)
    exact ⟨(a, n), h⟩
  have hinj : Function.Injective (fun x : R2 F =>
      ((hex x).choose, fun i : ℤ => x.val (HahnSeries.single i 1))) := by
    intro x x' hxx
    simp only [Prod.mk.injEq] at hxx
    obtain ⟨hp, hv⟩ := hxx
    have h := (hex x).choose_spec
    have h' := (hex x').choose_spec
    rw [← hp] at h'
    exact Subtype.ext (eq_of_isR2At h h' (congrFun hv))
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_prod, mk_prod, mk_arrow]
  simp only [lift_id, lift_uzero, mk_int, lift_aleph0, hK]
  rw [← power_mul, aleph0_mul_aleph0]
  exact mul_le_of_le hκ0 (mul_le_of_le hκ0 le_rfl hκ0) le_rfl

/-- The rank-one map `y ↦ y₀ · b`. -/
noncomputable def coeffZeroMul (b : K F) : E F where
  toFun y := y.coeff 0 • b
  map_add' y y' := by simp [add_smul]
  map_smul' c y := by simp [mul_smul]

/-- For `b ∈ T`, `y ↦ y₀ · b` lies in `R = R₁ ∩ R₂` (with `ψ = 0`). -/
theorem coeffZeroMul_mem {b : K F} (hb : b ∈ Tge F 0) : coeffZeroMul b ∈ Rsub F := by
  refine ⟨⟨fun y hy => ?_, fun y _ => ?_⟩, ⟨0, 1, one_pos, fun y hy => ?_, fun y => ?_⟩⟩
  · change y.coeff 0 • b ∈ V F
    rw [mem_V_iff.mp hy 0 le_rfl, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ hb
  · change y.coeff 0 • b = 0 * y
    rw [hy 0 one_pos, zero_smul, zero_mul]
  · change y.coeff 0 • b - 0 * y ∈ Tge F (-1)
    rw [zero_mul, sub_zero]
    exact Tge_antitone (by norm_num) (Submodule.smul_mem _ _ hb)

/-- `#F ^ ℵ₀ ≤ #R`: the maps `y ↦ y₀ · b`, `b ∈ T`, are pairwise distinct elements of `R`. -/
theorem le_mk_Rsub : #F ^ ℵ₀ ≤ #(Rsub F) := by
  rw [← CardFam.mk_powerSeries]
  have hT : ∀ f : PowerSeries F, HahnSeries.ofPowerSeries ℤ F f ∈ Tge F 0 := fun f i hi => by
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    have : (0 : ℤ) ≤ i := by rw [← hm]; exact Nat.cast_nonneg _
    omega
  refine mk_le_of_injective (f := fun f : PowerSeries F =>
    (⟨coeffZeroMul (HahnSeries.ofPowerSeries ℤ F f), coeffZeroMul_mem (hT f)⟩ : Rsub F)) ?_
  intro f g hfg
  have := congrArg (fun x : Rsub F => x.val 1) hfg
  simp only [coeffZeroMul, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_one,
    ite_true, one_smul] at this
  exact HahnSeries.ofPowerSeries_injective this

end R_81

/-- **`RING_000081` has cardinality `#F ^ ℵ₀`** (`DIM_000003`).  `Q ⊆ R₂`, and an element of `R₂`
is determined by `ψ(x) ∈ K`, an exponent `n`, and its values on the powers of `t`, so
`#Q ≤ #K ^ ℵ₀ = #F ^ ℵ₀`; conversely `R ⊆ Q` contains the maps `y ↦ y₀ · b`, `b ∈ F[[t]]`. -/
@[dart_ring_fact]
theorem R_81_card_eq (prm : R_81.Param.{u}) : Cardinal.mk (R_81 prm) = #prm.F ^ ℵ₀ :=
  le_antisymm
    ((mk_le_of_injective (Subring.inclusion_injective GoodearlBergman.Qsub_le_R2)).trans
      R_81.mk_R2_le)
    (R_81.le_mk_Rsub.trans
      (mk_le_of_injective (Subring.inclusion_injective GoodearlBergman.Rsub_le_Qsub)))

open GoodearlBergman

/-- `R_81` is not semisimple: it is not left Noetherian (`not_P_64_left_R_81`). -/
theorem R_81_not_isSemisimpleRing (prm : R_81.Param.{u}) : ¬ IsSemisimpleRing (R_81 prm) :=
  fun _ => not_P_64_left_R_81 prm (inferInstanceAs (IsNoetherianRing (R_81 prm)))

/-- **Loewy length** of Bergman's unit-regular ring `R_81 = Q` (left): `2`.  `ker ψ` (the
finite-rank elements) lies in the socle (`Q.mem_soc_of_psi_eq_zero`) and `Q / ker ψ = F((t))` is a
field (`Q.hinv`). -/
@[dart_ring_fact]
theorem R_81_loewyLength_eq (prm : R_81.Param.{u}) : loewyLengthLeft (R_81 prm) = 2 :=
  loewyLengthLeft_eq_two_of_exists_mul_sub_one (A := Qsub (F_81 prm))
    (P := fun x => psi (x : E (F_81 prm)) = 0)
    (fun _ hy => (socle_eq_sSup_atoms (Qsub (F_81 prm))).symm ▸ Q.mem_soc_of_psi_eq_zero hy)
    Q.hinv (R_81_not_isSemisimpleRing prm)

/-- **Loewy length** of `R_81` (right): `2`. -/
@[dart_ring_fact]
theorem R_81_loewyLength_op_eq (prm : R_81.Param.{u}) : loewyLengthLeft (R_81 prm)ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_exists_mul_sub_one (A := Qsub (F_81 prm))
    (P := fun x => psi (x : E (F_81 prm)) = 0)
    (fun _ hy => (socle_eq_sSup_atoms (Qsub (F_81 prm))ᵐᵒᵖ).symm ▸ Q.op_mem_soc_of_psi_eq_zero hy)
    Q.hinvR (R_81_not_isSemisimpleRing prm)

/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000081`: `1`.**  `Q` is prime, the
ideal `J = ker ψ` lies in the left socle and `Q / J = F((t))` is a field, so the ideals are
`0 ⊊ J ⊊ Q` (`SocleDiv.mem_iff_of_ne_bot`); both proper ones are prime. -/
@[dart_ring_fact]
theorem R_81_krullDim_eq (prm : R_81.Param.{u}) :
    ringClassicalKrullDim (R_81 prm) = 1 :=
  SocleDiv.ringClassicalKrullDim_eq_one (A := ↥(GoodearlBergman.Qsub (F_81 prm)))
    GoodearlBergman.Q.prime (P := fun x => GoodearlBergman.psi (x : GoodearlBergman.E (F_81 prm)) = 0)
    (fun _ => GoodearlBergman.Q.mem_soc_of_psi_eq_zero) GoodearlBergman.Q.hinv
    GoodearlBergman.Q.hinvR GoodearlBergman.Q.hadd GoodearlBergman.Q.hmulL GoodearlBergman.Q.hmulR
    GoodearlBergman.Q.psi_one_ne
    ⟨⟨_, GoodearlBergman.singleCoeff_mem_Qsub 0 0⟩,
      (GoodearlBergman.isRk1_singleCoeff 0 0).isJ.psi_eq_zero, fun h => by
        have := congrArg (fun x : ↥(GoodearlBergman.Qsub (F_81 prm)) =>
          (x : GoodearlBergman.E (F_81 prm)) (HahnSeries.single 0 1)) h
        simp [GoodearlBergman.singleCoeff_apply] at this⟩

end DartLean
