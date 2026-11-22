module

public import DartLean.Slop.Rings.R_81.Dimension
public import DartLean.Slop.Rings.R_82.Def
public import DartLean.Slop.Rings.R_82.Properties
public import DartLean.Slop.Dimension.ClassicalKrullChain

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000082` has cardinality `#F ^ ℵ₀`** (`DIM_000003`).  `R ⊆ R₂`, and an element of `R₂`
is determined by `ψ(x) ∈ K`, an exponent `n`, and its values on the powers of `t`, so
`#R ≤ #F ^ ℵ₀`; conversely `R` contains the maps `y ↦ y₀ · b`, `b ∈ F[[t]]`. -/
@[dart_ring_fact]
theorem R_82_card_eq (prm : R_82.Param.{u}) : Cardinal.mk (R_82 prm) = #prm.F ^ ℵ₀ :=
  le_antisymm
    ((mk_le_of_injective (Subring.inclusion_injective GoodearlBergman.Rsub_le_R2)).trans
      R_81.mk_R2_le)
    R_81.le_mk_Rsub

open GoodearlBergman

/-- **Loewy length** of `R_82` (left): `2`.  The socle is `ker ψ` (`R_82_mem_socle_iff`) and
`R_82 / ker ψ ≅ F((t))` is a field. -/
@[dart_ring_fact]
theorem R_82_loewyLength_eq (prm : R_82.Param.{u}) : loewyLengthLeft (R_82 prm) = 2 :=
  loewyLengthLeft_eq_two_of_exists_mul_sub_one (A := Rsub (F_82 prm))
    (P := fun x => psiR (F_82 prm) x = 0)
    (fun x hx => (R_82_mem_socle_iff prm x).2 hx)
    (fun _ hy => let ⟨z, hz, _⟩ := exists_mul_psi_eq_one hy; ⟨z, R_82_psiR_mul_sub_one hz⟩)
    (R_82_not_isSemisimpleRing prm)

/-- **Loewy length** of `R_82` (right): `2`. -/
@[dart_ring_fact]
theorem R_82_loewyLength_op_eq (prm : R_82.Param.{u}) : loewyLengthLeft (R_82 prm)ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_exists_mul_sub_one (A := Rsub (F_82 prm))
    (P := fun x => psiR (F_82 prm) x = 0)
    (fun x hx => (R_82_mem_socle_op_iff prm (MulOpposite.op x)).2 hx)
    (fun _ hy => let ⟨z, _, hz⟩ := exists_mul_psi_eq_one hy; ⟨z, R_82_psiR_mul_sub_one' hz⟩)
    (R_82_not_isSemisimpleRing prm)

/-! ## `DIM_000001` (classical Krull dimension) for `RING_000082`: `1`

`N = ker ψ` lies in the left socle and `R / N = F((t))` is a field, so every prime either contains
`N` (and is then the maximal ideal `N`) or misses a minimal left ideal (and is then a minimal
prime): `dim R ≤ 1` (`SocleDiv.ringClassicalKrullDim_le_one`).  For `≥ 1`: the annihilator of the
minimal left ideal `R e₂` (`e₂ = singleCoeff 0 0`, the projection onto `t⁰`) is prime and lies
strictly inside the prime `N` — an `x` with `x R e₂ = 0` kills every `tᵏ = shiftUpᵏ e₂ 1`, `k ≥ 0`,
so its symbol vanishes.  (`R` is not prime, so `0` is not prime: the primes are the two
annihilators of the halves `V`, `T` and `N`.) -/

namespace R_82

open GoodearlBergman

variable {F : Type u} [Field F]

/-- `e₂ = singleCoeff 0 0 ∈ R`. -/
noncomputable def e2R : Rsub F := ⟨singleCoeff F 0 0, R_82.good_sc00.mem_Rsub⟩

theorem isAtom_e2R : IsAtom (Ideal.span {(e2R : Rsub F)}) :=
  R_82.good_sc00.isAtom_left (R_82.e2_ne_zero (F := F))

theorem psi_eq_zero_of_mem_lannSpan {x : Rsub F} (hx : x ∈ SocleDiv.lannSpan (e2R : Rsub F)) :
    psi (x : E F) = 0 := by
  obtain ⟨n, hn⟩ := exists_isR2At_psi (mem_Rsub.mp x.property).2
  have hn0 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1.le
  have h1 := hn.2.1 (HahnSeries.single n 1) (single_mem_Tge n)
  have h2 : (x : E F) (HahnSeries.single n 1) = 0 := by
    have := congrArg (fun y : Rsub F => (y : E F) 1)
      ((SocleDiv.mem_lannSpan).mp hx (shiftUpR F ^ n.toNat))
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply] at this
    rw [← this]
    have hpow : ((shiftUpR F ^ n.toNat : Rsub F) : E F) = shiftUp F ^ n.toNat := by
      rw [SubmonoidClass.coe_pow]; rfl
    have he1 : singleCoeff F 0 0 (1 : K F) = 1 := by
      rw [singleCoeff_apply]; simp
    calc (x : E F) (HahnSeries.single n 1) = (x : E F) ((shiftUp F ^ n.toNat) 1) := by
          rw [Q.shiftUp_pow_one, hn0]
      _ = _ := by
          change _ = (x : E F) (((shiftUpR F ^ n.toNat : Rsub F) : E F) (singleCoeff F 0 0 1))
          rw [hpow, he1]
  rw [h2] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right (by simp)

end R_82

open GoodearlBergman R_82 in
/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000082`: `1`.** -/
@[dart_ring_fact]
theorem R_82_krullDim_eq (prm : R_82.Param.{u}) :
    ringClassicalKrullDim (R_82 prm) = 1 := by
  change ringClassicalKrullDim (Rsub (F_82 prm)) = 1
  refine le_antisymm (SocleDiv.ringClassicalKrullDim_le_one
    (P := fun x : Rsub (F_82 prm) => psi (x : E (F_82 prm)) = 0)
    (fun _ => mem_soc_of_psi_eq_zero) R_82.hinv) ?_
  let N : TwoSidedIdeal (Rsub (F_82 prm)) := TwoSidedIdeal.ker (psiR (F_82 prm))
  have hN : IsPrimeIdeal N := by
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · have h1 : (1 : Rsub (F_82 prm)) ∈ N := by rw [h]; trivial
      rw [TwoSidedIdeal.mem_ker, map_one] at h1
      exact one_ne_zero h1
    · have := hab 1
      rw [TwoSidedIdeal.mem_ker, mul_one, map_mul] at this
      rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker]
      exact mul_eq_zero.mp this
  have he2N : (e2R : Rsub (F_82 prm)) ∈ N := by
    rw [TwoSidedIdeal.mem_ker, psiR_apply]
    exact psi_eq R_82.e2_isR2At
  have he2 : (e2R : Rsub (F_82 prm)) ∉ SocleDiv.lannSpan (e2R : Rsub (F_82 prm)) := by
    intro h
    have := congrArg (fun y : Rsub (F_82 prm) => (y : E (F_82 prm)) 1)
      ((SocleDiv.mem_lannSpan).mp h 1)
    simp [e2R, singleCoeff_apply] at this
  refine one_le_ringClassicalKrullDim_of_lt (SocleDiv.isPrimeIdeal_lannSpan isAtom_e2R) hN
    (lt_of_le_of_ne (fun x hx => ?_) fun h => he2 (h ▸ he2N))
  rw [TwoSidedIdeal.mem_ker, psiR_apply]
  exact psi_eq_zero_of_mem_lannSpan hx

end DartLean
