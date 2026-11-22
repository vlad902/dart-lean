module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_81.GoodearlBergmanQ
public import DartLean.Slop.Rings.R_81.GoodearlBergmanCenter
public import DartLean.Slop.Rings.R_142.P_107
public import DartLean.Slop.Rings.R_81.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_81.P_13
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentsNotNoetherian
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Regular.RegularCountablyGenerated
public import DartLean.Slop.Framework.CountabilityTools

@[expose] public section

/-! # `R_81`: ring-property facts

Proofs of `P_m` facts about `R_81` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000014` ("von Neumann regular") holds for `RING_000081`** — Goodearl, *Von Neumann
Regular Rings*, Example 5.12, p. 54: *"Thus, `J` is a regular two-sided ideal of `Q`.  Inasmuch as
`Q/J ≅ K` is regular, we now see that `Q` is regular."*

This is the weaker half of DaRT's recorded `PROP_000013` ("unit regular") for this ring; the unit
part is `P_13_R_81` (`Slop/Rings/R_81/P_13.lean`).  The proof here is
`GoodearlBergman.isVonNeumannRegular_Qsub`. -/
@[dart_ring_property]
theorem P_14_R_81 (prm : R_81.Param.{u}) : P_14 (R_81 prm) :=
  GoodearlBergman.isVonNeumannRegular_Qsub (F_81 prm)

end

section

open GoodearlBergman

/-- **`RING_000081` is fully prime** (`PROP_000017`).  `Q` is prime (`GoodearlBergman.Q.prime`:
for `a, b ≠ 0` some rank-one `u ⊗ χ ∈ J` has `a (u ⊗ χ) b ≠ 0`), `J = ker ψ` lies in the left
socle (`Q.mem_soc_of_psi_eq_zero`), and `Q / J = F((t))` is a field, so the ideals are `0`, `J`,
`Q` and the proper ones are prime (`SocleDiv.p17`). -/
@[dart_ring_property]
theorem P_17_R_81 (prm : R_81.Param.{u}) : P_17 (R_81 prm) :=
  SocleDiv.p17 (A := ↥(Qsub (F_81 prm))) Q.prime (P := fun x => psi (x : E (F_81 prm)) = 0)
    (fun _ => Q.mem_soc_of_psi_eq_zero) Q.hinv Q.hinvR Q.hadd Q.hmulL Q.hmulR Q.psi_one_ne

end

section

open GoodearlBergman

/-- **`RING_000081` is not strongly π-regular** (`PROP_000045`).  The shift
`s = shiftUp : x ↦ t x − x₋₁` (multiplication by `t` on `T`, by `t` on `V` modulo `t⁻¹ ↦ 0`)
lies in `R ⊆ Q`; `sⁿ(1) = tⁿ` while every element of `s^{n+1}(K)` has zero coefficients in degrees
`0, …, n`, so `sⁿ = s^{n+1} y` is impossible (`GoodearlBergman.Q.not_p45`).  This is the mirror of
the standard witness (`z = t⁻¹` on `V`, backward shift on `T`, with `ker zᵏ` growing),
adapted to the `xⁿ = xⁿ⁺¹ y` side used by `P_45`. -/
@[dart_ring_property]
theorem not_P_45_R_81 (prm : R_81.Param.{u}) : ¬ P_45 (R_81 prm) :=
  Q.not_p45

end

section

/-! ## `R_81` is not (left- or right-) Noetherian (`¬ PROP_000064`, both sides)

`R_81 prm = ↥(Qsub F)` contains, for every `i j : ℕ`, the "`V`-matrix unit" `muV F i j`
(`DartLean/Slop/Regular/GoodearlBergman.lean`), with product law `muV i j * muV k l = if j = k then muV i l else
0`.  The diagonal family `e n := muV F n n` is therefore an infinite family of pairwise
orthogonal, nonzero idempotents in `R_81 prm`, which forces `R_81 prm` to be neither left- nor
right-Noetherian (`not_isNoetherianRing_of_orthogonalIdempotents`,
`not_isNoetherianRing_op_of_orthogonalIdempotents`) — this is DaRT's own recorded reason for
`PROP_000064` lacking on `RING_000081`: *"A Noetherian VNR ring is semisimple, and this one is
not semisimple."* -/

namespace R_81

variable {prm : R_81.Param.{u}}

/-- The diagonal family of `V`-matrix units, as elements of `R_81 prm = ↥(Qsub (F_81 prm))`. -/
noncomputable def eDiag (prm : R_81.Param.{u}) (n : ℕ) : R_81 prm :=
  ⟨GoodearlBergman.muV (F_81 prm) n n, GoodearlBergman.muV_mem_Qsub n n⟩

theorem eDiag_orthogonalIdempotents (prm : R_81.Param.{u}) :
    OrthogonalIdempotents (eDiag prm) where
  idem n := Subtype.ext (by
    change GoodearlBergman.muV (F_81 prm) n n * GoodearlBergman.muV (F_81 prm) n n
      = GoodearlBergman.muV (F_81 prm) n n
    rw [GoodearlBergman.muV_mul]
    simp)
  ortho {i j} hij := Subtype.ext (by
    change GoodearlBergman.muV (F_81 prm) i i * GoodearlBergman.muV (F_81 prm) j j = 0
    rw [GoodearlBergman.muV_mul]
    simp [hij])

theorem eDiag_ne_zero (prm : R_81.Param.{u}) (n : ℕ) : eDiag prm n ≠ 0 := fun h =>
  GoodearlBergman.muV_ne_zero n n (Subtype.ext_iff.mp h)

end R_81

@[dart_ring_property]
theorem not_P_64_left_R_81 (prm : R_81.Param.{u}) : ¬ P_64.left (R_81 prm) :=
  not_isNoetherianRing_of_orthogonalIdempotents
    (R_81.eDiag_orthogonalIdempotents prm) (R_81.eDiag_ne_zero prm)

@[dart_ring_property]
theorem not_P_64_right_R_81 (prm : R_81.Param.{u}) : ¬ P_64.right (R_81 prm) :=
  not_isNoetherianRing_op_of_orthogonalIdempotents
    (R_81.eDiag_orthogonalIdempotents prm) (R_81.eDiag_ne_zero prm)

end

section

open GoodearlBergman

/-- **`RING_000081` is right hereditary** (`PROP_000070`).  `Q` is von Neumann regular
(`isVonNeumannRegular_Qsub`), `J = ker ψ` lies in the right socle and `Q / J = F((t))` is a field,
so a right ideal inside `J` is a direct sum of minimal right ideals `eQ`, and any other right ideal
splits as `eQ ⊕ (L ∩ (1 - e)Q)` with `1 - e ∈ J` (`SocleDiv.p70_left` on `Qᵐᵒᵖ`). -/
@[dart_ring_property]
theorem P_70_right_R_81 (prm : R_81.Param.{u}) : P_70.right (R_81 prm) :=
  SocleDiv.p70_left (A := (↥(Qsub (F_81 prm)))ᵐᵒᵖ)
    (DartLean.isVonNeumannRegular_op (isVonNeumannRegular_Qsub _))
    (P := fun x => psi (x.unop : E (F_81 prm)) = 0) Q.hsoc_op Q.hinv_op Q.hmulL_op Q.hmulR_op

/-- `RING_000081` is also *left* hereditary (same argument on `Q`). -/
@[dart_ring_property]
theorem P_70_left_R_81 (prm : R_81.Param.{u}) : P_70.left (R_81 prm) :=
  SocleDiv.p70_left (A := ↥(Qsub (F_81 prm))) (isVonNeumannRegular_Qsub _)
    (P := fun x => psi (x : E (F_81 prm)) = 0)
    (fun _ => Q.mem_soc_of_psi_eq_zero) Q.hinv Q.hmulL Q.hmulR

end

section

open GoodearlBergman

/-! ### `RING_000081` is not left simple-injective (`PROP_000107`, left side)

With `gᵢ = singleCoeff (−i) (−i) : x ↦ x₋ᵢ t⁻ⁱ` and `uⱼ = singleCoeff (−j) 0 : x ↦ x₀ t⁻ʲ`
(`i, j ≥ 0`; all rank-one maps of `J`, so in `Q`), `gᵢ uⱼ = δᵢⱼ uᵢ`.  The left ideal `L = Σ Q gᵢ`
carries `f(x) = Σⱼ x uⱼ` (a finite sum on each element), with `f(gᵢ) = uᵢ`; its image is the
minimal left ideal `Q u₀` (`u₀ = 1 ⊗ coeff₀`).  An extension `x ↦ x c` would need
`gᵢ c = uᵢ`, i.e. the coefficient of `t⁻ⁱ` in `c(1)` equal to `1` for every `i ≥ 0` — impossible
for a Laurent series.  Generic engine: `R_142.not_P_107` (from `RING_000142`). -/

/-- **`RING_000081` is not left simple-injective.** -/
@[dart_ring_property]
theorem not_P_107_left_R_81 (prm : R_81.Param.{u}) : ¬ P_107.left (R_81 prm) := by
  set F := F_81 prm
  change ¬ P_107.left ↥(Qsub F)
  let sc : ℤ → ℤ → Qsub F := fun c d => ⟨singleCoeff F c d, singleCoeff_mem_Qsub c d⟩
  have hsc : ∀ c d c' d', sc c d * sc c' d' = if d = c' then sc c d' else 0 := by
    intro c d c' d'
    apply Subtype.ext
    change singleCoeff F c d * singleCoeff F c' d' = _
    rw [singleCoeff_mul]
    split_ifs <;> rfl
  have hne : singleCoeff F 0 0 ≠ 0 := by
    intro h
    have := congrArg (fun s : K F => s.coeff 0) (LinearMap.congr_fun h 1)
    simp [singleCoeff_apply] at this
  refine R_142.not_P_107 (fun i : ℕ => sc (-i) (-i)) (fun j : ℕ => sc (-j) 0) (sc 0 0)
    (fun j => ?_) ?_ (fun i => sc (-i) 0) (fun i => ⟨i + 1, fun j hj => ?_, ?_⟩) 0 (by simp) ?_
  · rw [hsc, ite_eq_left rfl]
  · rw [isSimpleModule_iff_isAtom]
    exact (isRk1_singleCoeff 0 0).isAtom_left hne
  · rw [hsc, ite_eq_right (by omega)]
  · rw [Finset.sum_eq_single i]
    · rw [hsc, ite_eq_left rfl]
    · intro j _ hj
      rw [hsc, ite_eq_right (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  · intro c
    by_contra hall
    push Not at hall
    have hci : ∀ i : ℕ, ((c : E F) 1).coeff (-(i : ℤ)) = 1 := by
      intro i
      have h1 := congrArg (fun z : Qsub F => ((z : E F) 1).coeff (-(i : ℤ))) (hall i)
      change (singleCoeff F (-i) (-i) ((c : E F) 1)).coeff (-(i : ℤ)) =
        (singleCoeff F (-i) 0 1).coeff (-(i : ℤ)) at h1
      rw [singleCoeff_apply, singleCoeff_apply, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_same] at h1
      rw [h1]
      simp
    obtain ⟨d, hd⟩ := exists_mem_Tge ((c : E F) 1)
    have := hci ((-d).toNat + 1)
    rw [hd _ (by omega)] at this
    exact zero_ne_one this

end

section

open GoodearlBergman

/-- **`RING_000081` is compressible** (`PROP_000144`), by the rank-one argument: `Q` contains the
scalars and every rank-one map `w ⊗ φ` with `φ` killing some `tⁿT`, and the coefficient
functionals separate `F((t))`; so for `c ∈ Z(eQe)` every vector of `eK` is an eigenvector of `c`
and `c = e (λ·1) e` (`GoodearlBergman.Q.p144`). -/
@[dart_ring_property]
theorem P_144_R_81 (prm : R_81.Param.{u}) : P_144 (R_81 prm) :=
  Q.p144

end

section

open GoodearlBergman

/-- **`RING_000081` is a right max ring** (`PROP_000148`): the `CornerChain` criterion with `0 < J <
Q`. `J = ker ψ` is a sum of minimal right ideals generated by rank-one maps
(`GoodearlBergman.Q.op_mem_soc_of_psi_eq_zero`) and `Q / J = F((t))` is a field
(`SocleDiv.p148_left` on `Qᵐᵒᵖ`).  This uses Goodearl's presentation of the ring rather than
O'Meara's; the two are the same ring (`Slop/Rings/R_81/Def.lean`). -/
@[dart_ring_property]
theorem P_148_right_R_81 (prm : R_81.Param.{u}) : P_148.right (R_81 prm) :=
  SocleDiv.p148_left (A := (↥(Qsub (F_81 prm)))ᵐᵒᵖ)
    (P := fun x => psi (x.unop : E (F_81 prm)) = 0) Q.hsoc_op Q.hinv_op

/-- `RING_000081` is also a *left* max ring (same argument on `Q`). -/
@[dart_ring_property]
theorem P_148_left_R_81 (prm : R_81.Param.{u}) : P_148.left (R_81 prm) :=
  SocleDiv.p148_left (A := ↥(Qsub (F_81 prm))) (P := fun x => psi (x : E (F_81 prm)) = 0)
    (fun _ => Q.mem_soc_of_psi_eq_zero) Q.hinv

end

section

universe u

/-- `F((t))` is uncountable for every field `F`: the `0`/`1`-valued power series embed
`ℕ → Bool`. -/
theorem not_countable_hahnSeries_int (F : Type u) [Field F] :
    ¬ Countable (GoodearlBergman.K F) := by
  intro h
  refine not_countable_nat_arrow_bool (Function.Injective.countable
    (f := fun b : ℕ → Bool =>
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.mk fun n => if b n then (1 : F) else 0)) ?_)
  intro b c hbc
  have hpw := HahnSeries.ofPowerSeries_injective hbc
  funext n
  have hn := congrArg (PowerSeries.coeff n) hpw
  simp only [PowerSeries.coeff_mk] at hn
  by_cases hb : b n <;> by_cases hc : c n <;> simp only [hb, hc, reduceIte] at hn ⊢
  · exact absurd hn one_ne_zero
  · exact absurd hn.symm one_ne_zero

/-- `RING_000081` is not countable: it maps onto `Q/J ≅ F((t))`, which is uncountable. -/
@[dart_ring_property]
theorem not_P_149_R_81 (prm : R_81.Param.{u}) : ¬ P_149 (R_81 prm) := by
  intro h
  have hc : Countable ↥(GoodearlBergman.Qsub (F_81 prm)) := h
  have hsurj : Function.Surjective (GoodearlBergman.psiQ (F_81 prm)) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, by rw [ha, map_zero]⟩
    · obtain ⟨w, hw⟩ := R_81.exists_unit_psiQ ha
      exact ⟨w, hw⟩
  exact not_countable_hahnSeries_int (F_81 prm) (hsurj.countable)

end

section

open GoodearlBergman

/-- **`RING_000081` is involutive** (`PROP_000163`): the adjoint for the residue pairing
`⟨f, g⟩ = res(f g)` on `F((t))` preserves `R = R₁ ∩ R₂` and `J` (an element of `J` has
finite-dimensional range `U`, and its adjoint kills the annihilator of `U`, which has finite
codimension: `GoodearlBergman.adj_isJ`), hence `Q = R + J`
(`GoodearlBergman.starRingQsub`). -/
@[dart_ring_property]
theorem P_163_R_81 (prm : R_81.Param.{u}) : P_163 (R_81 prm) :=
  ⟨starRingQsub⟩

end

end DartLean
