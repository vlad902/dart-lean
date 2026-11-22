module

public import DartLean.Slop.Rings.R_39.OpIsoR78
public import DartLean.Slop.Rings.R_39.Properties
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Triangular.TriangularExtra
public import DartLean.Slop.RingProperties.P_38.Def

@[expose] public section

/-! # `R_78`: ring-property facts

Proofs of `P_m` facts about `R_78` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

variable {prm : R_78.Param}

/-! ## `RING_000078` is not semilocal

DART's reason: *"the top is von Neumann regular but not artinian"*.  Both corners `Q = ∏F₂` and
`D = Q/M` are Boolean, hence semiprimitive, so `J(R_78) = [[0, S], [0, 0]]` and
`R_78 / J(R_78) ≅ Q × D`.  In particular `Q = RING_000057` is a homomorphic image of the top; it
is not Noetherian (`not_P_64_left_R_57`), hence not Artinian by Hopkins–Levitzki. -/

theorem R_78_jacobson_diag_eq_bot : Ring.jacobson (Q_78 × (D_78 prm)) = ⊥ :=
  jacobson_prod_eq_bot (jacobson_eq_bot_of_boolean S_39_boolean)
    (jacobson_eq_bot_of_boolean A_39_boolean)

theorem R_78_jacobson_le_ker :
    Ring.jacobson (R_78 prm) ≤ RingHom.ker (Triangular.fstRingHom (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))) := by
  intro x hx
  have h : x.fst ∈ Ring.jacobson (Q_78 × (D_78 prm)) := TrivSqZeroExt.mem_jacobson_iff.mp hx
  rw [R_78_jacobson_diag_eq_bot, Ideal.mem_bot] at h
  change x.fst.1 = 0
  rw [h]
  rfl

/-- The induced surjection `R_78 / J(R_78) ↠ Q`. -/
noncomputable def R_78topQ : ((R_78 prm) ⧸ Ring.jacobson (R_78 prm)) →+* Q_78 :=
  Ideal.Quotient.lift _ (Triangular.fstRingHom (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)))
    fun _a ha => R_78_jacobson_le_ker ha

theorem R_78topQ_surjective : Function.Surjective (R_78topQ (prm := prm)) := by
  intro q
  obtain ⟨x, hx⟩ := Triangular.fstRingHom_surjective' (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)) q
  exact ⟨Ideal.Quotient.mk (Ring.jacobson (R_78 prm)) x, hx⟩

@[dart_ring_property]
theorem not_P_24_R_78 (prm : R_78.Param) : ¬ P_24 (R_78 prm) := by
  intro h
  have hQ : IsArtinianRing Q_78 :=
    Function.Surjective.isArtinianRing (R_78topQ_surjective (prm := prm)) (H := h)
  have hN : IsNoetherianRing Q_78 := instIsNoetherianRingOfIsArtinianRing Q_78
  exact not_P_64_left_R_57 hN

end

section

variable {prm : R_78.Param}

/-- `RING_000078` has nilpotent radical: `J(R_78) = [[0, S], [0, 0]]` squares to zero, since the
diagonal `Q × D` is semiprimitive (`R_78_jacobson_diag_eq_bot`). -/
@[dart_ring_property]
theorem P_21_R_78 (prm : R_78.Param) : P_21 (R_78 prm) :=
  TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (M := TriBimod Q_78 (D_78 prm) (R_78N prm))
    R_78_jacobson_diag_eq_bot

end

section

variable {prm : R_78.Param}

/-- **`RING_000078` is 2-primal (`PROP_000034`)**: `R_78 ≅ R_39ᵐᵒᵖ` by transposition
(`R_39.opEquivR78`), `R_39` is 2-primal (`P_34_R_39`) and 2-primality is left-right symmetric. -/
@[dart_ring_property]
theorem P_34_R_78 (prm : R_78.Param) : P_34 (R_78 prm) :=
  P_34.well_defined R_39.opEquivR78 ((SymmetricRingProperty.symmetric_iff' (R_39 prm) P_34).mp (P_34_R_39 prm))

end

section

variable {prm : R_78.Param}

/-- `RING_000078` is not directly irreducible: `(e₁, 0, 0)` with `e₁ = (1, 0, 0, …) ∈ M = I_39`
(its zero set is cofinite) is a central idempotent different from `0` and `1`; it acts as `0` on
`S = Q/M`. -/
@[dart_ring_property]
theorem not_P_38_R_78 (prm : R_78.Param) : ¬ P_38 (R_78 prm) := by
  intro h
  classical
  let e1 : Q_78 := fun j => if j = 0 then 1 else 0
  have he1 : e1 ∈ (M_78 prm) := by
    rw [M_78, mem_I_39]
    refine Filter.mem_of_superset
      (Ultrafilter.compl_mem_iff_notMem.mpr (U_39_singleton_notMem 0)) fun j hj => ?_
    have hne : j ≠ 0 := hj
    simp [e1, hne]
  have hsq : e1 * e1 = e1 := Q_78_sq e1
  have hnz : e1 ≠ 0 := fun h0 => by simpa [e1] using congrFun h0 0
  have hid : IsIdempotentElem (mk78 e1 0 0 : R_78 prm) := by
    unfold IsIdempotentElem
    rw [mk78_mul_mk78, hsq]
    simp
  have hc : ∀ x : (R_78 prm), mk78 e1 0 0 * x = x * mk78 e1 0 0 := by
    intro x
    rw [← mk78_fst_snd x, mk78_mul_mk78, mk78_mul_mk78, mk78_eq_iff]
    refine ⟨mul_comm _ _, by simp, ?_⟩
    rw [R_78N_smul_eq_zero_of_mem he1]
    simp
  rcases h _ hid hc with h0 | h1
  · rw [← mk78_zero, mk78_eq_iff] at h0
    exact hnz h0.1
  · rw [← mk78_one, mk78_eq_iff] at h1
    exact zero_ne_one h1.2.1

end

section

variable {prm : R_78.Param}

/-- `RING_000078` is a PI ring: both corners `Q = ∏F₂` and `D = Q/M` are commutative, so
`(xy - yx)²` is an identity (`Triangular.P_51`). -/
@[dart_ring_property]
theorem P_51_R_78 (prm : R_78.Param) : P_51 (R_78 prm) :=
  Triangular.P_51 (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm)) (fun a b => mul_comm a b)
    (fun a b => mul_comm a b)

end

section

variable {prm : R_78.Param}

/-- `R_39 ≅ R_78ᵐᵒᵖ`: the opposite of the transposition `R_39.opEquivR78`. -/
noncomputable def R_39.equivR78Op : (R_39 prm) ≃+* (R_78 prm)ᵐᵒᵖ :=
  (RingEquiv.opOp (R_39 prm)).trans (RingEquiv.op R_39.opEquivR78)

/-- **`RING_000078` has essential left socle**: transposition `R_39ᵐᵒᵖ ≅ R_78` turns it into the
right-hand fact `P_101_right_R_39`. -/
@[dart_ring_property]
theorem P_101_left_R_78 (prm : R_78.Param) : P_101.left (R_78 prm) :=
  P_101.well_defined R_39.opEquivR78 (P_101_right_R_39 prm)

/-- **`RING_000078` has essential right socle**: `R_78ᵐᵒᵖ ≅ R_39`, which has essential left socle
(`P_101_left_R_39`). -/
@[dart_ring_property]
theorem P_101_right_R_78 (prm : R_78.Param) : P_101.right (R_78 prm) :=
  P_101.well_defined R_39.equivR78Op (P_101_left_R_39 prm)

end

section

variable {prm : R_78.Param}

/-- **`RING_000078` is right semihereditary (`PROP_000071`)**: `R_78ᵐᵒᵖ ≅ R_39`, which is left
semihereditary (`P_71_left_R_39`). -/
@[dart_ring_property]
theorem P_71_right_R_78 (prm : R_78.Param) : P_71.right (R_78 prm) :=
  P_71.well_defined R_39.equivR78Op (P_71_left_R_39 prm)

end

section

variable {prm : R_78.Param}

/-- **`RING_000078` is not right simple-injective (`PROP_000107`)**: `R_78ᵐᵒᵖ ≅ R_39`, which is not
left simple-injective (`not_P_107_left_R_39`). -/
@[dart_ring_property]
theorem not_P_107_right_R_78 (prm : R_78.Param) : ¬ P_107.right (R_78 prm) := fun h =>
  (not_P_107_left_R_39 prm) (P_107.well_defined R_39.equivR78Op.symm h)

end

section

variable {prm : R_78.Param}

/-- **`RING_000078` is compressible (`PROP_000144`)**: `R_78 ≅ R_39ᵐᵒᵖ` by transposition
(`R_39.opEquivR78`), `R_39` is compressible (`P_144_R_39`) and compressibility is left-right
symmetric. -/
@[dart_ring_property]
theorem P_144_R_78 (prm : R_78.Param) : P_144 (R_78 prm) :=
  P_144.well_defined R_39.opEquivR78
    ((SymmetricRingProperty.symmetric_iff' (R_39 prm) P_144).mp (P_144_R_39 prm))

end

end DartLean
