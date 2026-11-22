module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_67.Dimension
public import DartLean.Slop.EventuallyToeplitz.SterSShiftUnit
public import DartLean.Slop.EventuallyToeplitz.SterSCornerE00

@[expose] public section

namespace DartLean

universe u

/-! # The non-clean corner of `RING_000067`

Šter (*Corner rings of a clean ring need not be clean*, Comm. Algebra 40 (2012) 1595–1604,
Example 3.4): the corner of `R = T + F ⊆ M_ω(R₇₀)` at the matrix unit `E₀₀` is `R₇₀ = S(F, F)`
(Bergman's exchange ring over `F`), which is not clean.

* `R_67.cornerOf_R_70F`: `R_70F prm` is `CornerOf (R_67 prm)`, at `e = E₀₀ = mu00 1`.
* `not_P_52_R_70F`: `S(F, F)` is not clean — by Šter's shift argument
  (`SterS.nonempty_linearEquiv_of_clean_xInvL`) cleanness would give `F^h ≅ F^{h+1}`. -/

namespace SterS

variable {A : Type u} [Ring A]

end SterS

namespace R_67

open SterS

variable (prm : R_67.Param.{u})

/-- The matrix unit `E₀₀` of `R_67`. -/
noncomputable def e00 : R_67 prm := ⟨mu00 1, R_67.mu00_mem_sub prm 1⟩

theorem e00_idem : IsIdempotentElem (e00 prm) :=
  Subtype.ext (by change mu00 (1 : R_70F prm) * mu00 1 = mu00 1; rw [mu00_mul, mul_one])

theorem mu00_mem_corner (c : R_70F prm) :
    (⟨mu00 c, R_67.mu00_mem_sub prm c⟩ : R_67 prm) ∈ Subsemigroup.corner (e00 prm) := by
  refine (Subsemigroup.mem_corner_iff (e00_idem prm)).2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · change mu00 (1 : R_70F prm) * mu00 c = mu00 c; rw [mu00_mul, one_mul]
  · change mu00 c * mu00 (1 : R_70F prm) = mu00 c; rw [mu00_mul, mul_one]

/-- `E₀₀ R_67 E₀₀ ≅ R₇₀ = S(F, F)`. -/
noncomputable def cornerEquiv : R_70F prm ≃+* (e00_idem prm).Corner where
  toFun c := ⟨⟨mu00 c, R_67.mu00_mem_sub prm c⟩, mu00_mem_corner prm c⟩
  invFun q := entry q.val.val 0 0
  left_inv c := entry_mu00_zero_zero c
  right_inv q := by
    refine Subtype.ext (Subtype.ext ?_)
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (e00_idem prm)).1 q.property
    have h1' : mu00 (1 : R_70F prm) * q.val.val = q.val.val := congrArg Subtype.val h1
    have h2' : q.val.val * mu00 (1 : R_70F prm) = q.val.val := congrArg Subtype.val h2
    change mu00 (entry q.val.val 0 0) = q.val.val
    rw [← DartLean.SterS.mu00_one_mul_mul_mu00_one, h1', h2']
  map_mul' c c' := Subtype.ext (Subtype.ext (mu00_mul c c').symm)
  map_add' c c' := Subtype.ext (Subtype.ext (mu00_add c c'))

/-- **`R₇₀` (over `F`) is a corner ring of `RING_000067`.** -/
theorem cornerOf_R_70F : CornerOf (R_70F prm) (R_67 prm) :=
  ⟨e00 prm, e00_idem prm, ⟨cornerEquiv prm⟩⟩

end R_67

/-- **Bergman's ring `S(F, F)` over any field is not clean** (`PROP_000052`).  Šter's shift
argument: a clean decomposition of the forward shift gives `F^h ≅ F^{h+1}` as right
`F`-modules, impossible by dimension. -/
theorem not_P_52_sterS_field (F : Type u) [Field F] : ¬ P_52 ↥(SterS.sub F F) := by
  intro h
  obtain ⟨e, u, he, hu, hsum⟩ := h (SterS.toepS (SterS.xInvL F))
  obtain ⟨m, ⟨L⟩⟩ := SterS.nonempty_linearEquiv_of_clean_xInvL (A := F) he hu hsum
  let L' : (Fin m → F) ≃ₗ[F] (Fin (m + 1) → F) :=
    { L.toAddEquiv with
      map_smul' := fun c v => by
        have hop : ∀ {k : ℕ} (w : Fin k → F), MulOpposite.op c • w = c • w := fun w => by
          funext i; simp [mul_comm]
        change L (c • v) = c • L v
        rw [← hop, ← hop, map_smul] }
  have := L'.finrank_eq
  simp at this

/-- `R₇₀` over the parameter field of `RING_000067` is not clean. -/
theorem not_P_52_R_70F (prm : R_67.Param.{u}) : ¬ P_52 (R_70F prm) :=
  not_P_52_sterS_field (F_67 prm)

end DartLean
