module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Rings.R_217.Basic
public import DartLean.Slop.Rings.R_217.Ideals

@[expose] public section

namespace DartLean

/-! # `RING_000217` is not mininjective (`PROP_000179`)

`R_217 = T_2(𝔽_2)`.  With `n = [[0,1],[0,0]]` and `e = [[1,0],[0,0]]`, `R n = {[[0,m],[0,0]]}`
is a minimal left ideal and `l(n) = {x : x₁₁ = 0} ⊆ l(e)`, but `e ∉ n R = {[[0,m],[0,0]]}`.
So the elementwise criterion (`P_179_left_iff_elementwise`) fails on the left; the right side
follows by anti-automorphy (`R_217_left_iff_right`). -/

/-- `RING_000217` is not left mininjective. -/
@[dart_ring_property]
theorem not_P_179_left_R_217 : ¬ P_179.left R_217 := by
  intro h
  have hatom : IsAtom (Ideal.span ({R_217.mk 0 0 1} : Set R_217)) := by
    refine ⟨fun h0 => ?_, fun J hJ => ?_⟩
    · have : R_217.mk 0 0 1 ∈ (⊥ : Ideal R_217) := h0 ▸ Ideal.subset_span rfl
      rw [Ideal.mem_bot, ← R_217.mk_zero, R_217.mk_eq_mk_iff] at this
      exact absurd this.2.2 (by decide)
    · exact (R_217.le_nIdeal_cases hJ.le).resolve_right (ne_of_lt hJ)
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 h (R_217.mk 0 0 1) (R_217.mk 1 0 0) hatom
    fun x hx => by
      obtain ⟨a, b, m, rfl⟩ := R_217.exists_mk x
      rw [R_217.mk_mul_mk, ← R_217.mk_zero, R_217.mk_eq_mk_iff] at hx ⊢
      obtain ⟨-, -, hx⟩ := hx
      refine ⟨by simpa using hx, by ring, by ring⟩
  obtain ⟨c₁, c₂, c₃, rfl⟩ := R_217.exists_mk c
  rw [R_217.mk_mul_mk, R_217.mk_eq_mk_iff] at hc
  exact absurd hc.1 (by simp)

/-- `RING_000217` is not right mininjective (anti-automorphy). -/
@[dart_ring_property]
theorem not_P_179_right_R_217 : ¬ P_179.right R_217 :=
  fun h => not_P_179_left_R_217 ((R_217_left_iff_right P_179).mpr h)

end DartLean
