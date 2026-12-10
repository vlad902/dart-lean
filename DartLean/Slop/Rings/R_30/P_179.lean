module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.Slop.Rings.R_30.Socle

@[expose] public section

namespace DartLean

/-! # `RING_000030` is left but not right mininjective (`PROP_000179`)

* **Left.**  The only minimal left ideal is `J = [[0, ℤ/(2)], [0, 0]] = R·u` with `u = E₁₂`.  If
  `l(u) ⊆ l(b)` for `b = [[a, n], [0, β]]`, then `2E₁₁ · u = 0` forces `a = 0` and
  `E₂₂ · u = 0` forces `β = 0`, so `b = [[0, n], [0, 0]] = u · [[0, 0], [0, n]]`.
* **Right.**  `uR` is a minimal right ideal and `r(u) = {[[a, m], [0, 0]]} ⊆ r(E₂₂)`, but
  `E₂₂ ∉ R u = {[[0, a], [0, 0]]}`.
-/

/-- `RING_000030` is left mininjective, see the note above. -/
@[dart_ring_property]
theorem P_179_left_R_30 : P_179.left R_30 := by
  refine P_179_left_iff_elementwise.mpr fun a ha b hb => ?_
  have haJ : a ∈ Ring.jacobson R_30 :=
    R_30_atom_le_jacobson ha (Ideal.subset_span rfl)
  obtain ⟨q, rfl⟩ := R_30_mem_jacobson_iff_mk.mp haJ
  have ha0 : q ≠ 0 := by
    rintro rfl
    rw [R_30.mk_zero] at ha
    exact ha.1 (by simp)
  have hq : q = 1 := by
    have : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
    exact this q ha0
  subst hq
  obtain ⟨a', b', n', rfl⟩ := R_30.exists_mk b
  have h1 := hb (R_30.mk 2 0 0) (by
    rw [R_30.mk_mul_mk, ← R_30.mk_zero, R_30.mk_eq_mk_iff]
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    exact ⟨by norm_num, by simp, by rw [this]; simp⟩)
  have h2 := hb (R_30.mk 0 1 0) (by
    rw [R_30.mk_mul_mk, ← R_30.mk_zero, R_30.mk_eq_mk_iff]
    exact ⟨by simp, by simp, by simp⟩)
  rw [R_30.mk_mul_mk, ← R_30.mk_zero, R_30.mk_eq_mk_iff] at h1 h2
  have ha' : a' = 0 := by have := h1.1; omega
  have hb' : b' = 0 := by simpa using h2.2.1
  subst ha' hb'
  refine ⟨R_30.mk 0 n' 0, ?_⟩
  rw [R_30.mk_mul_mk, R_30.mk_eq_mk_iff]
  simp

/-- `RING_000030` is not right mininjective, see the note above. -/
@[dart_ring_property]
theorem not_P_179_right_R_30 : ¬ P_179.right R_30 := by
  intro h
  obtain ⟨c, hc⟩ := MinInjArtinian.exists_eq_mul_of_P_179_right h (R_30.mk 0 0 1) (R_30.mk 0 1 0)
    R_30.isAtom_span_xOff (fun x hx => by
      rw [R_30.off_one_mul, ← R_30.mk_zero, R_30.mk_eq_mk_iff] at hx
      rw [R_30.diag_one_mul, hx.2.2, R_30.mk_zero])
  obtain ⟨a, b, n, rfl⟩ := R_30.exists_mk c
  rw [R_30.mk_mul_mk, R_30.mk_eq_mk_iff] at hc
  simpa using hc.2.1

end DartLean
