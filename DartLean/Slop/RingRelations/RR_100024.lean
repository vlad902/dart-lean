module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_46.Def

@[expose] public section

/-! # `RING_000069` (`ℤ_(2)`) is the center of `RING_000046` (`[[𝔽₂, 𝔽₂], [0, ℤ_(2)]]`)

A central `[[a, n], [0, b]]` has `n = 0` (commute with `E₁₁`) and `a = b̄`, the residue of `b`
mod `2` (commute with `[[0, 1], [0, 0]]`).  Conversely every `[[b̄, 0], [0, b]]` is central, so
`b ↦ [[b̄, 0], [0, b]]` is an isomorphism `ℤ_(2) ≅ Z(R_46)`.  Not a DaRT row. -/

namespace DartLean

namespace RR_100024

open R_46

/-- `b ↦ [[b̄, 0], [0, b]]`. -/
noncomputable def diag : R_69 →+* R_46 where
  toFun b := mk (R_46residue b) b 0
  map_one' := by rw [map_one]; exact Triangular.mk_one_one_zero
  map_mul' b c := by rw [mk_mul_mk, map_mul]; simp
  map_zero' := by rw [map_zero]; exact Triangular.mk_zero_zero_zero
  map_add' b c := by
    rw [map_add]
    change _ = Triangular.mk _ _ _ + Triangular.mk _ _ _
    rw [Triangular.mk_add_mk]
    exact mk_eq_mk_iff.mpr ⟨rfl, rfl, (add_zero 0).symm⟩

theorem diag_mem_center (b : R_69) : diag b ∈ Subring.center R_46 := by
  refine Subring.mem_center_iff.mpr fun g => ?_
  obtain ⟨a', b', n', rfl⟩ : ∃ a' b' n', g = mk a' b' n' :=
    ⟨_, _, _, (Triangular.mk_fst_snd g).symm⟩
  change mk a' b' n' * mk _ _ _ = mk _ _ _ * mk a' b' n'
  rw [mk_mul_mk, mk_mul_mk, mk_eq_mk_iff]
  exact ⟨mul_comm _ _, mul_comm _ _, by ring⟩

/-- **`Z(R_46) ≅ ℤ_(2)`.** -/
noncomputable def centerEquiv : R_69 ≃+* Subring.center R_46 := by
  refine RingEquiv.ofBijective (diag.codRestrict _ diag_mem_center) ⟨fun b c h => ?_, ?_⟩
  · have h' := congrArg (fun z : Subring.center R_46 => (z : R_46).fst.2) h
    change (diag b).fst.2 = (diag c).fst.2 at h'
    simpa [diag, mk, Triangular.fst_mk] using h'
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, z = mk a b n :=
      ⟨_, _, _, (Triangular.mk_fst_snd z).symm⟩
    have he := Subring.mem_center_iff.mp hz (mk 1 0 0)
    have hf := Subring.mem_center_iff.mp hz (mk 0 0 1)
    rw [mk_mul_mk, mk_mul_mk, mk_eq_mk_iff] at he hf
    have hn : n = 0 := by simpa using he.2.2
    have ha : a = R_46residue b := by simpa using hf.2.2.symm
    exact ⟨b, Subtype.ext (by
      change mk _ _ _ = mk _ _ _
      rw [ha, hn])⟩

end RR_100024

/-- `RING_000069` (`ℤ_(2)`) `CENTER_OF` `RING_000046` (`[[𝔽₂, 𝔽₂], [0, ℤ_(2)]]`), via
`b ↦ [[b̄, 0], [0, b]]` with `b̄` the residue of `b` mod `2`. Not a DaRT row. -/
@[dart_ring_rel]
theorem RR_100024 : CenterOf R_69 R_46 := ⟨RR_100024.centerEquiv⟩

end DartLean
