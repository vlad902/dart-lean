module

public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.QuasiFrobenius.FrobeniusSocle

/-! # A Frobenius algebra whose completion at an idempotent ideal is `T₂(𝔽₂)`

`A = NakA = 𝔽₂Q/rad²` (`Q` the cyclic quiver `1 → 2 → 3 → 1`, `DartLean/Slop/Rings/R_100008/NakayamaCycleWitness.lean`)
is a Frobenius algebra, hence Frobenius (`P_18`) and quasi-Frobenius (`P_19`). The two-sided ideal
`A e₃ A` (spanned by `e₃, β, γ`) is idempotent, and `A ⧸ A e₃ A ≅ T₂(𝔽₂) = R_217` via
`el d₁ d₂ d₃ a b c ↦ [[d₁, a], [0, d₂]]` (`proj`); `T₂(𝔽₂)` is not QF. So the `A e₃ A`-adic
completion of `A` is `T₂(𝔽₂)`, refuting `MP_13` for `P_18`, `P_19` (and anything between QF and
"Frobenius algebra" that `T₂(𝔽₂)` fails). The Peirce condition `(1 - q) p (1 - q) = 0` with
`q = 1 - e = e₃` feeds `not_MP_13_of_surjective_of_forall_mem_ker_peirce`. -/

@[expose] public section

namespace DartLean

namespace NakayamaCycle

/-- `el d₁ d₂ d₃ a b c ↦ [[d₁, a], [0, d₂]]`, read off matrix entries. -/
def projFun (x : NakA) : R_217 := R_217.mk (x.val 0 0) (x.val 1 1) (x.val 0 4)

@[simp] theorem projFun_el (d₁ d₂ d₃ a b c : ZMod 2) :
    projFun (el d₁ d₂ d₃ a b c) = R_217.mk d₁ d₂ a := by
  simp [projFun, el, mat]

/-- The quotient map `A ↠ A ⧸ A e₃ A ≅ T₂(𝔽₂)`. -/
def proj : NakA →+* R_217 where
  toFun := projFun
  map_one' := by rw [el_one, projFun_el, R_217.mk_one]
  map_mul' x y := by
    obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective x
    obtain ⟨d₁', d₂', d₃', a', b', c', rfl⟩ := el_surjective y
    rw [el_mul, projFun_el, projFun_el, projFun_el, R_217.mk_mul_mk]
  map_zero' := by rw [el_zero, projFun_el, R_217.mk_zero]
  map_add' x y := by
    obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective x
    obtain ⟨d₁', d₂', d₃', a', b', c', rfl⟩ := el_surjective y
    rw [el_add, projFun_el, projFun_el, projFun_el, R_217.mk_add_mk]

theorem proj_surjective : Function.Surjective proj := fun x ↦ by
  obtain ⟨p, q, n, rfl⟩ := R_217.exists_mk x
  exact ⟨el p q 0 n 0 0, projFun_el ..⟩

/-- `ker proj = A e₃ A`: every kernel element `p` satisfies `e p e = 0` with `e = 1 - e₃`. -/
theorem peirce_ker (p : NakA) (hp : p ∈ RingHom.ker proj) :
    ∃ q ∈ RingHom.ker proj, (1 - q) * p * (1 - q) = 0 := by
  refine ⟨1 - e, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_one]
    change 1 - projFun (el 1 1 0 0 0 0) = 0
    rw [projFun_el, R_217.mk_one, sub_self]
  · rw [sub_sub_cancel]
    obtain ⟨d₁, d₂, d₃, a, b, c, rfl⟩ := el_surjective p
    have hp' : R_217.mk d₁ d₂ a = R_217.mk 0 0 0 := by
      rw [R_217.mk_zero, ← projFun_el d₁ d₂ d₃ a b c]
      exact hp
    obtain ⟨rfl, rfl, rfl⟩ := R_217.mk_eq_mk_iff.mp hp'
    rw [e_mul_el_mul_e]
    exact el_zero.symm

/-- **`𝔽₂Q/rad²` (cyclic quiver on three vertices) is Frobenius** (`P_18`), via the Frobenius
form `nakFrob`. -/
theorem P_18_nakA : P_18 NakA :=
  FrobeniusAlgebra.P_18_of_form (k := ZMod 2) nakFrob nakFrob_nondegenerate

end NakayamaCycle

end DartLean
