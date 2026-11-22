module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_134.P_98

@[expose] public section

namespace DartLean

open MulOpposite IdealHomExtension

namespace R_134

theorem c_add_one_mul_evalc (p : Polynomial (ZMod 2)) : (c + 1) * evalc p = evalc p * (c + 1) := by
  rw [add_mul, mul_add, one_mul, mul_one, evalc_mul_c]

/-- `(c + 1) n = λ(n) z` on `N`. -/
theorem c_add_one_mul_of_mem_N {n : R_134} (hn : n ∈ N) :
    (c + 1) * n = algebraMap (ZMod 2) R_134 (coA n + coB n) * z := by
  refine N_ext (mul_mem_N _ hn) (algebraMap_mul_mem_N _ z_mem_N) ?_ ?_
  · rw [add_mul, one_mul, map_add, coA_c_mul, coA_algebraMap_mul, coA_z]; ring
  · rw [add_mul, one_mul, map_add, coB_c_mul, coB_algebraMap_mul, coB_z]; ring

/-- `n ↦ (c + 1) n`, a left-linear map `N → R` onto `𝔽₂ z`. -/
noncomputable def tauHom : Nideal →ₗ[R_134] R_134 where
  toFun n := (c + 1) * n
  map_add' n m := by rw [Submodule.coe_add, mul_add]
  map_smul' r n := by
    rw [Submodule.coe_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
      mul_N (show (n : R_134) ∈ N from n.property) r, mul_N (mul_mem_N (c + 1) n.property) r, ← mul_assoc,
      ← mul_assoc, c_add_one_mul_evalc]

theorem range_tauHom : LinearMap.range tauHom = Ideal.span {z} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨n, rfl⟩
    change (c + 1) * (n : R_134) ∈ Ideal.span {z}
    rw [c_add_one_mul_of_mem_N n.property]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self z)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨⟨a, a_mem_N⟩, ?_⟩
    change (c + 1) * a = z
    rw [add_mul, one_mul, c_mul_a, z, add_comm]

/-- `N` as a left ideal of `R_134ᵐᵒᵖ` (i.e. a right ideal of `R_134`). -/
def Nop : Ideal R_134ᵐᵒᵖ where
  carrier := {X | X.unop ∈ N}
  add_mem' hX hY := N_add hX hY
  zero_mem' := zero_mem_N
  smul_mem' r X hX := mem_N_mul (show X.unop ∈ N from hX) r.unop

/-- On the right ideal `N`: `αa + βb ↦ αb`, a right-linear map onto the minimal right ideal
`𝔽₂ b`. -/
noncomputable def abHom : Nop →ₗ[R_134ᵐᵒᵖ] R_134ᵐᵒᵖ where
  toFun X := op (algebraMap (ZMod 2) R_134 (coA (X : R_134ᵐᵒᵖ).unop) * b)
  map_add' X Y := by
    rw [Submodule.coe_add, unop_add, map_add, map_add, add_mul, op_add]
  map_smul' r X := by
    have hX : (X : R_134ᵐᵒᵖ).unop ∈ N := X.property
    obtain ⟨ρ, rfl⟩ := op_surjective r
    rw [Submodule.coe_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply, unop_mul, unop_op,
      N_mul' hX, coA_algebraMap_mul, ← op_mul, mul_assoc, N_mul' b_mem_N, ← mul_assoc, ← map_mul,
      mul_comm (χ₀ ρ)]

theorem abHom_apply (X : Nop) :
    abHom X = op (algebraMap (ZMod 2) R_134 (coA (X : R_134ᵐᵒᵖ).unop) * b) := rfl

theorem range_abHom : LinearMap.range abHom = Ideal.span {op b} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X, rfl⟩
    rw [abHom_apply, Algebra.commutes, op_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨⟨op a, a_mem_N⟩, ?_⟩
    rw [abHom_apply]
    change op (algebraMap (ZMod 2) R_134 (coA (op R_134.a).unop) * R_134.b) = op R_134.b
    rw [unop_op, coA_a, map_one, one_mul]

end R_134

open R_134 in
/-- **`RING_000134` is not left simple-injective** (`PROP_000107`): `n ↦ (c + 1) n` maps the left
ideal `N` onto the minimal left ideal `𝔽₂ z`, but every extension is right multiplication by
some `y`, and `a y ∈ {0, a}` is never `(c + 1) a = z`. -/
@[dart_ring_property]
theorem not_P_107_left_R_134 : ¬ P_107.left R_134 := by
  intro h
  obtain ⟨g, hg⟩ := h Nideal tauHom
    (by rw [isSimpleModule_iff_isAtom, range_tauHom]; exact isAtom_span_z)
  have h1 : g a = z := by
    rw [hg a a_mem_N]
    change (c + 1) * a = z
    rw [add_mul, one_mul, c_mul_a, z, add_comm]
  have h2 : g a = a * g 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h1] at h2
  rcases DartLean.R_134.N_mul_eq_zero_or_self a_mem_N (g 1) with h3 | h3 <;> rw [h3] at h2
  · exact z_ne_zero h2
  · have := congrArg coB h2
    rw [coB_z, coB_a] at this
    exact one_ne_zero this

open R_134 in
/-- **`RING_000134` is not right simple-injective** (`PROP_000107`): on the right ideal `N`,
`a ↦ b`, `b ↦ 0` is right linear onto the minimal right ideal `𝔽₂ b`; an extension is left
multiplication by some `y` with `y a = b`, but then `y b = c (y a) = a ≠ 0`. -/
@[dart_ring_property]
theorem not_P_107_right_R_134 : ¬ P_107.right R_134 := by
  intro h
  obtain ⟨g, hg⟩ := h Nop abHom (by
    rw [isSimpleModule_iff_isAtom, range_abHom]; exact isAtom_span_op b_mem_N b_ne_zero)
  have happ : ∀ X : R_134ᵐᵒᵖ, g X = X * g 1 := fun X => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have ha := congrArg unop (hg (op a) a_mem_N)
  have hb := congrArg unop (hg (op b) b_mem_N)
  rw [happ, abHom_apply, unop_mul, unop_op, unop_op] at ha hb
  rw [coA_a, (algebraMap (ZMod 2) R_134).map_one, one_mul] at ha
  rw [coA_b, map_zero, zero_mul, mul_b_eq, ha, c_mul_b] at hb
  exact a_ne_zero hb

end DartLean
