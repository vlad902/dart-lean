module

public import DartLean.Slop.Injectivity.MatrixUnitsNotSimpleInjective
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Rings.R_83.RightInjective
public import DartLean.Slop.Injectivity.SimpleInjective

@[expose] public section

namespace DartLean

namespace R_83.SterSMU

open R_83 SterS

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-- In `S(C, F)`, `D λ ε = 0` only for `λ = 0`; packaged for the nonvanishing steps below. -/
theorem kappa_ne_zero_of {a : SC F F'} (h : eps F F' * a * eps F F' ≠ 0) : kappa a ≠ 0 :=
  fun h0 => h (by rw [eps_mul_mul_eps, h0, ← Dhom_apply, map_zero, zero_mul])

/-- `S ε` is a minimal left ideal: for `0 ≠ s ε`, primeness gives `ε r s ε = κ ε` with `κ ≠ 0`. -/
theorem isAtom_span_eps : IsAtom (Ideal.span ({eps F F'} : Set (SC F F'))) := by
  refine isAtom_span_singleton_of_regenerates eps_ne_zero fun z hz hz0 => ?_
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨r, hr⟩ := exists_eps_mul_ne_zero hz0
  have hrs : eps F F' * r * (s * eps F F') = D (kappa (r * s)) * eps F F' := by
    rw [← eps_mul_mul_eps]
    simp only [mul_assoc]
  rw [hrs] at hr
  have hk : kappa (r * s) ≠ 0 := fun h0 => hr (by rw [h0, ← Dhom_apply, map_zero, zero_mul])
  refine Ideal.mem_span_singleton'.mpr ⟨D (kappa (r * s))⁻¹ * eps F F' * r, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc (eps F F'), hrs, ← mul_assoc,
    ← Dhom_apply, ← Dhom_apply, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]

/-- **`S(C, F)` is not left simple-injective** (`MUNotSI`, units `E_{ij}(eₙ)`, finite column
`0`). -/
theorem not_simpleInjective_left : ¬ P_107.left (SC F F') := by
  refine MUNotSI.not_P_107_left (u := fun i j => mu (eLastC (F := F) (F' := F')) i j)
    (fun i j k l => by rw [mu_mul_mu, eLastC_idem]) eps_ne_zero isAtom_span_eps
    fun a => ?_
  obtain ⟨N, hN⟩ := exists_entry_eq_zero_of_lt a.val 1
  refine ⟨N, fun i hi => Subtype.ext ?_⟩
  change muAt eLastC i i * a.val * muAt eLastC 0 0 = (0 : E (C F F'))
  rw [muAt_mul_mul_muAt, hN i 0 hi (by omega), mul_zero, zero_mul, muAt_zero]

open MulOpposite in
/-- **`S(C, F)` is right simple-injective.**  Let `f : T → S` (`T` a right ideal) have minimal
image `K`.  Pick `0 ≠ k ∈ K`; primeness gives `y = k r ε ≠ 0` in `K`, so `K = y S`, and then
`w = κ⁻¹ ε s` with `w y = ε`.  Left multiplication by `w` carries `K` into `ε S`, which is
injective (`baer_eps`), so `w f(t) = m t`, and `f(t) = k r w f(t) = (k r m) t`. -/
theorem simpleInjective_right : P_107.right (SC F F') := by
  intro T f hs
  have hatom : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hs
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hatom.1
  set k : SC F F' := (f x₀).unop with hk
  have hk0 : k ≠ 0 := fun h => hx₀ (by rw [← op_unop (f x₀), ← hk, h, op_zero])
  obtain ⟨r, hr⟩ := exists_mul_eps_ne_zero hk0
  set y : SC F F' := k * r * eps F F' with hy
  have hymem : op y ∈ LinearMap.range f :=
    ⟨op (r * eps F F') • x₀, by
      rw [map_smul, smul_eq_mul]
      apply unop_injective
      rw [unop_mul, unop_op, unop_op, hy, hk, mul_assoc]⟩
  have hspan : LinearMap.range f = Ideal.span {op y} := by
    have hle : Ideal.span {op y} ≤ LinearMap.range f :=
      (Ideal.span_singleton_le_iff_mem _).mpr hymem
    rcases hatom.le_iff.mp hle with h | h
    · exact absurd (h ▸ Ideal.mem_span_singleton_self (op y) : op y ∈ (⊥ : Ideal (SC F F')ᵐᵒᵖ))
        (by rw [Submodule.mem_bot]; exact fun h' => hr (op_injective h'))
    · exact h.symm
  have hfy : ∀ x : T, ∃ a : SC F F', (f x).unop = y * a := fun x => by
    have hx : f x ∈ Ideal.span {op y} := hspan ▸ LinearMap.mem_range_self f x
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨a.unop, by rw [← ha, unop_mul, unop_op]⟩
  obtain ⟨s, hsy⟩ := exists_eps_mul_ne_zero hr
  have hsy' : eps F F' * s * y = D (kappa (s * k * r)) * eps F F' := by
    rw [← eps_mul_mul_eps, hy]
    simp only [mul_assoc]
  have hlam : kappa (s * k * r) ≠ 0 := fun h0 => hsy (by
    rw [hsy', h0, ← Dhom_apply, map_zero, zero_mul])
  set w : SC F F' := D (kappa (s * k * r))⁻¹ * eps F F' * s with hw
  have hwy : w * y = eps F F' := by
    rw [hw, mul_assoc, mul_assoc, ← mul_assoc (eps F F'), hsy', ← mul_assoc, ← Dhom_apply,
      ← Dhom_apply, ← map_mul, inv_mul_cancel₀ hlam, map_one, one_mul]
  have hepsw : eps F F' * w = w := by
    rw [hw, ← mul_assoc, ← mul_assoc, ← D_comm, mul_assoc (D _), eps_idem]
  set g : T →ₗ[(SC F F')ᵐᵒᵖ] (SC F F')ᵐᵒᵖ := (LinearMap.mulRight (SC F F')ᵐᵒᵖ (op w)).comp f
    with hg
  have hgx : ∀ x, (g x).unop = w * (f x).unop := fun x => by
    rw [hg, LinearMap.comp_apply, LinearMap.mulRight_apply, unop_mul, unop_op]
  obtain ⟨m, hm⟩ := baer_eps T g fun x => by rw [hgx, ← mul_assoc, hepsw]
  rw [extends_iff_eq_mulRight]
  refine ⟨op (k * r * m), fun x hx => ?_⟩
  apply unop_injective
  rw [unop_mul, unop_op]
  obtain ⟨a, ha⟩ := hfy ⟨x, hx⟩
  have h1 : (f ⟨x, hx⟩).unop = k * r * (w * (f ⟨x, hx⟩).unop) := by
    rw [ha, ← mul_assoc w, hwy, hy, mul_assoc]
  rw [h1, ← hgx, hm]
  simp only [mul_assoc]

end R_83.SterSMU

/-- **`RING_000083` is not left simple-injective** (`PROP_000107`, side 2): the matrix units
`E_{ij}(eₙ)` with the minimal left ideal `S E₀₀(eₙ)` and finite columns, via
`MUNotSI.not_P_107_left` -/
@[dart_ring_property]
theorem not_P_107_left_R_83 (prm : R_83.Param.{u}) : ¬ P_107.left (R_83 prm) :=
  R_83.SterSMU.not_simpleInjective_left (F := F_83 prm) (F' := F'_83 prm)

/-- **`RING_000083` is right simple-injective** (`PROP_000107`, side 3): it is prime, every
minimal right ideal is `≅ ε S` with `ε = E₀₀(eₙ)`, and `ε S ≅ Hom_F(S ε, F)` is injective. -/
@[dart_ring_property]
theorem P_107_right_R_83 (prm : R_83.Param.{u}) : P_107.right (R_83 prm) :=
  R_83.SterSMU.simpleInjective_right (F := F_83 prm) (F' := F'_83 prm)

end DartLean
