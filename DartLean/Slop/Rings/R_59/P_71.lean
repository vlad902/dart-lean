module

public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Rings.R_59.Letters
public import DartLean.Slop.Rings.R_59.P_88
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import DartLean.Slop.Rings.R_59.P_74

@[expose] public section

namespace DartLean

/-! # `RING_000059` is not semihereditary (`PROP_000071`)

The left ideal `I = R x + R y` is not projective.  Truncate `R_59` modulo words of length `≥ 2`:
`Φ : R_59 → ℚ ⋉ ℚ⁸` (trivial extension), `Φ r = (ε r, linear part of r)`.  If `I` were
projective, the surjection `R² → I`, `(r, s) ↦ r x + s y`, would split by some `σ`, with
`σ x = (p, q)`, `σ y = (p', q')`.  Then `p x + q y = x` and `p' x + q' y = y` give, on linear
parts, `ε p = 1` and `ε p' = 0`, while `σ` applied to Malcev's relation `a x = b y` gives
`a p = b p'`, whose linear part reads `(ε p) a = (ε p') b`, i.e. `a = 0`.  The right side follows
from the involution. -/

namespace R_59.Semihered

open MonoidAlgebra TrivSqZeroExt

/-- The truncation target `ℚ ⋉ ℚ⁸`. -/
abbrev T := TrivSqZeroExt ℚ (Fin 8 → ℚ)

/-- Words of length `0` go to `1`, letters to their basis vector, longer words to `0`. -/
noncomputable def τ0 (m : M_59) : T :=
  if (nf59 m).length = 0 then 1
  else inr (if (nf59 m).length = 1 then Pi.single (nf59 m).headI 1 else 0)

theorem τ0_one : τ0 1 = 1 := by simp [τ0]

/-- The truncation as a monoid hom. -/
noncomputable def τh : M_59 →* T where
  toFun := τ0
  map_one' := τ0_one
  map_mul' m n := by
    by_cases hm : (nf59 m).length = 0
    · rw [M_59.eq_one_of_length_nf59 m hm, one_mul, τ0_one, one_mul]
    by_cases hn : (nf59 n).length = 0
    · rw [M_59.eq_one_of_length_nf59 n hn, mul_one, τ0_one, mul_one]
    have h1 : ¬ (nf59 (m * n)).length = 0 := by rw [M_59.length_nf59_mul]; omega
    have h2 : ¬ (nf59 (m * n)).length = 1 := by rw [M_59.length_nf59_mul]; omega
    simp only [τ0, hm, hn, h1, h2, ite_false, inr_mul_inr, inr_zero]

/-- The truncation ring hom `R_59 → ℚ ⋉ ℚ⁸`. -/
noncomputable def Φ : R_59 →+* T := (MonoidAlgebra.lift ℚ T M_59 τh).toRingHom

theorem Φ_gen (i : Fin 8) : Φ (gen59 i) = inr (Pi.single i 1) := by
  change MonoidAlgebra.lift ℚ T M_59 τh (single (m59 i) 1) = _
  rw [MonoidAlgebra.lift_single, one_smul]
  simp [τh, τ0, DartLean.R_59.Prim.nf59_m59]

theorem snd_Φ_mul_gen (r : R_59) (i : Fin 8) :
    (Φ (r * gen59 i)).snd = (Φ r).fst • Pi.single i 1 := by
  rw [map_mul, Φ_gen, snd_mul]
  simp

theorem snd_Φ_gen_mul (r : R_59) (i : Fin 8) :
    (Φ (gen59 i * r)).snd = (Φ r).fst • Pi.single i 1 := by
  rw [map_mul, Φ_gen, snd_mul]
  simp

/-- The surjection `R² → I`, `(r, s) ↦ r x + s y`. -/
noncomputable def π {I : Ideal R_59} (hx : gen59 4 ∈ I) (hy : gen59 5 ∈ I) :
    (Fin 2 → R_59) →ₗ[R_59] I where
  toFun v := ⟨v 0 * gen59 4 + v 1 * gen59 5,
    I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)⟩
  map_add' v w := by
    ext
    simp only [Pi.add_apply, add_mul, Submodule.coe_add]
    abel
  map_smul' c v := by
    ext
    simp [mul_add, mul_assoc]

end R_59.Semihered

open R_59.Semihered MonoidAlgebra TrivSqZeroExt in
/-- **`RING_000059` is not left semihereditary** (`PROP_000071`). -/
@[dart_ring_property]
theorem not_P_71_left_R_59 : ¬ P_71.left R_59 := by
  intro h
  set I : Ideal R_59 := Ideal.span {gen59 4, gen59 5} with hI
  have hx : gen59 4 ∈ I := Ideal.subset_span (by simp)
  have hy : gen59 5 ∈ I := Ideal.subset_span (by simp)
  have := h I (Submodule.fg_span (Set.toFinite _))
  have hsurj : Function.Surjective (π hx hy) := by
    rintro ⟨z, hz⟩
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hz
    exact ⟨![c, d], by ext; simp [π]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (π hx hy) LinearMap.id hsurj
  have e1 := congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, hx⟩)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, π, LinearMap.coe_mk, AddHom.coe_mk]
    at e1
  have hrel : (gen59 0 • (⟨_, hx⟩ : I)) = gen59 1 • (⟨_, hy⟩ : I) := by
    ext
    simp only [Submodule.coe_smul, smul_eq_mul, gen59]
    rw [single_mul_single, single_mul_single, m59_ax_by]
  have e3 := congrFun (congrArg s hrel) 0
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e3
  set p := s ⟨_, hx⟩ 0
  set q := s ⟨_, hx⟩ 1
  set p' := s ⟨_, hy⟩ 0
  set q' := s ⟨_, hy⟩ 1
  have f1 := congrArg (fun r => (Φ r).snd 4) e1
  have f3 := congrArg (fun r => (Φ r).snd 0) e3
  simp only [map_add, snd_add, Pi.add_apply, snd_Φ_mul_gen, snd_Φ_gen_mul, Pi.smul_apply,
    smul_eq_mul, Φ_gen, snd_inr] at f1 f3
  simp at f1 f3
  simp [f1] at f3

/-- **`RING_000059` is not right semihereditary** (`PROP_000071`): the right ideal `aR + bR`,
transported by the involution. -/
@[dart_ring_property]
theorem not_P_71_right_R_59 : ¬ P_71.right R_59 :=
  RingProperty.not_right_of_starRing R_59.Inv.starRing DartLean.not_P_71_left_R_59

end DartLean
