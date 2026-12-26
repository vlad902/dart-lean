module

public import DartLean.Slop.Triangular.TriangularUniform
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.RingTheorems.T_7
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.Localization.NonOreDomain
public import DartLean.Slop.Rings.R_165.Properties
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A left Goldie triangular ring with a non-Goldie corner

For a division ring `E` and a subring `ι : B ↪ E`, the triangular ring
`T = [[E, E], [0, B]]` (`Triangular E B E`, with `B` acting on the right of `E` through `ι`) is
**left Goldie** (`P_86.left`):

* **finite left uniform dimension** — `_T T = colOne ⊕ colTwo` with both columns uniform
  (`Triangular.hasFiniteUniformDimension_triangular`; `E` is a division ring, and a nonzero
  `b ∈ B` acts injectively on `E` since `ι b ≠ 0`);
* **ACC on left annihilators** — `T` embeds in `M₂(E)` (`toMatrix`), which is right Artinian, so
  `M₂(E)` has ACC on left annihilators (`T_7`), and that passes to subrings (`MP_3_P_89`).

The corner `E₂₂ T E₂₂ ≅ B` (`Triangular.cornerOf_B`) can be anything embeddable in a division
ring, e.g. the free algebra `ℚ⟨x, y⟩` (`RING_000165`), which is not left Goldie.  This is the
witness for `¬ MP_7 P_86`; `R_100003 prm` is this ring over such an `E`.
-/

@[expose] public section

namespace DartLean

namespace R_100003

open Triangular

universe u

variable {E B : Type u} [DivisionRing E] [Ring B] [Module Bᵐᵒᵖ E] [SMulCommClass E Bᵐᵒᵖ E]

/-- `T = [[E, E], [0, B]]` has finite left uniform dimension (it is `2`). -/
theorem P_85_left
    (hBE : ∀ (b : B) (x : E), b ≠ 0 → x ≠ 0 → (MulOpposite.op b : Bᵐᵒᵖ) • x ≠ 0) :
    P_85.left (Triangular E B E) := by
  refine hasFiniteUniformDimension_triangular (fun a a' ha ha' => ?_) hBE
    (fun n n' hn hn' => ?_)
  · exact ⟨a⁻¹, a'⁻¹, by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ ha'],
      by rw [inv_mul_cancel₀ ha]; exact one_ne_zero⟩
  · refine ⟨n⁻¹, n'⁻¹, ?_, ?_⟩
    · simp only [smul_eq_mul, inv_mul_cancel₀ hn, inv_mul_cancel₀ hn']
    · simp only [smul_eq_mul, inv_mul_cancel₀ hn]; exact one_ne_zero

variable (ι : B →+* E) (hsmul : ∀ (b : B) (x : E), (MulOpposite.op b : Bᵐᵒᵖ) • x = x * ι b)

include hsmul in
theorem snd_mul_val (x y : Triangular E B E) :
    (x * y).snd.val = x.fst.1 * y.snd.val + x.snd.val * ι y.fst.2 := by
  rw [snd_mul, TriBimod.val_add, TriBimod.smul_def, TriBimod.op_smul_def]
  change x.fst.1 • y.snd.val + (MulOpposite.op y.fst.2 : Bᵐᵒᵖ) • x.snd.val = _
  rw [smul_eq_mul, hsmul]

/-- The embedding `[[a, n], [0, b]] ↦ !![a, n; 0, ι b]` of `T` into `M₂(E)`. -/
def toMatrix (hs : ∀ (b : B) (x : E), (MulOpposite.op b : Bᵐᵒᵖ) • x = x * ι b) :
    Triangular E B E →+* Matrix (Fin 2) (Fin 2) E where
  toFun x := !![x.fst.1, x.snd.val; 0, ι x.fst.2]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]
  map_mul' x y := by
    rw [Matrix.mul_fin_two, snd_mul_val ι hs]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]

include hsmul in
theorem toMatrix_injective (hι : Function.Injective ι) : Function.Injective (toMatrix ι hsmul) := by
  intro x y hxy
  have h00 : x.fst.1 = y.fst.1 := by simpa [toMatrix] using congrFun (congrFun hxy 0) 0
  have h01 : x.snd.val = y.snd.val := by simpa [toMatrix] using congrFun (congrFun hxy 0) 1
  have h11 : ι x.fst.2 = ι y.fst.2 := by simpa [toMatrix] using congrFun (congrFun hxy 1) 1
  exact Triangular.ext (Prod.ext h00 (hι h11)) (TriBimod.val_injective h01)

include hsmul in
/-- `T` has ACC on left annihilators, as a subring of the right Artinian ring `M₂(E)`. -/
theorem P_89_left (hι : Function.Injective ι) : P_89.left (Triangular E B E) :=
  SubringOf.left_of_MP_3 MP_3_P_89 ⟨toMatrix ι hsmul, toMatrix_injective ι hsmul hι⟩
    (T_7 (R := Matrix (Fin 2) (Fin 2) E) (inferInstanceAs (IsArtinianRing _)))

include hsmul in
/-- **`T = [[E, E], [0, B]]` is left Goldie.** -/
theorem P_86_left (hι : Function.Injective ι) : P_86.left (Triangular E B E) :=
  T_116_mirror.mpr ⟨P_89_left ι hsmul hι, P_85_left fun b x hb hx => by
    rw [hsmul]; exact mul_ne_zero hx ((map_ne_zero_iff ι hι).mpr hb)⟩

end R_100003

/-- The parameters of `R_100003`: a division ring `E` containing `ℚ⟨x, y⟩`. -/
structure R_100003.Param where
  E : Type
  [divisionRing : DivisionRing E]
  ι : R_165 →+* E
  injective : Function.Injective ι

attribute [instance] R_100003.Param.divisionRing

/-- Vacuity guard: the family is nonempty. -/
instance R_100003.Param.nonempty : Nonempty R_100003.Param := by
  obtain ⟨K, _, hK⟩ := NonOreDomain.exists_divisionRing_subringOf_freeAlgebra ℚ (Fin 2)
  obtain ⟨ι, hι⟩ := (show SubringOf R_165 K from hK)
  exact ⟨⟨K, ι, hι⟩⟩

/-- `ℚ⟨x, y⟩` acts on the right of `E` through `ι`. -/
instance (prm : R_100003.Param) : Module R_165ᵐᵒᵖ prm.E :=
  Module.compHom prm.E (RingHom.op prm.ι)

instance (prm : R_100003.Param) : SMulCommClass prm.E R_165ᵐᵒᵖ prm.E :=
  ⟨fun a b x => (mul_assoc a x (prm.ι b.unop)).symm⟩

/-- **R_100003**: the triangular ring `[[E, E], [0, ℚ⟨x, y⟩]]`. -/
abbrev R_100003 (prm : R_100003.Param) : Type := Triangular prm.E R_165 prm.E

end DartLean
