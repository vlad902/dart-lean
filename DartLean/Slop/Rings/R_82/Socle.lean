module

public import DartLean.Slop.Socle.GoodearlBergmanSocle
public import DartLean.Slop.Rings.R_82.Def
public import DartLean.Slop.Socle.SocleSingularConstructions
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingTheorems.T_593

@[expose] public section

/-! # `RING_000082`: `ker ψ` is in both socles and `R / ker ψ` is a field

Packaged hypotheses for `SocleDiv.p148_left` / `p70_left` / `p177_left`, on `R` and on `Rᵐᵒᵖ`.
The predicate is `ψ x = 0`. -/

namespace DartLean

namespace R_82

open GoodearlBergman

variable {F : Type*} [Field F]

theorem psi_sub_one {x y : Rsub F} (h : psi ((x * y : Rsub F) : E F) = 1) :
    psi ((x * y - 1 : Rsub F) : E F) = 0 := by
  rw [← psiR_apply, map_sub, map_one, psiR_apply, h, sub_self]

theorem hinv (x : Rsub F) (hx : ¬ psi (x : E F) = 0) :
    ∃ y : Rsub F, psi ((y * x - 1 : Rsub F) : E F) = 0 := by
  obtain ⟨y, hy, -⟩ := exists_mul_psi_eq_one hx
  exact ⟨y, psi_sub_one hy⟩

theorem hinv_op (x : (Rsub F)ᵐᵒᵖ) (hx : ¬ psi (x.unop : E F) = 0) :
    ∃ y : (Rsub F)ᵐᵒᵖ, psi (((y * x - 1).unop : Rsub F) : E F) = 0 := by
  obtain ⟨y, -, hy⟩ := exists_mul_psi_eq_one hx
  exact ⟨MulOpposite.op y, psi_sub_one hy⟩

theorem hmulL (a x : Rsub F) (hx : psi (x : E F) = 0) : psi ((a * x : Rsub F) : E F) = 0 := by
  rw [← psiR_apply, map_mul, psiR_apply x, hx, mul_zero]

theorem hmulR (x a : Rsub F) (hx : psi (x : E F) = 0) : psi ((x * a : Rsub F) : E F) = 0 := by
  rw [← psiR_apply, map_mul, psiR_apply x, hx, zero_mul]

theorem hsoc_op (x : (Rsub F)ᵐᵒᵖ) (hx : psi (x.unop : E F) = 0) :
    x ∈ SocleDiv.soc (Rsub F)ᵐᵒᵖ :=
  op_mem_soc_of_psi_eq_zero hx

end R_82

universe u

open GoodearlBergman

/-! ## The socles of `RING_000082` (`SUB_7`, `SUB_8`)

Goodearl–Bergman's `R = R₁ ∩ R₂`.  `ker ψ` (the finite-rank elements) lies in both socles
(`mem_soc_of_psi_eq_zero`, `op_mem_soc_of_psi_eq_zero`), and `R / ker ψ ≅ F((t))` is a field
(`exists_mul_psi_eq_one`), so both socles are exactly `ker ψ` — a larger one would contain `1`,
but `R` carries infinitely many orthogonal idempotents (the matrix units `muV i i`) and so is not
semisimple. -/

theorem R_82_not_isSemisimpleRing (prm : R_82.Param.{u}) : ¬ IsSemisimpleRing (R_82 prm) := by
  intro h
  refine (T_593 (T_189.mp h).1 : P_39 (R_82 prm))
    ⟨fun n => ⟨muV (F_82 prm) n n, muV_mem_Rsub n n⟩, ?_, fun n h0 =>
      muV_ne_zero (F := F_82 prm) n n (congrArg Subtype.val h0)⟩
  exact
    { idem := fun n => Subtype.ext (by
        change muV (F_82 prm) n n * muV (F_82 prm) n n = muV (F_82 prm) n n
        rw [muV_mul, ite_eq_left rfl])
      ortho := fun i j hij => Subtype.ext (by
        change muV (F_82 prm) i i * muV (F_82 prm) j j = 0
        rw [muV_mul, ite_eq_right hij]) }

theorem R_82_psiR_mul_sub_one {F : Type u} [Field F] {x y : Rsub F}
    (h : psi ((y * x : Rsub F) : E F) = 1) : psiR F (y * x - 1) = 0 := by
  rw [map_sub, map_one, psiR_apply, h, sub_self]

theorem R_82_psiR_mul_sub_one' {F : Type u} [Field F] {x y : Rsub F}
    (h : psi ((x * y : Rsub F) : E F) = 1) : psiR F (x * y - 1) = 0 := by
  rw [map_sub, map_one, psiR_apply, h, sub_self]

/-- **`SUB_8` (left socle) for `RING_000082`**: `ker ψ`, the finite-rank elements of `R`. -/
theorem R_82_mem_socle_iff (prm : R_82.Param.{u}) (x : R_82 prm) :
    x ∈ Ring.socle (R_82 prm) ↔ psiR (F_82 prm) x = 0 :=
  mem_socle_iff_of_exists_mul_sub_one (A := Rsub (F_82 prm))
    (P := fun x => psiR (F_82 prm) x = 0)
    (fun _ hy => (socle_eq_sSup_atoms (Rsub (F_82 prm))).symm ▸ mem_soc_of_psi_eq_zero hy)
    (fun _ hy => let ⟨z, hz, _⟩ := exists_mul_psi_eq_one hy; ⟨z, R_82_psiR_mul_sub_one hz⟩)
    (R_82_not_isSemisimpleRing prm) x

/-- **`SUB_7` (right socle) for `RING_000082`**: again `ker ψ`. -/
theorem R_82_mem_socle_op_iff (prm : R_82.Param.{u}) (x : (R_82 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_82 prm)ᵐᵒᵖ ↔ psiR (F_82 prm) x.unop = 0 := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  exact op_mem_socle_iff_of_exists_mul_sub_one (A := Rsub (F_82 prm))
    (P := fun x => psiR (F_82 prm) x = 0)
    (fun _ hy => (socle_eq_sSup_atoms (Rsub (F_82 prm))ᵐᵒᵖ).symm ▸ op_mem_soc_of_psi_eq_zero hy)
    (fun _ hy => let ⟨z, _, hz⟩ := exists_mul_psi_eq_one hy; ⟨z, R_82_psiR_mul_sub_one' hz⟩)
    (R_82_not_isSemisimpleRing prm) x

end DartLean
