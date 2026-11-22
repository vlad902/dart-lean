module

public import DartLean.Slop.Triangular.TriangularRefutations
public import DartLean.Slop.Triangular.TriangularCorner
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Rings.R_1.Def
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pi.Units
public import DartLean.Slop.Framework.RingRelationMeta

/-!
# A co-Hopfian triangular ring with a non-co-Hopfian corner and centre

Let `B := ∏_{p prime} 𝔽_p` and `R := [[B, B], [0, ℤ]]`, with `B` acting on the off-diagonal copy
of `B` by multiplication on the left and `ℤ` acting on the right through `ℤ → B`.

* **`R` is co-Hopfian** (`P_83`, "zero left annihilator ⇒ unit"; `P_83_R`).  Let
  `x = [[b, n], [0, a]]` have zero left annihilator.  If `a ∉ {±1}` some prime `p` divides `a`
  (every prime divides `0`), and `[[0, ε_p], [0, 0]]` kills `x` on the left (`ε_p · a = 0` in
  `𝔽_p`).  So `a = ±1`; if some `b_p = 0` then `[[ε_p, -a·ε_p n], [0, 0]]` kills `x`.  So `b` is a
  unit of `B` too, and `x` is a unit (`TrivSqZeroExt.isUnit_iff_isUnit_fst`).
* **`E₂₂ R E₂₂ ≅ ℤ`** (`Triangular.cornerOf_B`) and **`Z(R) ≅ ℤ`** (`centerEquiv`): a central
  element has zero off-diagonal entry (commute with `E₁₁`) and `B`-entry equal to the image of its
  `ℤ`-entry (commute with `[[0, 1], [0, 0]]`), so it is an integer cast.
* **`ℤ` is not co-Hopfian**: `2` has zero annihilator and is not a unit.

Hence `P_83` is neither inherited by arbitrary corners (`MP_7`) nor by the centre (`MP_10`).  This
is a variant of `R_100020 = [[∏_p 𝔽_p, ⊕_p 𝔽_p], [0, ℤ]]`, with the off-diagonal module `⊕_p 𝔽_p`
replaced by `∏_p 𝔽_p` (the argument only needs the vectors `ε_p`).
-/

@[expose] public section

universe u

namespace DartLean

namespace R_100021

/-- `∏_{p prime} 𝔽_p`. -/
abbrev B : Type := Π p : {p : ℕ // p.Prime}, ZMod p.val

instance (p : {p : ℕ // p.Prime}) : Fact p.val.Prime := ⟨p.property⟩

/-- The off-diagonal bimodule: `B` as a `(B, ℤ)`-bimodule. -/
def N : Type := B

instance : AddCommGroup N := inferInstanceAs (AddCommGroup B)
instance : Module B N := inferInstanceAs (Module B B)
noncomputable instance : Module ℤᵐᵒᵖ N :=
  Module.compHom N ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)
instance : SMulCommClass B ℤᵐᵒᵖ N where
  smul_comm b z n := mul_smul_comm (MulOpposite.unop z) b (show B from n)

/-- Read an off-diagonal entry as an element of `B`. -/
def toB (n : N) : B := n

/-- Read an element of `B` as an off-diagonal entry. -/
def ofB (b : B) : N := b

/-- The ring `[[∏_p 𝔽_p, ∏_p 𝔽_p], [0, ℤ]]`. -/
abbrev R : Type := Triangular B ℤ N

theorem op_smul_def (a : ℤ) (n : N) : (MulOpposite.op a : ℤᵐᵒᵖ) • n = a • n := rfl

/-- `ε_p`, the `p`-th standard basis vector of `B`. -/
noncomputable def ε (p : {p : ℕ // p.Prime}) : B := Pi.single p 1

theorem ε_ne_zero (p : {p : ℕ // p.Prime}) : ε p ≠ 0 := by
  intro h
  have := congrFun h p
  simp [ε] at this

theorem zsmul_ε_of_dvd {p : {p : ℕ // p.Prime}} {a : ℤ} (h : (p.val : ℤ) ∣ a) : a • ε p = 0 := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp only [ε, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one, Pi.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mpr h
  · simp [ε, Pi.single_eq_of_ne hq]

theorem ε_mul_of_eq_zero {p : {p : ℕ // p.Prime}} {b : B} (h : b p = 0) : ε p * b = 0 := by
  funext q
  by_cases hq : q = p
  · subst hq; simp [ε, h]
  · simp [ε, Pi.single_eq_of_ne hq]

/-- **`R` is co-Hopfian** (`PROP_000083`). -/
theorem P_83_R : P_83.left R := by
  intro x hx
  obtain ⟨b, a, n, rfl⟩ : ∃ b a n, x = Triangular.mk b a n :=
    ⟨_, _, _, (Triangular.mk_fst_snd x).symm⟩
  -- the `ℤ`-entry is a unit
  have ha : IsUnit a := by
    by_contra ha
    have h1 : a.natAbs ≠ 1 := fun h => ha (Int.isUnit_iff_natAbs_eq.mpr h)
    obtain ⟨q, hdvd⟩ : ∃ q : {p : ℕ // p.Prime}, (q.val : ℤ) ∣ a := by
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd h1
      exact ⟨⟨p, hp⟩, Int.natCast_dvd.mpr hpa⟩
    have h0 := hx (Triangular.off (show N from ε q)) (by
      rw [Triangular.off_mul, Triangular.fst_mk, op_smul_def]
      change Triangular.off (show N from a • ε q) = 0
      rw [zsmul_ε_of_dvd hdvd]
      exact Triangular.off_zero)
    exact ε_ne_zero q (Triangular.off_injective (A := B) (B := ℤ) (N := N)
      (h0.trans Triangular.off_zero.symm))
  have haa : a * a = 1 := by
    rcases Int.isUnit_iff.mp ha with rfl | rfl <;> rfl
  -- the `B`-entry is a unit
  have hb : IsUnit b := by
    refine Pi.isUnit_iff.mpr fun p => ?_
    by_contra hbp
    have hbp0 : b p = 0 := by
      by_contra h; exact hbp (IsUnit.mk0 _ h)
    have h0 := hx (Triangular.mk (ε p) 0 (ofB (-(a • (ε p * toB n))))) (by
      rw [Triangular.mk_mul_mk, ← Triangular.mk_zero_zero_zero, Triangular.mk_eq_mk_iff]
      refine ⟨ε_mul_of_eq_zero hbp0, zero_mul _, ?_⟩
      rw [op_smul_def]
      change ε p * toB n + a • (-(a • (ε p * toB n))) = 0
      rw [smul_neg, smul_smul, haa, one_smul, add_neg_cancel])
    have := congrArg (fun y : R => y.fst.1) h0
    exact ε_ne_zero p (by simpa using this)
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, Triangular.fst_mk]
  exact Prod.isUnit_iff.mpr ⟨hb, ha⟩

/-- An integer cast in `R` is `[[m, 0], [0, m]]`. -/
theorem intCast_eq (m : ℤ) : (m : R) = Triangular.mk (m : B) m 0 := by
  refine Triangular.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_intCast, Triangular.fst_mk]; rfl
  · rw [TrivSqZeroExt.snd_intCast, Triangular.snd_mk]; rfl

/-- **A central element of `R` is an integer cast.** -/
theorem eq_intCast_of_mem_center {z : R} (hz : z ∈ Subring.center R) :
    z = ((z.fst.2 : ℤ) : R) := by
  have hsm := Triangular.fst_smul_eq_op_snd_smul_of_mem_center (z := z) hz (show N from (1 : B))
  rw [op_smul_def] at hsm
  change z.fst.1 * 1 = z.fst.2 • (1 : B) at hsm
  rw [mul_one, zsmul_eq_mul, mul_one] at hsm
  obtain ⟨b, a, n, rfl⟩ : ∃ b a n, z = Triangular.mk b a n :=
    ⟨_, _, _, (Triangular.mk_fst_snd z).symm⟩
  have he := Subring.mem_center_iff.mp hz Triangular.e
  rw [Triangular.e, Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff] at he
  have hn : n = 0 := by
    have := he.2.2
    simpa using this
  simp only [Triangular.fst_mk] at hsm ⊢
  rw [intCast_eq, hn, hsm]

/-- **`Z(R) ≅ ℤ`.** -/
noncomputable def centerEquiv : ℤ ≃+* Subring.center R := by
  refine RingEquiv.ofBijective (Int.castRingHom (Subring.center R)) ⟨?_, ?_⟩
  · intro m k hmk
    have h := congrArg (fun z : Subring.center R => ((z : R).fst.2 : ℤ)) hmk
    simp only [eq_intCast, Subring.coe_intCast, TrivSqZeroExt.fst_intCast] at h
    exact h
  · rintro ⟨z, hz⟩
    refine ⟨z.fst.2, Subtype.ext ?_⟩
    simp only [eq_intCast, Subring.coe_intCast]
    exact (eq_intCast_of_mem_center hz).symm

/-- `ℤ` is not co-Hopfian: `2` has zero annihilator but is not a unit. -/
@[dart_ring_property]
theorem not_P_83_left_R_1 : ¬ P_83.left R_1 := by
  intro h
  have h2 := h (2 : ℤ) (fun y hy => by
    have hy' : (show ℤ from y) * 2 = 0 := hy
    have : (show ℤ from y) = 0 := by omega
    exact this)
  have := Int.isUnit_iff.mp h2
  omega

/-- `Z(ULift R) ≅ ULift ℤ`. -/
noncomputable def centerULiftEquiv : Subring.center (ULift.{u} R) ≃+* ULift.{u} R_1 :=
  ((Subring.centerCongr (ULift.ringEquiv (R := R))).trans centerEquiv.symm).trans
    (ULift.ringEquiv (R := ℤ)).symm

/-- **`MP_7` fails for `P_83`**: `R` is co-Hopfian, its corner `E₂₂ R E₂₂ ≅ ℤ` is not. -/
theorem not_MP_7 : ¬ MP_7.{u} P_83 :=
  (Triangular.cornerOf_B (A := B) (B := ℤ) (N := N) : CornerOf R_1 R).not_MP_7
    (P_83.ulift_iff.mpr P_83_R) (fun h => not_P_83_left_R_1 (P_83.ulift_iff.mp h))

/-- **`MP_10` fails for `P_83`**: `R` is co-Hopfian, its centre `ℤ` is not. -/
theorem not_MP_10 : ¬ MP_10.{u} P_83 := fun h =>
  not_P_83_left_R_1 (P_83.ulift_iff.mp
    (P_83.well_defined centerULiftEquiv (h (P_83.ulift_iff.mpr P_83_R))))

end R_100021

end DartLean
