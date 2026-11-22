module

public import DartLean.Slop.ChainConditions.SemiNoetherianLocalSeparated
public import DartLean.Slop.Rings.R_42.Subsets
public import DartLean.Slop.Rings.R_42.P_23

@[expose] public section

/-! # `RING_000042` is right semi-Noetherian (`PROP_000176`, right)

Grade `R = k[[x]] ⊕ k[[x]]y` by `deg xⁱ = i`, `deg xⁱy = i + 1`: `D n z` says `xⁿ ∣ z.fst` and
`xⁿ⁻¹ ∣ z.snd`.  Then `D a u → D b v → D (a + b) (uv)` (the relations are monomial), `D 1` is
exactly `J`, and `⋂ₙ {D n} = 0`.  So the right ideals `Fₙ = {D n}` form a separated
`J`-filtration of `R_R`, and the local ring `R` is right semi-Noetherian by C4
(`P_176_left_of_isLocalRing_of_filtration` applied to `Rᵐᵒᵖ`). -/

namespace DartLean

namespace R_42

open R_42 PowerSeries MulOpposite

variable {k : Type*} [Field k]

/-- `z` has degree `≥ n`. -/
def D (n : ℕ) (z : Lam k) : Prop := X ^ n ∣ z.fst ∧ X ^ (n - 1) ∣ z.snd.val

theorem fst_mul' (u s : Lam k) : (u * s).fst = u.fst * s.fst := by
  rw [← pair_fst_snd u, ← pair_fst_snd s, pair_mul]; rfl

theorem snd_mul' (u s : Lam k) :
    (u * s).snd.val = u.fst * s.snd.val + u.snd.val * eps k s.fst := by
  rw [← pair_fst_snd u, ← pair_fst_snd s, pair_mul]; rfl

theorem D_zero (z : Lam k) : D 0 z := ⟨by simp, by simp⟩

theorem D_add {n : ℕ} {u v : Lam k} (hu : D n u) (hv : D n v) : D n (u + v) :=
  ⟨(dvd_add hu.1 hv.1 : X ^ n ∣ u.fst + v.fst),
   (dvd_add hu.2 hv.2 : X ^ (n - 1) ∣ u.snd.val + v.snd.val)⟩

theorem D_mul {a b : ℕ} {u v : Lam k} (hu : D a u) (hv : D b v) : D (a + b) (u * v) := by
  refine ⟨?_, ?_⟩
  · rw [fst_mul', pow_add]; exact mul_dvd_mul hu.1 hv.1
  · rw [snd_mul']
    refine dvd_add ?_ ?_
    · exact (pow_dvd_pow X (by omega : a + b - 1 ≤ a + (b - 1))).trans
        (by rw [pow_add]; exact mul_dvd_mul hu.1 hv.2)
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact Dvd.dvd.mul_right hu.2 _
      · have : constantCoeff v.fst = 0 := by
          rw [← X_dvd_iff]
          simpa using (pow_dvd_pow X hb).trans hv.1
        rw [eps_apply, this, map_zero, mul_zero]
        exact dvd_zero _

theorem eq_zero_of_forall_D {z : Lam k} (h : ∀ n, D n z) : z = 0 := by
  have h1 : z.fst = 0 := by
    ext m
    have := (X_pow_dvd_iff.mp (h (m + 1)).1) m (by omega)
    simpa using this
  have h2 : z.snd.val = 0 := by
    ext m
    have := (X_pow_dvd_iff.mp (h (m + 2)).2) m (by omega)
    simpa using this
  rw [← pair_fst_snd z, h1, h2]
  rfl

/-- The filtration `Fₙ = {z : deg z ≥ n}` as left ideals of `Rᵐᵒᵖ`. -/
def F (n : ℕ) : Ideal (Lam k)ᵐᵒᵖ where
  carrier := {z | D n z.unop}
  zero_mem' := ⟨by simp, (dvd_zero _ : X ^ (n - 1) ∣ (0 : PowerSeries k))⟩
  add_mem' {a b} ha hb := D_add ha hb
  smul_mem' c z hz := by
    change D n (z.unop * c.unop)
    simpa using D_mul (b := 0) hz (D_zero c.unop)

theorem isLocalRing_op [IsLocalRing (Lam k)] : IsLocalRing (Lam k)ᵐᵒᵖ := by
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one (fun {a b} hab => ?_)
  have hab' : a.unop + b.unop = 1 := by rw [← unop_add, hab, unop_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab' with h | h
  · exact Or.inl (isUnit_op.mpr h)
  · exact Or.inr (isUnit_op.mpr h)

end R_42

/-- **`RING_000042` is right semi-Noetherian** (`PROP_000176`). -/
@[dart_ring_property]
theorem P_176_right_R_42 (prm : R_42.Param.{u}) : P_176.right (R_42 prm) := by
  have hloc : IsLocalRing (R_42.Lam prm.k) := P_23_R_42 prm
  have := R_42.isLocalRing_op (k := prm.k)
  change P_176.left (R_42.Lam prm.k)ᵐᵒᵖ
  refine SemiNoetherianLocalSeparated.P_176_left_of_isLocalRing_of_filtration R_42.F ?_ ?_ ?_
  · ext z
    simp only [Submodule.mem_top, iff_true]
    exact R_42.D_zero _
  · intro n a ha b hb
    rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal] at ha
    have ha' : ¬ IsUnit a.unop := fun h => ha (isUnit_op.mpr h)
    have h1 : R_42.D 1 a.unop := by
      refine ⟨?_, by simp⟩
      rw [pow_one, PowerSeries.X_dvd_iff]
      by_contra hc
      exact ha' ((R_42.isUnit_iff_constantCoeff_ne_zero a.unop).mpr hc)
    change R_42.D (n + 1) (b.unop * a.unop)
    exact R_42.D_mul hb h1
  · intro x hx
    have : x.unop = 0 := R_42.eq_zero_of_forall_D fun n => hx n
    rw [← MulOpposite.op_unop x, this, MulOpposite.op_zero]

end DartLean
