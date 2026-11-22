module

public import DartLean.Slop.Rings.R_67.Def

@[expose] public section

namespace DartLean

/-! # The symbol map `R = T + F ↠ F` of `RING_000067`

Šter's ring `S = T + F ⊆ M_ω(R₇₀)` (`R_67`) is the *direct* sum of the (non-unital) ideal `T` of
matrices with finitely many nonzero entries and the scalar copy `κ(F)` of the base field: a
nonzero scalar matrix has a nonzero entry in every diagonal position, hence infinitely many
nonzero entries, so `T ∩ κ(F) = 0` (`R_67.lam_unique`).  Therefore the coefficient `λ` in
`x = κ(λ) + N` is a function of `x`, and it is a surjective ring homomorphism
`R_67.symb : R_67 prm →+* F` with kernel `T`.

This is DaRT's own reason for the `PROP_000044` cell on this ring — *"has a commutative ring as a
homomorphic image (namely `R/T = F`)"* — and it is what `P_44.lean` consumes.
-/

open SterS

namespace R_67

variable {prm : R_67.Param.{u}}

/-- `κ` is injective, and more: a scalar matrix `κ(λ)` never has finitely many nonzero entries
unless `λ = 0`.  (`cF` is a ring map out of a field into a nontrivial ring, hence injective, and
`entry (diag c) i i = c` for **every** `i`.) -/
theorem eq_zero_of_finEntries_kappa {lam : F_67 prm}
    (h : FinEntries (kappa prm lam)) : lam = 0 := by
  by_contra hne
  obtain ⟨S, -, hS⟩ := h
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i ∉ S := ⟨S.sup id + 1, fun hmem => by
    have hle := Finset.le_sup (f := id) hmem
    simp only [id] at hle
    omega⟩
  have h0 : entry (kappa prm lam) i i = 0 := hS i i hi
  rw [kappa_eq, entry_diag] at h0
  simp only [ite_true] at h0
  have h2 : cF prm lam * cF prm lam⁻¹ = 0 := by rw [h0, zero_mul]
  rw [← map_mul, mul_inv_cancel₀ hne, map_one] at h2
  exact one_ne_zero h2

/-- **`T ∩ κ(F) = 0`**: the scalar coefficient in `x = κ(λ) + N` is unique. -/
theorem lam_unique {a b : F_67 prm} {M N : E (R_70F prm)}
    (hM : FinEntries M) (hN : FinEntries N)
    (h : kappa prm a + M = kappa prm b + N) : a = b := by
  have h2 : kappa prm a - kappa prm b - (N - M) = 0 := by
    have h0 := sub_eq_zero.mpr h
    rw [← h0]
    abel
  have hk : kappa prm (a - b) = N - M := by
    rw [map_sub]
    exact sub_eq_zero.mp h2
  have hfin : FinEntries (kappa prm (a - b)) := by
    have hNM : N - M = N + -M := by abel
    rw [hk, hNM]
    exact hN.add hM.neg
  exact sub_eq_zero.mp (eq_zero_of_finEntries_kappa hfin)

/-- The scalar coefficient of `x ∈ R = T + F`. -/
noncomputable def lam (prm : R_67.Param.{u}) (x : R_67 prm) : F_67 prm :=
  (mem_sub.mp x.property).choose

theorem lam_spec (x : R_67 prm) :
    ∃ N : E (R_70F prm), FinEntries N ∧ x.val = kappa prm (lam prm x) + N :=
  (mem_sub.mp x.property).choose_spec

/-- The defining property of `lam`, in the form used everywhere below. -/
theorem lam_eq {x : R_67 prm} {a : F_67 prm} {N : E (R_70F prm)} (hN : FinEntries N)
    (h : x.val = kappa prm a + N) : lam prm x = a := by
  obtain ⟨M, hM, hx⟩ := lam_spec x
  exact lam_unique hM hN (hx.symm.trans h)

/-- **The symbol map `R ↠ F`**, `κ(λ) + N ↦ λ`. -/
noncomputable def symb (prm : R_67.Param.{u}) : R_67 prm →+* F_67 prm where
  toFun := lam prm
  map_one' := lam_eq finEntries_zero (by rw [map_one, add_zero]; rfl)
  map_zero' := lam_eq finEntries_zero (by rw [map_zero, add_zero]; rfl)
  map_add' x y := by
    obtain ⟨M, hM, hx⟩ := lam_spec x
    obtain ⟨N, hN, hy⟩ := lam_spec y
    refine lam_eq (hM.add hN) ?_
    change x.val + y.val = _
    rw [hx, hy, map_add]
    abel
  map_mul' x y := by
    obtain ⟨M, hM, hx⟩ := lam_spec x
    obtain ⟨N, hN, hy⟩ := lam_spec y
    refine lam_eq
      (((hN.diag_mul (cF prm (lam prm x))).add (hM.mul_diag (cF prm (lam prm y)))).add
        (hM.mul hN)) ?_
    change x.val * y.val = _
    rw [hx, hy, map_mul, kappa_eq, kappa_eq]
    noncomm_ring

theorem symb_apply (x : R_67 prm) : symb prm x = lam prm x := rfl

/-- The symbol map is surjective: `λ ↦ κ(λ)` is a section. -/
theorem symb_surjective : Function.Surjective (symb prm) := by
  intro a
  refine ⟨⟨kappa prm a, ⟨a, 0, finEntries_zero, (add_zero _).symm⟩⟩, ?_⟩
  exact lam_eq finEntries_zero (add_zero _).symm

end R_67

end DartLean
