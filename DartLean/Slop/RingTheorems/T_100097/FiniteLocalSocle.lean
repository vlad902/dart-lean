module

public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.Injectivity.IkedaDuality

@[expose] public section

universe u

namespace DartLean

/-! # A finite local ring with simple right socle has simple left socle

Lam, *Exercises in Modules and Rings* (2007), comment to Ex. 16.2, p. 319 (after J. Xue): for a
finite local ring, `soc(R_R)` is simple iff `soc(_R R)` is.  Together with Dieudonné's
characterization (`Dieudonne.P_19_of_isSimpleModule_socle`) such a ring is QF, hence Frobenius.

The proof is a cardinality version of the Dieudonné/Ikeda count.  Let `q = |R/J|`; every simple
module (on either side) has `q` elements (`card_eq_of_isSimpleModule`, `q_op`).  For right ideals
`A ⋖ C`, `|C| = q |A|`, and `x ↦ x c` (`c ∈ C \ A`) embeds `l(A)/l(C)` into
`l(J) = soc(R_R)`, of size `q`; so `Φ(T) = |T| · |l(T)|` is monotone, with `Φ(0) = Φ(R) = |R|`.
At `T = r(J)`, where `l(r(J)) = J`, this gives `|r(J)| = q`, and `r(J) = soc(_R R)`; a left ideal
with `q` elements containing a simple left ideal (of size `q`) is simple. -/

namespace FiniteLocalSocle

theorem card_eq_card_quot_mul {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (N : Submodule A M) : Nat.card M = Nat.card (M ⧸ N) * Nat.card N :=
  AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N.toAddSubgroup

variable {R : Type u} [Ring R]

/-- The size of the residue division ring. -/
noncomputable abbrev q (R : Type u) [Ring R] : ℕ := Nat.card (R ⧸ Ring.jacobson R)

theorem card_eq_of_isSimpleModule [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsSimpleModule R M) : Nat.card M = q R := by
  obtain ⟨e⟩ := nonempty_linearEquiv_quotient_jacobson_of_isSimpleModule h
  exact Nat.card_congr e.toEquiv

theorem q_op [Finite R] [IsLocalRing R] : q Rᵐᵒᵖ = q R := by
  have := isLocalRing_op R
  have h1 := card_eq_card_quot_mul (Ring.jacobson R)
  have h2 := card_eq_card_quot_mul (Ring.jacobson Rᵐᵒᵖ)
  have hR : Nat.card Rᵐᵒᵖ = Nat.card R := Nat.card_congr MulOpposite.opEquiv.symm
  have hJ : Nat.card (Ring.jacobson Rᵐᵒᵖ) = Nat.card (Ring.jacobson R) := by
    rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.jacobson_eq_nonunitsIdeal]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.val.unop, by
          have := x.property
          simp only [IsLocalRing.mem_nonunitsIdeal] at this ⊢
          rwa [← isUnit_op]⟩
        invFun := fun x => ⟨MulOpposite.op x.val, by
          have := x.property
          simp only [IsLocalRing.mem_nonunitsIdeal] at this ⊢
          rwa [isUnit_op]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hpos : 0 < Nat.card (Ring.jacobson R) := Nat.card_pos
  rw [hR, hJ] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.symm.trans h1)

/-- In a local ring, `c J ⊆ A` for right ideals `A ⋖ C` and `c ∈ C`. -/
theorem mul_mem_of_covBy [IsLocalRing R] {A C : Submodule Rᵐᵒᵖ R} (h : A ⋖ C) {c : R}
    (hc : c ∈ C) {j : R} (hj : j ∈ Ring.jacobson R) : c * j ∈ A := by
  by_contra hcj
  have hcjC : c * j ∈ C := by
    have := C.smul_mem (MulOpposite.op j) hc
    rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  obtain ⟨k, hk, a, hka⟩ := mem_sup_span_of_covBy_op h hcjC hcj hc
  -- `c (1 - j a) = k ∈ A` with `1 - j a` a unit
  have hja : j * a ∈ Ring.jacobson R := Ideal.mul_mem_right a _ hj
  have hu : IsUnit (1 - j * a) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel 1 (j * a)) with hu | hu
    · exact hu
    · rw [IsLocalRing.jacobson_eq_nonunitsIdeal] at hja
      exact absurd hu hja
  obtain ⟨u, hu⟩ := hu
  have hk' : c * (1 - j * a) = k := by
    rw [mul_sub, mul_one, ← mul_assoc]
    exact sub_eq_of_eq_add hka
  refine hcj ?_
  have : c = k * ↑u⁻¹ := by
    rw [← hk', ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hcA : c ∈ A := by
    rw [this]
    have := A.smul_mem (MulOpposite.op (↑u⁻¹ : R)) hk
    rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  have := A.smul_mem (MulOpposite.op j) hcA
  rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this

variable [Finite R] [IsLocalRing R]

/-- The cover step: `|A| |l(A)| ≤ |C| |l(C)|` for right ideals `A ⋖ C`. -/
theorem card_mul_card_lAnn_le_of_covBy [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (hS : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ)) {A C : Submodule Rᵐᵒᵖ R} (h : A ⋖ C) :
    Nat.card A * Nat.card (lAnn A) ≤ Nat.card C * Nat.card (lAnn C) := by
  have : IsLocalRing Rᵐᵒᵖ := isLocalRing_op R
  -- `|C| = q |A|`
  have hC : Nat.card C = q R * Nat.card A := by
    have hsimp : IsSimpleModule Rᵐᵒᵖ (C ⧸ A.comap C.subtype) :=
      (covBy_iff_quot_is_simple h.le).mp h
    rw [card_eq_card_quot_mul (A.comap C.subtype), card_eq_of_isSimpleModule hsimp, q_op,
      Nat.card_congr (Submodule.comapSubtypeEquivOfLe h.le).toEquiv]
  -- `|l(J)| = q`
  have hlJ : Nat.card (Dieudonne.socleRight R) = q R := by
    have e : Dieudonne.socleRight R ≃ Ring.socle Rᵐᵒᵖ :=
      { toFun := fun x => ⟨MulOpposite.op x.val, Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr x.property⟩
        invFun := fun y => ⟨y.val.unop, Dieudonne.op_mem_socle_op_iff_mem_socleRight.mp y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_eq_of_isSimpleModule hS, q_op]
  -- `|l(A)| ≤ q |l(C)|`
  obtain ⟨c, hcC, hcA⟩ := IsConcreteLE.exists_of_lt h.lt
  let φ : lAnn A →ₗ[R] R := (LinearMap.mulRight R c).comp (lAnn A).subtype
  have hker : Nat.card (LinearMap.ker φ) ≤ Nat.card (lAnn C) := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.val.val, fun w hw => ?_⟩) fun x y hxy => ?_
    · obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy_op h hcC hcA hw
      have hxc : x.val.val * c = 0 := x.property
      rw [mul_add, x.val.property k hk, ← mul_assoc, hxc, zero_mul, zero_add]
    · have h := congrArg Subtype.val hxy
      dsimp only at h
      exact Subtype.ext (Subtype.ext h)
  have hrange : Nat.card (LinearMap.range φ) ≤ q R := by
    rw [← hlJ]
    refine Nat.card_le_card_of_injective (fun y => ⟨y.val, ?_⟩) fun x y hxy => ?_
    · obtain ⟨x, hx⟩ := y.property
      rw [← hx]
      intro j hj
      change x.val * c * j = 0
      rw [mul_assoc]
      exact x.property _ (mul_mem_of_covBy h hcC hj)
    · have h := congrArg Subtype.val hxy
      dsimp only at h
      exact Subtype.ext h
  have hlA : Nat.card (lAnn A) ≤ q R * Nat.card (lAnn C) := by
    rw [card_eq_card_quot_mul (LinearMap.ker φ), Nat.card_congr φ.quotKerEquivRange.toEquiv]
    exact Nat.mul_le_mul hrange hker
  calc Nat.card A * Nat.card (lAnn A) ≤ Nat.card A * (q R * Nat.card (lAnn C)) :=
        Nat.mul_le_mul_left _ hlA
    _ = Nat.card C * Nat.card (lAnn C) := by rw [hC]; ring

/-- **A finite local ring with simple right socle has simple left socle.** -/
theorem isSimpleModule_socle (hS : IsSimpleModule Rᵐᵒᵖ ↥(Ring.socle Rᵐᵒᵖ)) :
    IsSimpleModule R ↥(Ring.socle R) := by
  classical
  have : IsArtinianRing R := isArtinian_of_finite
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  have : IsArtinianRing Rᵐᵒᵖ := isArtinian_of_finite
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  set J := Ring.jacobson R with hJdef
  -- `Φ` is monotone
  have mono : ∀ A C : Submodule Rᵐᵒᵖ R, A ≤ C →
      Nat.card A * Nat.card (lAnn A) ≤ Nat.card C * Nat.card (lAnn C) := by
    intro A
    induction A using WellFoundedGT.induction with
    | _ A ih => ?_
    intro C hAC
    rcases hAC.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨D, hAD, hDC⟩ := exists_covBy_le_of_lt hlt
    exact (card_mul_card_lAnn_le_of_covBy hS hAD).trans (ih D hAD.lt C hDC)
  have hbot : Nat.card (⊥ : Submodule Rᵐᵒᵖ R) * Nat.card (lAnn (⊥ : Submodule Rᵐᵒᵖ R)) =
      Nat.card R := by
    have h1 : Nat.card (⊥ : Submodule Rᵐᵒᵖ R) = 1 := Nat.card_unique
    rw [lAnn_bot, h1, one_mul]
    exact Nat.card_congr Submodule.topEquiv.toEquiv
  have htop : Nat.card (⊤ : Submodule Rᵐᵒᵖ R) * Nat.card (lAnn (⊤ : Submodule Rᵐᵒᵖ R)) =
      Nat.card R := by
    have h1 : Nat.card (⊥ : Ideal R) = 1 := Nat.card_unique
    rw [lAnn_top, h1, mul_one]
    exact Nat.card_congr Submodule.topEquiv.toEquiv
  -- the left socle is `r(J)`, as a set
  have hsoc : ∀ x : R, x ∈ Ring.socle R ↔ x ∈ rAnn J := fun x => by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal, mem_rAnn]
  have hsocne : Ring.socle R ≠ ⊥ := fun h0 => not_isArtinianRing_of_socle_eq_bot h0 inferInstance
  -- `l(r(J)) = J`
  have hJmax : J.IsMaximal := by
    rw [hJdef, IsLocalRing.jacobson_eq_nonunitsIdeal]
    exact IsLocalRing.nonunitsIdeal_isMaximal R
  have hlr : lAnn (rAnn J) = J := by
    refine (hJmax.eq_of_le (fun htop' => hsocne ?_) (le_lAnn_rAnn J)).symm
    refine eq_bot_iff.mpr fun y hy => ?_
    have h1 : (1 : R) ∈ lAnn (rAnn J) := htop' ▸ Submodule.mem_top
    simpa using h1 y ((hsoc y).mp hy)
  have hΦ : Nat.card (rAnn J) * Nat.card (lAnn (rAnn J)) = Nat.card R :=
    le_antisymm ((mono _ ⊤ le_top).trans htop.le) (hbot.symm.le.trans (mono ⊥ _ bot_le))
  rw [hlr] at hΦ
  have hcardJ := card_eq_card_quot_mul J
  have hJpos : 0 < Nat.card J := Nat.card_pos
  have hrJ : Nat.card (rAnn J) = q R := by
    refine Nat.eq_of_mul_eq_mul_right hJpos ?_
    rw [hΦ, hcardJ]
  have hcsoc : Nat.card (Ring.socle R) = q R := by
    rw [← hrJ]
    exact Nat.card_congr (Equiv.subtypeEquivRight hsoc)
  -- a left ideal of size `q` containing a simple left ideal is simple
  rw [isSimpleModule_iff_isAtom]
  refine ⟨hsocne, fun P hP => ?_⟩
  by_contra hPne
  obtain ⟨S, hSat, hSP⟩ := (eq_bot_or_exists_atom_le P).resolve_left hPne
  have hSs : IsSimpleModule R S := (isSimpleModule_iff_isAtom).mpr hSat
  have hcS := card_eq_of_isSimpleModule hSs
  have hle : Nat.card (Ring.socle R) ≤ Nat.card P := by
    rw [hcsoc, ← hcS]
    exact Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hSP)
  have hbij := (Submodule.inclusion_injective hP.le).bijective_of_nat_card_le hle
  refine hP.ne (le_antisymm hP.le fun x hx => ?_)
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have h := congrArg Subtype.val hy
  simp only [Submodule.coe_inclusion] at h
  exact h ▸ y.property

end FiniteLocalSocle

end DartLean
