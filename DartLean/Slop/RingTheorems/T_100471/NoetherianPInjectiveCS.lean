module

public import DartLean.Slop.RingTheorems.T_100109
public import DartLean.Slop.RingTheorems.T_100296
public import DartLean.Slop.RingTheorems.T_100348
public import DartLean.Slop.Localization.HereditaryOre

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Right Noetherian, left P-injective, left CS rings are quasi-Frobenius

Shen–Chen, *A Note on Quasi-Frobenius Rings* (arXiv math/0504068, 2005), Corollary 2.7 (quoting
J. Chen and W. Li, *On artiness of right CF rings*, Comm. Algebra 32 (2004), Thm 2.21). The proof
here is shorter than the paper's (which goes through Lemma 2.3's regularity of `R ⧸ J`, left GPF
rings and N–Y Theorem 3.31):

* `J` is nilpotent (N–Y Lemma 8.6, `T_100109`), and left P-injective + left CS is left continuous
  (`T_100348_left`); right Noetherian rings are orthogonally finite, so `R` is semiperfect
  (`QuasiContinuousSemiperfect`), hence semiprimary, hence right Artinian (Hopkins–Levitzki).
* `exists_eq_mul_of_P_95` — **in any left P-injective ring the dual of a simple left module
  `R e ⧸ J e` (`e` local) is zero or simple**, elementwise: for `0 ≠ a ∈ e R` and `J b = 0`,
  `e b ∈ a R`.  (If `x a = 0` then `x e ∈ J`, since otherwise `R x e = R e` would give `a = 0`; so
  `x e b = 0`, and `r(l(a)) = a R`.)
* The mirror statement comes from left CS (`R f` uniform for local `f`) and `Sr ⊆ Sl` (Rutter's
  counting, `RutterPEP.mem_socle_of_mul_jacobson`).
* Utumi's duality count (`NY422.rAnn_wcovBy_of`/`lAnn_wcovBy_of`, `IkedaDuality.galois_eq`) then
  gives left Artinian and both double-annihilator conditions, hence QF.
-/

namespace NoetherianPInjectiveCS

open IkedaDuality ContKasch NY422

variable {R : Type u} [Ring R]

/-- For a local idempotent `e` and `x e ∉ J`, some `w` has `w * x * e = e` (`R̄ ē` is simple). -/
theorem exists_mul_mul_eq_of_notMem {e x : R} (he : IsLocalIdempotent e)
    (hx : x * e ∉ Ring.jacobson R) : ∃ w : R, w * x * e = e := by
  set π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  have hat := he.isAtom_span_quotient
  have hmem : π (x * e) ∈ (Ideal.span {π e} : Ideal (R ⧸ Ring.jacobson R)) := by
    rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hne : π (x * e) ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hspan : (Ideal.span {π (x * e)} : Ideal (R ⧸ Ring.jacobson R)) = Ideal.span {π e} := by
    refine (hat.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).resolve_left ?_
    rw [Ideal.span_singleton_eq_bot]; exact hne
  have he' : π e ∈ (Ideal.span {π (x * e)} : Ideal (R ⧸ Ring.jacobson R)) := by
    rw [hspan]; exact Ideal.subset_span rfl
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp he'
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hj : e - r * (x * e) ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hπ, map_mul, hs, sub_self]
  set j := e - r * (x * e) with hjdef
  have hje : j * e = j := by
    rw [hjdef, sub_mul, he.isIdempotentElem.eq, mul_assoc, mul_assoc, he.isIdempotentElem.eq]
  have hu : IsUnit (1 - j) := by
    simpa [sub_eq_add_neg] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-1)
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  refine ⟨w * r, ?_⟩
  have h1 : (1 - j) * e = r * (x * e) := by
    rw [sub_mul, one_mul, hje, hjdef]; abel
  calc w * r * x * e = w * (r * (x * e)) := by noncomm_ring
    _ = w * ((1 - j) * e) := by rw [h1]
    _ = e := by rw [← mul_assoc, hw, one_mul]

/-- **Left P-injective ⟹ the dual of `R e ⧸ J e` is zero or simple** (elementwise; `e` local):
for `a ≠ 0` with `e a = a` and `b` with `J b = 0`, `e b ∈ a R`.  No chain condition and no
semiperfectness is needed. -/
theorem exists_eq_mul_of_P_95 (hpi : P_95.left R) {e a b : R} (he : IsLocalIdempotent e)
    (ha0 : a ≠ 0) (hea : e * a = a) (hbJ : ∀ j ∈ Ring.jacobson R, j * b = 0) :
    ∃ c : R, e * b = a * c := by
  refine (P_95_iff R).mp hpi a (e * b) fun x hx => ?_
  by_cases hxe : x * e ∈ Ring.jacobson R
  · rw [← mul_assoc]; exact hbJ _ hxe
  · obtain ⟨w, hw⟩ := exists_mul_mul_eq_of_notMem he hxe
    exact absurd (by rw [← hea, ← hw, mul_assoc, mul_assoc, hea, hx, mul_zero]) ha0

/-- **Utumi–Dieudonné endgame.**  A right Artinian, semiperfect ring in which the duals of simple
modules on both sides are zero or simple (elementwise, as in `NY422.rAnn_wcovBy_of` /
`lAnn_wcovBy_of`) is quasi-Frobenius. -/
theorem P_19_of_dual_simple [IsArtinianRing Rᵐᵒᵖ] (hR : IsSemiperfectRing R)
    (hEMr : ∀ e a b : R, IsLocalIdempotent e → a ≠ 0 → e * a = a →
      (∀ j ∈ Ring.jacobson R, j * b = 0) → ∃ c : R, e * b = a * c)
    (hEMl : ∀ e a b : R, IsLocalIdempotent e → a ≠ 0 → a * e = a →
      (∀ j ∈ Ring.jacobson R, b * j = 0) → ∃ c : R, b * e = c * a) : P_19 R := by
  have : IsArtinianRing R := isArtinianRing_of_lAnn_wcovBy fun _ _ h => lAnn_wcovBy_of hR hEMl h
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hL : IsLeftDualRing R := fun L =>
    galois_eq (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      rAnn lAnn (fun _ _ h => rAnn_wcovBy_of hR hEMr h) (fun _ _ h => lAnn_wcovBy_of hR hEMl h)
      rAnn_bot rAnn_top lAnn_bot lAnn_top le_lAnn_rAnn L
  have hRd : IsRightDualRing R := fun T =>
    galois_eq (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      lAnn rAnn (fun _ _ h => lAnn_wcovBy_of hR hEMl h) (fun _ _ h => rAnn_wcovBy_of hR hEMr h)
      lAnn_bot lAnn_top rAnn_bot rAnn_top le_rAnn_lAnn T
  exact P_19_of_isNoetherianRing_of_dual inferInstance (isLeftDualRing_iff.mpr hL)
    (isRightDualRing_iff.mpr hRd)

/-- **Right Noetherian + left P-injective + left CS ⟹ semiprimary.** -/
theorem isSemiprimaryRing (hN : P_64.right R) (hpi : P_95.left R) (hcs : P_110.left R) :
    IsSemiprimaryRing R := by
  have hl : P_92.left R := T_100348_left ⟨hpi, hcs⟩
  have hN' : IsNoetherianRing Rᵐᵒᵖ := hN
  have h39 : OrthogonallyFinite R := (orthogonallyFinite_of_isNoetherianRing hN').unop
  obtain ⟨hsp, -, -⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
    (isAnnSplitRing_of_p109 (T_138 hl)) h39 (p83_left_of_isC2Ring hl.2 (T_151 h39))
  exact ⟨hsp.1, T_100109Aux.isNilpotent_jacobson hN' hpi⟩

/-- **Shen–Chen Corollary 2.7 (= Chen–Li Thm 2.21)**: a right Noetherian, left CS, left
P-injective ring is quasi-Frobenius. -/
theorem P_19_of_P_64_right_of_P_110_left_of_P_95_left (hN : P_64.right R) (hcs : P_110.left R)
    (hpi : P_95.left R) : P_19 R := by
  have hsp : IsSemiprimaryRing R := isSemiprimaryRing hN hpi hcs
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hN' : IsNoetherianRing Rᵐᵒᵖ := hN
  have hspo : IsSemiprimaryRing Rᵐᵒᵖ :=
    (SymmetricRingProperty.symmetric_iff' R P_20).mp hsp
  have : IsArtinianRing Rᵐᵒᵖ :=
    (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := Rᵐᵒᵖ) (M := Rᵐᵒᵖ)).mp hN'
  have h24 : P_24 R := by
    change IsArtinianRing (R ⧸ Ring.jacobson R)
    infer_instance
  have hmi : MinInjKasch.MinInjective R := MinInjKasch.minInjective_of_P_95 hpi
  obtain ⟨n, e, he, hmax⟩ :=
    DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  obtain ⟨n', e', he', hmax'⟩ :=
    DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel Rᵐᵒᵖ
  have hSr : ∀ b : R, (∀ j ∈ Ring.jacobson R, b * j = 0) → ∀ j ∈ Ring.jacobson R, j * b = 0 :=
    fun b hb j hj => jacobson_mul_socle_eq_zero hj
      (RutterPEP.mem_socle_of_mul_jacobson hpi hmi hsp.isNilpotent h24 he hmax he' hmax' hb)
  exact P_19_of_dual_simple hR (fun _ _ _ he ha0 hea hbJ => exists_eq_mul_of_P_95 hpi he ha0 hea hbJ)
    (hEM_left hR (isCSRing_of_P_110 hcs) hSr)

end NoetherianPInjectiveCS

end DartLean
