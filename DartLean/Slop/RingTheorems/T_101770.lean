module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.CSContinuous.QuasiContinuousOrthogonalCorners
public import DartLean.Slop.Injectivity.UtumiUnitRegular
public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.RingProperties.P_11.Meta
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_144.Meta
public import DartLean.Slop.RingTheorems.T_101373
public import DartLean.Slop.RingTheorems.T_101742
public import DartLean.Slop.RingTheorems.T_101462.LowerCorner
public import DartLean.Slop.RingTheorems.T_370
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

/-!
# `T_101770` — left Bézout, semiprime, left quasi-continuous ⟹ compressible

Mohamed–Müller, *Continuous and Discrete Modules* (1990), Theorem 2.37, supplies the
square-free/quasi-injective decomposition of the quasi-continuous regular module. The central
splitting and compressibility arguments below are proved in this project; no published source
for the full implication is known.

The proof follows the semiprime structural reduction: orthogonality puts mixed Peirce corners in
the Jacobson radical; left Bézoutness and direct finiteness of the square-free corner kill one
mixed corner; semiprimeness kills the other. The resulting central product has an Abelian
square-free factor and a self-injective quasi-injective factor. The former is compressible by
`T_370`, the latter by `T_101373`.
-/

open QuasiContIC QCTypes

variable {R : Type u} [Ring R]

private theorem sqFree_corner_df {D : Ideal R} (hD : SqFree D) {e : R}
    (he : IsIdempotentElem e) (heD : e ∈ D) :
    IsDedekindFiniteMonoid he.Corner := by
  have hspan : (Ideal.span ({e} : Set R) : Ideal R) ≤ D :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heD))
  have hdfOpp : IsDedekindFiniteMonoid he.Cornerᵐᵒᵖ :=
    BezoutQCOre.lowerCorner_isDedekindFinite he (hD.mono hspan)
  exact MulOpposite.isDedekindFiniteMonoid_iff.mp hdfOpp

/-- In a Bézout ring, orthogonal complementary summands and a directly finite `eRe` force
`eR(1-e)=0` whenever that Peirce corner is radical. -/
private theorem upper_peirce_eq_zero [IsBezout R] (hQC : IsQC R R) {e : R}
    (he : IsIdempotentElem e)
    (horth : Orth (Ideal.span {e}) (Ideal.span {1 - e}))
    (hdf : IsDedekindFiniteMonoid he.Corner) :
    ∀ x : R, e * x * (1 - e) = 0 := by
  intro x
  let f : R := 1 - e
  let m : R := e * x * f
  have hf : IsIdempotentElem f := he.one_sub
  have hmemJ : m ∈ Ring.jacobson R := by
    have horth' : Orth (Ideal.span {f}) (Ideal.span {1 - f}) := by
      simpa [f, sub_sub_cancel] using orth_symm horth
    have h := QuasiContIC.peirce_mem_jacobson_of_orth hQC hf
      horth' x
    simpa [f, m, sub_sub_cancel] using h
  have hme : m * e = 0 := by
    dsimp [m, f]
    rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  let I : Ideal R := Ideal.span ({e, m} : Set R)
  have hIFG : I.FG := by
    change (Ideal.span ({e, m} : Set R)).FG
    exact Submodule.fg_span (Set.finite_insert.mpr (Set.finite_singleton m))
  obtain ⟨z, hz⟩ := (IsBezout.isPrincipal_of_FG I hIFG).principal
  have heI : e ∈ I := Submodule.subset_span (by simp)
  have hmI : m ∈ I := Submodule.subset_span (by simp)
  have hzI : z ∈ I := hz ▸ Ideal.mem_span_singleton_self z
  rw [hz, Submodule.mem_span_singleton] at heI hmI
  obtain ⟨a, haz⟩ := heI
  obtain ⟨b, hbz⟩ := hmI
  rw [Submodule.mem_span_pair] at hzI
  obtain ⟨h, k, hzk⟩ := hzI
  simp only [smul_eq_mul] at haz hbz hzk
  have hze : z * e = h * e := by
    rw [← hzk, add_mul, mul_assoc h e e, he.eq, mul_assoc k m e, hme, mul_zero, add_zero]
  have hhb : b * h * e = 0 := by
    calc
      b * h * e = b * (h * e) := by noncomm_ring
      _ = b * (z * e) := by rw [← hze]
      _ = (b * z) * e := by rw [mul_assoc]
      _ = m * e := by rw [hbz]
      _ = 0 := hme
  have hmdecomp : e = e * a * h * e + e * a * k * m := by
    calc
      e = e * e := he.eq.symm
      _ = e * (a * z) := by rw [haz, he.eq]
      _ = e * a * z := by noncomm_ring
      _ = e * a * (h * e + k * m) := by rw [← hzk]
      _ = e * a * h * e + e * a * k * m := by noncomm_ring
  have hcrossJ : f * h * e ∈ Ring.jacobson R := by
    have h := QuasiContIC.peirce_mem_jacobson_of_orth hQC he horth h
    simpa [f] using h
  have hcornerJ (q : he.Corner) (hq : q.val ∈ Ring.jacobson R) :
      q ∈ Ring.jacobson he.Corner :=
    (mem_corner_jacobson_iff he).2 hq
  let A : he.Corner := Corner.proj he a
  let H : he.Corner := Corner.proj he h
  have hj1 : e * a * f * h * e ∈ Ring.jacobson R :=
    by simpa [mul_assoc] using (Ring.jacobson R).mul_mem_left (e * a) hcrossJ
  have hj2 : e * a * k * m ∈ Ring.jacobson R :=
    by simpa [mul_assoc] using (Ring.jacobson R).mul_mem_left (e * a * k) hmemJ
  have hdiff1 : e * a * e * (e * h * e) - e * a * h * e =
      -(e * a * f * h * e) := by
    calc
      e * a * e * (e * h * e) - e * a * h * e =
          e * a * e * e * h * e - e * a * h * e := by noncomm_ring
      _ = e * a * (e * e) * h * e - e * a * h * e := by noncomm_ring
      _ = e * a * e * h * e - e * a * h * e := by rw [he.eq]
      _ = -(e * a * f * h * e) := by dsimp [f]; noncomm_ring
  have hdiff2 : e * a * h * e - e = -(e * a * k * m) := by
    calc
      e * a * h * e - e = e * a * h * e - (e * a * h * e + e * a * k * m) := by
        rw [← hmdecomp]
      _ = -(e * a * k * m) := by abel
  have hprodJ : A * H - 1 ∈ Ring.jacobson he.Corner := by
    apply hcornerJ
    change e * a * e * (e * h * e) - e ∈ Ring.jacobson R
    have hsum : e * a * e * (e * h * e) - e =
        (e * a * e * (e * h * e) - e * a * h * e) + (e * a * h * e - e) := by abel
    rw [hsum, hdiff1, hdiff2]
    exact (Ring.jacobson R).add_mem
      ((Ring.jacobson R).neg_mem hj1) ((Ring.jacobson R).neg_mem hj2)
  let q : he.Corner →+* he.Corner ⧸ Ring.jacobson he.Corner :=
    Ideal.Quotient.mk _
  have hAbarHbar : q A * q H = 1 := by
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hprodJ
    change q (A * H - 1) = 0 at hh
    rw [map_sub, map_one, sub_eq_zero] at hh
    exact hh
  have hDF : IsDedekindFiniteMonoid
      (he.Corner ⧸ Ring.jacobson he.Corner) :=
    UtumiUnitRegular.isDedekindFiniteMonoid_quotient_jacobson hdf
  have hHbarAbar : q H * q A = 1 := hDF.mul_eq_one_symm hAbarHbar
  have hUnitBar : IsUnit (q H) := by
    refine ⟨⟨q H, q A, hHbarAbar, hAbarHbar⟩, rfl⟩
  have hUnitH : IsUnit H :=
    isUnit_of_isUnit_quotient_jacobson he.Corner hUnitBar
  have hebf : e * b * f ∈ Ring.jacobson R := by
    have horth' : Orth (Ideal.span {f}) (Ideal.span {1 - f}) := by
      simpa [f, sub_sub_cancel] using orth_symm horth
    have h := QuasiContIC.peirce_mem_jacobson_of_orth hQC hf
      horth' b
    simpa [f] using h
  have hsumB : e * b * h * e = e * b * e * h * e + e * b * f * h * e := by
    calc
      e * b * h * e = e * b * (e + f) * h * e := by
        rw [show e + f = 1 by dsimp [f]; abel]
        simp
      _ = e * b * e * h * e + e * b * f * h * e := by noncomm_ring
  have hprodBval : e * b * e * (e * h * e) =
      e * b * h * e - e * b * f * h * e := by
    calc
      e * b * e * (e * h * e) = e * b * e * e * h * e := by noncomm_ring
      _ = e * b * (e * e) * h * e := by noncomm_ring
      _ = e * b * e * h * e := by rw [he.eq]
      _ = e * b * h * e - e * b * f * h * e := by
        calc
          e * b * e * h * e =
              (e * b * e * h * e + e * b * f * h * e) - e * b * f * h * e :=
            (add_sub_cancel_right _ _).symm
          _ = e * b * h * e - e * b * f * h * e := by rw [← hsumB]
  have hprodB : (Corner.proj he b) * H ∈ Ring.jacobson he.Corner := by
    apply hcornerJ
    change e * b * e * (e * h * e) ∈ Ring.jacobson R
    rw [hprodBval]
    have hcross : e * b * f * h * e ∈ Ring.jacobson R := by
      simpa [mul_assoc] using (Ring.jacobson R).mul_mem_right (h * e) hebf
    have hzero : e * b * h * e = 0 := by
      calc
        e * b * h * e = e * (b * h * e) := by noncomm_ring
        _ = 0 := by rw [hhb]; simp
    rw [hzero, zero_sub]
    exact (Ring.jacobson R).neg_mem hcross
  have hqprodB :
      q (Corner.proj he b) * q H = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hprodB
  have hQunit : IsUnit (q H) := hUnitH.map q
  have hqB : q (Corner.proj he b) = 0 := by
    exact hQunit.mul_left_eq_zero.mp hqprodB
  have hebJ : e * b * e ∈ Ring.jacobson R := by
    have hC := Ideal.Quotient.eq_zero_iff_mem.mp hqB
    have hR := (mem_corner_jacobson_iff he).mp hC
    simpa [Corner.proj_val] using hR
  have hebJ' : e * b ∈ Ring.jacobson R := by
    have hsplit : e * b = e * b * e + e * b * f := by
      dsimp [f]
      noncomm_ring
    rw [hsplit]
    exact (Ring.jacobson R).add_mem hebJ hebf
  have hmfix : m = e * b * k * m := by
    calc
      m = e * m := by
        dsimp [m]
        calc
          e * x * f = (e * e) * x * f := by rw [he.eq]
          _ = e * (e * x * f) := by noncomm_ring
      _ = e * (b * z) := by rw [← hbz]
      _ = e * b * z := by rw [mul_assoc]
      _ = e * b * (h * e + k * m) := by rw [hzk]
      _ = e * b * h * e + e * b * k * m := by noncomm_ring
      _ = e * b * k * m := by rw [show e * b * h * e = 0 by
        calc
          e * b * h * e = e * (b * h * e) := by noncomm_ring
          _ = 0 := by rw [hhb]; simp, zero_add]
  have hJc : e * b * k ∈ Ring.jacobson R :=
    (Ring.jacobson R).mul_mem_right k hebJ'
  have hu : IsUnit (1 - e * b * k) :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJc
  have hkill : (1 - e * b * k) * m = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr (by simpa [mul_assoc] using hmfix)
  exact hu.mul_right_eq_zero.mp hkill

/-- Every idempotent summand inside the square-free part is orthogonal to its complement in
the whole regular module. -/
private theorem orth_idempotent_of_decomp {D P : Ideal R}
    (hD : SqFree D) (hDP : Orth D P) (hcompl : IsCompl D P)
    {e : R} (he : IsIdempotentElem e) (heD : e ∈ D) :
    Orth (Ideal.span {e}) (Ideal.span {1 - e}) := by
  intro U V hU hV ⟨equiv⟩
  have hspanD : Ideal.span {e} ≤ D :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heD)
  have hUD : U ≤ D := hU.trans hspanD
  have hUV : Disjoint U V :=
    (IsIdempotentElem.isCompl_span_singleton_one_sub he).disjoint.mono hU hV
  by_cases hVD : V ⊓ D = ⊥
  · let π := P.projection D hcompl.symm
    let p : V →ₗ[R] P :=
      LinearMap.codRestrict P (π ∘ₗ V.subtype)
        (fun x => P.projection_apply_mem hcompl.symm x)
    have hp : Function.Injective p := by
      intro x y hxy
      apply Subtype.ext
      have hproj : π ((x : R) - y) = 0 := by
        have hval := congrArg Subtype.val hxy
        change π x = π y at hval
        calc
          π ((x : R) - y) = π x - π y := map_sub π _ _
          _ = 0 := sub_eq_zero.mpr hval
      have hdiffD : (x : R) - y ∈ D :=
        (Submodule.projection_apply_eq_zero_iff hcompl.symm).mp hproj
      have hdiffV : (x : R) - y ∈ V := V.sub_mem x.property y.property
      have hdiff0 : (x : R) - y = 0 := by
        have hmem : (x : R) - y ∈ V ⊓ D := ⟨hdiffV, hdiffD⟩
        simpa [hVD] using hmem
      exact sub_eq_zero.mp hdiff0
    let ψ : V →ₗ[R] R := P.subtype ∘ₗ p
    have hψ : Function.Injective ψ := P.injective_subtype.comp hp
    have hequiv : U ≃ₗ[R] LinearMap.range ψ :=
      equiv.trans (LinearEquiv.ofInjective ψ hψ)
    have hrangeP : LinearMap.range ψ ≤ P := by
      rintro _ ⟨x, rfl⟩
      exact (p x).property
    exact hDP U (LinearMap.range ψ) hUD hrangeP
      ⟨hequiv⟩
  · let W : Submodule R R := V ⊓ D
    have hWne : W ≠ ⊥ := hVD
    let Wv : Submodule R V := W.comap V.subtype
    let U₀ : Submodule R U := Wv.comap equiv.toLinearMap
    let ψ : U₀ →ₗ[R] Wv :=
      { toFun := fun x => ⟨equiv x, x.property⟩
        map_add' := by intro x y; ext; simp
        map_smul' := by intro r x; ext; simp }
    have hψbij : Function.Bijective ψ := by
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact equiv.injective (congrArg Subtype.val hxy)
      · intro y
        refine ⟨⟨equiv.symm y, ?_⟩, ?_⟩
        · change equiv (equiv.symm y) ∈ Wv
          simpa only [equiv.apply_symm_apply] using y.property
        · apply Subtype.ext
          exact equiv.apply_symm_apply y
    let eW : Wv ≃ₗ[R] W :=
      Submodule.comapSubtypeEquivOfLe (inf_le_left : W ≤ V)
    let e₀W : U₀ ≃ₗ[R] W := (LinearEquiv.ofBijective ψ hψbij).trans eW
    let U₀' : Submodule R R := U₀.map U.subtype
    have eMap : U₀ ≃ₗ[R] U₀' := Submodule.equivMapOfInjective U.subtype
      U.injective_subtype U₀
    have hU₀'D : U₀' ≤ D := by
      rintro _ ⟨x, -, rfl⟩
      exact hUD x.property
    have hU₀'W : Disjoint U₀' W := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      have hxU' : x ∈ U₀' := hx.1
      obtain ⟨y, hy, rfl⟩ := hxU'
      have hyU : (y : R) ∈ U := y.property
      have hyV : (y : R) ∈ V := hx.2.1
      have h0 : (y : R) ∈ U ⊓ V := ⟨hyU, hyV⟩
      have := hUV.le_bot h0
      simpa using this
    have hsq := hD U₀' W hU₀'D inf_le_right hU₀'W
      ⟨eMap.symm.trans e₀W⟩
    have hWbot : W = ⊥ := by
      have hU₀'bot : U₀' = ⊥ := hsq
      have hU₀bot : U₀ = ⊥ := by
        apply Submodule.map_injective_of_injective U.injective_subtype
        simpa [U₀'] using hU₀'bot
      exact eq_bot_of_equiv_bot (eMap.symm.trans e₀W).symm hU₀'bot
    exact (hWne hWbot).elim

/-- The square-free summand's idempotents become central after the mixed Peirce corners vanish. -/
private theorem central_idempotent_of_decomp [IsBezout R]
    (hQC : IsQC R R) (hsemi : P_11 R) {D P : Ideal R}
    (hD : SqFree D) (hDP : Orth D P) (hcompl : IsCompl D P)
    {e : R} (he : IsIdempotentElem e) (heD : e ∈ D) :
    e ∈ Set.center R := by
  have horth := orth_idempotent_of_decomp hD hDP hcompl he heD
  have hdf := sqFree_corner_df hD he heD
  have hupper := upper_peirce_eq_zero hQC he horth hdf
  have hlower : ∀ r : R, (1 - e) * r * e = 0 := by
    intro r
    apply hsemi
    intro s
    calc
      ((1 - e) * r * e) * s * ((1 - e) * r * e) =
          (1 - e) * r * (e * s * (1 - e)) * r * e := by noncomm_ring
      _ = 0 := by rw [hupper s]; simp
  exact mem_center_of_forall_peirce_eq_zero hsemi hlower


/-- **T_101770**: left Bézout, semiprime, and left quasi-continuous imply compressible. -/
@[dart_ring_theorem]
theorem T_101770 :
    P_67.left R ∧ P_11 R ∧ P_109.left R → P_144 R := by
  rintro ⟨hbez, hsemi, hqc⟩
  let _ : IsBezout R := hbez
  have hQC := isQC_of_P_109 hqc
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨e, he, heD, heP⟩ := exists_isIdempotentElem_of_isCompl hd.compl
  have heInD : e ∈ D := by rw [heD]; exact Ideal.mem_span_singleton_self e
  have hec := central_idempotent_of_decomp hQC hsemi hd.sqFree hd.orth hd.compl he heInD
  have hfc := one_sub_mem_center hec
  let f : R := 1 - e
  have hf : IsIdempotentElem f := he.one_sub
  have hqi : RelInj (Ideal.span {f}) (Ideal.span {f}) := heP ▸ hd.qi
  have hcompF : P_144 hf.Corner :=
    T_101373 (R := hf.Corner)
      ⟨injective_corner_of_relInj hf hfc hqi, MP_7_P_11 hf hsemi⟩
  have hab : ∀ g : R, IsIdempotentElem g → g * e = g → g ∈ Set.center R := by
    intro g hg hge
    have hgD : g ∈ D := by
      rw [heD]
      change g ∈ Submodule.span R ({e} : Set R)
      rw [Submodule.mem_span_singleton]
      exact ⟨g, by change g * e = g; exact hge⟩
    exact central_idempotent_of_decomp hQC hsemi hd.sqFree hd.orth hd.compl hg hgD
  have hcomp : ∀ g : R, IsIdempotentElem g → g * (1 - e) = g →
      cornerCenter g = centerCorner g := by
    intro g hg hgf
    exact cornerCenter_of_central_corner hf hfc hcompF hg hgf
  exact P_144_of_central_split he hec hab hcomp

end DartLean

end
