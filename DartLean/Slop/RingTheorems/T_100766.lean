module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.Injectivity.FiniteRingCharacters

@[expose] public section

universe u

namespace DartLean

/-! # `T_100766` — finite ∧ left Bezout ⟹ Frobenius

**Citation.**  J. A. Wood, *Duality for modules over finite rings and applications to coding
theory*, Amer. J. Math. 121 (1999) 555–575, Theorem 3.10: a finite ring `R` is Frobenius iff
`R̂ = Hom_ℤ(R, ℚ/ℤ) ≅ R` as left modules.  The proof below is self-contained: it builds that
isomorphism from a cyclic left socle (T. Honold, *Characterization of finite Frobenius rings*,
Arch. Math. 76 (2001) 406–415), and the left socle of a finite left Bezout ring is cyclic because
every left ideal is finitely generated.

**Proof.**  Let `R̂ = Hom_ℤ(R, ℚ/ℤ)` with `(r χ)(x) = χ(x r)`: an injective left module
(`FinChar.baer_Dl`) of cardinality `|R|` (`TauCeti.natCard_characterModule`).  Write `J = J(R)`,
`R̄ = R/J`
(semisimple), and `soc(_R R) = R s` (Bezout).
1. `x̄ ↦ x s` maps `R̄` onto the socle; a complement of its kernel gives an `R`-linear embedding
   `σ : soc → R̄`.  `R̄` has a generating character `ν` (Artin–Wedderburn, `μ ∘ trace` on matrix
   factors).  Extend `ν ∘ σ` to an additive `φ : R → ℚ/ℤ`.
2. `F : R → R̂`, `F a = φ(· a)`, is left linear and injective: a nonzero `R a` contains a nonzero
   socle element `t`, and some `b` has `φ(b t) = ν(b̄ σ t) ≠ 0`.  By counting `F` is bijective, so
   `_R R ≅ R̂` is injective, and `R` (finite, hence Noetherian) is quasi-Frobenius.
3. `F` carries `soc = r(J)` into `{χ : χ(J) = 0} ≅ Hom(R̄, ℚ/ℤ)`, so `|soc| ≥ |R̄|` and the
   surjection `R̄ → soc` is an isomorphism: `soc(_R R) ≅ R/J`, i.e. `R` is Frobenius.

Finiteness is essential: `F[x;σ]/(x²)` with `[F : σF] = 2` is a left Artinian left chain ring that is
not quasi-Frobenius. -/

namespace FiniteBezoutFrobenius

open FinChar

variable {R : Type u} [Ring R]

/-- In `R ⧸ J`, left multiplication by `π r` is the module action of `r`. -/
theorem mk_mul_eq_smul (J : Ideal R) [J.IsTwoSided] (r : R) (x : R ⧸ J) :
    Ideal.Quotient.mk J r * x = r • x := by
  induction x using Submodule.Quotient.induction_on with
  | H y => rfl

/-- `R ⧸ J` is a semisimple left `R`-module when the ring `R ⧸ J` is semisimple. -/
theorem complementedLattice_quotient (J : Ideal R) [J.IsTwoSided] [IsSemisimpleRing (R ⧸ J)] :
    ComplementedLattice (Submodule R (R ⧸ J)) := by
  let l : (R ⧸ J) →ₛₗ[Ideal.Quotient.mk J] (R ⧸ J) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (mk_mul_eq_smul J r x).symm }
  have : RingHomSurjective (Ideal.Quotient.mk J) := ⟨Ideal.Quotient.mk_surjective⟩
  have hl : Function.Bijective l := Function.bijective_id
  exact (Submodule.orderIsoMapComapOfBijective l hl).complementedLattice_iff.mpr inferInstance

variable [Finite R] [IsBezout R]

/-- **Main lemma.**  A finite left Bezout ring is Frobenius (left-handed `P_18`). -/
theorem P_18_of_finite_of_isBezout : P_18 R := by
  classical
  set J := Ring.jacobson R with hJdef
  have : IsArtinianRing R := inferInstance
  have : IsSemisimpleRing (R ⧸ J) := inferInstance
  have : Finite (R ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  -- the socle is `R s`
  have hsocJ : Ring.socle R = rightAnnihilatorIdeal J := socle_eq_rightAnnihilatorIdeal_jacobson R
  obtain ⟨s, hs⟩ := (IsBezout.isPrincipal_of_FG (Ring.socle R) (IsNoetherian.noetherian _)).principal
  have hsmem : s ∈ Ring.socle R := hs ▸ Submodule.mem_span_singleton_self s
  have hJs : ∀ j ∈ J, j * s = 0 := fun j hj =>
    (mem_rightAnnihilatorIdeal.mp (hsocJ ▸ hsmem)) j hj
  -- `p : R ⧸ J → soc`, `x̄ ↦ x s`
  let ps : R →ₗ[R] R := LinearMap.toSpanSingleton R R s
  have hker : J ≤ LinearMap.ker ps := fun j hj => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]; exact hJs j hj
  let pb : (R ⧸ J) →ₗ[R] R := J.liftQ ps hker
  have hpb_mk : ∀ x : R, pb (Submodule.Quotient.mk x) = x * s := fun x => rfl
  have hrange : ∀ y, y ∈ Ring.socle R ↔ ∃ x : R ⧸ J, pb x = y := by
    intro y
    rw [hs, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | H x => exact ⟨x, rfl⟩
  -- `σ : soc → R ⧸ J`, via a complement of `ker pb`
  have := complementedLattice_quotient J
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker pb)
  let pC : C →ₗ[R] Ring.socle R :=
    LinearMap.codRestrict (Ring.socle R) (pb.comp C.subtype)
      (fun c => (hrange _).mpr ⟨c, rfl⟩)
  have hpC : Function.Bijective pC := by
    constructor
    · intro a b hab
      have h : pb ((a : R ⧸ J) - b) = 0 := by
        have := congrArg Subtype.val hab
        simp only [pC, LinearMap.codRestrict_apply, LinearMap.comp_apply,
          Submodule.subtype_apply] at this
        rw [map_sub, this, sub_self]
      have hmem : (a : R ⧸ J) - b ∈ LinearMap.ker pb ⊓ C := ⟨h, C.sub_mem a.property b.property⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact Subtype.ext hmem
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (hrange y).mp hy
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top (x := x))
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      simp only [pC, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let eC := LinearEquiv.ofBijective pC hpC
  let σ : Ring.socle R →ₗ[R] (R ⧸ J) := C.subtype.comp eC.symm.toLinearMap
  have hσinj : Function.Injective σ := Subtype.val_injective.comp eC.symm.injective
  -- the generating character and its extension
  obtain ⟨ν, hν⟩ := exists_isGen_of_isSemisimpleRing (R ⧸ J)
  let φS : Ring.socle R →+ Q := ν.comp σ.toAddMonoidHom
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_isDivisibleBy Q).extension_property_addMonoidHom
    (Ring.socle R).subtype.toAddMonoidHom Subtype.val_injective φS
  have hφS : ∀ t : Ring.socle R, φ t = ν (σ t) := fun t => by
    exact DFunLike.congr_fun hφ t
  -- key: a nonzero socle element `t` has `φ (b t) ≠ 0` for some `b`
  have hkey : ∀ t ∈ Ring.socle R, t ≠ 0 → ∃ b : R, φ (b * t) ≠ 0 := by
    intro t ht ht0
    have hσt : σ ⟨t, ht⟩ ≠ 0 := fun h0 =>
      ht0 (congrArg Subtype.val (hσinj (h0.trans (map_zero σ).symm)))
    by_contra hall
    push Not at hall
    apply hσt
    refine hν _ fun b => ?_
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [mk_mul_eq_smul, ← map_smul]
    have := hall b'
    rw [show b' * t = ((b' • (⟨t, ht⟩ : Ring.socle R) : Ring.socle R) : R) from rfl, hφS] at this
    exact this
  -- the map `F : R → R̂`
  let F : R →ₗ[R] Dl R :=
    { toFun := fun a => Dl.mk (φ.comp (AddMonoidHom.mulRight a))
      map_add' := fun a b => Dl.ext fun x => by simp [mul_add]
      map_smul' := fun r a => Dl.ext fun x => by
        simp only [Dl.mk_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, smul_eq_mul,
          RingHom.id_apply, Dl.smul_apply]
        rw [mul_assoc] }
  have hF : ∀ a x, F a x = φ (x * a) := fun _ _ => rfl
  have hFinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun a ha => ?_
    by_contra ha0
    -- a nonzero socle element inside `R a`
    have hspan : (Ideal.span {a} : Ideal R) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨T, hT, hTle⟩ := (eq_bot_or_exists_atom_le (Ideal.span {a} : Ideal R)).resolve_left hspan
    obtain ⟨t, htT, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.1
    have htsoc : t ∈ Ring.socle R :=
      TauCeti.le_socle ((isSimpleModule_iff_isAtom).mpr hT) htT
    obtain ⟨b, hb⟩ := hkey t htsoc ht0
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (hTle (T.mul_mem_left b htT))
    apply hb
    rw [← hx, ← hF, ha]
    rfl
  have : Finite (Dl R) := Dl.finite
  have hFbij : Function.Bijective F :=
    hFinj.bijective_of_nat_card_le (Dl.card (R := R)).le
  let eF := LinearEquiv.ofBijective F hFbij
  have hinj : Module.Injective R R := (Module.Baer.of_equiv eF.symm baer_Dl).injective
  refine ⟨⟨show IsNoetherianRing R from inferInstance, hinj⟩, ?_⟩
  -- `|soc| ≥ |R ⧸ J|`
  have hsocJ' : ∀ a : R, (∀ j ∈ J, F a j = 0) → a ∈ Ring.socle R := by
    intro a ha
    rw [hsocJ, mem_rightAnnihilatorIdeal]
    intro j hj
    refine hFinj ?_
    rw [map_zero]
    refine Dl.ext fun x => ?_
    rw [hF, Dl.zero_apply, ← mul_assoc]
    rw [← hF]
    exact ha _ (J.mul_mem_left x hj)
  let g : ((R ⧸ J) →+ Q) → Ring.socle R := fun ψ =>
    ⟨eF.symm (Dl.mk (ψ.comp (Ideal.Quotient.mk J).toAddMonoidHom)), hsocJ' _ fun j hj => by
      change eF (eF.symm _) j = 0
      rw [LinearEquiv.apply_symm_apply, Dl.mk_apply, AddMonoidHom.comp_apply]
      rw [show (Ideal.Quotient.mk J).toAddMonoidHom j = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]⟩
  have hg : Function.Injective g := by
    intro ψ ψ' h
    have h1 := congrArg (fun y : Ring.socle R => eF (y : R)) h
    simp only [g, LinearEquiv.apply_symm_apply] at h1
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun χ : Dl R => χ y) h1
  have : Finite (Ring.socle R) := Subtype.finite
  have hcard : Nat.card (R ⧸ J) ≤ Nat.card (Ring.socle R) := by
    rw [← TauCeti.natCard_characterModule (R ⧸ J)]
    have := FinChar.Dl.finite (R := R ⧸ J)
    exact Nat.card_le_card_of_injective g hg
  -- the surjection `R ⧸ J → soc` is an isomorphism
  let pS : (R ⧸ J) →ₗ[R] Ring.socle R :=
    LinearMap.codRestrict (Ring.socle R) pb (fun x => (hrange _).mpr ⟨x, rfl⟩)
  have hpS : Function.Surjective pS := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (hrange y).mp hy
    exact ⟨x, rfl⟩
  have hpSbij : Function.Bijective pS := hpS.bijective_of_nat_card_le hcard
  exact ⟨(LinearEquiv.ofBijective pS hpSbij).symm⟩

end FiniteBezoutFrobenius

/-- **T_100766** (matching `T_100766/LOG.yaml`, side codes `0 ∧ 2 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_100766 {R : Type u} [Ring R] : P_43 R ∧ P_67.left R → P_18 R := by
  rintro ⟨hfin, hB⟩
  have : Finite R := hfin
  have : IsBezout R := hB
  exact FiniteBezoutFrobenius.P_18_of_finite_of_isBezout

/-- **T_100766, mirror** (side codes `0 ∧ 3 ⟹ 0`): *finite ∧ right Bezout ⟹ Frobenius*. -/
theorem T_100766_right {R : Type u} [Ring R] : P_43 R ∧ P_67.right R → P_18 R := by
  rintro ⟨hfin, hB⟩
  have : Finite R := hfin
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  have h : P_18 Rᵐᵒᵖ := DartLean.T_100766 ⟨‹Finite Rᵐᵒᵖ›, hB⟩
  exact (SymmetricRingProperty.symmetric_iff R P_18).mpr h

end DartLean
