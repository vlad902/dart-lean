module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.ChainConditions.JohnsAnnihilatorChain
public import DartLean.Slop.ChainConditions.GinnMoss

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_101057` — left Noetherian ∧ right finitely cogenerated ⟹ left Artinian

**Proof.**  Let `R` be left Noetherian and right finitely cogenerated; `S = Soc(R_R)` (a two-sided
ideal) is essential in `R_R` and finitely generated, hence of finite length, as a right module
(`essSocle_of_finitelyCogenerated`, `fg_socle_of_P_103` on `Rᵐᵒᵖ`).  Let `Z = l(S)`, a two-sided
ideal.

1. *`r(Z)` is essential in `R_R`*: it contains `S`.
2. *`Z` is nilpotent* (`JohnsChain.isNilpotent_of_forall_exists_mul`): Johns' argument
   (W. K. Nicholson, M. F. Yousif, *Quasi-Frobenius Rings*, CUP 2003, Lemma 8.6(1) /
   Thm 1.50 Case 2) mirrored; the chain of two-sided ideals `r(Zⁿ)` stops because `R` is left
   Noetherian.
3. *`R/Z` is left Artinian*: Lenagan's theorem (T. H. Lenagan, *Artinian ideals in Noetherian
   rings*, Proc. AMS 51 (1975) 499–500; here `GinnMoss.isArtinian_quotient_colon`) for the
   bimodule `_R S_R`, Noetherian on the left (a left ideal of a left Noetherian ring) and of
   finite length on the right.
4. `R` is left Noetherian, `Z` nilpotent, `R/Z` left Artinian, so `R` is left Artinian
   (`GinnMoss.isArtinianRing_of_isNilpotent`).

Finite generation of the socle is needed: essential right socle alone does not suffice.  No
source states the mixed-side result; the ingredients are
Lenagan's theorem and Johns' argument. -/

variable {R : Type u} [Ring R]

/-- **T_101057**: left Noetherian ∧ right finitely cogenerated ⟹ left Artinian. -/
@[dart_ring_theorem]
theorem T_101057 : P_64.left R ∧ P_103.right R → P_63.left R := by
  classical
  rintro ⟨h64, h103⟩
  have : IsNoetherianRing R := h64
  have h103' : P_103.left Rᵐᵒᵖ := h103
  -- the right socle `K`, essential and of finite length
  set K : Ideal Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ with hK
  have hess : IsEssential K := essSocle_of_finitelyCogenerated h103'
  have : Module.Finite Rᵐᵒᵖ K := Module.Finite.iff_fg.mpr (fg_socle_of_P_103 h103')
  have : IsNoetherian Rᵐᵒᵖ K := inferInstance
  have : IsArtinian Rᵐᵒᵖ K := inferInstance
  -- the same set as a two-sided ideal of `R`, an `(R, R)`-bimodule
  let T : TwoSidedIdeal R := K.toTwoSided.unop
  have hmemT : ∀ x : R, x ∈ T ↔ op x ∈ K := fun x => by
    simp [T, TwoSidedIdeal.mem_unop_iff, Ideal.mem_toTwoSided]
  let f : T →ₗ[Rᵐᵒᵖ] K :=
    LinearMap.codRestrict K T.subtypeMop fun x => (hmemT x.val).mp x.property
  have hf : Function.Injective f := fun x y h =>
    T.subtypeMop_injective (congrArg Subtype.val h :)
  have : IsNoetherian Rᵐᵒᵖ T := isNoetherian_of_injective f hf
  have : IsArtinian Rᵐᵒᵖ T := isArtinian_of_injective f hf
  have : IsNoetherian R T := isNoetherian_of_injective T.subtype T.subtype_injective
  -- Lenagan for `⊥ ≤ ⊤`: `R ⧸ l(S)` is left Artinian
  have hbot : GinnMoss.IsBi R (⊥ : Submodule Rᵐᵒᵖ T) := fun r m hm => by
    rw [Submodule.mem_bot] at hm ⊢
    rw [hm, smul_zero]
  have htop : GinnMoss.IsBi R (⊤ : Submodule Rᵐᵒᵖ T) := fun _ _ _ => Submodule.mem_top
  have hArt := GinnMoss.isArtinian_quotient_colon (R := R) ⊤ ⊥ hbot htop bot_le
  set Z : Ideal R := GinnMoss.colon ⊥ ⊤ hbot with hZ
  have : Z.IsTwoSided := GinnMoss.colon_isTwoSided hbot htop
  -- Johns: `Z` is nilpotent
  have hnil : IsNilpotent Z := by
    refine JohnsChain.isNilpotent_of_forall_exists_mul Z fun x hx => ?_
    obtain ⟨c, hc, hmem⟩ := JohnsChain.exists_mul_ne_zero_op_mem_of_isEssential hess hx
    refine ⟨c, hc, fun z hz => ?_⟩
    have h := hz ⟨x * c, (hmemT _).mpr hmem⟩ Submodule.mem_top
    rw [Submodule.mem_bot] at h
    exact congrArg Subtype.val h
  exact GinnMoss.isArtinianRing_of_isNilpotent Z hnil hArt

end DartLean
