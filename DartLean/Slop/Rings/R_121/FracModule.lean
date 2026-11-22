module

public import DartLean.Slop.OreExtension.SkewLaurent
public import DartLean.Slop.Rings.R_121.Def

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

universe u

/-! # The quantum torus inside a skew Laurent ring over a field, and a rank-one module

`S = T ∗ ⟨x⟩` (`T = k[y^{±1}]`) embeds in `L = K[x^{±1}; σ]`, `K = Frac T`, `σ(y) = λ y`
(`R_121.UGP.ι`, coefficientwise).  This gives `S` the width (`x`-length) calculus of
`SkewLaurent` (`width_mul`, `deg_mul`, `ord_mul`).

For `φ ∈ Kˣ`, `K` is an `S`-module (`R_121.UGP.Cφ`) with `T` acting by multiplication and
`x · z = φ σ(z)`. -/

namespace R_121.UGP

variable (prm : R_121.Param.{u})

/-- `K = Frac(k[y^{±1}])`. -/
abbrev K : Type u := FractionRing (R_121.T prm)

/-- `ℤ` acts on `K` by extending `y ↦ λ y`. -/
noncomputable instance actK : MulSemiringAction (Multiplicative ℤ) (K prm) :=
  MulSemiringAction.compHom (K prm)
    ((IsFractionRing.ringEquivOfRingEquivHom (R_121.T prm) (K prm)).comp
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) (R_121.T prm)))

/-- `T ↪ K`. -/
noncomputable abbrev emb : R_121.T prm →+* K prm := algebraMap (R_121.T prm) (K prm)

lemma emb_injective : Function.Injective (emb prm) := IsFractionRing.injective _ _

lemma smul_emb (g : Multiplicative ℤ) (t : R_121.T prm) :
    g • emb prm t = emb prm (g • t) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

/-- The ambient skew Laurent ring `K[x^{±1}; σ]`. -/
abbrev L : Type u := SkewLaurent (K prm)

/-- `S ↪ L`, coefficientwise. -/
noncomputable def ι : R_121.S prm →+* L prm :=
  liftNCRingHom ((singleOneRingHom : K prm →+* L prm).comp (emb prm))
    (of (K prm) (Multiplicative ℤ)) (by
      intro x g
      simp only [RingHom.comp_apply, singleOneRingHom, of_apply]
      change single 1 _ * single g 1 = single g 1 * single 1 _
      rw [single_mul_single, single_mul_single, smul_one, mul_one, one_mul, mul_one, one_mul,
        smul_emb])

lemma ι_single (g : Multiplicative ℤ) (t : R_121.T prm) :
    ι prm (single g t) = single g (emb prm t) := by
  change liftNC _ _ (single g t) = _
  rw [liftNC_single]
  change single 1 (emb prm t) * single g 1 = _
  rw [single_mul_single, smul_one, mul_one, one_mul]

lemma cf_ι (s : R_121.S prm) (n : ℤ) :
    SkewLaurent.cf (ι prm s) n = emb prm (s.coeff (ofAdd n)) := by
  classical
  induction s using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add f g hf hg => rw [map_add, SkewLaurent.cf_add, hf, hg, coeff_add, Finsupp.add_apply,
      map_add]
  | single g t =>
    rw [ι_single]
    simp only [SkewLaurent.cf, coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

lemma coeff_eq_zero_iff (s : R_121.S prm) (n : ℤ) :
    s.coeff (ofAdd n) = 0 ↔ SkewLaurent.cf (ι prm s) n = 0 := by
  rw [cf_ι, map_eq_zero_iff _ (emb_injective prm)]

lemma ι_injective : Function.Injective (ι prm) := by
  intro s s' h
  apply SkewMonoidAlgebra.ext
  intro g
  apply emb_injective prm
  rw [← ofAdd_toAdd g, ← cf_ι, ← cf_ι, h]

lemma ι_ne_zero {s : R_121.S prm} (hs : s ≠ 0) : ι prm s ≠ 0 :=
  fun h => hs (ι_injective prm (h.trans (map_zero _).symm))

/-! ## The module `C_φ` -/

/-- `σ = ofAdd 1 •` on `K`. -/
noncomputable abbrev sg (z : K prm) : K prm := (ofAdd (1 : ℤ)) • z

/-- `x ↦ (z ↦ φ σ(z))` as a unit of `AddMonoid.End K`. -/
noncomputable def Xu (φ : (K prm)ˣ) : (AddMonoid.End (K prm))ˣ where
  val := AddMonoidHom.mk' (fun z => (φ : K prm) * sg prm z) (fun a b => by
    simp only [sg, smul_add, mul_add])
  inv := AddMonoidHom.mk' (fun z => (ofAdd (-1 : ℤ)) • ((φ⁻¹ : (K prm)ˣ) * z)) (fun a b => by
    simp only [mul_add, smul_add])
  val_inv := by
    refine AddMonoidHom.ext fun z => ?_
    change (φ : K prm) * (ofAdd (1 : ℤ)) • (ofAdd (-1 : ℤ)) • ((φ⁻¹ : (K prm)ˣ) * z) = z
    rw [smul_smul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, one_smul, ← mul_assoc,
      Units.mul_inv, one_mul]
  inv_val := by
    refine AddMonoidHom.ext fun z => ?_
    change (ofAdd (-1 : ℤ)) • ((φ⁻¹ : (K prm)ˣ) * ((φ : K prm) * (ofAdd (1 : ℤ)) • z)) = z
    rw [← mul_assoc, Units.inv_mul, one_mul, smul_smul, ← ofAdd_add, neg_add_cancel,
      ofAdd_zero, one_smul]

lemma Xu_apply (φ : (K prm)ˣ) (z : K prm) :
    ((Xu prm φ : AddMonoid.End (K prm)) z) = (φ : K prm) * sg prm z := rfl

lemma Xu_inv_apply (φ : (K prm)ˣ) (z : K prm) :
    (((Xu prm φ)⁻¹ : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z
      = (ofAdd (-1 : ℤ)) • ((φ⁻¹ : (K prm)ˣ) * z) := rfl

omit prm in
lemma endMul {M : Type*} [AddCommMonoid M] (f g : AddMonoid.End M) (z : M) :
    (f * g) z = f (g z) := rfl

/-- `xⁿ (c z) = σⁿ(c) xⁿ z`. -/
lemma Xu_zpow_mul (φ : (K prm)ˣ) (n : ℤ) (c z : K prm) :
    (((Xu prm φ ^ n : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) (c * z))
      = ((ofAdd n) • c) * (((Xu prm φ ^ n : (AddMonoid.End (K prm))ˣ) :
          AddMonoid.End (K prm)) z) := by
  induction n using Int.induction_on generalizing c z with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, endMul, endMul, Xu_apply, Xu_apply, sg, sg, smul_mul',
      mul_left_comm, ih, smul_smul, ← ofAdd_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, endMul, endMul, Xu_inv_apply, Xu_inv_apply, mul_left_comm,
      smul_mul', ih, smul_smul, ← ofAdd_add, sub_eq_add_neg]

/-- The representation of `L` on `K`: `c ↦ c ·`, `x ↦ Xu φ`. -/
noncomputable def repL (φ : (K prm)ˣ) : L prm →+* AddMonoid.End (K prm) :=
  liftNCRingHom (Module.toAddMonoidEnd (K prm) (K prm))
    ((Units.coeHom _).comp (zpowersHom _ (Xu prm φ))) (by
      intro c g
      refine AddMonoidHom.ext fun z => ?_
      change (g • c) • (((Xu prm φ ^ toAdd g : (AddMonoid.End (K prm))ˣ) :
          AddMonoid.End (K prm)) z) =
        (((Xu prm φ ^ toAdd g : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) (c • z))
      rw [smul_eq_mul, smul_eq_mul, Xu_zpow_mul, ofAdd_toAdd])

/-- `S` acting on `K` through `L`. -/
noncomputable def rho (φ : (K prm)ˣ) : R_121.S prm →+* AddMonoid.End (K prm) :=
  (repL prm φ).comp (ι prm)

lemma rho_single (φ : (K prm)ˣ) (n : ℤ) (t : R_121.T prm) (z : K prm) :
    rho prm φ (single (ofAdd n) t) z
      = emb prm t * (((Xu prm φ ^ n : (AddMonoid.End (K prm))ˣ) : AddMonoid.End (K prm)) z) := by
  change repL prm φ (ι prm (single (ofAdd n) t)) z = _
  rw [ι_single]
  have h1 : repL prm φ (single (ofAdd n) (emb prm t)) =
      Module.toAddMonoidEnd (K prm) (K prm) (emb prm t) *
        ((Units.coeHom _).comp (zpowersHom _ (Xu prm φ))) (ofAdd n) :=
    liftNC_single _ _ _ _
  rw [h1]
  rfl

end R_121.UGP

end DartLean
