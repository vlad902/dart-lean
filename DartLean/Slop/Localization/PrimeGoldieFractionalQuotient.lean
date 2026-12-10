module

public import DartLean.Slop.Localization.GoldieQuotient
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Fractional pairing and the fractional quotient bimodule of a prime Goldie ring

A fixed regular element in a left ideal represents its projective dual as a
right ideal. This gives a strict order reversal on the finitely generated
left ideals containing that element.

The quotient `Q / R` of the classical quotient ring is a bimodule; its left-annihilated
pieces are Noetherian on the right when `R` is right Noetherian.
-/

namespace DartLean.PrimeHereditaryFPF

open MulOpposite OreLocalization

universe u

variable {R : Type u} [Ring R] [OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

/-- A projective left ideal containing a regular element admits a finite
fractional dual basis whose trace on the right is one. -/
theorem exists_leftDualBasis {L : Ideal R} [Module.Projective R L] {c : R}
    (hcL : c ∈ L) (hc : c ∈ nonZeroDivisors R) :
    ∃ (s : Finset L) (q : L → Q),
      (∀ i (x : L), ι (x : R) * q i ∈ Set.range ι) ∧
        ∑ i ∈ s, q i * ι (i : R) = 1 := by
  classical
  let cL : L := ⟨c, hcL⟩
  have hcU : IsUnit (ι c) := GoldieQuotient.isUnit_ι ⟨c, hc⟩
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := L)
  let q (i : L) : Q := ↑hcU.unit⁻¹ * ι (s cL i)
  have hq (i x : L) : ι (x : R) * q i = ι (s x i) := by
    obtain ⟨v, w, hvw⟩ := oreCondition (x : R) ⟨c, hc⟩
    have hu : IsUnit (ι (w : R)) := GoldieQuotient.isUnit_ι w
    have hlin : (w : R) • x = v • cL := Subtype.ext hvw
    have hh := DFunLike.congr_fun (s.congr_arg hlin) i
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
    apply hu.mul_left_cancel
    rw [← mul_assoc, ← map_mul, hvw, map_mul, mul_assoc]
    simp only [q, ← mul_assoc (ι c), IsUnit.mul_val_inv, one_mul, ← map_mul, hh]
  refine ⟨(s cL).support, q, fun i x => ⟨_, (hq i x).symm⟩, ?_⟩
  have he := congrArg Subtype.val (hs cL)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
  apply hcU.mul_left_cancel
  rw [mul_one, Finset.mul_sum]
  calc
    ∑ i ∈ (s cL).support, ι c * (q i * ι (i : R)) =
        ∑ i ∈ (s cL).support, ι (s cL i * (i : R)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, map_mul]
      exact congrArg (· * ι (i : R)) (hq i cL)
    _ = ι c := by rw [← map_sum]; simpa using congrArg ι he

/-- The projective left ideal is recovered from its fractional right dual. -/
theorem exists_leftIdeal_of_mul_mem {L : Ideal R} [Module.Projective R L] {c : R}
    (hcL : c ∈ L) (hc : c ∈ nonZeroDivisors R) {p : Q}
    (hp : ∀ q : Q, (∀ x : L, ι (x : R) * q ∈ Set.range ι) → p * q ∈ Set.range ι) :
    p ∈ ι '' (L : Set R) := by
  obtain ⟨s, q, hq, hs⟩ := exists_leftDualBasis hcL hc
  choose r hr using fun i => hp (q i) (hq i)
  refine ⟨∑ i ∈ s, r i * (i : R), L.sum_mem fun i _ => L.mul_mem_left _ i.property, ?_⟩
  rw [map_sum, ← mul_one p, ← hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hr, mul_assoc]

/-- The right ideal representing the right dual of a left ideal at a regular denominator. -/
def rightDualAt (c : R) (hc : c ∈ nonZeroDivisors R) (L : Ideal R) : Ideal Rᵐᵒᵖ where
  carrier := {y | ∀ x ∈ L, ι x * ↑(GoldieQuotient.isUnit_ι ⟨c, hc⟩).unit⁻¹ *
    ι y.unop ∈ Set.range ι}
  add_mem' {y z} hy hz x hx := by
    obtain ⟨p, hp⟩ := hy x hx
    obtain ⟨q, hq⟩ := hz x hx
    exact ⟨p + q, by rw [map_add, hp, hq, unop_add, map_add, mul_add]⟩
  zero_mem' x _ := ⟨0, by rw [unop_zero, map_zero, mul_zero]⟩
  smul_mem' r y hy x hx := by
    obtain ⟨w, hw⟩ := hy x hx
    exact ⟨w * r.unop, by rw [map_mul, hw, smul_eq_mul, unop_mul, map_mul, mul_assoc]⟩

theorem rightDualAt_antitone (c : R) (hc : c ∈ nonZeroDivisors R) :
    Antitone (rightDualAt c hc) := fun _ _ h _ hy x hx => hy x (h hx)

theorem span_le_rightDualAt (c : R) (hc : c ∈ nonZeroDivisors R) (L : Ideal R) :
    Ideal.span {op c} ≤ rightDualAt c hc L := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  intro x _
  refine ⟨x, ?_⟩
  rw [unop_op, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- An inclusion of fractional right duals recovers the reverse inclusion
when the ideal on the target side is projective. -/
theorem le_of_rightDualAt_le {c : R} {hc : c ∈ nonZeroDivisors R} {L K : Ideal R}
    [Module.Projective R K] (hcK : c ∈ K) (h : rightDualAt c hc K ≤ rightDualAt c hc L) :
    L ≤ K := by
  intro x hx
  have ha := GoldieQuotient.isUnit_ι (⟨c, hc⟩ : nonZeroDivisors R)
  obtain ⟨y, hy, he⟩ := exists_leftIdeal_of_mul_mem hcK hc (p := ι x) fun q hq => by
    obtain ⟨z, hz⟩ := hq ⟨c, hcK⟩
    have hq' : (↑ha.unit⁻¹ : Q) * ι z = q := by rw [hz, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    have hm : op z ∈ rightDualAt c hc K := fun k hk => by
      rw [unop_op, mul_assoc, hq']
      exact hq ⟨k, hk⟩
    have hh : ι x * ↑ha.unit⁻¹ * ι ((op z).unop) ∈ Set.range ι := h hm x hx
    rw [unop_op, mul_assoc, hq'] at hh
    exact hh
  exact GoldieQuotient.ι_injective he ▸ hy

/-- Above a regular principal left ideal, the finitely generated left ideals
have well-founded inclusion when the ring is right Noetherian. -/
theorem exists_cover_span [IsNoetherianRing Rᵐᵒᵖ] {c : R} (hc : c ∈ nonZeroDivisors R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    {L : Ideal R} (hL : Ideal.span {c} < L) :
    ∃ K : Ideal R, K ≤ L ∧ K.FG ∧ Ideal.span {c} ⋖ K := by
  let S : Set (Ideal Rᵐᵒᵖ) := { J | ∃ K : Ideal R,
    K ≤ L ∧ K.FG ∧ Ideal.span {c} < K ∧ rightDualAt c hc K = J }
  have hex (J : Ideal R) (hJ : Ideal.span {c} < J) :
      ∃ K : Ideal R, K ≤ J ∧ K.FG ∧ Ideal.span {c} < K := by
    obtain ⟨x, hx, hxc⟩ := exists_mem_notMem_of_lt hJ
    let K := Ideal.span {c} ⊔ Ideal.span {x}
    refine ⟨K, sup_le hJ.le ((Ideal.span_singleton_le_iff_mem _).mpr hx),
      Submodule.FG.sup ⟨{c}, by simp⟩ ⟨{x}, by simp⟩, ?_⟩
    exact lt_of_le_of_ne le_sup_left fun he =>
      hxc (he ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))
  obtain ⟨J, hJL, hJfg, hJgt⟩ := hex L hL
  obtain ⟨_, ⟨K, hKL, hKfg, hKgt, rfl⟩, hKmax⟩ :=
    (wellFounded_gt (α := Ideal Rᵐᵒᵖ)).has_min S ⟨_, J, hJL, hJfg, hJgt, rfl⟩
  refine ⟨K, hKL, hKfg, hKgt, fun {T} hcT hTK => ?_⟩
  obtain ⟨U, hUT, hUfg, hUgt⟩ := hex T hcT
  have hUK := hUT.trans hTK.le
  have hle := rightDualAt_antitone c hc hUK
  have he : rightDualAt c hc K = rightDualAt c hc U := by
    by_contra hn
    exact hKmax _ ⟨U, hUK.trans hKL, hUfg, hUgt, rfl⟩ (lt_of_le_of_ne hle hn)
  have := hproj U hUfg
  exact hTK.not_ge ((le_of_rightDualAt_le (hUgt.le (Ideal.mem_span_singleton_self c))
    he.ge).trans hUT)

/-- Right Artinian principal factors bound the duals of finitely generated
left ideals, so every left ideal containing the denominator is finitely generated. -/
theorem fg_of_isArtinian_rightQuotient {c : R} (hc : c ∈ nonZeroDivisors R)
    (hproj : ∀ L : Ideal R, L.FG → Module.Projective R L)
    [IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op c})] (L : Ideal R) (hcL : c ∈ L) :
    L.FG := by
  have hwf : WellFoundedLT (Set.Ici (Ideal.span {op c})) :=
    (Submodule.comapMkQRelIso _).symm.strictMono.wellFoundedLT
  let S : Set (Set.Ici (Ideal.span {op c})) := {K |
    ∃ J : Ideal R, J.FG ∧ c ∈ J ∧ J ≤ L ∧ K.val = rightDualAt c hc J}
  have hmem (J : Ideal R) (hfg : J.FG) (hcJ : c ∈ J) (hle : J ≤ L) :
      (⟨rightDualAt c hc J, span_le_rightDualAt c hc J⟩ : Set.Ici _) ∈ S :=
    ⟨J, hfg, hcJ, hle, rfl⟩
  obtain ⟨K, ⟨J, hJfg, hcJ, hJL, hK⟩, hmin⟩ :=
    (@wellFounded_lt _ _ hwf).has_min S ⟨_, hmem (Ideal.span {c}) ⟨{c}, by simp⟩
      (Ideal.mem_span_singleton_self c) ((Ideal.span_singleton_le_iff_mem _).mpr hcL)⟩
  suffices L ≤ J from le_antisymm this hJL ▸ hJfg
  intro x hx
  let J' := J ⊔ Ideal.span {x}
  have hJ'fg : J'.FG := Submodule.FG.sup hJfg ⟨{x}, by simp⟩
  have hJ'L : J' ≤ L := sup_le hJL ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have hcJ' : c ∈ J' := Submodule.mem_sup_left hcJ
  have hle : rightDualAt c hc J' ≤ rightDualAt c hc J := rightDualAt_antitone c hc le_sup_left
  have he : rightDualAt c hc J' = rightDualAt c hc J := by
    by_contra hn
    exact hmin _ (hmem J' hJ'fg hcJ' hJ'L) (show rightDualAt c hc J' < K.val by
      rw [hK]
      exact lt_of_le_of_ne hle hn)
  have := hproj J hJfg
  exact le_of_rightDualAt_le hcJ he.ge (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))

end DartLean.PrimeHereditaryFPF

namespace DartLean.PrimeHereditaryFPF

open MulOpposite OreLocalization

universe u

variable {R : Type u} [Ring R] [OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* Q)

noncomputable local instance : Module Rᵐᵒᵖ Q := Module.compHom Q (RingHom.op ι)

private theorem left_smul_eq (r : R) (q : Q) : r • q = ι r * q := by
  change r • q = (r /ₒ 1) * q
  simpa only [smul_eq_mul, mul_one] using (smul_one_oreDiv_one_smul r q).symm
private theorem right_smul_eq (r : Rᵐᵒᵖ) (q : Q) : r • q = q * ι r.unop := rfl

/-- Left numerator submodule of the quotient ring. -/
noncomputable def leftNumerators : Submodule R Q where
  carrier := Set.range ι
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]⟩
  smul_mem' r := fun ⟨x, hx⟩ => ⟨r * x, by rw [map_mul, hx, left_smul_eq]⟩

/-- Right numerator submodule of the quotient ring. -/
noncomputable def rightNumerators : Submodule Rᵐᵒᵖ Q where
  carrier := Set.range ι
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]⟩
  smul_mem' r := fun ⟨x, hx⟩ => ⟨x * r.unop, by rw [map_mul, hx, right_smul_eq]⟩

/-- Quotient of the classical quotient ring by its numerator subring. -/
abbrev FractionQuotient (R : Type u) [Ring R] [OreSet (nonZeroDivisors R)] :=
  OreLocalization (nonZeroDivisors R) R ⧸ (leftNumerators : Submodule R _)

theorem same_numerators :
    (leftNumerators : Submodule R Q).toAddSubgroup =
      (rightNumerators : Submodule Rᵐᵒᵖ Q).toAddSubgroup := by
  ext x
  rfl

noncomputable def rightEquiv :
    FractionQuotient R ≃+ (Q ⧸ (rightNumerators : Submodule Rᵐᵒᵖ Q)) :=
  QuotientAddGroup.quotientAddEquivOfEq same_numerators

noncomputable instance : Module Rᵐᵒᵖ (FractionQuotient R) := by
  let e := rightEquiv (R := R)
  let : SMul Rᵐᵒᵖ (FractionQuotient R) := ⟨fun a x => e.symm (a • e x)⟩
  exact Function.Injective.module _ e.toAddMonoidHom e.injective
    (fun a x => e.apply_symm_apply (a • e x))

/-- The quotient homomorphism on the left. -/
noncomputable def leftQuotient : Q →ₗ[R] FractionQuotient R :=
  (leftNumerators : Submodule R Q).mkQ

/-- The quotient homomorphism on the right. -/
noncomputable def rightQuotient : Q →ₗ[Rᵐᵒᵖ] FractionQuotient R := by
  let e := rightEquiv (R := R)
  exact
    { e.symm.toAddMonoidHom.comp (rightNumerators : Submodule Rᵐᵒᵖ Q).mkQ.toAddMonoidHom with
      map_smul' := fun a x => by
        change e.symm ((rightNumerators : Submodule Rᵐᵒᵖ Q).mkQ (a • x)) =
          e.symm (a • e (e.symm _))
        rw [map_smul, e.apply_symm_apply]; rfl }

theorem leftQuotient_eq_rightQuotient (q : Q) :
    (leftQuotient : Q →ₗ[R] FractionQuotient R) q =
      (rightQuotient : Q →ₗ[Rᵐᵒᵖ] FractionQuotient R) q := by
  apply (rightEquiv (R := R)).injective
  change rightEquiv (Submodule.Quotient.mk q) = rightEquiv (rightEquiv.symm (Submodule.Quotient.mk q))
  rw [(rightEquiv (R := R)).apply_symm_apply]
  exact QuotientAddGroup.quotientAddEquivOfEq_mk same_numerators q

theorem leftQuotient_surjective :
    Function.Surjective (leftQuotient : Q →ₗ[R] FractionQuotient R) :=
  Submodule.mkQ_surjective _

theorem leftQuotient_eq_zero {q : Q} :
    (leftQuotient : Q →ₗ[R] FractionQuotient R) q = 0 ↔ q ∈ Set.range ι :=
  Submodule.Quotient.mk_eq_zero _

theorem left_smul_quotient (r : R) (q : Q) :
    r • (leftQuotient : Q →ₗ[R] FractionQuotient R) q = leftQuotient (ι r * q) :=
  by rw [← left_smul_eq, map_smul]

theorem right_smul_quotient (r : Rᵐᵒᵖ) (q : Q) :
    r • (leftQuotient : Q →ₗ[R] FractionQuotient R) q = leftQuotient (q * ι r.unop) :=
  by rw [leftQuotient_eq_rightQuotient, leftQuotient_eq_rightQuotient, ← right_smul_eq,
    LinearMap.map_smul]

instance : SMulCommClass R Rᵐᵒᵖ (FractionQuotient R) where
  smul_comm a b x := by
    obtain ⟨q, rfl⟩ := leftQuotient_surjective x
    simp only [right_smul_quotient, left_smul_quotient, mul_assoc]

/-- The left annihilator of a two-sided ideal in the fractional quotient,
viewed as a right module. -/
noncomputable def leftAnnihilated (M : Ideal R) : Submodule Rᵐᵒᵖ (FractionQuotient R) where
  carrier := {x | ∀ m ∈ M, m • x = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' hx hy m hm := by rw [smul_add, hx m hm, hy m hm, add_zero]
  smul_mem' r x hx m hm := by rw [smul_comm m r x, hx m hm, smul_zero]

/-- The same annihilated fractions, viewed as a left submodule. -/
noncomputable def leftAnnihilatedAsLeft (M : Ideal R) [M.IsTwoSided] :
    Submodule R (FractionQuotient R) where
  carrier := {x | ∀ m ∈ M, m • x = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' hx hy m hm := by rw [smul_add, hx m hm, hy m hm, add_zero]
  smul_mem' r x hx m hm := by rw [smul_smul, hx _ (M.mul_mem_right r hm)]

noncomputable instance (M : Ideal R) [M.IsTwoSided] : Module Rᵐᵒᵖ (leftAnnihilatedAsLeft M) :=
  inferInstanceAs (Module Rᵐᵒᵖ (leftAnnihilated M))

instance (M : Ideal R) [M.IsTwoSided] : SMulCommClass R Rᵐᵒᵖ (leftAnnihilatedAsLeft M) :=
  ⟨fun a b x => Subtype.ext (smul_comm a b (x : FractionQuotient R))⟩

/-- The quotient elements killed by a left ideal containing a regular
element form a Noetherian right module. Left multiplication by the element
embeds this module in the corresponding cyclic right factor of the ring. -/
theorem isNoetherian_leftAnnihilated [IsNoetherianRing Rᵐᵒᵖ]
    {M : Ideal R} {c : R} (hcM : c ∈ M) (hc : c ∈ nonZeroDivisors R) :
    IsNoetherian Rᵐᵒᵖ (leftAnnihilated M) := by
  let L : FractionQuotient R →ₗ[Rᵐᵒᵖ] FractionQuotient R :=
    { toFun := (c • ·)
      map_add' := smul_add c
      map_smul' := fun r x => smul_comm c r x }
  let f : Q →ₗ[Rᵐᵒᵖ] Q :=
    { toFun := (ι c * ·)
      map_add' := mul_add _
      map_smul' := by intro r x; change ι c * (x * ι r.unop) = ι c * x * ι r.unop; rw [mul_assoc] }
  have hf : Function.Injective f := fun _ _ h =>
    (GoldieQuotient.isUnit_ι (⟨c, hc⟩ : nonZeroDivisors R)).mul_left_cancel h
  let K := (rightNumerators : Submodule Rᵐᵒᵖ Q).comap f
  have hn : IsNoetherian Rᵐᵒᵖ (rightNumerators : Submodule Rᵐᵒᵖ Q) := by
    let g : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Q :=
      { toFun := fun r => ι r.unop
        map_add' := fun x y => by rw [unop_add, map_add]
        map_smul' := fun x y => by rw [smul_eq_mul, unop_mul, map_mul, right_smul_eq, RingHom.id_apply] }
    have h : LinearMap.range g = rightNumerators := by
      ext q
      exact ⟨fun ⟨r, hr⟩ => ⟨r.unop, hr⟩, fun ⟨r, hr⟩ => ⟨op r, hr⟩⟩
    rw [← h]
    exact isNoetherian_range g
  let g : K →ₗ[Rᵐᵒᵖ] (rightNumerators : Submodule Rᵐᵒᵖ Q) :=
    (f.comp K.subtype).codRestrict _ (fun x => x.property)
  have hg : Function.Injective g := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have : IsNoetherian Rᵐᵒᵖ K := isNoetherian_of_injective g hg
  have hK : Set.MapsTo rightQuotient K (LinearMap.ker L : Set (FractionQuotient R)) := by
    intro q hq
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← leftQuotient_eq_rightQuotient]
    change c • leftQuotient q = 0
    rw [left_smul_quotient, leftQuotient_eq_zero]
    exact hq
  let h : K →ₗ[Rᵐᵒᵖ] LinearMap.ker L := (rightQuotient.comp K.subtype).codRestrict _
    (fun q => hK q.property)
  have hh : Function.Surjective h := by
    intro x
    obtain ⟨q, hq⟩ := leftQuotient_surjective (x : FractionQuotient R)
    have hqK : q ∈ K := by
      have hh := x.property
      change c • (x : FractionQuotient R) = 0 at hh
      rw [← hq, left_smul_quotient, leftQuotient_eq_zero] at hh
      exact hh
    exact ⟨⟨q, hqK⟩, Subtype.ext ((leftQuotient_eq_rightQuotient q).symm.trans hq)⟩
  have : IsNoetherian Rᵐᵒᵖ (LinearMap.ker L) := isNoetherian_of_surjective h (LinearMap.range_eq_top.mpr hh)
  exact isNoetherian_of_injective
    ((leftAnnihilated M).subtype.codRestrict (LinearMap.ker L) fun x => x.property c hcM)
    (fun _ _ h => Subtype.ext (congrArg (fun x : LinearMap.ker L => (x : FractionQuotient R)) h))

end DartLean.PrimeHereditaryFPF
