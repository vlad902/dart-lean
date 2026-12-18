module

public import DartLean.Slop.ChainConditions.ReducedRank
public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.Injectivity.InjectiveEndQuotient
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.Regular.OrthogonalLiftRegular

@[expose] public section

/-! # Regular elements of a simple Noetherian ring act injectively on Noetherian bimodules

Let `A` be a simple left Noetherian ring and `W` a Noetherian left `B`-module with a ring
homomorphism `ρ : Aᵐᵒᵖ → End_B W` (so `W` is a `(B, A)`-bimodule).  Then every regular `c : A`
acts injectively on `W`.  No Krull dimension is used.

* For an injective module `E` of finite uniform dimension, `End_B E ⧸ Δ` (`Δ` the endomorphisms
  with essential kernel) is von Neumann regular and orthogonally finite, hence semisimple.
* Take `E` an injective hull of `W` and extend each `ρ a` to `E`.  Extensions are unique modulo
  `Δ`, so this gives a ring map `φ : Aᵐᵒᵖ → End_B E ⧸ Δ`.  Since `Δ` is the Jacobson radical, if
  `φ c` is a unit then the extension of `ρ c` is a unit, so `ρ c` is injective.
* For a ring map `φ : Aᵐᵒᵖ → T` with `T` semisimple, let `A` act on `T` through `φ`.  The torsion
  elements form a left ideal of `T` (by the Ore condition), which is finitely generated, so a
  single regular element kills it.  The annihilator in `A` of the torsion is a two-sided ideal,
  hence everything.  So `φ c` is right regular in `T`, hence a unit.
-/

universe u

open MulOpposite

namespace DartLean.BimoduleRegular

variable {B A : Type u} [Ring B] [Ring A]

/-- **The endomorphism ring of an injective module of finite uniform dimension, modulo the
endomorphisms with essential kernel, is semisimple.** -/
theorem isSemisimpleRing_end_quotient {E : Type u} [AddCommGroup E] [Module B E]
    (hE : Module.Injective B E) (hdim : HasFiniteUniformDimension B E) :
    IsSemisimpleRing (Module.End B E ⧸ QCNonIBN.singularIdeal B E) :=
  OrthLift.isSemisimpleRing_of_orthogonallyFinite (InjectiveEndQuotient.regular hE)
    (HullSemisimpleRep.orthogonallyFinite_end_quotient hdim)

/-- **A representation of `Aᵐᵒᵖ` on a Noetherian module `W` yields a map to a semisimple ring**
(namely `End_B E(W) ⧸ Δ`) that detects injectivity: if the image of `c` is a unit, then `c` acts
injectively on `W`. -/
theorem exists_hull_rep {W : Type u} [AddCommGroup W] [Module B W] [IsNoetherian B W]
    (ρ : Aᵐᵒᵖ →+* Module.End B W) :
    ∃ (T : Type u) (_ : Ring T) (_ : IsSemisimpleRing T) (φ : Aᵐᵒᵖ →+* T),
      ∀ c : A, IsUnit (φ (op c)) → Function.Injective (ρ (op c)) := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := B) W
  have hdim : HasFiniteUniformDimension B E :=
    FPFDeltaStar.hasFiniteUniformDimension_of_isEssential hasFiniteUniformDimension_of_isNoetherian
      hι.injective_map hι.essential_range
  choose ext hext using fun a : Aᵐᵒᵖ => hι.injective_module.out ι hι.injective_map (ι ∘ₗ ρ a)
  -- two endomorphisms of `E` agreeing on `W` are congruent modulo `Δ`
  have key : ∀ p q : Module.End B E, (∀ x, p (ι x) = q (ι x)) →
      Ideal.Quotient.mk (QCNonIBN.singularIdeal B E) p = Ideal.Quotient.mk _ q := fun p q h =>
    Ideal.Quotient.eq.mpr <| QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map
      hι.essential_range fun x => by rw [LinearMap.sub_apply, h, sub_self]
  let φ : Aᵐᵒᵖ →+* Module.End B E ⧸ QCNonIBN.singularIdeal B E :=
    { toFun := fun a => Ideal.Quotient.mk _ (ext a)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk (QCNonIBN.singularIdeal B E))]
        exact key _ _ fun x => by simp [hext]
      map_mul' := fun a a' => by
        rw [← map_mul]
        exact key _ _ fun x => by simp [hext, mul_apply_eq_comp]
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk (QCNonIBN.singularIdeal B E))]
        exact key _ _ fun x => by simp [hext]
      map_add' := fun a a' => by
        rw [← map_add]
        exact key _ _ fun x => by simp [hext] }
  refine ⟨_, inferInstance, isSemisimpleRing_end_quotient hι.injective_module hdim, φ,
    fun c hc => ?_⟩
  have hu : IsUnit (ext (op c)) :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson (Ideal.Quotient.mk (QCNonIBN.singularIdeal B E))
      Ideal.Quotient.mk_surjective fun q hq => by
        rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq).mpr hc
  intro x y hxy
  refine hι.injective_map ((Module.End.isUnit_iff _).mp hu |>.injective ?_)
  rw [hext, hext, LinearMap.comp_apply, LinearMap.comp_apply, hxy]

/-- **In a simple left Noetherian ring, regular elements become units under any ring map from
`Aᵐᵒᵖ` to a semisimple ring.** -/
theorem isUnit_of_simple [IsSimpleRing A] [IsNoetherianRing A] {T : Type u} [Ring T]
    [IsSemisimpleRing T] (φ : Aᵐᵒᵖ →+* T) {c : A} (hc : c ∈ nonZeroDivisors A) :
    IsUnit (φ (op c)) := by
  have hore : IsLeftOreRing A := by
    refine isLeftOreRing_of_semiprime_of_isNoetherianRing (fun a ha => ?_) inferInstance
    by_contra h0
    have h1 : (1 : A) ∈ TwoSidedIdeal.span {a} := by
      rw [(IsSimpleOrder.eq_bot_or_eq_top (TwoSidedIdeal.span {a})).resolve_left fun h => h0 <| by
        simpa [h] using TwoSidedIdeal.subset_span (Set.mem_singleton a)]
      trivial
    -- the elements `x` with `a * A * x = 0` form a two-sided ideal containing `a`
    let J : TwoSidedIdeal A := .mk' {x | ∀ r, a * r * x = 0}
      (fun r => mul_zero _) (fun hx hy r => by rw [mul_add, hx, hy, add_zero])
      (fun hx r => by rw [mul_neg, hx, neg_zero])
      (fun {s x} hx r => by rw [← mul_assoc, mul_assoc a]; exact hx _)
      (fun {x s} hx r => by rw [← mul_assoc, hx, zero_mul])
    have hJ : TwoSidedIdeal.span {a} ≤ J := TwoSidedIdeal.span_le.mpr <| by
      rintro _ rfl
      exact (TwoSidedIdeal.mem_mk' ..).mpr ha
    exact h0 <| by simpa using (TwoSidedIdeal.mem_mk' ..).mp (hJ h1) 1
  -- common left multiples of regular elements
  have common : ∀ a b : A, a ∈ nonZeroDivisors A → b ∈ nonZeroDivisors A →
      ∃ d ∈ nonZeroDivisors A, (∃ u, d = u * a) ∧ ∃ v, d = v * b := fun a b ha hb => by
    obtain ⟨u, v, hu, h⟩ := hore a b hb
    exact ⟨u * a, mul_mem hu ha, ⟨u, rfl⟩, v, h⟩
  have kills : ∀ (x : T) (a u : A), x * φ (op a) = 0 → x * φ (op (u * a)) = 0 := fun x a u h => by
    rw [op_mul, map_mul, ← mul_assoc, h, zero_mul]
  -- the torsion of `T`, for the action `a • x = x * φ (op a)`
  let t : Ideal T :=
    { carrier := {x | ∃ d ∈ nonZeroDivisors A, x * φ (op d) = 0}
      zero_mem' := ⟨1, one_mem _, zero_mul _⟩
      add_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        obtain ⟨d, hd, ⟨u, hu⟩, v, hv⟩ := common a b ha hb
        refine ⟨d, hd, ?_⟩
        rw [add_mul]
        conv_lhs => arg 1; rw [hu]
        rw [kills x a u hx, hv, kills y b v hy, add_zero]
      smul_mem' := fun s x ⟨a, ha, hx⟩ => ⟨a, ha, by rw [smul_eq_mul, mul_assoc, hx, mul_zero]⟩ }
  -- one regular element kills all of the torsion
  obtain ⟨d, hd, hdt⟩ : ∃ d ∈ nonZeroDivisors A, ∀ x ∈ t, x * φ (op d) = 0 := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian t : t.FG)
    have hfin : ∀ s : Finset T, (∀ x ∈ s, x ∈ t) →
        ∃ d ∈ nonZeroDivisors A, ∀ x ∈ s, x * φ (op d) = 0 := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
      | insert y s _ ih =>
        intro h
        obtain ⟨a, ha, hsa⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
        obtain ⟨b, hb, hyb⟩ := h y (Finset.mem_insert_self _ _)
        obtain ⟨d, hd, ⟨u, hu⟩, v, hv⟩ := common a b ha hb
        refine ⟨d, hd, fun x hx => ?_⟩
        obtain rfl | hx := Finset.mem_insert.mp hx
        · rw [hv]; exact kills _ b v hyb
        · rw [hu]; exact kills _ a u (hsa x hx)
    obtain ⟨d, hd, h⟩ := hfin s fun x hx => hs ▸ Ideal.subset_span hx
    refine ⟨d, hd, fun x hx => ?_⟩
    rw [← hs] at hx
    refine Submodule.span_induction (p := fun x _ => x * φ (op d) = 0) h (zero_mul _)
      (fun x y _ _ hx hy => by rw [add_mul, hx, hy, add_zero])
      (fun r x _ hx => by rw [smul_eq_mul, mul_assoc, hx, mul_zero]) hx
  -- the annihilator of the torsion is a nonzero two-sided ideal
  let I : TwoSidedIdeal A := .mk' {a | ∀ x ∈ t, x * φ (op a) = 0}
    (fun x _ => by simp)
    (fun ha hb x hx => by rw [op_add, map_add, mul_add, ha x hx, hb x hx, add_zero])
    (fun ha x hx => by rw [op_neg, map_neg, mul_neg, ha x hx, neg_zero])
    (fun {b a} ha x hx => kills x a b (ha x hx))
    (fun {a b} ha x hx => by
      have hbx : x * φ (op b) ∈ t := by
        obtain ⟨e, he, hxe⟩ := hx
        obtain ⟨u, v, hu, h⟩ := hore b e he
        refine ⟨u, hu, ?_⟩
        rw [mul_assoc, ← map_mul, ← op_mul, h]
        exact kills x e v hxe
      rw [op_mul, map_mul, ← mul_assoc]
      exact ha _ hbx)
  have h1 : (1 : A) ∈ I := by
    rw [(IsSimpleOrder.eq_bot_or_eq_top I).resolve_left fun h => ?_]
    · trivial
    have hdI : d ∈ I := (TwoSidedIdeal.mem_mk' ..).mpr hdt
    rw [h, TwoSidedIdeal.mem_bot] at hdI
    exact nonZeroDivisors.ne_zero hd hdI
  have htor : ∀ x : T, x * φ (op c) = 0 → x = 0 := fun x hx => by
    simpa using (TwoSidedIdeal.mem_mk' ..).mp h1 x ⟨c, hc, hx⟩
  -- right multiplication by `φ (op c)` is injective, hence surjective
  have hinj : Function.Injective (LinearMap.toSpanSingleton T T (φ (op c))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact htor
  obtain ⟨y, hy⟩ := IsArtinian.surjective_of_injective_endomorphism _ hinj 1
  change y * φ (op c) = 1 at hy
  refine ⟨⟨φ (op c), y, ?_, hy⟩, rfl⟩
  refine sub_eq_zero.mp (htor _ ?_)
  rw [sub_mul, mul_assoc, hy, mul_one, one_mul, sub_self]

/-- **A regular element of a simple left Noetherian ring `A` acts injectively on every
`(B, A)`-bimodule that is Noetherian over `B`.** -/
theorem injective_of_mem_nonZeroDivisors [IsSimpleRing A] [IsNoetherianRing A] {W : Type u}
    [AddCommGroup W] [Module B W] [IsNoetherian B W] (ρ : Aᵐᵒᵖ →+* Module.End B W)
    {c : A} (hc : c ∈ nonZeroDivisors A) : Function.Injective (ρ (op c)) := by
  obtain ⟨T, _, _, φ, hφ⟩ := exists_hull_rep ρ
  exact hφ c (isUnit_of_simple φ hc)

end DartLean.BimoduleRegular
