module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.Slop.Completion.LinearCompactSubdirect
public import DartLean.Slop.Valuation.FGCHelpers
public import DartLean.Slop.Products.PiInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100613` — a CS maximal ring with essential socle is self-injective

*"ring is CS on the left AND ring is maximal ring AND ring is essential socle on the left ===>
ring is self-injective on the left"*; commutativity is implied by maximal ring (`T_522`).

**Strengthening.**  Only the CS half (C1) of *continuous* (`P_92`, side 2) is
used, so the hypothesis is weakened to *CS* (`P_110`).  The continuous form is `T_100613_P_92`.

**Proof.**  `R` is commutative and linearly compact, hence semiperfect, so `1 = ε₁ + … + εₙ` with
orthogonal local idempotents and `R ≅ ∏ R ⧸ (1 - εᵢ)` (Zelinsky; Brandal LNM 723 Thm 1.6).  A
product of self-injective rings is self-injective (`injective_pi`), so fix a local idempotent `e`
and put `Q = R ⧸ (1 - e) ≅ eR`, a local linearly compact ring.
1. *`eR` is uniform* (`inf_ne_bot`): a nonzero ideal `K ⊆ eR` is essential in a summand
   `D = fR`, `f` idempotent.  `K ∩ (1 - e)R = 0` forces `f(1 - e) = 0`, i.e. `f ∈ eRe`, and `e`
   local forces `f ∈ {0, e}`; `K ≠ 0` gives `f = e`.  So `K` is essential in `eR`.
2. *A minimal ideal `T = t₀R ⊆ eR`* (`exists_atom`): the socle meets `eR`; if `e` killed every
   minimal ideal it would kill the socle, so some minimal `T` has `eT = T`.
3. *`T` is the monolith of `eR`*: for `ex ≠ 0`, `(ex) ∩ T ≠ 0` by (1), so `T ⊆ (ex)`.
4. Hence `t₀ ≠ 0` in `Q` divides into every nonzero element of `Q`: `Q` is a local linearly
   compact subdirectly irreducible ring, hence self-injective (Ánh; Xue, *Rings with Morita
   Duality*, LNM 1523, Prop. 6.7: `LinearCompactSubdirect.injective`).

**Citation.**  None for the rule as stated (cf. Vámos, *Classical rings*, J. Algebra 34
(1975) 114–129; Faith, *Rings and Things* §5; Brandal LNM 723; Xue LNM 1523).  Vámos proves
"classical ⟹ SISI" (Prop. 3.2), and "linearly compact ⟹ classical" is Ánh's theorem; the step
from SISI to self-injectivity of `R` (via CS + essential socle) is this project's argument. -/

namespace CSMaximalSocle

variable {R : Type u} [CommRing R]

/-- An idempotent in the corner of a local idempotent `e` is `0` or `e`. -/
theorem eq_zero_or_eq_of_isLocalIdempotent {e f : R} (he : IsLocalIdempotent e)
    (hf : IsIdempotentElem f) (hfe : f * e = f) : f = 0 ∨ f = e := by
  rcases he.mem_jacobson_or_isUnit f (by rw [mul_comm, hfe]) hfe with hJ | ⟨b, -, -, hfb, -⟩
  · exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson hf hJ)
  · right
    calc f = f * e := hfe.symm
      _ = f * (f * b) := by rw [hfb]
      _ = e := by rw [← mul_assoc, hf.eq, hfb]

/-- An element of `eR` is fixed by `e`. -/
theorem mul_eq_of_mem_span {e y : R} (he : IsIdempotentElem e) (hy : y ∈ Ideal.span {e}) :
    e * y = y := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [mul_comm, mul_assoc, he.eq]

/-- **Step 1**: in a CS commutative ring, `eR` is uniform for a local idempotent `e`. -/
theorem inf_ne_bot (hcs : P_110.left R) {e : R} (he : IsLocalIdempotent e) {K K' : Ideal R}
    (hK : K ≤ Ideal.span {e}) (hK0 : K ≠ ⊥) (hK' : K' ≤ Ideal.span {e}) (hK'0 : K' ≠ ⊥) :
    K ⊓ K' ≠ ⊥ := by
  obtain ⟨D, ⟨D', hDD'⟩, hKD⟩ := hcs K hK0
  obtain ⟨f, hfD, f', hf'D', hff'⟩ := Submodule.mem_sup.1
    (show (1 : R) ∈ D ⊔ D' by rw [hDD'.sup_eq_top]; exact Submodule.mem_top)
  -- every `d ∈ D` satisfies `d * f = d`
  have hfix : ∀ d ∈ D, d * f = d := fun d hd => by
    have h1 : d * f' ∈ D' := D'.mul_mem_left d hf'D'
    have h2 : d * f' ∈ D := by
      have : d * f' = d - d * f := by linear_combination d * hff'
      rw [this]; exact D.sub_mem hd (D.mul_mem_left d hfD)
    have h3 : d * f' = 0 := by
      have : d * f' ∈ D ⊓ D' := ⟨h2, h1⟩
      rw [hDD'.inf_eq_bot] at this
      simpa using this
    calc d * f = d * f + d * f' := by rw [h3, add_zero]
      _ = d := by rw [← mul_add, hff', mul_one]
  have hfidem : IsIdempotentElem f := hfix f hfD
  -- `f * (1 - e) = 0`
  have hfe : f * e = f := by
    set x := f * (1 - e)
    have hxD : x ∈ D := D.mul_mem_right _ hfD
    by_contra hne
    have hx0 : x ≠ 0 := fun h => hne (by
      have : f - f * e = 0 := by rw [← h]; ring
      exact (sub_eq_zero.1 this).symm)
    have hL : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨y, ⟨hyK, hyL⟩, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (hKD.2 _ ((Ideal.span_singleton_le_iff_mem _).2 hxD) hL)
    have h1 : e * y = y := mul_eq_of_mem_span he.isIdempotentElem (hK hyK)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hyL
    have hee : e * e = e := he.isIdempotentElem.eq
    have h2 : e * (t * x) = 0 := by simp only [x]; linear_combination (-(t * f)) * hee
    exact hy (h1 ▸ h2)
  rcases eq_zero_or_eq_of_isLocalIdempotent he hfidem hfe with h0 | hfe'
  · refine absurd (eq_bot_iff.2 ?_) hK0
    refine fun k hk => ?_
    have := hfix k (hKD.1 hk)
    rw [h0, mul_zero] at this
    simp [← this]
  · refine hKD.2 K' (hK'.trans ((Ideal.span_singleton_le_iff_mem _).2 (hfe' ▸ hfD))) hK'0

/-- **Step 2**: with essential socle, `eR` contains a minimal ideal `t₀R` (`e t₀ = t₀`). -/
theorem exists_atom (hess : P_101.left R) {e : R} (he : IsLocalIdempotent e) :
    ∃ t₀ : R, e * t₀ = t₀ ∧ IsAtom (Ideal.span {t₀}) := by
  have hne : Ideal.span {e} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact he.ne_zero
  obtain ⟨x, ⟨hxS, hxe⟩, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hne)
  have hex : e * x = x := mul_eq_of_mem_span he.isIdempotentElem hxe
  obtain ⟨T, hT, t, htT, ht⟩ : ∃ T : Ideal R, IsAtom T ∧ ∃ t ∈ T, e * t ≠ 0 := by
    by_contra hno
    push Not at hno
    have hle : Ring.socle R ≤ LinearMap.ker (LinearMap.mulLeft R e) := by
      rw [socle_eq_sSup_atoms]
      exact sSup_le fun T hT y hy => by simpa using hno T hT y hy
    exact hx (by simpa [hex] using hle hxS)
  refine ⟨e * t, by rw [← mul_assoc, he.isIdempotentElem.eq], ?_⟩
  have hle : Ideal.span {e * t} ≤ T :=
    (Ideal.span_singleton_le_iff_mem _).2 (T.mul_mem_left e htT)
  have hne' : Ideal.span {e * t} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rwa [(hT.le_iff.mp hle).resolve_left hne']

/-- **Steps 3–4**: for a local idempotent `e`, the factor `R ⧸ (1 - e)` is self-injective. -/
theorem injective_quotient (hlc : IsLinearlyCompact R R) (hcs : P_110.left R)
    (hess : P_101.left R) {e : R} (he : IsLocalIdempotent e) :
    Module.Injective (R ⧸ Ideal.span {1 - e}) (R ⧸ Ideal.span {1 - e}) := by
  have := FGCHelpers.isLocalRing_quotient_of_isLocalIdempotent he
  have hee : e * e = e := he.isIdempotentElem.eq
  obtain ⟨t₀, het, hT⟩ := exists_atom hess he
  set π := Ideal.Quotient.mk (Ideal.span {1 - e})
  have hπ : ∀ x : R, π x = 0 ↔ e * x = 0 := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨s, rfl⟩; linear_combination (-s) * hee
    · intro h; exact ⟨x, by linear_combination (-1 : R) * h⟩
  have ht₀ : t₀ ≠ 0 := fun h => hT.1 (by rw [h, Ideal.span_singleton_eq_bot])
  refine LinearCompactSubdirect.injective (h := π t₀)
    ((p170_left_iff_isLinearlyCompact _).mpr (hlc.quotient _))
    (fun h => ht₀ (by rw [← het]; exact (hπ t₀).1 h)) fun y hy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hex : e * x ≠ 0 := fun h => hy ((hπ x).2 h)
  have hK : Ideal.span {e * x} ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨x, mul_comm _ _⟩)
  have hT' : Ideal.span {t₀} ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton'.2 ⟨t₀, by rw [mul_comm, het]⟩)
  have hmeet := inf_ne_bot hcs he hK (by rwa [Ne, Ideal.span_singleton_eq_bot]) hT' hT.1
  have hsub : Ideal.span {t₀} ≤ Ideal.span {e * x} := by
    have := (hT.le_iff.mp (inf_le_right : Ideal.span {e * x} ⊓ Ideal.span {t₀} ≤ _)).resolve_left
      hmeet
    rw [← this]; exact inf_le_left
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hsub (Ideal.mem_span_singleton_self t₀))
  refine ⟨π (r * e), ?_⟩
  change π (r * e) * π x = π t₀
  rw [← map_mul, ← hr, mul_assoc]

/-- **T_100613, core**: a commutative linearly compact CS ring with essential socle is
self-injective. -/
theorem injective (hlc : IsLinearlyCompact R R) (hcs : P_110.left R) (hess : P_101.left R) :
    Module.Injective R R := by
  obtain ⟨n, ε, hc, hloc⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (p25_of_isLinearlyCompact hlc)
  have hc' : CompleteOrthogonalIdempotents (ε ∘ (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)) :=
    (CompleteOrthogonalIdempotents.equiv _).mpr hc
  have hpi := injective_pi (fun i : ULift.{u} (Fin n) => R ⧸ Ideal.span {1 - ε i.down})
    fun i => injective_quotient hlc hcs hess (hloc i.down)
  exact P_80.well_defined (RingEquiv.ofBijective _ hc'.bijective_pi).symm hpi

end CSMaximalSocle

variable {R : Type u} [Ring R]

/-- **T_100613** (`2:110 ∧ 0:171 ∧ 2:101 ⟹ 2:80`): *a CS maximal ring with essential socle is
self-injective* (strengthened from *continuous* to *CS*). -/
@[dart_ring_theorem]
theorem T_100613 : P_110.left R ∧ P_171 R ∧ P_101.left R → P_80.left R := by
  rintro ⟨hcs, ⟨hcomm, hlc⟩, hess⟩
  let : CommRing R := IsMulCommutative.instCommRing
  exact CSMaximalSocle.injective ((p170_left_iff_isLinearlyCompact R).mp hlc) hcs hess

/-- **T_100613, mirror** (`3:110 ∧ 0:171 ∧ 3:101 ⟹ 3:80`). -/
theorem T_100613_right : P_110.right R ∧ P_171 R ∧ P_101.right R → P_80.right R := by
  rintro ⟨hcs, h171, hess⟩
  have h1 : IsMulCommutative R := h171.1
  exact (RingProperty.left_iff_right_of_isMulCommutative (P := P_80) h1).mp
    (T_100613 ⟨(RingProperty.left_iff_right_of_isMulCommutative (P := P_110) h1).mpr hcs, h171,
      (RingProperty.left_iff_right_of_isMulCommutative (P := P_101) h1).mpr hess⟩)

/-- **T_100613 with the hypothesis *continuous*** (`2:92 ∧ 0:171 ∧ 2:101 ⟹ 2:80`): continuous ⟹ CS. -/
theorem T_100613_P_92 : P_92.left R ∧ P_171 R ∧ P_101.left R → P_80.left R := by
  rintro ⟨⟨hcs, -⟩, h171, hess⟩
  exact T_100613 ⟨fun I _ => hcs I, h171, hess⟩

end DartLean
