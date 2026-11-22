module

public import DartLean.Slop.Endomorphism.EndPrimitive
public import DartLean.Slop.Endomorphism.EndRankOneSocle
public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Rings.R_100103.CenterTopRegular
public import DartLean.Slop.Rings.R_100180.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingTheorems.T_168
public import DartLean.RingMetaProperty

@[expose] public section

namespace DartLean

/-! # Kaplansky's ring `F + A·1`: every subring of a field is the centre of a primitive ring

Let `K` be a field, `A ⊆ K` a subring, `V = ℕ →₀ K` (countable-dimensional) and `F ⊆ End_K(V)` the
ideal of finite-rank endomorphisms.  Then

  `R := F + A·1 = {f ∈ End_K(V) | f - a·1 ∈ F for some a ∈ A}`

is a subring of `End_K(V)` containing every rank-one map, so (Lam, *A First Course in
Noncommutative Rings*, GTM 131, 2nd ed., (11.21)):

* `R` is **left primitive** (`EndPrimitive.P_74_left_of_rankOne`) with **`J(R) = 0`**
  (`EndFinsupp.jacobson_eq_bot_of_rankOne`);
* every nonzero left ideal of `R` contains a nonzero idempotent `e` with `R e` a **minimal** left
  ideal (`exists_idempotent_atom`): `R` is semipotent (`P_48`) with essential, nonzero socle;
* **`Z(R) ≅ A`** (`centerEquiv`): a central element commutes with all rank-one maps, hence is a
  scalar `c·1`, and `(c - a)·1` has finite rank only if `c = a` (`V` is infinite-dimensional).

So any property that `R` inherits from these facts but that `A` lacks is not inherited by centres
(`not_MP_10`).  Instances used downstream: `A = ℤ_(2) ⊆ ℚ` (local domain, `J ≠ 0` not nil, zero
socle, not primitive) and `A ≅ R_100180.T` (a local domain with `𝔪 = 𝔪² ≠ 0`, not
semi-Noetherian) inside its fraction field.
-/

namespace KaplanskyCenter

open EndFinsupp

/-! ### Rank-one idempotents in any subring containing the rank-one maps -/

section RankOne

variable {K ι S : Type*} [Field K] [Ring S] (φ : S →+* Module.End K (ι →₀ K))

/-- If `φ r = θ ⊗ w` (`v ↦ θ v • w`) with `w ≠ 0` and `r ≠ 0`, then `S r` is a minimal left ideal,
as soon as the image of `φ` contains the rank-one maps. -/
theorem isAtom_span_of_smulRight (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ)
    {r : S} (hr0 : r ≠ 0) {θ : (ι →₀ K) →ₗ[K] K} {w : ι →₀ K}
    (hr : ∀ v, φ r v = θ v • w) : IsAtom (Ideal.span ({r} : Set S)) := by
  refine isAtom_span_singleton hr0 fun y hy hy0 => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hφy : ∀ v, φ (c • r) v = θ v • φ c w := fun v => by
    rw [smul_eq_mul, map_mul, mul_apply_eq_comp, hr, map_smul]
  have hu0 : φ c w ≠ 0 := by
    intro h
    refine hy0 (hinj (LinearMap.ext fun v => ?_))
    rw [hφy, h, smul_zero, map_zero, LinearMap.zero_apply]
  obtain ⟨j, z, hz, -⟩ := exists_rankOne_apply_eq hu0 w
  obtain ⟨d, hd⟩ := hrange j z
  refine Submodule.mem_span_singleton.2 ⟨d, hinj (LinearMap.ext fun v => ?_)⟩
  rw [smul_eq_mul, map_mul, mul_apply_eq_comp, hφy, map_smul, hd, hz, hr]

/-- **Every nonzero element has a left multiple that is a nonzero idempotent generating a minimal
left ideal.** -/
theorem exists_idempotent_atom (hinj : Function.Injective φ)
    (hrange : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ) {x : S} (hx : x ≠ 0) :
    ∃ y : S, IsIdempotentElem (y * x) ∧ y * x ≠ 0 ∧ IsAtom (Ideal.span ({y * x} : Set S)) := by
  obtain ⟨v, hv⟩ : ∃ v : ι →₀ K, φ x v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (hinj (by rw [map_zero]; exact LinearMap.ext hcon))
  obtain ⟨i, hi⟩ : ∃ i, (φ x v) i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (Finsupp.ext hcon)
  set c := (φ x v) i
  set w : ι →₀ K := c⁻¹ • v with hw
  obtain ⟨y, hy⟩ := hrange i w
  let θ : (ι →₀ K) →ₗ[K] K := Finsupp.lapply i ∘ₗ (φ x : (ι →₀ K) →ₗ[K] (ι →₀ K))
  have hθ : ∀ u, θ u = (φ x u) i := fun _ => rfl
  have happ : ∀ u, φ (y * x) u = θ u • w := fun u => by
    rw [map_mul, mul_apply_eq_comp, hy, rankOne_apply, hθ]
  have hθw : θ w = 1 := by
    rw [hw, map_smul, hθ, smul_eq_mul, inv_mul_cancel₀ hi]
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact smul_ne_zero (inv_ne_zero hi) hv0
  have hne : y * x ≠ 0 := by
    intro h
    have := happ v
    rw [h, map_zero, LinearMap.zero_apply, hθ] at this
    exact hw0 ((smul_eq_zero.mp this.symm).resolve_left hi)
  refine ⟨y, hinj (LinearMap.ext fun u => ?_), hne, isAtom_span_of_smulRight φ hinj hrange hne happ⟩
  rw [map_mul, mul_apply_eq_comp, happ, happ, map_smul, hθw, smul_eq_mul, mul_one]

end RankOne

/-! ### The ring `F + A·1` -/

variable {K : Type} [Field K]

/-- The scalar endomorphisms `c · 1` of `V = ℕ →₀ K`. -/
noncomputable def scal : K →+* Module.End K (ℕ →₀ K) := algebraMap K (Module.End K (ℕ →₀ K))

theorem scal_apply (c : K) (v : ℕ →₀ K) : scal c v = c • v := Module.algebraMap_end_apply _ _ _ _ _

theorem scal_commutes (c : K) (f : Module.End K (ℕ →₀ K)) : scal c * f = f * scal c :=
  Algebra.commutes c f

/-- Finite rank: the range is finitely generated.  (Stated directly rather than through
`finiteRankIdeal`, whose `Ring K`-based instance path does not match the `CommSemiring K` one that
`algebraMap K (Module.End K _)` elaborates with.) -/
def FinRk (f : Module.End K (ℕ →₀ K)) : Prop := (LinearMap.range f).FG

theorem finRk_zero : FinRk (0 : Module.End K (ℕ →₀ K)) := by
  simpa [FinRk] using Submodule.fg_bot

theorem FinRk.add {f g : Module.End K (ℕ →₀ K)} (hf : FinRk f) (hg : FinRk g) : FinRk (f + g) :=
  (hf.sup hg).of_le (LinearMap.range_add_le f g)

theorem FinRk.neg {f : Module.End K (ℕ →₀ K)} (hf : FinRk f) : FinRk (-f) := by
  simpa only [FinRk, LinearMap.range_neg] using hf

theorem FinRk.mul_left (f : Module.End K (ℕ →₀ K)) {g : Module.End K (ℕ →₀ K)} (hg : FinRk g) :
    FinRk (f * g) := by
  refine (hg.map f).of_le ?_
  rw [show f * g = f ∘ₗ g from rfl, LinearMap.range_comp]

theorem FinRk.mul_right {f : Module.End K (ℕ →₀ K)} (hf : FinRk f) (g : Module.End K (ℕ →₀ K)) :
    FinRk (f * g) :=
  hf.of_le (by rw [show f * g = f ∘ₗ g from rfl]; exact LinearMap.range_comp_le_range g f)

theorem FinRk.congr {f g : Module.End K (ℕ →₀ K)} (hf : FinRk f) (e : f = g) : FinRk g := e ▸ hf

/-- Kaplansky's ring `F + A·1 ⊆ End_K(ℕ →₀ K)`.  (The identities below are proved pointwise:
rewriting with `sub_self` etc. directly in `Module.End K (ℕ →₀ K)` over a variable field fails to
unify the `Field`-derived `AddCommGroup`/`AddCommMonoid` instance paths.) -/
def kap (A : Subring K) : Subring (Module.End K (ℕ →₀ K)) where
  carrier := {f | ∃ a ∈ A, FinRk (f - scal a)}
  one_mem' := ⟨1, A.one_mem, finRk_zero.congr (LinearMap.ext fun v => by simp)⟩
  zero_mem' := ⟨0, A.zero_mem, finRk_zero.congr (LinearMap.ext fun v => by simp)⟩
  add_mem' := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    exact ⟨a + b, A.add_mem ha hb,
      (hf.add hg).congr (LinearMap.ext fun v => by simp [scal_apply]; abel)⟩
  neg_mem' := by
    rintro f ⟨a, ha, hf⟩
    exact ⟨-a, A.neg_mem ha, hf.neg.congr (LinearMap.ext fun v => by simp [scal_apply]; abel)⟩
  mul_mem' := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    exact ⟨a * b, A.mul_mem ha hb, ((hf.mul_right g).add (hg.mul_left (scal a))).congr
      (LinearMap.ext fun v => by simp [scal_apply, smul_sub, smul_smul, mul_comm])⟩

variable (A : Subring K)

theorem rankOne_mem_kap (i : ℕ) (w : ℕ →₀ K) : rankOne i w ∈ kap A := by
  refine ⟨0, A.zero_mem, FinRk.congr (f := rankOne i w) ?_
    (LinearMap.ext fun v => by simp)⟩
  refine (Submodule.fg_span_singleton w).of_le ?_
  rintro _ ⟨v, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)

theorem scal_mem_kap (a : K) (ha : a ∈ A) : scal a ∈ kap A :=
  ⟨a, ha, finRk_zero.congr (LinearMap.ext fun v => by simp)⟩

theorem subtype_injective : Function.Injective (kap A).subtype := Subtype.val_injective

theorem rankOne_mem_range (i : ℕ) (w : ℕ →₀ K) : rankOne i w ∈ Set.range (kap A).subtype :=
  ⟨⟨_, rankOne_mem_kap A i w⟩, rfl⟩

/-! ### Upstairs facts -/

theorem jacobson_eq_bot : Ring.jacobson (kap A) = ⊥ :=
  jacobson_eq_bot_of_rankOne _ (subtype_injective A) (rankOne_mem_range A)

theorem P_74_left : P_74.left (kap A) :=
  EndFinsupp.P_74_left_of_rankOne _ (subtype_injective A) (rankOne_mem_range A)

theorem P_6_kap : P_6 (kap A) := jacobson_eq_bot A

theorem P_21_kap : P_21 (kap A) := by
  change IsNilpotent (Ring.jacobson (kap A))
  rw [jacobson_eq_bot A]
  exact ⟨1, by simp⟩

theorem P_22_kap : P_22 (kap A) := fun x hx => by
  rw [jacobson_eq_bot A, Ideal.mem_bot] at hx
  exact hx ▸ IsNilpotent.zero

theorem P_97_left : P_97.left (kap A) := fun f hf => by
  refine ⟨0, ?_⟩
  have h0 := hf 0
  rw [jacobson_eq_bot A, Ideal.mem_bot] at h0
  simp [h0]

theorem P_176_left : P_176.left (kap A) := P_176_of_jacobson_eq_bot (jacobson_eq_bot A)

theorem P_49_kap : P_49 (kap A) := by
  refine ⟨fun I hI => ?_, P_22_kap A⟩
  rw [jacobson_eq_bot A, le_bot_iff] at hI
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hid, hne, -⟩ :=
    exists_idempotent_atom _ (subtype_injective A) (rankOne_mem_range A) hx0
  exact ⟨y * x, I.smul_mem y hxI, hid, hne⟩

theorem P_101_left : P_101.left (kap A) := by
  intro I hI hcon
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, -, hne, hatom⟩ :=
    exists_idempotent_atom _ (subtype_injective A) (rankOne_mem_range A) hx0
  have hmem : y * x ∈ Ring.socle (kap A) ⊓ I :=
    ⟨le_socle_of_isAtom hatom (Ideal.mem_span_singleton_self _), I.smul_mem y hxI⟩
  rw [hcon, Submodule.mem_bot] at hmem
  exact hne hmem

theorem P_100_left : P_100.left (kap A) := by
  intro hbot
  obtain ⟨y, -, hne, hatom⟩ :=
    exists_idempotent_atom _ (subtype_injective A) (rankOne_mem_range A) (one_ne_zero (α := kap A))
  have := le_socle_of_isAtom hatom (Ideal.mem_span_singleton_self (y * 1))
  rw [hbot, Submodule.mem_bot] at this
  exact hne this

/-! ### The centre is `A` -/

/-- `A → Z(F + A·1)`, `a ↦ a·1`. -/
noncomputable def toCenter : A →+* Subring.center (kap A) :=
  (scal.comp A.subtype |>.codRestrict (kap A)
    (fun a => scal_mem_kap A a a.property)).codRestrict (Subring.center (kap A)) (fun a => by
      rw [Subring.mem_center_iff]
      intro g
      exact Subtype.ext (scal_commutes _ _).symm)

theorem toCenter_injective : Function.Injective (toCenter A) := by
  intro a b h
  have h1 := congrArg (fun z : Subring.center (kap A) =>
    ((z : kap A) : Module.End K (ℕ →₀ K)) (Finsupp.single 0 1) 0) h
  change scal (a : K) (Finsupp.single 0 1) 0 = scal (b : K) (Finsupp.single 0 1) 0 at h1
  simp only [scal_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
  exact Subtype.ext h1

theorem not_fg_range_scal {c : K} (hc : c ≠ 0) : ¬ (LinearMap.range (scal c)).FG := by
  intro hfg
  have htop : LinearMap.range (scal c) = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ⟨c⁻¹ • v, ?_⟩
    rw [scal_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [htop] at hfg
  have : Module.Finite K (ℕ →₀ K) := ⟨hfg⟩
  rcases Module.finite_finsupp_self_iff.mp this with h | h
  · exact not_subsingleton K h
  · exact not_finite ℕ

theorem toCenter_surjective : Function.Surjective (toCenter A) := by
  rintro ⟨⟨f, a, ha, hf⟩, hz⟩
  set c : K := f (Finsupp.single 0 1) 0
  -- `f` commutes with every rank-one map, hence is `c · 1`.
  have hscal : f = scal c := by
    refine LinearMap.ext fun w => ?_
    have hcomm := (Subring.mem_center_iff.mp hz) ⟨_, rankOne_mem_kap A 0 w⟩
    have h1 := congrArg (fun z : kap A => (z : Module.End K (ℕ →₀ K)) (Finsupp.single 0 1)) hcomm
    simp only [Subring.coe_mul, mul_apply_eq_comp, rankOne_apply, Finsupp.single_eq_same,
      one_smul] at h1
    rw [scal_apply]
    exact h1.symm
  have hca : c = a := by
    by_contra hne
    rw [hscal] at hf
    have hf := hf.congr (LinearMap.ext fun v => by simp [scal_apply] :
      scal c - scal a = scal (c - a))
    exact not_fg_range_scal (sub_ne_zero.mpr hne) hf
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change scal a = f
  rw [hscal, hca]

/-- **`Z(F + A·1) ≅ A`.** -/
noncomputable def centerEquiv : A ≃+* Subring.center (kap A) :=
  RingEquiv.ofBijective (toCenter A) ⟨toCenter_injective A, toCenter_surjective A⟩

/-- `Z(ULift (F + A·1)) ≅ ULift A`. -/
noncomputable def centerULiftEquiv.{u} :
    Subring.center (ULift.{u} (kap A)) ≃+* ULift.{u} A :=
  ((Subring.centerCongr (ULift.ringEquiv (R := kap A))).trans (centerEquiv A).symm).trans
    (ULift.ringEquiv (R := A)).symm

/-- **Generic refutation of `MP_10`** from Kaplansky's ring: any property that `F + A·1` has but
`A` lacks is not inherited by centres. -/
theorem not_MP_10.{u} {P : RingProperty.{u}} (h1 : P.left (ULift.{u} (kap A)))
    (h2 : ¬ P.left (ULift.{u} A)) : ¬ MP_10.{u} P := fun h =>
  h2 (P.well_defined (centerULiftEquiv A) (h h1))

/-! ### The centre `ℤ_(2)` -/

/-- `ℤ_(2) ⊆ ℚ`. -/
noncomputable abbrev Z2 : Subring ℚ := CenterTopRegular.Zp 2 Nat.prime_two

/-- `2 ∈ ℤ_(2)`: a nonzero non-unit. -/
theorem two_ne_zero' : (2 : Z2) ≠ 0 := fun h => by
  have := congrArg (fun z : Z2 => (z : ℚ)) h
  norm_num at this

theorem not_isUnit_two : ¬ IsUnit (2 : Z2) := by
  rintro ⟨u, hu⟩
  apply CenterTopRegular.inv_p_not_mem_Zp Nat.prime_two
  have hmul : ((u : Z2) : ℚ) * ((u⁻¹ : Z2ˣ) : Z2) = 1 := by
    rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one]
  have : ((u⁻¹ : Z2ˣ) : Z2).val = ((2 : ℕ) : ℚ)⁻¹ := by
    rw [hu] at hmul
    rw [Nat.cast_ofNat]
    exact eq_inv_of_mul_eq_one_right (by rwa [show ((2 : Z2) : ℚ) = 2 from rfl] at hmul)
  exact this ▸ ((u⁻¹ : Z2ˣ) : Z2).property

theorem two_mem_jacobson : (2 : Z2) ∈ Ring.jacobson Z2 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact (IsLocalRing.mem_maximalIdeal _).mpr not_isUnit_two

theorem not_isNilpotent_two : ¬ IsNilpotent (2 : Z2) := fun h =>
  two_ne_zero' h.eq_zero

theorem not_P_6_Z2 : ¬ P_6 Z2 := fun h => by
  have := two_mem_jacobson
  rw [show Ring.jacobson Z2 = ⊥ from h, Ideal.mem_bot] at this
  exact two_ne_zero' this

theorem not_P_22_Z2 : ¬ P_22 Z2 := fun h => not_isNilpotent_two (h _ two_mem_jacobson)

theorem not_P_21_Z2 : ¬ P_21 Z2 := by
  rintro ⟨n, hn⟩
  have : (2 : Z2) ^ n ∈ Ring.jacobson Z2 ^ n := Ideal.pow_mem_pow two_mem_jacobson n
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  exact not_isNilpotent_two ⟨n, this⟩

theorem not_P_49_Z2 : ¬ P_49 Z2 := fun h => not_P_22_Z2 h.2

theorem not_P_97_Z2 : ¬ P_97.left Z2 := by
  intro h
  obtain ⟨n, hn⟩ := h (fun _ => 2) (fun _ => two_mem_jacobson)
  rw [List.prod_ofFn, Fin.prod_const] at hn
  exact not_isNilpotent_two ⟨_, hn⟩

theorem not_P_74_Z2 : ¬ P_74.left Z2 := fun h =>
  not_isUnit_two ((T_168 ⟨(inferInstance : IsMulCommutative Z2), Or.inl h⟩ :
    IsDivisionRing Z2).forall_isUnit _ two_ne_zero')

theorem socle_Z2 : Ring.socle Z2 = ⊥ := socle_eq_bot_of_not_isUnit two_ne_zero' not_isUnit_two

theorem not_P_100_Z2 : ¬ P_100.left Z2 := not_P_100_of_socle_eq_bot socle_Z2

theorem not_P_101_Z2 : ¬ P_101.left Z2 := not_P_101_of_socle_eq_bot socle_Z2

/-! ### A centre that is not semi-Noetherian -/

/-- The fraction field of `R_100180.D[Y]`. -/
noncomputable abbrev KK := FractionRing (Polynomial R_100180.D)

theorem primeCompl_le : R_100180.P.primeCompl ≤ nonZeroDivisors (Polynomial R_100180.D) :=
  R_100180.P.primeCompl_le_nonZeroDivisors

/-- `R_100180.T = D[Y]_P` (a local domain with `𝔪 = 𝔪² ≠ 0`) realised as a subring of the
fraction field of `D[Y]`. -/
noncomputable abbrev TT : Subring KK :=
  (Localization.subalgebra KK R_100180.P.primeCompl primeCompl_le).toSubring

noncomputable def equivTT : R_100180.T ≃+* TT :=
  (IsLocalization.algEquiv R_100180.P.primeCompl R_100180.T
    (Localization.subalgebra KK R_100180.P.primeCompl primeCompl_le)).toRingEquiv

theorem not_P_176_TT : ¬ P_176.left TT := fun h =>
  R_100180.not_P_176_T (P_176.well_defined (equivTT).symm h)

end KaplanskyCenter

end DartLean
