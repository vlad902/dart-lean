module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Completion.AdicCompletionStable
public import DartLean.Slop.Completion.AdicCompletion
public import DartLean.Slop.Framework.QuotientCorrespondence
public import Mathlib.Tactic.LinearCombination
public import Mathlib.GroupTheory.GroupAction.Ring

@[expose] public section

/-! # Generic `MP_13` (adic completion) engines

For a commutative ring `R` and an ideal `I`, write `R̂ = AdicCompletion I R` and
`π = AdicCompletion.evalOneₐ I : R̂ ↠ R ⧸ I`.  No finiteness of `I` is assumed anywhere.

**Structure of `R̂` along `π`** (namespace `AdicCompletionEngines`):
* `ker_le_jacobson` — `ker π ≤ J(R̂)`; hence units lift (`isUnit_of_isUnit_evalOneₐ`),
  `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸ J(R ⧸ I)` (`quotJacobsonEquiv`) and `R̂` is local when `R ⧸ I` is
  (`isLocalRing`).
* `exists_isIdempotentElem_evalOneₐ_eq` / `eq_of_isIdempotentElem_of_evalOneₐ_eq` — idempotents
  lift uniquely along `π`, so `Idem(R̂) ≃ Idem(R ⧸ I)`.

**Positive engines**: `MP_13_of_isField` (a property forcing a field, hence commutativity).
`MP_13` itself is stated for noncommutative rings via `NCAdicCompletion`; the general positive
engines (stabilizing filtrations, the radical, idempotent lifting) are in
`DartLean/Slop/NCAdicCompletion/Engines.lean`. The commutative structure results here reach
`MP_13` through `NCAdicCompletion.equivAdicCompletion`.

**Refutation engines** use only the commutative case: a commutative counterexample refutes
`MP_13`, since `NCAdicCompletion I R` is (definitionally) `AdicCompletion I R` for commutative
`R`.

* idempotent kernel: `not_MP_13_of_idempotent_ideal`, `not_MP_13_of_surjective_ker_mul_self`,
  `not_MP_13_of_surjective_ker_localUnits`, `not_MP_13_of_adicCompletion_equiv` — the completion
  *is* a quotient;
* nontrivial idempotent: `not_MP_13_of_idem_mod` (an idempotent of `R ⧸ I` other than `0`, `1`
  lifts to `R̂`), specialised to comaximal products `not_MP_13_of_comaximal` (`ℤ` at `(6)` is
  `ℤ₂ × ℤ₃`), `not_MP_13_of_isCoprime(_self)` and `not_MP_13_of_polynomial` (`K[X]` at
  `(X² + X)`);
* non-nilpotent radical element: `AdicCompletionEngines.not_MP_13_of_jacobson_witness`.

Ring-specific witnesses (`ℤ`, `ℤ_{(2),(3)}`) live in `IntAdicWitness.lean`. -/

universe u

namespace DartLean

/-! ## The completion along `evalOneₐ` -/

namespace AdicCompletionEngines

open AdicCompletion

section Radical

variable {R : Type u} [CommRing R]

/-- `MP_4` phrased for an `Ideal` of a commutative ring. -/
theorem left_quotient_of_MP_4 {P : RingProperty} (h4 : MP_4.{u} P) {A : Type u} [CommRing A]
    (J : Ideal A) (hJ : J ≠ ⊤) (hA : P.left A) : P.left (A ⧸ J) := by
  have hT : J.toTwoSided ≠ ⊤ := fun h => hJ (by
    rw [← Ideal.asIdeal_toTwoSided J, h]
    ext; simp)
  exact P.well_defined ((TwoSidedIdeal.ringConQuotientRingEquiv _).trans
    (Ideal.quotEquivOfEq (Ideal.asIdeal_toTwoSided J))) (h4 J.toTwoSided hT hA)

/-- `evalOneₐ` in terms of level `1`. -/
theorem evalOneₐ_eq_mk (I : Ideal R) (x : AdicCompletion I R) (r : R)
    (h : x.val 1 = Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal R) r) :
    AdicCompletion.evalOneₐ I x = Ideal.Quotient.mk I r := by
  rw [← AdicCompletion.factorₐ_evalₐ_one]
  have hle : (I ^ 1 • ⊤ : Ideal R) ≤ I ^ 1 := by simp
  have : AdicCompletion.evalₐ I 1 x = Ideal.Quotient.mk (I ^ 1) r := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x hle]
    change Ideal.Quotient.factor hle (x.val 1) = _
    rw [h]; rfl
  rw [this]; rfl

/-- An element of `ker evalOneₐ` is nilpotent at every level. -/
theorem isNilpotent_val_of_evalOneₐ_eq_zero {I : Ideal R} {x : AdicCompletion I R}
    (hx : AdicCompletion.evalOneₐ I x = 0) (n : ℕ) : IsNilpotent (x.val n) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ?_⟩
    rw [← hr, pow_one, Ideal.Quotient.eq_zero_iff_mem]
    simp
  have h1 : x.val 1 = Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal R) r := by
    rw [← x.property hn, ← hr]; rfl
  have hrI : r ∈ I := by
    rw [evalOneₐ_eq_mk I x r h1, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hx
  refine ⟨n, ?_⟩
  rw [← hr, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  simpa using Ideal.pow_mem_pow hrI n

/-- A levelwise unit of `AdicCompletion I R` is a unit: the levelwise inverses are compatible
by uniqueness of inverses. -/
theorem isUnit_of_forall_isUnit_val {I : Ideal R} {w : AdicCompletion I R}
    (hw : ∀ n, IsUnit (w.val n)) : IsUnit w := by
  let v : AdicCompletion I R := ⟨fun n => ↑(hw n).unit⁻¹, fun {m n} hmn => by
    have hu : Units.map (transitionMapₐ I hmn).toRingHom.toMonoidHom (hw n).unit =
        (hw m).unit := Units.ext (w.property hmn)
    have := congrArg (fun u => ((u⁻¹ : Units _) : R ⧸ (I ^ m • ⊤ : Ideal R))) hu
    exact this⟩
  refine isUnit_iff_exists_inv.mpr ⟨v, AdicCompletion.ext fun n => ?_⟩
  change w.val n * ↑(hw n).unit⁻¹ = 1
  exact (hw n).mul_val_inv

/-- Units lift along a surjection of commutative rings whose kernel lies in the radical. -/
theorem isUnit_of_isUnit_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson A) {u : A}
    (hu : IsUnit (f u)) : IsUnit u := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨v, rfl⟩ := hf b
  have hmem : u * v - 1 ∈ Ring.jacobson A := hker (by
    rw [RingHom.mem_ker, map_sub, map_mul, hb, map_one, sub_self])
  rw [Ring.mem_jacobson_iff] at hmem
  have := hmem 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

/-- **`ker evalOneₐ ≤ J(R̂)`**, with no finiteness hypothesis on `I`. -/
theorem ker_le_jacobson (I : Ideal R) :
    RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom ≤ Ring.jacobson (AdicCompletion I R) := by
  intro x hx
  rw [Ring.mem_jacobson_iff]
  intro y
  have hxy : AdicCompletion.evalOneₐ I (x * y) = 0 := by
    rw [map_mul]
    have : AdicCompletion.evalOneₐ I x = 0 := hx
    rw [this, zero_mul]
  refine isUnit_of_forall_isUnit_val fun n => ?_
  change IsUnit ((x * y).val n + 1)
  exact (isNilpotent_val_of_evalOneₐ_eq_zero hxy n).isUnit_add_one

/-- If `f : A ↠ B` has kernel inside `J(A)`, then `J(A) = f⁻¹ J(B)`. -/
theorem comap_jacobson_of_surjective {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson A) :
    Ideal.comap f (Ring.jacobson B) = Ring.jacobson A := by
  have : RingHomSurjective f := ⟨hf⟩
  refine le_antisymm (fun x hx => ?_) (Ring.le_comap_jacobson f)
  rw [Ring.mem_jacobson_iff]
  intro y
  refine isUnit_of_isUnit_map f hf hker ?_
  have hx' : f x ∈ Ring.jacobson B := hx
  rw [Ring.mem_jacobson_iff] at hx'
  simpa using hx' (f y)

/-- If `f : A ↠ B` has kernel inside `J(A)`, then `A ⧸ J(A) ≃+* B ⧸ J(B)`. -/
noncomputable def quotJacobsonEquivOfSurjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson A) :
    A ⧸ Ring.jacobson A ≃+* B ⧸ Ring.jacobson B := by
  have hcomap : RingHom.ker ((Ideal.Quotient.mk (Ring.jacobson B)).comp f) =
      Ring.jacobson A := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact comap_jacobson_of_surjective f hf hker
  exact (Ideal.quotEquivOfEq hcomap.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp hf))

/-- **`R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸ J(R ⧸ I)`.** -/
noncomputable def quotJacobsonEquiv (I : Ideal R) :
    AdicCompletion I R ⧸ Ring.jacobson (AdicCompletion I R) ≃+*
      (R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) :=
  quotJacobsonEquivOfSurjective _ (AdicCompletion.evalOneₐ_surjective I) (ker_le_jacobson I)

/-- Units lift along `evalOneₐ`. -/
theorem isUnit_of_isUnit_evalOneₐ {I : Ideal R} {w : AdicCompletion I R}
    (hw : IsUnit (AdicCompletion.evalOneₐ I w)) : IsUnit w :=
  isUnit_of_isUnit_map (AdicCompletion.evalOneₐ I).toRingHom
    (AdicCompletion.evalOneₐ_surjective I) (ker_le_jacobson I) hw

/-- **`R̂` is local as soon as `R ⧸ I` is.** -/
theorem isLocalRing (I : Ideal R) [IsLocalRing (R ⧸ I)] : IsLocalRing (AdicCompletion I R) := by
  have : Nontrivial (AdicCompletion I R) :=
    (AdicCompletion.evalOneₐ_surjective I).nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (AdicCompletion.evalOneₐ I a) with h | h
  · exact Or.inl (isUnit_of_isUnit_evalOneₐ h)
  · refine Or.inr (isUnit_of_isUnit_evalOneₐ ?_)
    rwa [map_sub, map_one]

/-- `quotJacobsonEquivOfSurjective` on representatives. -/
theorem quotJacobsonEquivOfSurjective_mk {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson A) (a : A) :
    quotJacobsonEquivOfSurjective f hf hker (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (f a) := rfl

theorem mem_smul_top_iff {A : Type u} [CommRing A] (J : Ideal A) (x : A) :
    x ∈ (J • ⊤ : Ideal A) ↔ x ∈ J := by simp

end Radical

/-! ### Idempotents lift uniquely along `evalOneₐ` -/

section IdempotentLift

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The projection from level `n ≥ 1` of the completion tower to `R ⧸ I`. -/
noncomputable abbrev sigma {n : ℕ} (hn : 1 ≤ n) : R ⧸ (I ^ n • ⊤ : Ideal R) →+* R ⧸ I :=
  Ideal.Quotient.factor (by
    rw [show (I ^ n • ⊤ : Ideal R) = I ^ n by ext; simp]
    exact Ideal.pow_le_self (by omega))

theorem sigma_mk {n : ℕ} (hn : 1 ≤ n) (r : R) :
    sigma I hn (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk I r := rfl

/-- Level `0` of the tower is the zero ring. -/
theorem eq_zero_level_zero (z : R ⧸ (I ^ 0 • ⊤ : Ideal R)) : z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.eq_zero_iff_mem]
  simp

/-- The kernel of `sigma` is nil. -/
theorem isNilpotent_of_sigma_eq_zero {n : ℕ} (hn : 1 ≤ n) (z : R ⧸ (I ^ n • ⊤ : Ideal R))
    (hz : sigma I hn z = 0) : IsNilpotent z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [sigma_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  simpa using Ideal.pow_mem_pow hz n

theorem sigma_transitionMap {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (z : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    sigma I hm (transitionMap I R hmn z) = sigma I (hm.trans hmn) z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- `evalOneₐ` is read off at any level `n ≥ 1`. -/
theorem evalOneₐ_eq_sigma {n : ℕ} (hn : 1 ≤ n) (x : AdicCompletion I R) :
    evalOneₐ I x = sigma I hn (x.val n) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have h1 : x.val 1 = Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal R) r := by
    rw [← x.property hn, ← hr]; rfl
  rw [evalOneₐ_eq_mk I x r h1, ← hr, sigma_mk]

/-- Two idempotents at level `m ≥ 1` with the same image in `R ⧸ I` coincide. -/
theorem eq_of_sigma_eq {m : ℕ} (hm : 1 ≤ m) {a b : R ⧸ (I ^ m • ⊤ : Ideal R)}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (h : sigma I hm a = sigma I hm b) :
    a = b :=
  eq_of_isNilpotent_sub_of_isIdempotentElem ha hb
    (isNilpotent_of_sigma_eq_zero I hm _ (by rw [map_sub, h, sub_self]))

/-- **Idempotents lift from `R ⧸ I` to `AdicCompletion I R`.** -/
theorem exists_isIdempotentElem_evalOneₐ_eq {e : R ⧸ I} (he : IsIdempotentElem e) :
    ∃ x : AdicCompletion I R, IsIdempotentElem x ∧ evalOneₐ I x = e := by
  have hex : ∀ n : ℕ, ∃ f : R ⧸ (I ^ n • ⊤ : Ideal R),
      IsIdempotentElem f ∧ ∀ hn : 1 ≤ n, sigma I hn f = e := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, IsIdempotentElem.zero, fun h => absurd h (by omega)⟩
    · obtain ⟨f, hf, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (sigma I hn)
        (fun z hz => isNilpotent_of_sigma_eq_zero I hn z hz) e
        (Ideal.Quotient.factor_surjective _ e) he
      exact ⟨f, hf, fun _ => hfe⟩
  choose f hf hfe using hex
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n), transitionMap I R hmn (f n) = f m := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [eq_zero_level_zero I (transitionMap I R hmn (f n)), eq_zero_level_zero I (f 0)]
    · refine eq_of_sigma_eq I hm ?_ (hf m) ?_
      · change transitionMap I R hmn (f n) * transitionMap I R hmn (f n) = _
        rw [← transitionMap_map_mul, (hf n).eq]
      · rw [sigma_transitionMap, hfe, hfe]
  let x : AdicCompletion I R := ⟨f, fun hmn => hcompat hmn⟩
  refine ⟨x, ?_, ?_⟩
  · refine AdicCompletion.ext fun n => ?_
    change f n * f n = f n
    exact (hf n).eq
  · rw [evalOneₐ_eq_sigma I le_rfl x]
    exact hfe 1 le_rfl

/-- **Idempotent lifts are unique.** -/
theorem eq_of_isIdempotentElem_of_evalOneₐ_eq {x y : AdicCompletion I R}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (h : evalOneₐ I x = evalOneₐ I y) :
    x = y := by
  refine AdicCompletion.ext fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_zero_level_zero I (x.val 0), eq_zero_level_zero I (y.val 0)]
  · refine eq_of_sigma_eq I hn ?_ ?_ ?_
    · change (x * x).val n = x.val n; rw [hx.eq]
    · change (y * y).val n = y.val n; rw [hy.eq]
    · rw [← evalOneₐ_eq_sigma, ← evalOneₐ_eq_sigma, h]

/-- An idempotent of `R̂` killed by `evalOneₐ` is `0`. -/
theorem eq_zero_of_isIdempotentElem_of_evalOneₐ_eq_zero {x : AdicCompletion I R}
    (hx : IsIdempotentElem x) (h : evalOneₐ I x = 0) : x = 0 :=
  eq_of_isIdempotentElem_of_evalOneₐ_eq I hx IsIdempotentElem.zero (by rw [h, map_zero])

end IdempotentLift

end AdicCompletionEngines

/-! ## Refutation engines: the completion along an idempotent ideal is a quotient -/

section Idempotent

variable {R : Type u} [CommRing R]

/-- An idempotent ideal has a stable `I`-adic filtration: `I ^ n = I ^ 1` for `n ≥ 1`. -/
theorem pow_eq_pow_one_of_mul_self_eq (I : Ideal R) (h : I * I = I) :
    ∀ n, 1 ≤ n → I ^ n = I ^ 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [pow_succ, ih hk, pow_one, h]

/-- **The completion along an idempotent ideal is the quotient.** -/
noncomputable def adicCompletionEquivQuotientOfIdempotent (I : Ideal R) (h : I * I = I) :
    AdicCompletion I R ≃+* R ⧸ I :=
  (adicCompletionEquivQuotientOfPowStable I 1 (pow_eq_pow_one_of_mul_self_eq I h)).trans
    (Ideal.quotEquivOfEq (pow_one I))

/-- **Idempotent-ideal `MP_13` refuter.**  A commutative `R` with `P`, and a proper idempotent
ideal `I` with `¬ P (R ⧸ I)`, refute `MP_13 P`: the `I`-adic completion *is* `R ⧸ I`. -/
theorem not_MP_13_of_idempotent_ideal {P : RingProperty.{u}} (I : Ideal R) (hI : I ≠ ⊤)
    (h : I * I = I) (hR : P.left R) (hQ : ¬ P.left (R ⧸ I)) : ¬ MP_13.{u} P := fun hmp =>
  hQ (P.well_defined (adicCompletionEquivQuotientOfIdempotent I h) (hmp I hI hR))

/-- Surjection form of `not_MP_13_of_idempotent_ideal`: `f : R ↠ A` with idempotent kernel. -/
theorem not_MP_13_of_surjective_ker_mul_self {P : RingProperty.{u}} {A : Type u} [CommRing A]
    [Nontrivial A] (f : R →+* A) (hf : Function.Surjective f)
    (h : RingHom.ker f * RingHom.ker f = RingHom.ker f) (hR : P.left R) (hA : ¬ P.left A) :
    ¬ MP_13.{u} P :=
  not_MP_13_of_idempotent_ideal (RingHom.ker f) (RingHom.ker_ne_top f) h hR
    fun hQ => hA (P.well_defined (RingHom.quotientKerEquivOfSurjective hf) hQ)

end Idempotent

section ULift

/-- An ideal in which every element has a "local unit" is idempotent. -/
theorem Ideal.mul_self_eq_of_forall_exists_mul_eq {R : Type*} [CommRing R] (I : Ideal R)
    (h : ∀ x ∈ I, ∃ e ∈ I, x * e = x) : I * I = I := by
  refine le_antisymm Ideal.mul_le_right fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := h x hx
  rw [← hxe]; exact Ideal.mul_mem_mul hx he

/-- **Surjection form across universes** of `not_MP_13_of_idempotent_ideal`: a surjection
`f : B ↠ A` of commutative rings whose kernel has local units (every `x ∈ ker f` has `x = x e`
with `e ∈ ker f`), with `P (ULift B)` and `¬ P (ULift A)`, refutes `MP_13 P`. -/
theorem not_MP_13_of_surjective_ker_localUnits.{v, w} {P : RingProperty.{max v w}}
    {A B : Type v} [CommRing A] [CommRing B] [Nontrivial A] (f : B →+* A)
    (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, ∃ e ∈ RingHom.ker f, x * e = x)
    (hB : P.left (ULift.{w} B)) (hA : ¬ P.left (ULift.{w} A)) : ¬ MP_13.{max v w} P := by
  let f' : ULift.{w} B →+* ULift.{w} A :=
    (ULift.ringEquiv.symm : A ≃+* ULift.{w} A).toRingHom.comp
      (f.comp (ULift.ringEquiv : ULift.{w} B ≃+* B).toRingHom)
  have hmem : ∀ x : ULift.{w} B, x ∈ RingHom.ker f' ↔ x.down ∈ RingHom.ker f := fun x => by
    simp only [RingHom.mem_ker]
    exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩
  refine not_MP_13_of_surjective_ker_mul_self f' (fun a => ?_)
    (Ideal.mul_self_eq_of_forall_exists_mul_eq _ fun x hx => ?_) hB hA
  · obtain ⟨b, hb⟩ := hf a.down
    exact ⟨ULift.up b, ULift.ext hb⟩
  · obtain ⟨e, he, hxe⟩ := hker x.down ((hmem x).mp hx)
    exact ⟨ULift.up e, (hmem _).mpr he, ULift.ext hxe⟩

end ULift

section Congr

/-- **Completion-isomorphism form across universes.**  If some proper `I`-adic completion of a
commutative `R` is isomorphic to `A`, then `P (ULift R)` and `¬ P (ULift A)` refute `MP_13 P`. -/
theorem not_MP_13_of_adicCompletion_equiv.{v, w} {P : RingProperty.{max v w}}
    {R A : Type v} [CommRing R] [CommRing A] (I : Ideal R) (hI : I ≠ ⊤)
    (e : AdicCompletion I R ≃+* A) (hR : P.left (ULift.{w} R)) (hA : ¬ P.left (ULift.{w} A)) :
    ¬ MP_13.{max v w} P := fun hmp => by
  let E : R ≃+* ULift.{w} R := ULift.ringEquiv.symm
  have hI' : I.map (E : R →+* ULift.{w} R) ≠ ⊤ := fun h => hI (by
    have := congrArg (Ideal.map (E.symm : ULift.{w} R →+* R)) h
    rwa [Ideal.map_map, show (E.symm : ULift.{w} R →+* R).comp (E : R →+* ULift.{w} R) =
      RingHom.id R from RingHom.ext E.symm_apply_apply, Ideal.map_id, Ideal.map_top] at this)
  exact hA (P.well_defined (((adicCompletionCongr E rfl).symm.trans e).trans
    (ULift.ringEquiv.symm : A ≃+* ULift.{w} A)) (hmp _ hI' hR))

end Congr

/-! ## Positive engines: a stabilizing filtration -/

section Stable

variable {R : Type u} [CommRing R]

/-- In a (left) Artinian ring the powers of every two-sided ideal stabilize (at a positive
stage). Stated for noncommutative rings; every ideal of a commutative ring is two-sided. -/
theorem exists_pow_stable_of_isArtinianRing {A : Type*} [Ring A] [IsArtinianRing A]
    (I : Ideal A) [I.IsTwoSided] : ∃ N, 1 ≤ N ∧ ∀ n, N ≤ n → I ^ n = I ^ N := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes
    (⟨(I ^ ·), fun _ _ h ↦ Ideal.pow_le_pow_right h⟩ : ℕ →o (Submodule A A)ᵒᵈ)
  refine ⟨N + 1, Nat.le_add_left 1 N, fun n hn => ?_⟩
  have h1 : I ^ n = I ^ N := (hN n (by omega)).symm
  have h2 : I ^ (N + 1) = I ^ N := (hN (N + 1) (by omega)).symm
  rw [h1, h2]

/-- Adic completeness passes from `I` to its positive powers (the `Iᵏ`-adic and `I`-adic
topologies coincide). -/
theorem isAdicComplete_pow {I : Ideal R} [h : IsAdicComplete I R] {k : ℕ} (hk : 1 ≤ k) :
    IsAdicComplete (I ^ k) R := by
  have hsm : ∀ J : Ideal R, (J • ⊤ : Submodule R R) = J := fun J => by ext z; simp
  have H : IsHausdorff (I ^ k) R := ⟨fun x hx => IsHausdorff.haus h.toIsHausdorff x fun n => by
    have := hx n
    rw [SModEq.zero, hsm] at this ⊢
    rw [← pow_mul] at this
    exact Ideal.pow_le_pow_right (by nlinarith) this⟩
  have P : IsPrecomplete (I ^ k) R := ⟨fun f hf => by
    have hf' : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      have := hf hmn
      rw [SModEq.sub_mem, hsm] at this ⊢
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by nlinarith) this
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h.toIsPrecomplete hf'
    refine ⟨L, fun a => ?_⟩
    have h1 := hf (show a ≤ k * a by nlinarith)
    have h2 := hL (k * a)
    rw [SModEq.sub_mem, hsm] at h1 h2 ⊢
    rw [← pow_mul] at h1 ⊢
    have := Ideal.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at this⟩
  exact {}

end Stable

/-! ### Fields -/

/-- In a field the only proper ideal is `⊥`, and the `⊥`-adic completion is the ring itself. -/
noncomputable def adicCompletionEquivOfIsField {K : Type u} [CommRing K] (hK : IsField K)
    (I : Ideal K) (hI : I ≠ ⊤) : AdicCompletion I K ≃+* K := by
  have hbot : I = ⊥ := by
    let := hK.toField
    rcases Ideal.eq_bot_or_top I with h | h
    · exact h
    · exact absurd h hI
  exact (adicCompletionEquivQuotientOfPowStable I 1 (fun n hn => by
      rw [hbot, pow_one, Ideal.bot_pow (by omega)])).trans
    ((Ideal.quotEquivOfEq (by rw [hbot, pow_one])).trans (RingEquiv.quotientBot K))

/-- **`MP_13` for any property that forces a field.** -/
theorem MP_13_of_isField (P : RingProperty)
    (hP : ∀ {K : Type u} [Ring K], P.left K → IsField K) : MP_13.{u} P := by
  intro R _ I _ hI hR
  have : IsMulCommutative R := ⟨⟨(hP hR).mul_comm⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P.well_defined ((NCAdicCompletion.equivAdicCompletion I).trans
    (adicCompletionEquivOfIsField (hP hR) I hI)).symm hR

namespace AdicCompletionEngines

variable {R : Type u} [CommRing R]

/-! ### Idempotent ideals in von Neumann regular rings -/

/-- In a von Neumann regular commutative ring every ideal is idempotent. -/
theorem mul_self_eq_of_vnr (h : ∀ x : R, ∃ y, x = x * y * x) (I : Ideal R) : I * I = I := by
  refine le_antisymm Ideal.mul_le_left fun x hx => ?_
  obtain ⟨y, hy⟩ := h x
  rw [hy, mul_assoc]
  exact Ideal.mul_mem_mul hx (I.mul_mem_left y hx)

/-! ### Engine 2: a non-nilpotent element of the radical -/

/-- **Refuting `MP_13` by a non-nilpotent radical element.**  If `x ∈ I` and `xᵏ ∉ Iᵏ⁺¹` for all
`k`, the image of `x` lies in `J(R̂)` (`ker_le_jacobson`) and is not nilpotent. -/
theorem not_MP_13_of_jacobson_witness {P : RingProperty} {A : Type u} [CommRing A] (I : Ideal A)
    (hI : I ≠ ⊤) (hA : P.left A) {x : A} (hx : x ∈ I) (hk : ∀ k : ℕ, x ^ k ∉ I ^ (k + 1))
    (hP : ∀ {B : Type u} [CommRing B], P.left B → ∀ b ∈ Ring.jacobson B, IsNilpotent b) :
    ¬ MP_13.{u} P := by
  intro h
  obtain ⟨k, hk'⟩ := hP (h I hI hA) (algebraMap A (AdicCompletion I A) x) (ker_le_jacobson I (by
    change AdicCompletion.evalOneₐ I (algebraMap A _ x) = 0
    rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hx))
  apply hk k
  have := congrArg (AdicCompletion.evalₐ I (k + 1)) hk'
  rw [← map_pow, AlgHom.commutes, map_zero, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

end AdicCompletionEngines

/-! ## Refutation engines: a nontrivial idempotent in the completion -/

section IdempotentMod

variable {R : Type u} [CommRing R]

/-- **An idempotent of `R ⧸ I` other than `0`, `1` gives one of `R̂`**: lift it along `evalOneₐ`
(`AdicCompletionEngines.exists_isIdempotentElem_evalOneₐ_eq`; no finiteness of `I`). -/
theorem exists_idempotent_adicCompletion_of_mod (I : Ideal R) (e : R) (he : e * e - e ∈ I)
    (h0 : e ∉ I) (h1 : 1 - e ∉ I) :
    ∃ x : AdicCompletion I R, IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1 := by
  have hf : IsIdempotentElem (Ideal.Quotient.mk I e) := by
    rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact he
  obtain ⟨x, hx, hxe⟩ := AdicCompletionEngines.exists_isIdempotentElem_evalOneₐ_eq I hf
  refine ⟨x, hx, fun hx0 => h0 ?_, fun hx1 => h1 ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hxe, hx0, map_zero]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← hxe, hx1, map_one, sub_self]

/-- **`MP_13` refutation by an idempotent modulo `I`.**  If `P` forces every idempotent to be `0`
or `1`, and some commutative `R` with `P` has an ideal `I` modulo which `e` is an idempotent other
than `0`, `1`, then `MP_13 P` fails: the `I`-adic completion inherits a nontrivial idempotent. -/
theorem not_MP_13_of_idem_mod {P : RingProperty.{u}} (hR : P.left R) (I : Ideal R) (e : R)
    (he : e * e - e ∈ I) (h0 : e ∉ I) (h1 : 1 - e ∉ I)
    (hidem : ∀ {S : Type u} [CommRing S], P.left S →
      ∀ x : S, IsIdempotentElem x → x = 0 ∨ x = 1) : ¬ MP_13.{u} P := fun hmp => by
  obtain ⟨x, hx, hx0, hx1⟩ := exists_idempotent_adicCompletion_of_mod I e he h0 h1
  exact (hidem (hmp I (fun h => h0 (h ▸ Submodule.mem_top)) hR) x hx).elim hx0 hx1

/-- **A comaximal product has a nontrivially split completion.**  If `J`, `K` are proper with
`J ⊔ K = ⊤`, write `1 = c + d` with `c ∈ J`, `d ∈ K`; then `d` is an idempotent modulo
`J * K = J ⊓ K` other than `0`, `1`, so the `(J * K)`-adic completion (`≅ Ĵ × K̂`) has one too. -/
theorem exists_idempotent_adicCompletion_mul {J K : Ideal R} (hJ : J ≠ ⊤) (hK : K ≠ ⊤)
    (hJK : J ⊔ K = ⊤) :
    ∃ e : AdicCompletion (J * K) R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (hJK ▸ Submodule.mem_top : (1 : R) ∈ J ⊔ K)
  refine exists_idempotent_adicCompletion_of_mod (J * K) d ?_ ?_ ?_
  · rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hJK)]
    refine ⟨?_, K.sub_mem (K.mul_mem_left d hd) hd⟩
    have : d * d - d = -(d * c) := by linear_combination d * hcd
    rw [this]
    exact J.neg_mem (J.mul_mem_left d hc)
  · intro h
    apply hJ
    rw [Ideal.eq_top_iff_one, ← hcd]
    exact J.add_mem hc (Ideal.mul_le_left h)
  · intro h
    apply hK
    rw [Ideal.eq_top_iff_one, show (1 : R) = (1 - d) + d by ring]
    exact K.add_mem (Ideal.mul_le_right h) hd

/-- **Comaximal `MP_13` refuter.**  If `P` forces every idempotent to be `0` or `1`, and `P` holds
for some commutative `R` with proper comaximal ideals `J`, `K`, then `MP_13 P` fails (at the
proper ideal `J * K`). -/
theorem not_MP_13_of_comaximal {P : RingProperty.{u}} {J K : Ideal R} (hJ : J ≠ ⊤) (hK : K ≠ ⊤)
    (hJK : J ⊔ K = ⊤) (hR : P.left R)
    (hidem : ∀ {S : Type u} [CommRing S], P.left S →
      ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) : ¬ MP_13.{u} P := fun hmp => by
  have hJK' : J * K ≠ ⊤ := fun h => hJ (eq_top_iff.mpr (h ▸ Ideal.mul_le_left))
  obtain ⟨e, he, he0, he1⟩ := exists_idempotent_adicCompletion_mul hJ hK hJK
  rcases hidem (hmp (J * K) hJK' hR) e he with h | h
  · exact he0 h
  · exact he1 h

end IdempotentMod

/-- **`MP_13` refutation engine: completing at a product of two coprime non-units.**  If a
commutative ring `R` has `P`, has coprime non-units `a`, `b`, and `P` forbids nontrivial
idempotents, then `MP_13 P` fails: complete at `(a * b)` (`not_MP_13_of_comaximal`).  E.g.
`ℚ[X]` at `(X(X - 1))`, `ℤ` at `(6)`. -/
theorem not_MP_13_of_isCoprime_self {P : RingProperty.{u}} {R : Type u} [CommRing R]
    (hP : P.left R) {a b : R} (hab : IsCoprime a b) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (hnot : ∀ (S : Type u) [CommRing S] (x : S), IsIdempotentElem x → x ≠ 0 → x ≠ 1 →
      ¬ P.left S) : ¬ MP_13.{u} P :=
  not_MP_13_of_comaximal (J := Ideal.span {a}) (K := Ideal.span {b})
    (fun h => ha (Ideal.span_singleton_eq_top.mp h)) (fun h => hb (Ideal.span_singleton_eq_top.mp h))
    (Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hab)) hP
    fun {S} _ hS x hx => by
      by_contra hne
      exact hnot S x hx (fun h => hne (Or.inl h)) (fun h => hne (Or.inr h)) hS

/-- `not_MP_13_of_isCoprime_self` for a witness living in a smaller universe, lifted by `ULift`. -/
theorem not_MP_13_of_isCoprime.{v, w} {P : RingProperty.{max v w}} {R : Type v} [CommRing R]
    (hP : P.left (ULift.{w} R)) {a b : R} (hab : IsCoprime a b) (ha : ¬ IsUnit a)
    (hb : ¬ IsUnit b)
    (hnot : ∀ (S : Type (max v w)) [CommRing S] (x : S), IsIdempotentElem x → x ≠ 0 → x ≠ 1 →
      ¬ P.left S) : ¬ MP_13.{max v w} P := by
  let φ : R ≃+* ULift.{w} R := ULift.ringEquiv.symm
  refine not_MP_13_of_isCoprime_self hP (hab.map (φ : R →+* ULift.{w} R)) (fun h => ha ?_)
    (fun h => hb ?_) hnot
  · simpa using h.map (φ.symm : ULift.{w} R →+* R)
  · simpa using h.map (φ.symm : ULift.{w} R →+* R)

section Polynomial

open Polynomial

/-- **The comaximal refuter over `K[X]`** (`K` a field), with `J = (X)`, `K = (X + 1)`: if `K[X]`
has `P` and `P` forces trivial idempotents, `MP_13 P` fails — the `(X² + X)`-adic completion of
`K[X]` is `K⟦X⟧ × K⟦X⟧`. -/
theorem not_MP_13_of_polynomial {P : RingProperty.{u}} (k : Type u) [Field k] (hR : P.left k[X])
    (hidem : ∀ {S : Type u} [CommRing S], P.left S →
      ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) : ¬ MP_13.{u} P := by
  refine not_MP_13_of_comaximal (J := Ideal.span {(X : k[X])}) (K := Ideal.span {X + C 1})
    ?_ ?_ ?_ hR hidem
  · exact fun h => not_isUnit_X (Ideal.span_singleton_eq_top.mp h)
  · exact fun h => not_isUnit_X_add_C (1 : k) (Ideal.span_singleton_eq_top.mp h)
  · refine (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr
      ⟨-X, Submodule.neg_mem _ (Ideal.mem_span_singleton_self _), X + C 1,
        Ideal.mem_span_singleton_self _, by simp⟩)

end Polynomial

/-! ## Idempotent obstructions -/

/-- In a ring without zero divisors an idempotent is `0` or `1`. -/
theorem eq_zero_or_one_of_isIdempotentElem_of_noZeroDivisors {S : Type*} [Ring S]
    [NoZeroDivisors S] {x : S} (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  have : x * (x - 1) = 0 := by rw [mul_sub, hx.eq, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- A nilpotent idempotent is zero. -/
theorem eq_zero_of_idem_of_nilpotent {S : Type*} [CommRing S] {e : S} (he : IsIdempotentElem e)
    (hn : IsNilpotent e) : e = 0 := by
  obtain ⟨n, hn⟩ := hn
  have hpow : ∀ k, e ^ (k + 1) = e := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, he.eq]
  cases n with
  | zero => rw [← mul_one e, ← pow_zero e, hn, mul_zero]
  | succ n => rw [← hpow n, hn]

/-- A ring with a prime ideal contained in every prime (a unique minimal prime) has no
nontrivial idempotents: `e(1 - e) = 0` puts `e` or `1 - e` in that prime, hence in every prime,
hence it is nilpotent, hence zero. -/
theorem eq_zero_or_one_of_prime_le_all {S : Type*} [CommRing S] {P : Ideal S} (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal S, Q.IsPrime → P ≤ Q) {e : S} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases hP.mem_or_mem (h0 ▸ P.zero_mem) with h | h
  · exact Or.inl (eq_zero_of_idem_of_nilpotent he
      (nilpotent_iff_mem_prime.mpr fun J hJ => hmin J hJ h))
  · exact Or.inr (sub_eq_zero.mp (eq_zero_of_idem_of_nilpotent he.one_sub
      (nilpotent_iff_mem_prime.mpr fun J hJ => hmin J hJ h))).symm

section IdempotentFacts

variable {S : Type*} [CommRing S]

/-- For an idempotent `e ≠ 0, 1`, the ideals `(e)` and `(1 - e)` meet in `0` — so a ring with a
nontrivial idempotent is not uniform. -/
theorem span_idempotent_inf_span_one_sub {e : S} (he : IsIdempotentElem e) :
    Ideal.span {e} ⊓ Ideal.span {1 - e} = ⊥ := by
  refine le_bot_iff.mp fun x ⟨hx1, hx2⟩ => ?_
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx2
  have h1 : a * e * e = a * e := by rw [mul_assoc, he.eq]
  have h2 : b * (1 - e) * e = 0 := by
    rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  rw [Ideal.mem_bot, ← h1, ← hb, h2]

/-- For an idempotent `e ≠ 0, 1`, the principal ideal `(e)` is not a free module: a basis vector
would be annihilated by `1 - e ≠ 0`. -/
theorem not_free_span_idempotent {e : S} (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ Module.Free S (Ideal.span {e}) := by
  intro hfree
  let b := Module.Free.chooseBasis S (Ideal.span {e})
  by_cases hι : IsEmpty (Module.Free.ChooseBasisIndex S (Ideal.span {e}))
  · have : (⟨e, Ideal.mem_span_singleton_self e⟩ : Ideal.span {e}) = 0 :=
      b.repr.injective (by ext i; exact (hι.false i).elim)
    exact h0 (congrArg Subtype.val this)
  · obtain ⟨i⟩ := not_isEmpty_iff.mp hι
    have hkill : (1 - e) • b i = 0 := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (b i).property
      apply Subtype.ext
      change (1 - e) * (b i : S) = 0
      rw [← ha, mul_comm a, ← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]
    have := congrArg (fun v => b.repr v i) hkill
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact h1 (sub_eq_zero.mp this).symm

end IdempotentFacts

/-- A subdirectly irreducible commutative ring (one with a nonzero two-sided ideal below every
nonzero one) has no nontrivial idempotents. -/
theorem eq_zero_or_one_of_subdirectlyIrreducible {S : Type*} [CommRing S] {I : TwoSidedIdeal S}
    (hI : I ≠ ⊥) (hmin : ∀ J : TwoSidedIdeal S, J ≠ ⊥ → I ≤ J) {e : S}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨he0, he1⟩ := hne
  have hne0 : (Ideal.span {e}).toTwoSided ≠ ⊥ := fun h => he0 <| by
    have : e ∈ (Ideal.span {e}).toTwoSided := by
      simp
    rw [h] at this
    simpa using this
  have hne1 : (Ideal.span {1 - e}).toTwoSided ≠ ⊥ := fun h => he1 <| by
    have : 1 - e ∈ (Ideal.span {1 - e}).toTwoSided := by
      simp
    rw [h] at this
    exact (sub_eq_zero.mp (by simpa using this)).symm
  apply hI
  rw [eq_bot_iff]
  intro x hx
  have h1 : x ∈ Ideal.span {e} := by simpa using hmin _ hne0 hx
  have h2 : x ∈ Ideal.span {1 - e} := by simpa using hmin _ hne1 hx
  have h3 : x ∈ Ideal.span {e} ⊓ Ideal.span {1 - e} := ⟨h1, h2⟩
  rw [span_idempotent_inf_span_one_sub he] at h3
  simpa using h3

end DartLean
