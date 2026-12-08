module

public import DartLean.Slop.Excellence.JapaneseCoherence.Integral
public import DartLean.Slop.Excellence.JapaneseCoherence.Coefficient
public import DartLean.Slop.CommutativeAlgebra.BoundedLinearImage
public import TauCeti.RingTheory.Coherent.Basic
public import DartLean.Slop.TauCetiBridge.Excellence
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

@[expose] public section

/-! # Coherence of normal universally Japanese domains -/

namespace DartLean.JapaneseCoherence

open MvPolynomial
open scoped BigOperators Polynomial
open TauCeti.Ring

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable section

variable (a : ι → R) {p : ι}

private theorem finite_in_polynomial_ring {B A F : Type*} [CommRing B] [CommRing A]
    [CommRing F] [Algebra B A] [Algebra B F] [Algebra A F] [IsScalarTower B A F]
    [IsIntegrallyClosedIn A F] (hF : Module.Finite B (integralClosure B F)) :
    Module.Finite B (integralClosure B A) := by
  have : IsIntegralClosure (integralClosure B A) B F :=
    IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn B (integralClosure B A) A F
  let e := IsIntegralClosure.equiv B (integralClosure B F) F (integralClosure B A)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

private theorem finite_normalization [IsUniversallyJapanese R] (hp : a p ≠ 0) :
    Module.Finite (chartRing a p) (integralClosure (chartRing a p) (Chart R p)) := by
  let B := chartRing a p
  let A := Chart R p
  let F := ChartField R p
  have : IsFractionRing B F := chart_fraction a hp
  have hJP : P138.IsJapanese B := (P139.isJapanese_iff B).mpr
    (IsUniversallyJapanese.isJapanese R B)
  let e : FractionRing B ≃ₐ[B] F := IsLocalization.algEquiv (nonZeroDivisors B)
    (FractionRing B) F
  let : Algebra (FractionRing B) F := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower B (FractionRing B) F :=
    IsScalarTower.of_algebraMap_eq fun b => (e.commutes b).symm
  have : Module.Finite (FractionRing B) F :=
    Module.Finite.of_surjective (Algebra.linearMap (FractionRing B) F) e.surjective
  have : Module.Finite B (integralClosure B F) := hJP F inferInstance
  exact finite_in_polynomial_ring (A := A) (F := F) this

private theorem specialize_lifts (hp : a p ≠ 0) (V : ValuationSubring (K R))
    (hR : ∀ r : R, algebraMap R (K R) r ∈ V) (j i : ι)
    (hj : ∀ l, algebraMap R (K R) (a l) / algebraMap R (K R) (a j) ∈ V)
    (keep : Bool) {z : Chart R p} (hz : z ∈ chartRing a p) :
    specialize a p j i (algebraMap R (K R) (a j)) keep z ∈ Polynomial.lifts V.subtype := by
  classical
  let b := algebraMap R (K R) ∘ a
  let f := specialize a p j i (b j) keep
  have hp' : b p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R (K R))).mpr hp
  have x_mem {c : K R} (hc : c ∈ V) (n : ℕ) :
      Polynomial.C c * (Polynomial.X : (K R)[X]) ^ n ∈ Polynomial.lifts V.subtype := by
    refine (Polynomial.mem_lifts _).mpr ⟨Polynomial.C (⟨c, hc⟩ : V) * Polynomial.X ^ n, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    rfl
  change f z ∈ Polynomial.lifts V.subtype
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨r, rfl⟩ := hz
    rcases r with _ | r
    · change f (h p) ∈ Polynomial.lifts V.subtype
      rw [specialize_h]
      have hb : b j ∈ V := hR (a j)
      simpa only [pow_one] using x_mem hb 1
    rcases r with l | ⟨l, k⟩
    · change f (parameter a p l) ∈ Polynomial.lifts V.subtype
      rw [show f (parameter a p l) = _ from specialize_parameter a hp j i keep l]
      split
      · simpa only [Polynomial.C_1, one_mul] using x_mem V.one_mem 2
      · exact (Polynomial.lifts V.subtype).zero_mem
    · change f (form p (pair b l k)) ∈ Polynomial.lifts V.subtype
      rw [specialize_form, show complete b p (fun m => pair b l k m) = pair b l k from
        complete_eq b hp' _ (row_pair b l k)]
      split
      · apply x_mem
        rw [pair, sub_div]
        exact V.toSubring.sub_mem
          (by split <;> first | exact hj l | simp)
          (by split <;> first | exact hj k | simp)
      · exact (Polynomial.lifts V.subtype).zero_mem
  | algebraMap r =>
    change f (C (algebraMap R (K R) r)) ∈ Polynomial.lifts V.subtype
    simpa [f, specialize] using x_mem (hR r) 0
  | add x y _ _ hx hy => rw [map_add]; exact (Polynomial.lifts _).add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact (Polynomial.lifts _).mul_mem hx hy

private theorem specialize_coeff_mem (hp : a p ≠ 0) (V : ValuationSubring (K R))
    (hR : ∀ r : R, algebraMap R (K R) r ∈ V) (j i : ι)
    (hj : ∀ l, algebraMap R (K R) (a l) / algebraMap R (K R) (a j) ∈ V)
    (keep : Bool) {z : Chart R p} (hz : IsIntegral (chartRing a p) z) :
    (specialize a p j i (algebraMap R (K R) (a j)) keep z).coeff 3 ∈ V := by
  let A := Chart R p
  let B := chartRing a p
  let f : A →+* (K R)[X] := specialize a p j i (algebraMap R (K R) (a j)) keep
  let g : V[X] →+* (K R)[X] := Polynomial.mapRingHom V.subtype
  have hg : Function.Injective g := Polynomial.map_injective _ Subtype.val_injective
  let e : V[X] ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => hg (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  let l : B →+* g.range := ((f.comp (chartRing a p).val.toRingHom).codRestrict g.range)
    fun w => (Polynomial.mem_lifts _).mp (specialize_lifts a hp V hR j i hj keep w.property)
  let q : B →+* V[X] := e.symm.toRingHom.comp l
  let : Algebra V[X] (K R)[X] := Polynomial.algebra V (K R)
  have heq : (algebraMap V[X] (K R)[X]).comp q = f.comp (algebraMap B A) := by
    apply RingHom.ext
    intro w
    change g (e.symm (l w)) = f w.val
    exact congrArg Subtype.val (e.apply_symm_apply (l w))
  have hi : IsIntegral V[X] (f z) := hz.map_of_comp_eq q f heq
  have hc : IsIntegral V ((f z).coeff 3) := hi.coeff 3
  obtain ⟨v, hv⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hc
  change (v : K R) = _ at hv
  exact hv ▸ v.property

private theorem probe_of_integral [IsIntegrallyClosed R] (hp : a p ≠ 0) (i : ι)
    {z : Chart R p} (hz : IsIntegral (chartRing a p) z) :
    ∃ r : R, algebraMap R (K R) r = probe a p p i 1 z := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply integral_of_forall_valuation
  intro V hV
  obtain ⟨j, hnj, hj⟩ := exists_pivot V a hp
  rw [← probe_independent a j i _ hnj]
  exact V.toSubring.sub_mem (specialize_coeff_mem a hp V hV j i hj true hz)
    (specialize_coeff_mem a hp V hV j i hj false hz)

private def probeLinear (p : ι) : Chart R p →ₗ[R] (ι → K R) where
  toFun z i := probe a p p i 1 z
  map_add' x y := funext fun _ => probe_add a p _ 1 x y
  map_smul' r z := by
    funext i
    have hs : r • z = C (algebraMap R (K R) r) * z := Algebra.smul_def r z
    simp only [hs, Pi.smul_apply, Algebra.smul_def]
    exact probe_c_mul a p i 1 (algebraMap R (K R) r) z

private theorem probe_bounded (g : Unit ⊕ ι ⊕ (ι × ι)) (z : Chart R p) :
    probeLinear a p (generator a p g ^ 4 * z) = 0 := by
  funext i
  have hpow (keep : Bool) :
      (Polynomial.X : (K R)[X]) ∣ specialize a p p i 1 keep (generator a p g) := by
    rcases g with _ | g
    · change _ ∣ specialize a p p i 1 keep (h p)
      rw [specialize_h]
      simp
    rcases g with j | ⟨j,l⟩
    · change _ ∣ specialize a p p i 1 keep (parameter a p j)
      apply Polynomial.X_dvd_iff.mpr
      have hpar (k : {k // k ≠ p}) :
          (specialize a p p i 1 keep (X (some (.inl k)))).coeff 0 = 0 := by
        simp [specialize, probeScalar, probeWeight, k.property]
      have hcoeff (r : K R) :
          specialize a p p i 1 keep (C r) = Polynomial.C r := eval₂Hom_C _ _ _
      simp only [parameter]
      split
      · simp only [map_mul, map_sub, map_pow, map_sum, specialize_h, Polynomial.C_1,
          one_mul, hcoeff, Polynomial.mul_coeff_zero, Polynomial.coeff_sub]
        simp [hpar]
      · exact hpar _
    · change _ ∣ specialize a p p i 1 keep (form p (pair (algebraMap R (K R) ∘ a) j l))
      rw [specialize_form]
      split
      · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
      · exact dvd_zero _
  have hv (keep : Bool) :
      (specialize a p p i 1 keep (generator a p g ^ 4 * z)).coeff 3 = 0 := by
    have hdiv : (Polynomial.X : (K R)[X]) ^ 4 ∣
        specialize a p p i 1 keep (generator a p g ^ 4 * z) := by
      rw [map_mul, map_pow]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hpow keep) 4) _
    exact Polynomial.X_pow_dvd_iff.mp hdiv 3 (by decide)
  change (specialize a p p i 1 true _).coeff 3 -
    (specialize a p p i 1 false _).coeff 3 = 0
  rw [hv true, hv false, sub_self]

omit [DecidableEq ι] in
/-- Every row map to a normal universally Japanese domain has a finitely generated kernel. -/
theorem fg_ker_of_row [IsIntegrallyClosed R] [IsUniversallyJapanese R]
    (f : (ι → R) →ₗ[R] R) (hf : ∀ x, f x = ∑ i, a i * x i) :
    (LinearMap.ker f).FG := by
  classical
  by_cases ha : ∃ p, a p ≠ 0
  · obtain ⟨p, hp⟩ := ha
    let B := chartRing a p
    let C₀ := integralClosure B (Chart R p)
    have : Module.Finite B C₀ := finite_normalization a hp
    have hc : C₀.toSubmodule.FG := Module.Finite.iff_fg.mp ‹_›
    let L := probeLinear a p
    have hfg : ((C₀.toSubmodule.restrictScalars R).map L).FG :=
      fg_map_of_bounded (generator a p) C₀.toSubmodule hc L 4 (probe_bounded a)
    let e : (ι → R) →ₗ[R] (ι → K R) :=
      { toFun := fun x i => algebraMap R (K R) (x i)
        map_add' := fun x y => funext fun i => map_add _ (x i) (y i)
        map_smul' := fun r x => by
          funext i
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul] }
    have hinj : Function.Injective e := fun x y h =>
      funext fun i => IsFractionRing.injective R (K R) (congrFun h i)
    apply Submodule.fg_of_fg_map_injective e hinj
    rw [show (LinearMap.ker f).map e = (C₀.toSubmodule.restrictScalars R).map L from ?_]
    · exact hfg
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ∑ i, a i * x i = 0 := (hf x).symm.trans hx
      let z := h p * form p (algebraMap R (K R) ∘ x)
      refine ⟨z, integral_relation a hp x hx', ?_⟩
      have hh : ∑ i, algebraMap R (K R) (a i) * algebraMap R (K R) (x i) = 0 := by
        simpa only [map_sum, map_mul, map_zero] using congrArg (algebraMap R (K R)) hx'
      funext i
      change probe a p p i 1 z = algebraMap R (K R) (x i)
      rw [probe_h_form a p i 1 one_ne_zero]
      exact congrFun (complete_eq (algebraMap R (K R) ∘ a)
        ((map_ne_zero_iff _ (IsFractionRing.injective R (K R))).mpr hp)
        (algebraMap R (K R) ∘ x) hh) i
    · rintro ⟨z, hz, rfl⟩
      choose x hx using fun i => probe_of_integral a hp i hz
      refine ⟨x, ?_, funext hx⟩
      apply LinearMap.mem_ker.mpr
      rw [hf]
      apply IsFractionRing.injective R (K R)
      simp only [map_sum, map_mul, hx, map_zero, probe_row a hp]
  · push Not at ha
    have hf' : f = 0 := by ext x; simp [hf, ha]
    rw [hf', LinearMap.ker_zero]
    exact Module.Finite.fg_top

/-- A normal universally Japanese domain is coherent. -/
theorem isCoherentRing {R : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsUniversallyJapanese R] : TauCeti.IsCoherentRing R := by
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun n f => ?_⟩
  let a (i : Fin n) : R := f (Pi.single i 1)
  have heq (x : Fin n → R) : f x = ∑ i, a i * x i := by
    classical
    have hs : ∑ i, x i • Pi.single i (1 : R) = x := by
      funext i
      simp [Pi.single_apply]
    conv_lhs => rw [← hs, map_sum]
    simp only [map_smul, smul_eq_mul, a, mul_comm]
  exact fg_ker_of_row a f heq

end
end DartLean.JapaneseCoherence
