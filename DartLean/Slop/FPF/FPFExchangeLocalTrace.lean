module

public import DartLean.Slop.FPF.FPFExchangeLattice
public import DartLean.Slop.Matrix.SemiperfectBasicCorner
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentsNotNoetherian
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.RingTheorems.T_378
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.RingTheory.Coherent.Basic

@[expose] public section

/-! # Cyclic generation in exchange-ring stalks -/

/-! ## Simultaneous traces and cyclic generation over a basic corner -/

section

namespace DartLean.ExchangeLocalTrace

universe u

variable {T A : Type u} [Ring T] [Ring A]

/-- Every finite list, together with the unit, admits a common family of right
multipliers whose evaluations give a generator trace. -/
def HasTrace (f : T →+* A) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → A),
    ∃ (K : Type) (_ : Fintype K) (g : K → A) (a : K → Option I → T),
      (∀ (i : K) (j : Option I), j.elim 1 x * g i ∈ f.range) ∧
        ∑ i, ∑ j : Option I, f (a i j) * (j.elim 1 x * g i) = 1

/-- The trace property passes to the image of the coefficient ring in a surjective
homomorphic image of the ambient ring. -/
theorem HasTrace.surjective {B : Type u} [Ring B] {f : T →+* A} (h : HasTrace f)
    (p : A →+* B) (hp : Function.Surjective p) :
    HasTrace (p.comp f).range.subtype := by
  intro I _ x
  choose y hy using fun j => hp (x j)
  obtain ⟨K, _, g, a, hg, ha⟩ := h I y
  let c := (p.comp f).rangeRestrict
  have he (j : Option I) : p (j.elim 1 y) = j.elim 1 x := by cases j <;> simp [hy]
  refine ⟨K, inferInstance, p ∘ g, fun i j => c (a i j), ?_, ?_⟩
  · intro i j
    obtain ⟨r, hr⟩ := hg i j
    refine ⟨c r, ?_⟩
    change p (f r) = j.elim 1 x * p (g i)
    rw [hr, map_mul, he]
  · change (∑ i, ∑ j : Option I, p (f (a i j)) * (j.elim 1 x * p (g i))) = 1
    have hh := congrArg p ha
    simpa only [map_sum, map_mul, map_one, he] using hh

/-- In a basic semiperfect coefficient ring, the trace can be assembled into one
evaluation which is a unit. This produces a common right denominator and a
generator for the submodule spanned by the finite list and the unit. -/
theorem exists_generator_of_basic {f : T →+* A}
    (hf : Function.Injective f) (htrace : HasTrace f) [IsDedekindFiniteMonoid A]
    {l : ℕ} {D : Fin l → Type u} [∀ i, DivisionRing (D i)]
    (φ : (T ⧸ Ring.jacobson T) ≃+* ∀ i, D i) (I : Type) [Fintype I] (x : I → A) :
    ∃ v m : A, IsUnit v ∧ IsUnit m ∧ m ∈ f.range ∧
      (∃ a : Option I → T, v = ∑ i, f (a i) * i.elim 1 x) ∧
      (∀ j : Option I, ∃ t : T, f t * v = j.elim 1 x) ∧
      (∀ j : I, x j * m ∈ f.range) := by
  classical
  obtain ⟨K, _, g, a, hg, ha⟩ := htrace I x
  let y (j : Option I) := j.elim (1 : A) x
  let w (i : K) := ∑ j : Option I, f (a i j) * y j
  have hw (i j : K) : w i * g j ∈ f.range := by
    rw [show w i * g j = ∑ t : Option I, f (a i t) * (y t * g j) by
      simp only [w, Finset.sum_mul, mul_assoc]]
    exact f.range.sum_mem fun t _ => f.range.mul_mem ⟨_, rfl⟩ (hg j t)
  choose b hb using hw
  have hsum : ∑ i, b i i = 1 := hf (by
    simp only [map_sum, hb, w, Finset.sum_mul, mul_assoc]
    rw [ha, map_one])
  let p := φ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson T))
  have hp : Function.Surjective p := φ.surjective.comp Ideal.Quotient.mk_surjective
  have hselect (d : Fin l) : ∃ i : K, p (b i i) d ≠ 0 := by
    by_contra! h
    have hu := congrFun (congrArg p hsum) d
    simp only [map_sum, map_one, Finset.sum_apply, h, Finset.sum_const_zero, Pi.one_apply] at hu
    exact zero_ne_one hu
  choose s hs using hselect
  choose e he using fun d : Fin l => hp (Pi.single d (1 : D d))
  choose u hu using fun d : Fin l => hp (Pi.single d ((p (b (s d) (s d)) d)⁻¹))
  let v : A := ∑ d, f (e d * u d) * w (s d)
  let m : A := ∑ d, g (s d) * f (e d)
  let u0 : T := ∑ d, ∑ d', e d * u d * b (s d) (s d') * e d'
  have hu0 : f u0 = v * m := by
    simp only [u0, v, m, map_sum, map_mul, hb, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hp0 : p u0 = 1 := by
    funext j
    simp only [u0, map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, Pi.one_apply, he, hu]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [hs]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · simp
  have hU : IsUnit u0 := by
    apply isUnit_of_isUnit_quotient_jacobson
    have heq : Ideal.Quotient.mk (Ring.jacobson T) u0 = 1 :=
      φ.injective (hp0.trans (map_one φ).symm)
    rw [heq]
    exact isUnit_one
  have hv_m : IsUnit (v * m) := hu0 ▸ hU.map f
  have hv : IsUnit v := isUnit_of_mul_isUnit_left hv_m
  have hm : IsUnit m := isUnit_of_mul_isUnit_right hv_m
  have hxm (j : Option I) : y j * m ∈ f.range := by
    rw [show y j * m = ∑ d, (y j * g (s d)) * f (e d) by
      simp only [m, Finset.mul_sum, mul_assoc]]
    exact f.range.sum_mem fun d _ => f.range.mul_mem (hg _ _) ⟨_, rfl⟩
  obtain ⟨U, hU⟩ := hU
  refine ⟨v, m, hv, hm, by simpa [y] using hxm none,
    ⟨fun j => ∑ d, e d * u d * a (s d) j, ?_⟩, ?_, fun j => hxm (some j)⟩
  · simp only [v, w, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    obtain ⟨q, hq⟩ := hxm j
    refine ⟨q * ↑U⁻¹, ?_⟩
    apply (IsUnit.mul_left_injective hm)
    change (f (q * ↑U⁻¹) * v) * m = y j * m
    rw [mul_assoc, ← hu0, ← map_mul, ← hU, mul_assoc, Units.inv_mul, mul_one, hq]

/-- A full corner inherits simultaneous traces. Each denominator is compressed after
multiplication by a coefficient of a finite fullness equation. -/
theorem HasTrace.corner {f : T →+* A} (h : HasTrace f) {e : T}
    (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span {e} = ⊤) :
    HasTrace (FPFExchangeLattice.cornerMap f he) := by
  classical
  intro I _ x
  let ε := he.map f.toNonUnitalRingHom
  let F := FPFExchangeLattice.cornerMap f he
  obtain ⟨n, α, β, hsum⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  let Y (j : Option I) : ε.Corner := j.elim 1 x
  let X (ji : Option I × Fin n) : A := (Y ji.1).val * f (β ji.2)
  obtain ⟨K, _, g, a, hg, ha⟩ := h (Option I × Fin n) X
  let G (ki : K × Fin n) : ε.Corner :=
    Corner.projAddHom ε (f (β ki.2) * g ki.1)
  let c (ki : K × Fin n) (j : Option I) : he.Corner :=
    Corner.projAddHom he (a ki.1 (some (j, ki.2)) +
      j.elim (a ki.1 none * α ki.2) (fun _ => 0))
  refine ⟨K × Fin n, inferInstance, G, c, ?_, ?_⟩
  · intro ki j
    obtain ⟨t, ht⟩ := hg ki.1 (some (j, ki.2))
    refine ⟨Corner.projAddHom he t, Subtype.ext ?_⟩
    change f (e * t * e) = (Y j).val * (f e * (f (β ki.2) * g ki.1) * f e)
    have hY₁ : f e * (Y j).val = (Y j).val := Corner.mul_val ε _
    have hY₂ : (Y j).val * f e = (Y j).val := Corner.val_mul ε _
    rw [map_mul, map_mul, ht]
    let z : A := (Y j).val
    change f e * (z * f (β ki.2) * g ki.1) * f e =
      z * (f e * (f (β ki.2) * g ki.1) * f e)
    have hz₁ : f e * z = z := hY₁
    have hz₂ : z * f e = z := hY₂
    calc
      _ = (f e * z) * (f (β ki.2) * g ki.1) * f e := by noncomm_ring
      _ = z * (f (β ki.2) * g ki.1) * f e := by rw [hz₁]
      _ = _ := by rw [← mul_assoc z _ (f e), ← mul_assoc z (f e), hz₂]
  · apply Subtype.ext
    have H (ki : K × Fin n) (j : Option I) :
        (F (c ki j) * (Y j * G ki)).val =
          f e * (f (a ki.1 (some (j, ki.2))) * (X (j, ki.2) * g ki.1)) * f e +
            j.elim (f e * (f (a ki.1 none) * (f (α ki.2 * e * β ki.2) * g ki.1)) * f e)
              (fun _ => 0) := by
      have hY₁ : f e * (Y j).val = (Y j).val := Corner.mul_val ε _
      have hY₂ : (Y j).val * f e = (Y j).val := Corner.val_mul ε _
      change f (e * (a ki.1 (some (j, ki.2)) +
          j.elim (a ki.1 none * α ki.2) (fun _ => 0)) * e) *
        ((Y j).val * (f e * (f (β ki.2) * g ki.1) * f e)) = _
      rw [map_mul, map_mul, map_add]
      rw [show (Y j).val * (f e * (f (β ki.2) * g ki.1) * f e) =
          (Y j).val * (f (β ki.2) * g ki.1) * f e by
            rw [← mul_assoc, ← mul_assoc, hY₂]]
      rw [show f e * (f (a ki.1 (some (j, ki.2))) +
            f (j.elim (a ki.1 none * α ki.2) (fun _ => 0))) * f e *
            ((Y j).val * (f (β ki.2) * g ki.1) * f e) =
          f e * (f (a ki.1 (some (j, ki.2))) +
            f (j.elim (a ki.1 none * α ki.2) (fun _ => 0))) *
            (f e * (Y j).val) * (f (β ki.2) * g ki.1) * f e by noncomm_ring,
        hY₁, mul_add, add_mul, add_mul, add_mul]
      congr 1
      · dsimp [X]
        noncomm_ring
      · cases j with
        | none =>
          change f e * f (a ki.1 none * α ki.2) * f e * (f (β ki.2) * g ki.1) * f e = _
          simp only [map_mul, Option.elim_none]
          noncomm_ring
        | some j => simp
    have hsum' : ∑ i, f (α i * e * β i) = 1 := by rw [← map_sum, hsum, map_one]
    have hfix (i : K) :
        (∑ j : Option (Option I × Fin n), f (a i j) * (j.elim 1 X * g i)) =
          ∑ l : Fin n, ∑ j : Option I,
            (f (a i (some (j, l))) * (X (j, l) * g i) +
              j.elim (f (a i none) * (f (α l * e * β l) * g i)) (fun _ => 0)) := by
      have hExtra (l : Fin n) : (∑ j : Option I,
          j.elim (f (a i none) * (f (α l * e * β l) * g i)) (fun _ => 0)) =
            f (a i none) * (f (α l * e * β l) * g i) := by
        simp [Fintype.sum_option]
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, one_mul, Fintype.sum_prod_type,
        Finset.sum_add_distrib, hExtra, ← Finset.mul_sum, ← Finset.sum_mul, hsum', one_mul]
      rw [add_comm, Finset.sum_comm]
    change (∑ ki : K × Fin n, ∑ j : Option I, F (c ki j) * (Y j * G ki)).val = f e
    rw [show (∑ ki : K × Fin n, ∑ j : Option I, F (c ki j) * (Y j * G ki)).val =
        ∑ ki : K × Fin n, ∑ j : Option I, (F (c ki j) * (Y j * G ki)).val from
          map_sum (Corner.valAddHom ε) _ _ |>.trans
            (Finset.sum_congr rfl fun ki _ => map_sum (Corner.valAddHom ε) _ _)]
    simp_rw [H]
    rw [Fintype.sum_prod_type]
    calc
      _ = f e * (∑ i : K, ∑ j : Option (Option I × Fin n),
          f (a i j) * (j.elim 1 X * g i)) * f e := by
        simp_rw [hfix, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro j _
        cases j <;> simp
      _ = f e := by rw [ha, mul_one, ← map_mul, he.eq]

end DartLean.ExchangeLocalTrace

end

/-! ## Cyclic generation in an Artinian stalk -/

section

namespace DartLean.ExchangeLocalTrace

open FPFExchangeLattice

universe u

variable {T A : Type u} [Ring T] [Ring A]

/-- An exchange subring of a semisimple ring is semiperfect because the ambient ring
bounds the size of orthogonal idempotent families. -/
theorem semiperfect_of_subring (f : T →+* A) (hf : Function.Injective f)
    (hex : P_47 T) [IsSemisimpleRing A] : TauCeti.IsSemiperfectRing T := by
  apply isSemiperfectRing_iff_tc.mp
  apply isSemiperfectRing_of_isSemipotentRing
    (isSemipotentRing_iff.mpr (T_377.mp (T_378 hex)).1)
  rintro ⟨p, hp, hp0⟩
  apply not_isNoetherianRing_of_orthogonalIdempotents (R := A) (e := f ∘ p)
    ⟨fun i => (hp.idem i).map f, fun i j hij => by
      change f (p i) * f (p j) = 0
      rw [← map_mul, hp.ortho hij, map_zero]⟩
    (fun i h => hp0 i (hf (h.trans f.map_zero.symm))) inferInstance

private theorem isStableRange1_pi_division {n : ℕ} {D : Fin n → Type u}
    [∀ i, DivisionRing (D i)] : IsStableRange1 (∀ i, D i) := by
  classical
  intro a b x h
  refine ⟨fun j => if a j = 0 then 1 else 0, Pi.isUnit_iff.mpr fun j => ?_⟩
  have hj : x j * a j + b j = 1 := congrFun h j
  change IsUnit (a j + (if a j = 0 then 1 else 0) * b j)
  by_cases ha : a j = 0
  · rw [ha, mul_zero, zero_add] at hj
    simp [ha, hj]
  · simp [ha]

/-- A trace in an Artinian stalk supplies principal generation of all full left
ideals of the exchange coefficient ring. -/
theorem exists_generator_of_full_ideal (f : T →+* A) (hf : Function.Injective f)
    (hex : P_47 T) (htrace : HasTrace f) [IsSemisimpleRing A]
    (L : Ideal T) (hL : L.FG) {s : T} (hsL : s ∈ L) (hs : IsUnit (f s)) :
    ∃ d : T, IsUnit (f d) ∧ L = Ideal.span {d} := by
  have := semiperfect_of_subring f hf hex
  obtain ⟨e, he, hfull, n, D, _, ⟨φ⟩⟩ := Corner.exists_basic_idempotent T
  have hdf : IsDedekindFiniteMonoid A :=
    isDedekindFiniteMonoid_of_isStableRange1 (isStableRange1_of_isSemisimpleRing _)
  let ε := he.map f.toNonUnitalRingHom
  let fc := cornerMap f he
  have hfc : Function.Injective fc := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hsrc : IsStableRange1 he.Corner := isStableRange1_of_quotient_jacobson
    (P_27.well_defined φ.symm isStableRange1_pi_division)
  have hc : HasTrace fc := htrace.corner he hfull
  have hd : IsDedekindFiniteMonoid ε.Corner := Corner.isDedekindFiniteMonoid ε
  have hgen : ∀ (I : Type) [Fintype I] (x : I → ε.Corner),
      ∃ v : ε.Corner, IsUnit v ∧
        (∃ a : Option I → he.Corner, v = ∑ i, fc (a i) * i.elim 1 x) ∧
          (∀ j : Option I, ∃ t : he.Corner, fc t * v = j.elim 1 x) := by
    intro I _ x
    obtain ⟨v, _, hv, -, -, ha, hgens, -⟩ := exists_generator_of_basic hfc hc φ I x
    exact ⟨v, hv, ha, hgens⟩
  have hp (J : Ideal he.Corner) (hJ : J.FG) (hu : ∃ c ∈ J, IsUnit (fc c)) :
      ∃ d : he.Corner, IsUnit (fc d) ∧ J = Ideal.span {d} := by
    obtain ⟨d, hspan, hd⟩ := exists_principal_of_fractional_generator fc hfc hgen hJ hu
    exact ⟨d, hd, hspan⟩
  have hright (x : ε.Corner) : ∃ s b : he.Corner, IsUnit (fc s) ∧ fc b = x * fc s := by
    obtain ⟨_, m, -, hm, hmf, -, -, hz⟩ :=
      exists_generator_of_basic hfc hc φ Unit (fun _ => x)
    obtain ⟨s', hs'⟩ := hmf
    exact ⟨s', (hz ()).choose, hs'.symm ▸ hm, by rw [hs']; exact (hz ()).choose_spec⟩
  exact exists_generator_of_full_corner f hf hdf he hfull hsrc hp
    (fun g => exists_left_denominators fc hfc hsrc hp hright g) L hL hsL hs

/-- Clearing a right denominator reduces a two-generated fractional ideal to a full
ideal of the coefficient ring. -/
theorem exists_generator_pair (f : T →+* A) (hf : Function.Injective f)
    (hex : P_47 T) (htrace : HasTrace f) [IsSemisimpleRing A]
    {x : A} {s t : T} (hs : IsUnit (f s)) (ht : f t = x * f s) :
    ∃ a b c d : T, f c * (f a + f b * x) = 1 ∧ f d * (f a + f b * x) = x := by
  let L : Ideal T := Ideal.span {s, t}
  have hsL : s ∈ L := Ideal.subset_span (by simp)
  have htL : t ∈ L := Ideal.subset_span (by simp)
  obtain ⟨w, -, hL⟩ := exists_generator_of_full_ideal f hf hex htrace L
    (Submodule.fg_span (Set.toFinite _)) hsL hs
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hL ▸ hsL)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hL ▸ htL)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp
    (hL.symm ▸ Ideal.mem_span_singleton_self w)
  have hcw : f c * f w = f s := by rw [← map_mul, hc]
  have hdw : f d * f w = f t := by rw [← map_mul, hd]
  have hw : (f a + f b * x) * f s = f w := by
    rw [add_mul, mul_assoc, ← ht, ← map_mul, ← map_mul, ← map_add, hab]
  refine ⟨a, b, c, d, ?_, ?_⟩
  · apply IsUnit.mul_left_injective hs
    change (f c * (f a + f b * x)) * f s = 1 * f s
    rw [mul_assoc, hw, hcw, one_mul]
  · apply IsUnit.mul_left_injective hs
    change (f d * (f a + f b * x)) * f s = x * f s
    rw [mul_assoc, hw, hdw, ht]

end DartLean.ExchangeLocalTrace

end
