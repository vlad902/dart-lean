module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import DartLean.Slop.Divisibility.BezoutAnnihilatorLocalization
public import DartLean.Slop.RingTheorems.T_100046
public import DartLean.Slop.RingTheorems.T_100720
public import DartLean.Slop.RingTheorems.T_207
public import DartLean.Slop.RingTheorems.T_214
public import Mathlib.RingTheory.OreLocalization.Ring

@[expose] public section

/-! # Semilocality and uniform dimension of the Bézout localization

A maximal left annihilator outside a maximal ideal avoiding the denominators
yields a radical containment by perturbing a Bézout relation. This containment
separates that maximal ideal by a central idempotent in the radical quotient.
-/

/-! ## A unit test for simple factors of the Bézout localization

The test yields a nonzero idempotent and shows that every nonzero element of
its principal left ideal generates that ideal.
-/

section

namespace DartLean.BezoutAnnihilatorLocalization

variable {A : Type*} [Ring A]

/-- A nonzero element with this unit test forces a simple ring to be semisimple. -/
theorem simpleArtinian_of_nonunit_test [IsSimpleRing A] {w : A} (hw : w ≠ 0)
    (htest : ∀ q : A, ¬ IsUnit (1 - q * w) → w * q * w = w) :
    IsSemisimpleRing A := by
  obtain ⟨q, hq⟩ : ∃ q : A, ¬ IsUnit (1 - q * w) := by
    by_contra! h
    have hmem : w ∈ Ring.jacobson A :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun r => by
        simpa [sub_eq_add_neg, neg_mul] using h (-r)
    rw [T_207Aux.jacobson_eq_bot_of_isSimpleRing] at hmem
    exact hw ((Submodule.mem_bot A).mp hmem)
  let e := q * w
  have hwe : w * e = w := by simpa [e, mul_assoc] using htest q hq
  have he : e * e = e := by
    calc e * e = q * (w * e) := by simp [e, mul_assoc]
         _ = e := by rw [hwe]
  have he0 : e ≠ 0 := by
    intro hz
    exact hw (by simpa [hz] using hwe.symm)
  refine ((IsSimpleRing.tfae (R := A)).out 3 1
    (a := ∃ I : Ideal A, IsAtom I) (b := IsSemisimpleRing A)).mp ?_
  refine ⟨Ideal.span {e}, ⟨by simpa using he0, fun J hJ => ?_⟩⟩
  by_contra hJ0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  have hxe : x * e = x := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hx)
    simp [mul_assoc, he]
  obtain ⟨a, ha⟩ : ∃ a : A, e * a * x ≠ 0 := by
    by_contra! h
    exact (T_214Aux.prime_of_isSimpleRing e x h).elim he0 hx0
  let y := e * a * x
  have hye : y * e = y := by simpa [y, mul_assoc] using congrArg (e * a * ·) hxe
  have hyJ : y ∈ J := J.mul_mem_left _ hx
  have hu : IsUnit (1 - (e - y)) := by
    by_contra hn
    have ht : (e - y) * q * w = e - y := by
      rw [mul_assoc, ← show e = q * w from rfl, sub_mul, he, hye]
    have := congrArg (q * ·) (htest ((e - y) * q) (by rwa [ht]))
    have hy : e * (e - y) = e := by simpa [e, mul_assoc, ht] using this
    have hey : e * y = y := by simpa [y, mul_assoc] using congrArg (· * (a * x)) he
    rw [mul_sub, he, hey, sub_eq_self] at hy
    exact ha hy
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have hb' : b * y = e := by
    calc
      b * y = b * ((1 - (e - y)) * e) := by rw [sub_mul, one_mul, sub_mul, he, hye, sub_sub_cancel]
      _ = e := by rw [← mul_assoc, hb, one_mul]
  have heJ : e ∈ J := hb' ▸ J.mul_mem_left b hyJ
  exact hJ.not_ge ((Ideal.span_singleton_le_iff_mem _).mpr heJ)

/-- The two-sided annihilator of a central element. -/
def centralAnnihilator (e : A) (hc : ∀ x : A, Commute e x) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | x * e = 0}
    (by simp)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at *
      rw [add_mul, hx, hy, zero_add])
    (fun {x} hx => by
      simp only [Set.mem_ofPred_eq] at *
      rw [neg_mul, hx, neg_zero])
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq] at *
      rw [mul_assoc, hy, mul_zero])
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq] at *
      rw [mul_assoc, ← (hc y).eq, ← mul_assoc, hx, zero_mul])

@[simp]
theorem mem_centralAnnihilator (e : A) (hc : ∀ x : A, Commute e x) (x : A) :
    x ∈ centralAnnihilator e hc ↔ x * e = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- If central elements generate the ring as a left ideal and their annihilator
quotients are semisimple, then the ring is semisimple. -/
theorem isSemisimpleRing_of_iSup_span_central {ι : Type*} (f : ι → A)
    (hc : ∀ i x, Commute (f i) x) (hJ : (⨆ i, (Ideal.span {f i} : Ideal A)) = ⊤)
    (hs : ∀ i, IsSemisimpleRing (A ⧸ (centralAnnihilator (f i) (hc i)).asIdeal)) :
    IsSemisimpleRing A := by
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (fun i => ?_) hJ
  let K := (centralAnnihilator (f i) (hc i)).asIdeal
  let p := LinearMap.toSpanSingleton A A (f i)
  have heq : K = LinearMap.ker p := by
    ext x
    rw [LinearMap.mem_ker, TwoSidedIdeal.mem_asIdeal, mem_centralAnnihilator]
    rfl
  have hrange : LinearMap.range p = Ideal.span {f i} := LinearMap.range_toSpanSingleton (f i)
  let e := (Submodule.quotEquivOfEq K _ heq).trans
    (p.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  have : IsSemisimpleRing (A ⧸ K) := hs i
  have := Lenagan.isSemisimpleModule_quotient K
  exact e.isSemisimpleModule_iff.mp this

end DartLean.BezoutAnnihilatorLocalization

end

/-! ## Central separation at maximal ideals avoiding the denominators -/

section

namespace DartLean.BezoutAnnihilatorLocalization

open OreLocalization

variable {R : Type*} [Ring R]

/-- A two-sided ideal maximal among the ideals avoiding the denominators. -/
def MaxAvoiding (P : TwoSidedIdeal R) : Prop :=
  Maximal (fun I : TwoSidedIdeal R => ∀ s ∈ I, s ∉ nonZeroDivisorsRight R) P

theorem exists_maxAvoiding (I : TwoSidedIdeal R)
    (hI : ∀ s ∈ I, s ∉ nonZeroDivisorsRight R) : ∃ P, I ≤ P ∧ MaxAvoiding P := by
  refine zorn_le_nonempty₀
    {P : TwoSidedIdeal R | ∀ s ∈ P, s ∉ nonZeroDivisorsRight R} ?_ I hI
  intro c hc hch J hJ
  let L : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x | ∃ K ∈ c, x ∈ K}
    ⟨J, hJ, J.zero_mem⟩
    (by
      rintro x y ⟨K, hK, hx⟩ ⟨U, hU, hy⟩
      rcases hch.directedOn K hK U hU with ⟨V, hV, hKV, hUV⟩
      exact ⟨V, hV, V.add_mem (hKV hx) (hUV hy)⟩)
    (fun ⟨K, hK, hx⟩ => ⟨K, hK, K.neg_mem hx⟩)
    (fun {a b} ⟨K, hK, hb⟩ => ⟨K, hK, K.mul_mem_left a b hb⟩)
    (fun {a b} ⟨K, hK, ha⟩ => ⟨K, hK, K.mul_mem_right a b ha⟩)
  refine ⟨L, ?_, ?_⟩
  · rintro s hs
    simp only [L, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hs
    obtain ⟨K, hK, hs⟩ := hs
    exact hc hK s hs
  · intro K hK x hx
    simpa only [L, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using
      (show ∃ K ∈ c, x ∈ K from ⟨K, hK, hx⟩)

private theorem MaxAvoiding.exists_mem_denominators {P I : TwoSidedIdeal R} (hP : MaxAvoiding P)
    (hPI : P ≤ I) (hn : ¬ I ≤ P) : ∃ s ∈ I, s ∈ nonZeroDivisorsRight R := by
  classical
  by_contra h
  exact hn (hP.2 (fun s hs hs' => h ⟨s, hs, hs'⟩) hPI)

private theorem MaxAvoiding.one_notMem {P : TwoSidedIdeal R} (hP : MaxAvoiding P) : (1 : R) ∉ P :=
  fun h => hP.1 1 h (one_mem _)

/-- The right ideal quotient of two two-sided ideals. -/
private def rightColon (N P : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {b | ∀ a ∈ P, a * b ∈ N}
    (fun a _ => by rw [mul_zero]; exact N.zero_mem)
    (fun hx hy a ha => by rw [mul_add]; exact N.add_mem (hx a ha) (hy a ha))
    (fun hx a ha => by rw [mul_neg]; exact N.neg_mem (hx a ha))
    (fun {a b} hb x hx => by rw [← mul_assoc]; exact hb _ (P.mul_mem_right _ _ hx))
    (fun {a b} ha x hx => by rw [← mul_assoc]; exact N.mul_mem_right _ _ (ha x hx))

private theorem mem_rightColon {N P : TwoSidedIdeal R} {b : R} :
    b ∈ rightColon N P ↔ ∀ a ∈ P, a * b ∈ N := by simp [rightColon]

private theorem MaxAvoiding.exists_mul_mul_notMem {P : TwoSidedIdeal R}
    (hP : MaxAvoiding P) {a b : R} (ha : a ∉ P) (hb : b ∉ P) :
    ∃ r : R, a * r * b ∉ P := by
  classical
  by_contra h
  have hab (r : R) : a * r * b ∈ P := by
    by_contra hr
    exact h ⟨r, hr⟩
  let D : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x | ∀ r : R, a * r * x ∈ P}
    (by intro r; rw [mul_zero]; exact P.zero_mem)
    (fun hx hy r => by rw [mul_add]; exact P.add_mem (hx r) (hy r))
    (fun hx r => by rw [mul_neg]; exact P.neg_mem (hx r))
    (fun {z x} hx r => by rw [← mul_assoc, mul_assoc a]; exact hx (r * z))
    (fun {x z} hx r => by rw [← mul_assoc]; exact P.mul_mem_right _ _ (hx r))
  let C : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x | ∀ y ∈ D, ∀ r : R, x * r * y ∈ P}
    (by intro y hy r; rw [zero_mul, zero_mul]; exact P.zero_mem)
    (fun hx hy z hz r => by rw [add_mul, add_mul]; exact P.add_mem (hx z hz r) (hy z hz r))
    (fun hx z hz r => by rw [neg_mul, neg_mul]; exact P.neg_mem (hx z hz r))
    (fun {z x} hx y hy r => by rw [mul_assoc z x, mul_assoc z]; exact P.mul_mem_left _ _ (hx y hy r))
    (fun {x z} hx y hy r => by rw [mul_assoc x]; exact hx y hy (z * r))
  have hD (x : R) : x ∈ D ↔ ∀ r : R, a * r * x ∈ P := by simp [D]
  have hC (x : R) : x ∈ C ↔ ∀ y ∈ D, ∀ r : R, x * r * y ∈ P := by simp [C]
  obtain ⟨s, hs, hsE⟩ := hP.exists_mem_denominators (I := D)
    (fun x hx => (hD x).mpr fun r => P.mul_mem_left _ _ hx)
    (fun hDP => hb (hDP ((hD b).mpr hab)))
  obtain ⟨t, ht, htE⟩ := hP.exists_mem_denominators (I := C)
    (fun x hx => (hC x).mpr fun y _ r => P.mul_mem_right _ _ (P.mul_mem_right _ _ hx))
    (fun hCP => ha (hCP ((hC a).mpr fun y hy => (hD y).mp hy)))
  have hts : t * s ∈ P := by
    have := (hC t).mp ht s hs 1
    rwa [mul_one] at this
  exact hP.1 _ hts (mul_mem htE hsE)

section Fractions

variable [OreSet (nonZeroDivisorsRight R)]

private theorem MaxAvoiding.saturated {P : TwoSidedIdeal R} (hP : MaxAvoiding P)
    {s x : R} (hs : s ∈ nonZeroDivisorsRight R) (hsx : s * x ∈ P) : x ∈ P := by
  let E := nonZeroDivisorsRight R
  let D : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x | ∃ s : E, (s : R) * x ∈ P}
    ⟨1, by simp⟩
    (by
      rintro x y ⟨s, hs⟩ ⟨t, ht⟩
      obtain ⟨o, u, h⟩ := (nonempty_oreSet_iff.mp
        (show Nonempty (OreSet E) from ⟨inferInstance⟩)).2 (s : R) t
      refine ⟨u * s, ?_⟩
      change ((u : R) * (s : R)) * (x + y) ∈ P
      rw [mul_add, mul_assoc, h, mul_assoc]
      exact P.add_mem (P.mul_mem_left _ _ hs) (P.mul_mem_left _ _ ht))
    (by rintro x ⟨s, hs⟩; exact ⟨s, by rw [mul_neg]; exact P.neg_mem hs⟩)
    (by
      rintro y x ⟨s, hs⟩
      obtain ⟨o, u, hu⟩ := (nonempty_oreSet_iff.mp
        (show Nonempty (OreSet E) from ⟨inferInstance⟩)).2 y s
      exact ⟨u, by rw [← mul_assoc, hu, mul_assoc]; exact P.mul_mem_left _ _ hs⟩)
    (by rintro x y ⟨s, hs⟩; exact ⟨s, by rw [← mul_assoc]; exact P.mul_mem_right _ _ hs⟩)
  have hD (x : R) : x ∈ D ↔ ∃ s : E, (s : R) * x ∈ P := by simp [D]
  have hDE : ∀ d ∈ D, d ∉ E := by
    intro d hd hdE
    obtain ⟨t, ht⟩ := (hD d).mp hd
    exact hP.1 _ ht (mul_mem t.property hdE)
  have hPD : P ≤ D := fun d hd => (hD d).mpr ⟨1, by simpa using hd⟩
  exact hP.2 hDE hPD ((hD x).mpr ⟨⟨s, hs⟩, hsx⟩)

private def radicalPreimage (R : Type*) [Ring R] [OreSet (nonZeroDivisorsRight R)] :
    TwoSidedIdeal R := (RingHom.ker (ρ R)).toTwoSided

private theorem mem_radicalPreimage {x : R} : x ∈ radicalPreimage R ↔ ρ R x = 0 := by
  simp [radicalPreimage, RingHom.mem_ker]

private theorem MaxAvoiding.radicalPreimage_le [IsBezout R] (hacc : P_89.left R)
    {P : TwoSidedIdeal R} (hP : MaxAvoiding P) : radicalPreimage R ≤ P := by
  classical
  by_contra h
  have hsup : ¬ P ⊔ radicalPreimage R ≤ P := fun hs => h (le_sup_right.trans hs)
  obtain ⟨s, hs, hsE⟩ := hP.exists_mem_denominators le_sup_left hsup
  obtain ⟨p, hp, n, hn, rfl⟩ := TwoSidedIdeal.mem_sup.mp hs
  have hρ : ρ R p = ρ R (p + n) := by rw [map_add, mem_radicalPreimage.mp hn, add_zero]
  have hu : IsUnit (ρ R p) := hρ ▸ (isUnit_ι hsE).map (Ideal.Quotient.mk _)
  exact hP.1 p hp (mem_denominators_of_isUnit hacc (isUnit_of_isUnit_quotient_jacobson _ hu))

omit [OreSet (nonZeroDivisorsRight R)] in
private theorem exists_max_ann (hacc : P_89.left R) {P : TwoSidedIdeal R} (hP : MaxAvoiding P) :
    ∃ w ∉ P, ∀ x ∉ P, leftAnnihilator ({w} : Set R) ≤ leftAnnihilator {x} →
      leftAnnihilator ({x} : Set R) ≤ leftAnnihilator {w} := by
  let A (t : R) : LeftAnnihilatorPoset R := ⟨leftAnnihilator {t}, {t}, rfl⟩
  let C : Set (LeftAnnihilatorPoset R) := {I | ∃ t ∉ P, I = A t}
  obtain ⟨_, ⟨w, hw, rfl⟩, hmax⟩ :=
    (wellFoundedGT_leftAnnihilatorPoset hacc).has_min C ⟨A 1, 1, hP.one_notMem, rfl⟩
  refine ⟨w, hw, fun x hx hle => ?_⟩
  by_contra hn
  exact hmax (A x) ⟨x, hx, rfl⟩ (lt_of_le_not_ge hle hn)

omit [OreSet (nonZeroDivisorsRight R)] in
/-- If the normalized coefficient is not a denominator, each Bézout
identity for it gives two vanishing products modulo the maximal ideal. -/
private theorem perturbation [IsBezout R] [IsDedekindFiniteMonoid R]
    {P : TwoSidedIdeal R} (hP : MaxAvoiding P) {w t u v : R}
    (hw : w ∉ P)
    (hmax : ∀ x ∉ P, leftAnnihilator ({w} : Set R) ≤ leftAnnihilator {x} →
      leftAnnihilator ({x} : Set R) ≤ leftAnnihilator {w})
    (hrel : u * t + v * w = 1) (ht : t ∉ nonZeroDivisorsRight R) :
    w * u * t ∈ P ∧ t * v * w ∈ P := by
  have hfirst (a b : R) (hab : a * t + b * w = 1) : w * a * t ∈ P := by
    by_contra hn
    have hle := hmax _ hn (by
      rw [mul_assoc]
      exact leftAnnihilator_singleton_le_mul_right w (a * t))
    apply ht
    apply DedekindFiniteBezoutOre.right_factor_cancel (y := a)
    intro x hxa
    have hxbw : x * b * w = x := by
      calc
        x * b * w = x * (a * t + b * w) := by rw [mul_add, hxa, zero_add, mul_assoc]
        _ = x := by rw [hab, mul_one]
    have hz : x * b ∈ leftAnnihilator {w * a * t} := by
      apply mem_leftAnnihilator_singleton.mpr
      calc
        (x * b) * (w * a * t) = (x * b * w) * (a * t) := by noncomm_ring
        _ = 0 := by rw [hxbw, hxa]
    exact hxbw.symm.trans (mem_leftAnnihilator_singleton.mp (hle hz))
  refine ⟨hfirst u v hrel, ?_⟩
  by_contra hn
  obtain ⟨r, hr⟩ := hP.exists_mul_mul_notMem hw hn
  have htu : (1 - t * u) * t = t * v * w := by
    calc
      (1 - t * u) * t = t * (1 - u * t) := by noncomm_ring
      _ = t * (v * w) := by rw [← hrel, add_sub_cancel_left]
      _ = t * v * w := by rw [mul_assoc]
  have hnew : (u + r * (1 - t * u)) * t + (v - r * t * v) * w = 1 := by
    calc
      _ = (u * t + v * w) + (r * ((1 - t * u) * t) - r * (t * v * w)) := by noncomm_ring
      _ = 1 := by rw [htu, sub_self, add_zero, hrel]
  apply hr
  have hdiff := P.sub_mem (hfirst _ _ hnew) (hfirst u v hrel)
  rwa [show w * (u + r * (1 - t * u)) * t - w * u * t = w * r * (t * v * w) by
    calc
      _ = w * r * ((1 - t * u) * t) := by noncomm_ring
      _ = _ := by rw [htu]] at hdiff

omit [OreSet (nonZeroDivisorsRight R)] in
private theorem normalize [IsBezout R] [IsDedekindFiniteMonoid R] {s w : R}
    (hs : s ∈ nonZeroDivisorsRight R) :
    ∃ a g w' α β : R, a ∈ nonZeroDivisorsRight R ∧ g ∈ nonZeroDivisorsRight R ∧
      s = a * g ∧ w = w' * g ∧ α * a + β * w' = 1 := by
  obtain ⟨g, a, w', α, β, hsg, hwg, hg⟩ :=
    BezoutNilSupports.exists_left_gcd (inferInstance : IsBezout R) s w
  have hag : a * g ∈ nonZeroDivisorsRight R := hsg ▸ hs
  have ha (x : R) (hx : x * a = 0) : x = 0 := hag x (by rw [← mul_assoc, hx, zero_mul])
  have hg' := DedekindFiniteBezoutOre.right_factor_cancel hag
  refine ⟨a, g, w', α, β, ha, hg', hsg, hwg, ?_⟩
  apply sub_eq_zero.mp
  apply hg'
  rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, ← hsg, ← hwg, ← hg, sub_self]

omit [OreSet (nonZeroDivisorsRight R)] in
private theorem transported_max {P : TwoSidedIdeal R} {w w' g : R}
    (hwg : w = w' * g) (hg : g ∈ nonZeroDivisorsRight R) (hw : w ∉ P)
    (hmax : ∀ x ∉ P, leftAnnihilator ({w} : Set R) ≤ leftAnnihilator {x} →
      leftAnnihilator ({x} : Set R) ≤ leftAnnihilator {w}) :
    w' ∉ P ∧ (∀ x ∉ P, leftAnnihilator ({w'} : Set R) ≤ leftAnnihilator {x} →
      leftAnnihilator ({x} : Set R) ≤ leftAnnihilator {w'}) := by
  have hann : leftAnnihilator ({w} : Set R) = leftAnnihilator {w'} := by
    rw [hwg]
    apply le_antisymm _ (leftAnnihilator_singleton_le_mul_right w' g)
    intro x hx
    apply mem_leftAnnihilator_singleton.mpr
    apply hg
    rw [mul_assoc, mem_leftAnnihilator_singleton.mp hx]
  exact ⟨fun h => hw (hwg ▸ P.mul_mem_right _ _ h), hann ▸ hmax⟩

private theorem denominator_sub_mul [IsBezout R] [IsDedekindFiniteMonoid R]
    {P : TwoSidedIdeal R} (hP : MaxAvoiding P) {w : R} (hw : w ∉ P)
    (hmax : ∀ x ∉ P, leftAnnihilator ({w} : Set R) ≤ leftAnnihilator {x} →
      leftAnnihilator ({x} : Set R) ≤ leftAnnihilator {w})
    {s m : R} (hs : s ∈ nonZeroDivisorsRight R) (hm : m ∈ P) :
    s - m * w ∈ nonZeroDivisorsRight R := by
  obtain ⟨a, g, w', u, β, ha, hg, hsg, hwg, hrel⟩ := normalize (w := w) hs
  obtain ⟨hw', hmax'⟩ := transported_max hwg hg hw hmax
  let t := a - m * w'
  let v := β + u * m
  have hnew : u * t + v * w' = 1 := by
    calc
      _ = u * a + β * w' := by dsimp [t, v]; noncomm_ring
      _ = 1 := hrel
  have ht : t ∈ nonZeroDivisorsRight R := by
    by_contra hn
    obtain ⟨h₁, h₂⟩ := perturbation hP hw' hmax' hnew hn
    have havw : a * (v * w') ∈ P := by
      have hh : (m * w') * v * w' ∈ P :=
        P.mul_mem_right _ _ (P.mul_mem_right _ _ (P.mul_mem_right _ _ hm))
      have hd := P.add_mem h₂ hh
      rw [← add_mul, ← add_mul, show t + m * w' = a by dsimp [t]; exact sub_add_cancel _ _, mul_assoc] at hd
      exact hd
    have hvw := hP.saturated ha havw
    apply hw'
    have hsum := P.add_mem h₁ (P.mul_mem_left w' _ hvw)
    rwa [mul_assoc w' u, ← mul_add, hnew, mul_one] at hsum
  rw [hsg, hwg, ← mul_assoc, ← sub_mul]
  exact mul_mem ht hg

private theorem exists_rightColon_not_le [IsBezout R] (hacc : P_89.left R)
    {P : TwoSidedIdeal R} (hP : MaxAvoiding P) :
    ¬ rightColon (radicalPreimage R) P ≤ P := by
  let : IsDedekindFiniteMonoid R := dedekindFinite hacc
  obtain ⟨w, hw, hmax⟩ := exists_max_ann hacc hP
  intro hc
  apply hw
  apply hc
  apply mem_rightColon.mpr
  intro m hm
  apply mem_radicalPreimage.mpr
  change Ideal.Quotient.mk (Ring.jacobson (Q R)) (ι R (m * w)) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr
  intro q
  obtain ⟨s, b, hsb⟩ := exists_mul_ι_eq q
  have hmb : -(b * m) ∈ P := P.neg_mem (P.mul_mem_left _ _ hm)
  have he := denominator_sub_mul hP hw hmax s.property hmb
  have heq : ι R s * (1 + q * ι R (m * w)) = ι R ((s : R) - -(b * m) * w) := by
    rw [mul_add, mul_one, ← mul_assoc, hsb, ← map_mul, ← map_add]
    congr 1
    noncomm_ring
  obtain ⟨U, hU⟩ := isUnit_ι s.property
  have heq' : 1 + q * ι R (m * w) = (↑U⁻¹ : Q R) * ι R ((s : R) - -(b * m) * w) := by
    rw [← heq, ← hU, ← mul_assoc, U.inv_mul, one_mul]
  rw [heq']
  exact U⁻¹.isUnit.mul (isUnit_ι he)

/-- For distinct maximal avoiding ideals, the colon of the first belongs
to the second. -/
private theorem rightColon_le_of_ne [IsBezout R] (hacc : P_89.left R)
    {P P' : TwoSidedIdeal R} (hP : MaxAvoiding P) (hP' : MaxAvoiding P') (hne : P ≠ P') :
    rightColon (radicalPreimage R) P ≤ P' := by
  classical
  have hn : ¬ P ≤ P' := fun hle => hne (le_antisymm hle (hP.2 hP'.1 hle))
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ P, a ∉ P' := by
    by_contra h
    exact hn fun a ha => by by_contra ha'; exact h ⟨a, ha, ha'⟩
  intro b hb
  by_contra hb'
  obtain ⟨r, hr⟩ := hP'.exists_mul_mul_notMem ha' hb'
  exact hr (hP'.radicalPreimage_le hacc ((mem_rightColon.mp hb) _ (P.mul_mem_right _ _ ha)))

private def leftColon (N P : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {b | ∀ a ∈ P, b * a ∈ N}
    (fun a _ => by rw [zero_mul]; exact N.zero_mem)
    (fun hx hy a ha => by rw [add_mul]; exact N.add_mem (hx a ha) (hy a ha))
    (fun hx a ha => by rw [neg_mul]; exact N.neg_mem (hx a ha))
    (fun {a b} hb x hx => by rw [mul_assoc]; exact N.mul_mem_left _ _ (hb x hx))
    (fun {a b} ha x hx => by rw [mul_assoc]; exact ha _ (P.mul_mem_left _ _ hx))

omit [OreSet (nonZeroDivisorsRight R)] in
private theorem mem_leftColon {N P : TwoSidedIdeal R} {b : R} :
    b ∈ leftColon N P ↔ ∀ a ∈ P, b * a ∈ N := by simp [leftColon]

private abbrev AvoidingIdeals (R : Type*) [Ring R] := {P : TwoSidedIdeal R // MaxAvoiding P}
private abbrev H (P : AvoidingIdeals R) := rightColon (radicalPreimage R) P.val

private theorem exists_denominator_iSup_H [IsBezout R] (hacc : P_89.left R) :
    ∃ s ∈ (⨆ P : AvoidingIdeals R, H P), s ∈ nonZeroDivisorsRight R := by
  classical
  by_contra hn
  obtain ⟨P, hP, hmax⟩ := exists_maxAvoiding (⨆ P : AvoidingIdeals R, H P)
    (fun s hs hs' => hn ⟨s, hs, hs'⟩)
  exact exists_rightColon_not_le hacc hmax ((le_iSup H ⟨P, hmax⟩).trans hP)

/-- The data separating a maximal avoiding ideal in the radical quotient. -/
private structure Support (P : AvoidingIdeals R) where
  f : S R
  idem : IsIdempotentElem f
  central : ∀ b : S R, b * f = f * b
  ne_zero : f ≠ 0
  ker_iff : ∀ a : R, ρ R a * f = 0 ↔ a ∈ P.val
  covers : ∀ a ∈ H P, ρ R a * f = ρ R a
  s : nonZeroDivisorsRight R
  p : R
  p_mem : p ∈ P.val
  p_eq : ρ R p = ρ R s * (1 - f)

private theorem exists_support [IsBezout R] (hacc : P_89.left R) (P : AvoidingIdeals R) :
    Nonempty (Support P) := by
  classical
  let L : TwoSidedIdeal R := ⨆ P' : {P' : AvoidingIdeals R // P' ≠ P}, H P'.val
  have hL : L ≤ P.val := iSup_le fun P' =>
    rightColon_le_of_ne hacc P'.val.property P.property (fun h => P'.property (Subtype.ext h))
  have horth : L ≤ leftColon (radicalPreimage R) (H P) :=
    fun a ha => mem_leftColon.mpr fun b hb => (mem_rightColon.mp hb) _ (hL ha)
  have horth' : L ≤ rightColon (radicalPreimage R) (H P) := by
    refine iSup_le fun P' a ha => mem_rightColon.mpr fun b hb => ?_
    have hb' : b ∈ P'.val.val :=
      rightColon_le_of_ne hacc P.property P'.val.property (fun h => P'.property (Subtype.ext h.symm)) hb
    exact (mem_rightColon.mp ha) _ hb'
  obtain ⟨s, hs, hsE⟩ := exists_denominator_iSup_H hacc (R := R)
  have hall : (⨆ P' : AvoidingIdeals R, H P') ≤ L ⊔ H P := by
    refine iSup_le fun P' => ?_
    by_cases h : P' = P
    · exact h ▸ le_sup_right
    · exact (le_iSup (fun P' : {P' : AvoidingIdeals R // P' ≠ P} => H P'.val) ⟨P', h⟩).trans le_sup_left
  obtain ⟨p, hp, h, hh, hph⟩ := TwoSidedIdeal.mem_sup.mp (hall hs)
  let a := ρ R p
  let b := ρ R h
  obtain ⟨U, hU⟩ := (isUnit_ι hsE).map (Ideal.Quotient.mk (Ring.jacobson (Q R)))
  have hU' : (U : S R) = a + b := by
    change (U : S R) = ρ R p + ρ R h
    rw [← map_add, hph]
    exact hU
  have hab (x : R) : a * ρ R x * b = 0 := by
    change ρ R p * ρ R x * ρ R h = 0
    rw [← map_mul, ← map_mul]
    exact mem_radicalPreimage.mp (mem_leftColon.mp (horth (L.mul_mem_right _ x hp)) _ hh)
  have hba (x : R) : b * ρ R x * a = 0 := by
    change ρ R h * ρ R x * ρ R p = 0
    rw [← map_mul, ← map_mul]
    exact mem_radicalPreimage.mp (mem_rightColon.mp (horth' hp) _ ((H P).mul_mem_right _ x hh))
  have hab₀ : a * b = 0 := by simpa only [map_one, mul_one] using hab 1
  have hba₀ : b * a = 0 := by simpa only [map_one, mul_one] using hba 1
  let f : S R := (↑U⁻¹ : S R) * b
  have hUf : (U : S R) * f = b := by
    rw [show f = (↑U⁻¹ : S R) * b from rfl, ← mul_assoc, U.mul_inv, one_mul]
  have hfU : f * (U : S R) = b := by
    have hc : b * (U : S R) = (U : S R) * b := by
      rw [hU', add_mul, mul_add, hab₀, hba₀, zero_add]
    rw [show f = (↑U⁻¹ : S R) * b from rfl, mul_assoc, hc, ← mul_assoc, U.inv_mul, one_mul]
  have hUone : (U : S R) * (1 - f) = a := by
    rw [mul_sub, mul_one, hUf, hU', add_sub_cancel_right]
  have hUinv (x y : S R) (hxy : (U : S R) * x = (U : S R) * y) : x = y := by
    have he := congrArg ((↑U⁻¹ : S R) * ·) hxy
    simpa only [← mul_assoc, U.inv_mul, one_mul] using he
  have hUinv' (x y : S R) (hxy : x * (U : S R) = y * (U : S R)) : x = y := by
    have he := congrArg (· * (↑U⁻¹ : S R)) hxy
    simpa only [mul_assoc, U.mul_inv, mul_one] using he
  have hf : IsIdempotentElem f := by
    change f * f = f
    apply hUinv
    rw [← mul_assoc, hUf]
    apply hUinv'
    rw [mul_assoc b, hfU, hU', mul_add, hba₀, zero_add]
  have hf0 : f ≠ 0 := by
    intro hzero
    have hb0 : b = 0 := by rw [← hUf, hzero, mul_zero]
    have hmem : h ∈ P.val := P.property.radicalPreimage_le hacc (mem_radicalPreimage.mpr hb0)
    exact P.property.1 s (hph ▸ P.val.add_mem (hL hp) hmem) hsE
  have hcen_num (x : R) : ρ R x * f = f * ρ R x := by
    apply hUinv
    apply hUinv'
    calc
      ((U : S R) * (ρ R x * f)) * U = (U : S R) * ρ R x * b := by
        rw [← mul_assoc (U : S R) (ρ R x), mul_assoc ((U : S R) * ρ R x) f, hfU]
      _ = b * ρ R x * b := by rw [hU', add_mul, add_mul, hab, zero_add]
      _ = b * ρ R x * U := by rw [hU', mul_add, hba, zero_add]
      _ = (U : S R) * (f * ρ R x) * U := by rw [← mul_assoc, hUf]
  have hcen (x : S R) : x * f = f * x := by
    obtain ⟨t, y, hty⟩ := exists_mul_ρ_eq x
    obtain ⟨V, hV⟩ := (isUnit_ι t.property).map (Ideal.Quotient.mk (Ring.jacobson (Q R)))
    have hh' : ρ R t * (x * f) = ρ R t * (f * x) := by
      rw [← mul_assoc, hty, hcen_num y, ← hty, ← mul_assoc f, ← hcen_num (t : R), mul_assoc]
    have hmul := congrArg ((↑V⁻¹ : S R) * ·) hh'
    change (V : S R) = ρ R t at hV
    simpa only [← hV, ← mul_assoc, V.inv_mul, one_mul] using hmul
  let K := (centralAnnihilator f (fun x => (hcen x).symm)).comap (ρ R)
  have hK (x : R) : x ∈ K ↔ ρ R x * f = 0 := by
    exact (TwoSidedIdeal.mem_comap (ρ R)).trans
      (mem_centralAnnihilator f (fun x => (hcen x).symm) (ρ R x))
  have hPK : P.val ≤ K := by
    intro x hx
    apply (hK x).mpr
    apply hUinv'
    rw [mul_assoc, hfU, zero_mul]
    exact (map_mul (ρ R) x h).symm.trans (mem_radicalPreimage.mp (mem_rightColon.mp hh _ hx))
  have hKE (x : R) (hx : x ∈ K) : x ∉ nonZeroDivisorsRight R := by
    intro hxE
    apply hf0
    obtain ⟨V, hV⟩ := (isUnit_ι hxE).map (Ideal.Quotient.mk (Ring.jacobson (Q R)))
    change (V : S R) = ρ R x at hV
    have he := congrArg ((↑V⁻¹ : S R) * ·) ((hK x).mp hx)
    simpa only [← hV, ← mul_assoc, V.inv_mul, one_mul, mul_zero] using he
  have hKP := P.property.2 hKE hPK
  refine ⟨⟨f, hf, hcen, hf0, fun x => (hK x).symm.trans ⟨fun hx => hKP hx, fun hx => hPK hx⟩, ?_, ⟨s, hsE⟩, p, hL hp, ?_⟩⟩
  · intro x hx
    have hp' : a * ρ R x = 0 :=
      (map_mul (ρ R) p x).symm.trans (mem_radicalPreimage.mp (mem_rightColon.mp hx _ (hL hp)))
    have hx' : (1 - f) * ρ R x = 0 := by
      apply hUinv
      rw [← mul_assoc, hUone, hp', mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at hx'
    rw [← hcen] at hx'
    exact hx'.symm
  · change a = Ideal.Quotient.mk (Ring.jacobson (Q R)) (ι R s) * (1 - f)
    rw [← hU, hUone]

/-- Every ideal avoiding the denominators is killed by a nonzero central
summand of the radical quotient. An element outside the denominators maps
to a unit denominator on the complementary summand. -/
theorem exists_central_separation [IsBezout R] (hacc : P_89.left R) (I : TwoSidedIdeal R)
    (hI : ∀ s ∈ I, s ∉ nonZeroDivisorsRight R) :
    ∃ f : S R, IsIdempotentElem f ∧ (∀ b : S R, b * f = f * b) ∧ f ≠ 0 ∧
      (∀ a ∈ I, ρ R a * f = 0) ∧
      ∃ (s : nonZeroDivisorsRight R) (p : R), p ∉ nonZeroDivisorsRight R ∧
        ρ R p = ρ R s * (1 - f) := by
  obtain ⟨P, hIP, hP⟩ := exists_maxAvoiding I hI
  obtain ⟨F⟩ := exists_support hacc ⟨P, hP⟩
  exact ⟨F.f, F.idem, F.central, F.ne_zero, fun a ha => (F.ker_iff a).mpr (hIP ha),
    F.s, F.p, hP.1 _ F.p_mem, F.p_eq⟩

private abbrev Support.Ann {P : AvoidingIdeals R} (F : Support P) :=
  centralAnnihilator F.f (fun x => (F.central x).symm)

private abbrev Support.Factor {P : AvoidingIdeals R} (F : Support P) :=
  S R ⧸ F.Ann.asIdeal

private abbrev Support.φ {P : AvoidingIdeals R} (F : Support P) : R →+* F.Factor :=
  (Ideal.Quotient.mk F.Ann.asIdeal).comp (ρ R)

private theorem Support.φ_eq_zero_iff {P : AvoidingIdeals R} (F : Support P) (x : R) :
    F.φ x = 0 ↔ x ∈ P.val :=
  Ideal.Quotient.eq_zero_iff_mem.trans
    ((TwoSidedIdeal.mem_asIdeal.trans (mem_centralAnnihilator _ _ _)).trans (F.ker_iff x))

private theorem Support.isUnit_φ {P : AvoidingIdeals R} (F : Support P) {x : R}
    (hx : x ∈ nonZeroDivisorsRight R) : IsUnit (F.φ x) :=
  (isUnit_ι hx).map ((Ideal.Quotient.mk F.Ann.asIdeal).comp (Ideal.Quotient.mk _))

private theorem Support.exists_mul_φ_eq {P : AvoidingIdeals R} (F : Support P) (x : F.Factor) :
    ∃ (s : nonZeroDivisorsRight R) (a : R), F.φ s * x = F.φ a := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, a, ha⟩ := exists_mul_ρ_eq y
  refine ⟨s, a, ?_⟩
  change Ideal.Quotient.mk F.Ann.asIdeal (ρ R s) * _ = _
  rw [← map_mul, ha]
  rfl

private theorem Support.isSimpleRing {P : AvoidingIdeals R} (F : Support P) : IsSimpleRing F.Factor := by
  have : Nontrivial F.Factor := by
    refine ⟨⟨1, 0, fun h => F.ne_zero ?_⟩⟩
    have := (mem_centralAnnihilator F.f (fun x => (F.central x).symm) 1).mp
      (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk F.Ann.asIdeal 1 = 0 by rwa [map_one])))
    rwa [one_mul] at this
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => or_iff_not_imp_right.mpr fun hJ => ?_
  let K := J.comap F.φ
  have hK (x : R) : x ∈ K ↔ F.φ x ∈ J := TwoSidedIdeal.mem_comap _
  have hPK : P.val ≤ K := fun x hx => (hK x).mpr (by rw [(F.φ_eq_zero_iff x).mpr hx]; exact J.zero_mem)
  have hKE s (hs : s ∈ K) : s ∉ nonZeroDivisorsRight R := by
    intro hsE
    apply hJ
    have hu := F.isUnit_φ hsE
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have h1 : (1 : F.Factor) ∈ J := hv ▸ J.mul_mem_left _ _ ((hK s).mp hs)
    exact top_unique fun x _ => by simpa only [mul_one] using J.mul_mem_left x 1 h1
  have hKP := P.property.2 hKE hPK
  refine bot_unique fun x hx => ?_
  obtain ⟨s, a, ha⟩ := F.exists_mul_φ_eq x
  have haJ : F.φ a ∈ J := ha ▸ J.mul_mem_left _ _ hx
  have ha0 := (F.φ_eq_zero_iff a).mpr (hKP ((hK a).mpr haJ))
  rw [ha0] at ha
  obtain ⟨v, hv⟩ := (F.isUnit_φ s.property).exists_left_inv
  have hx0 : x = 0 := by
    calc x = v * (F.φ s * x) := by rw [← mul_assoc, hv, one_mul]
      _ = 0 := by rw [ha, mul_zero]
  simpa only [hx0] using (⊥ : TwoSidedIdeal F.Factor).zero_mem

private theorem Support.isSemisimpleRing [IsBezout R] (hacc : P_89.left R)
    {P : AvoidingIdeals R} (F : Support P) : IsSemisimpleRing F.Factor := by
  let : IsSimpleRing F.Factor := F.isSimpleRing
  let : IsDedekindFiniteMonoid R := dedekindFinite hacc
  obtain ⟨w, hw, hmax⟩ := exists_max_ann hacc P.property
  refine simpleArtinian_of_nonunit_test (w := F.φ w) (fun hz => hw ((F.φ_eq_zero_iff w).mp hz)) ?_
  intro q hq
  obtain ⟨s, m, hsq⟩ := F.exists_mul_φ_eq q
  obtain ⟨a, g, w', u, β, ha, hg, hsg, hwg, hrel⟩ := normalize (w := w) s.property
  obtain ⟨hw', hmax'⟩ := transported_max hwg hg hw hmax
  let t := a - m * w'
  let v := β + u * m
  have hnew : u * t + v * w' = 1 := by
    calc
      _ = u * a + β * w' := by dsimp [t, v]; noncomm_ring
      _ = 1 := hrel
  have ht : t ∉ nonZeroDivisorsRight R := by
    intro ht
    apply hq
    have he : F.φ s * (1 - q * F.φ w) = F.φ t * F.φ g := by
      calc
        _ = F.φ s - F.φ m * F.φ w := by rw [mul_sub, mul_one, ← mul_assoc, hsq]
        _ = F.φ (a * g - m * (w' * g)) := by rw [← hsg, ← hwg, map_sub, map_mul]
        _ = F.φ t * F.φ g := by rw [← map_mul]; congr 1; dsimp [t]; noncomm_ring
    obtain ⟨U, hU⟩ := F.isUnit_φ s.property
    have hEq : 1 - q * F.φ w = (↑U⁻¹ : F.Factor) * (F.φ t * F.φ g) := by
      rw [← he, ← hU, ← mul_assoc, U.inv_mul, one_mul]
    rw [hEq]
    exact U⁻¹.isUnit.mul ((F.isUnit_φ ht).mul (F.isUnit_φ hg))
  obtain ⟨h₁, h₂⟩ := perturbation P.property hw' hmax' hnew ht
  have h₁' : F.φ w' * (F.φ u * F.φ t) = 0 := by
    rw [← mul_assoc, ← map_mul, ← map_mul]
    exact (F.φ_eq_zero_iff _).mpr h₁
  have h₂' : F.φ t * (F.φ v * F.φ w') = 0 := by
    rw [← mul_assoc, ← map_mul, ← map_mul]
    exact (F.φ_eq_zero_iff _).mpr h₂
  have hwv : F.φ w' * (F.φ v * F.φ w') = F.φ w' := by
    have h := congrArg (F.φ w' * ·) (congrArg F.φ hnew)
    simpa only [map_add, map_mul, map_one, mul_add, h₁', zero_add, mul_one] using h
  have hv : (F.φ g * q) * F.φ w' = F.φ v * F.φ w' := by
    obtain ⟨A, hA⟩ := F.isUnit_φ ha
    have hh : F.φ a * ((F.φ g * q) * F.φ w') = F.φ a * (F.φ v * F.φ w') := by
      rw [← mul_assoc _ _ (F.φ w'), ← mul_assoc (F.φ a), ← map_mul, ← hsg, hsq]
      have h := h₂'
      change F.φ (a - m * w') * (F.φ v * F.φ w') = 0 at h
      rw [map_sub, map_mul, sub_mul, sub_eq_zero, mul_assoc (F.φ m), hwv] at h
      exact h.symm
    have h := congrArg ((↑A⁻¹ : F.Factor) * ·) hh
    simpa only [← hA, ← mul_assoc, A.inv_mul, one_mul] using h
  rw [hwg, map_mul]
  calc
    _ = (F.φ w' * ((F.φ g * q) * F.φ w')) * F.φ g := by noncomm_ring
    _ = F.φ w' * F.φ g := by rw [hv, hwv]

/-- The radical quotient of the left localization is semisimple. -/
theorem isSemisimpleRing_S [IsBezout R] (hacc : P_89.left R) : IsSemisimpleRing (S R) := by
  classical
  let F (P : AvoidingIdeals R) := (exists_support hacc P).some
  let J : Ideal (S R) := ⨆ P : AvoidingIdeals R, Ideal.span {(F P).f}
  refine isSemisimpleRing_of_iSup_span_central (fun P => (F P).f)
    (fun P x => ((F P).central x).symm) ?_ (fun P => (F P).isSemisimpleRing hacc)
  change J = ⊤
  let D : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x | ∀ q : S R, ρ R x * q ∈ J}
    (by intro q; rw [map_zero, zero_mul]; exact J.zero_mem)
    (fun hx hy q => by rw [map_add, add_mul]; exact J.add_mem (hx q) (hy q))
    (fun hx q => by rw [map_neg, neg_mul]; exact J.neg_mem (hx q))
    (fun {x y} hy q => by rw [map_mul, mul_assoc]; exact J.mul_mem_left _ (hy q))
    (fun {x y} hx q => by rw [map_mul, mul_assoc]; exact hx _)
  have hD (x : R) : x ∈ D ↔ ∀ q : S R, ρ R x * q ∈ J := by simp [D]
  have hHD : (⨆ P : AvoidingIdeals R, H P) ≤ D := by
    refine iSup_le fun P x hx => (hD x).mpr fun q => ?_
    have he : ρ R x * q ∈ Ideal.span {(F P).f} := by
      refine Ideal.mem_span_singleton'.mpr ⟨ρ R x * q, ?_⟩
      rw [mul_assoc, (F P).central q, ← mul_assoc, (F P).covers x hx]
    exact (le_iSup (fun P : AvoidingIdeals R => Ideal.span {(F P).f}) P) he
  obtain ⟨s, hs, hsE⟩ := exists_denominator_iSup_H hacc (R := R)
  have hsJ : ρ R s ∈ J := by simpa only [mul_one] using (hD s).mp (hHD hs) 1
  exact Ideal.eq_top_of_isUnit_mem J hsJ ((isUnit_ι hsE).map (Ideal.Quotient.mk _))

end Fractions

end DartLean.BezoutAnnihilatorLocalization

end

/-! ## Uniform dimension in the Bézout localization

A left Ore localization preserves left Bézoutness. If the numerator map is injective,
extensions of independent left ideals remain independent. Therefore a semilocal
localization of a left Bézout ring bounds its left uniform dimension.
-/

section

namespace DartLean.BezoutAnnihilatorLocalization

open OreLocalization

variable {R : Type*} [Ring R] {D : Submonoid R} [OreSet D]

local notation "F" => OreLocalization D R
local notation "num" => (numeratorRingHom : R →+* F)

private theorem exists_numerator (x : F) : ∃ (s : D) (a : R), num s * x = num a := by
  induction x using OreLocalization.ind with
  | _ a s => exact ⟨s, a, OreLocalization.mul_cancel⟩

private theorem leftIdeal_fraction (I : Ideal R) :
    ∀ x ∈ I.map num, ∃ (s : D) (a : R), a ∈ I ∧ num s * x = num a := by
  let L : Ideal F :=
    { carrier := {x | ∃ (s : D) (a : R), a ∈ I ∧ num s * x = num a}
      zero_mem' := ⟨1, 0, I.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨s, a, ha, hs⟩ ⟨t, b, hb, ht⟩
        let u := oreDenom (s : R) t
        let v := oreNum (s : R) t
        have hnum := congrArg num (ore_eq (s : R) t)
        simp only [map_mul] at hnum
        refine ⟨u * s, (u : R) * a + v * b, I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb), ?_⟩
        simp only [Submonoid.coe_mul, map_mul, map_add, mul_add, mul_assoc _ _ x, hs]
        change _ + num u * num s * y = _
        rw [hnum, mul_assoc, ht]
      smul_mem' := by
        rintro q x ⟨s, a, ha, hs⟩
        obtain ⟨t, b, ht⟩ := exists_numerator q
        let u := oreDenom b s
        let v := oreNum b s
        have hnum := congrArg num (ore_eq b s)
        simp only [map_mul] at hnum
        refine ⟨u * t, v * a, I.mul_mem_left v ha, ?_⟩
        rw [smul_eq_mul, Submonoid.coe_mul, map_mul, map_mul, ← mul_assoc, mul_assoc _ _ q, ht]
        change num u * num b * x = num v * num a
        rw [hnum, mul_assoc, hs] }
  have hle : I.map num ≤ L := (Ideal.map_le_iff_le_comap).mpr fun a ha =>
    ⟨1, a, ha, by simp⟩
  exact fun _ hx => hle hx

private theorem disjoint_map_numerator (hinj : Function.Injective num) {I J : Ideal R}
    (h : Disjoint I J) : Disjoint (I.map num) (J.map num) := by
  rw [Submodule.disjoint_def]
  intro x hxI hxJ
  obtain ⟨s, a, ha, hs⟩ := leftIdeal_fraction I x hxI
  obtain ⟨t, b, hb, ht⟩ := leftIdeal_fraction J x hxJ
  let u := oreDenom (s : R) t
  let v := oreNum (s : R) t
  have hnum := congrArg num (ore_eq (s : R) t)
  simp only [map_mul] at hnum
  have hEq : (u : R) * a = v * b := hinj (by
    simp only [map_mul]
    rw [← hs, ← ht, ← mul_assoc, ← mul_assoc, hnum])
  have hzero : (u : R) * a = 0 := (Submodule.disjoint_def.mp h) _
    (I.mul_mem_left u ha) (hEq ▸ J.mul_mem_left v hb)
  have hz : num (u * s : D) * x = 0 := by
    rw [Submonoid.coe_mul, map_mul, mul_assoc, hs, ← map_mul, hzero, map_zero]
  exact ((numerator_isUnit (u * s)).mul_right_eq_zero).mp hz

/-- Left Ore localization preserves left Bézoutness. -/
theorem isBezout_oreLocalization [IsBezout R] : IsBezout F := by
  classical
  refine ⟨fun I hI => ?_⟩
  obtain ⟨s, rfl⟩ := hI
  choose den lift hlift using fun x : F => exists_numerator x
  let t := s.image lift
  have heq : Ideal.span (s : Set F) = (Ideal.span (t : Set R)).map num := by
    rw [Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro x hx
      have hmem : num (lift x) ∈ Ideal.span (num '' (t : Set R)) :=
        Ideal.subset_span ⟨lift x, by exact Finset.mem_image_of_mem lift hx, rfl⟩
      obtain ⟨b, hb⟩ := (numerator_isUnit (den x)).exists_left_inv
      change b * num (den x) = 1 at hb
      have := (Ideal.span (num '' (t : Set R))).mul_mem_left b hmem
      rwa [← hlift x, ← mul_assoc, hb, one_mul] at this
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      rw [← hlift x]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hx)
  obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span (t : Set R)) ⟨t, rfl⟩).principal
  exact ⟨num a, by
    change Ideal.span (s : Set F) = Ideal.span {num a}
    rw [heq, ha, Ideal.map_span, Set.image_singleton]⟩

/-- An injective left Ore localization with finite left uniform dimension gives
finite left uniform dimension of the original ring. -/
theorem P_85_left_of_oreLocalization (hinj : Function.Injective num) (h : P_85.left F) :
    P_85.left R := by
  rintro ⟨f, hne, hind⟩
  apply h
  refine ⟨fun n => Ideal.map num (f n), fun n hn => hne n ?_, fun i => ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    apply hinj
    rw [map_zero]
    exact (Submodule.mem_bot F).mp (hn ▸ Ideal.mem_map_of_mem num hx)
  · have hd := disjoint_map_numerator hinj (hind i)
    refine hd.mono_right ?_
    exact iSup_le fun j => iSup_le fun hj => Ideal.map_mono (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

/-- If an injective left Ore localization of a left Bézout ring is semilocal,
the original ring has finite left uniform dimension. -/
theorem P_85_left_of_semilocal_oreLocalization [IsBezout R] (hinj : Function.Injective num)
    (h : IsSemisimpleRing (F ⧸ Ring.jacobson F)) : P_85.left R := by
  have hart : IsArtinianRing (F ⧸ Ring.jacobson F) := inferInstance
  exact P_85_left_of_oreLocalization hinj (T_100720 ⟨hart, isBezout_oreLocalization⟩)

/-- Semiprimeness and ACC on left annihilators make the Bézout localization
injective, so its semilocality bounds the original ring's uniform dimension. -/
theorem leftGoldie_of_semiprime (hb : P_67.left R) (hacc : P_89.left R)
    (hsemi : P_11 R) : P_86.left R := by
  let : IsBezout R := hb
  let : IsDedekindFiniteMonoid R := dedekindFinite hacc
  obtain ⟨ore⟩ := nonempty_oreSet hacc
  let : OreSet (nonZeroDivisorsRight R) := ore
  have hns : IsLeftNonsingular R := T_100046_2_mirror ⟨hacc, hsemi⟩
  have hinj : Function.Injective (ι R) := (RingHom.injective_iff_ker_eq_bot (ι R)).mpr (by
    refine le_antisymm (fun x hx => (Submodule.mem_bot R).mpr ?_) bot_le
    obtain ⟨s, hs⟩ := mem_kernel_iff.mp hx
    apply hns x
    exact (BezoutMcCoyCorners.isEssential_span_of_left_regular s.property).mono
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_leftAnnihilator_singleton.mpr hs))))
  exact ⟨P_85_left_of_semilocal_oreLocalization (D := nonZeroDivisorsRight R) hinj
    (isSemisimpleRing_S hacc), wellFoundedGT_leftAnnihilatorPoset hacc⟩

end DartLean.BezoutAnnihilatorLocalization

end
