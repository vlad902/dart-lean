module

public import DartLean.Slop.RingTheorems.T_101870.Chart
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Excellence.FiniteJ0ModelsCriteria
public import DartLean.Slop.Excellence.J2LocalDomainCone

@[expose] public section

/-! # Analytically unramified J-2 rings have a nonempty regular locus

A generator of nonnilpotent initial form defines a blowup chart with nonempty exceptional
fibre. Over the reduced completion, relative normalization in the parameter localization
provides a DVR stalk on that fibre. Approximation descends the chart modulo the square of the
parameter. The corresponding J-2 stalk has a regular principal maximal ideal and is a DVR,
which yields a field stalk on the original ring.
-/

/-! ## Comparing finite quotients of ratio charts across an adic completion -/

namespace DartLean.J2CompletionChart

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (I : Ideal R) {x : R}

local notation "S" => Localization.Away x
local notation "T" => Localization.Away (algebraMap R A x)

theorem compare_chart_quotients (C : Subalgebra R S) (D : Subalgebra A T)
    (F : S →+* T) (hF : ∀ r : R, F (algebraMap R S r) = algebraMap A T (algebraMap R A r))
    (hCD : ∀ c : C, F c ∈ D)
    (hgen : Algebra.adjoin A (Set.range fun c : C => F c) = D)
    (hC : I.map (algebraMap R C) = Ideal.span {algebraMap R C x})
    (hD : (I.map (algebraMap R A)).map (algebraMap A D) =
      Ideal.span {algebraMap A D (algebraMap R A x)})
    (hdense : ∀ (a : A) (n : ℕ), ∃ r : R,
      algebraMap R A r - a ∈ (I.map (algebraMap R A)) ^ n)
    (hreflect : ∀ (r : R) (n : ℕ),
      algebraMap R A r ∈ (I.map (algebraMap R A)) ^ n → r ∈ I ^ n) :
    let g : C →+* D := (F.comp C.val.toRingHom).codRestrict D.toSubring hCD
    ∀ j : ℕ, (∀ a : D, (∃ b : C, g (algebraMap R C x) ^ j ∣ a - g b)) ∧
      (∀ a : C, g (algebraMap R C x) ^ j ∣ g a → (algebraMap R C x) ^ j ∣ a) := by
  let f : R →+* A := algebraMap R A
  let i : R →+* S := algebraMap R S
  let k : A →+* T := algebraMap A T
  let aI := I.map f
  let v := i x
  let w := k (f x)
  let X := algebraMap R C x
  let Y := algebraMap A D (f x)
  let g : C →+* D := (F.comp C.val.toRingHom).codRestrict D.toSubring hCD
  have hXY : g X = Y := Subtype.ext (hF x)
  have hw : IsUnit w := IsLocalization.map_units T (⟨f x, ⟨1, pow_one (f x)⟩⟩ :
    Submonoid.powers (f x))
  have hv : IsUnit v := IsLocalization.map_units S (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)
  have hCpow (n : ℕ) : (I ^ n).map (algebraMap R C) = Ideal.span {X ^ n} := by
    rw [Ideal.map_pow, hC, Ideal.span_singleton_pow]
  have hDpow (n : ℕ) : (aI ^ n).map (algebraMap A D) = Ideal.span {Y ^ n} := by
    rw [Ideal.map_pow, hD, Ideal.span_singleton_pow]
  have clear (c : C) : ∃ n : ℕ, ∃ r : R, v ^ n * (c : S) = i r := by
    obtain ⟨⟨r, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers x) (c : S)
    obtain ⟨n, hn⟩ := s.property
    change x ^ n = (s : R) at hn
    exact ⟨n, r, by simpa only [v, ← map_pow, hn, mul_comm] using hr⟩
  let Good (d : T) : Prop := ∃ (n : ℕ) (a : A), w ^ n * d = k a ∧
    ∀ m : ℕ, ∃ (c : C) (r : R), v ^ n * (c : S) = i r ∧ f r - a ∈ aI ^ m
  have hgood (d : T) (hd : d ∈ D) : Good d := by
    rw [← hgen] at hd
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨c, rfl⟩
      obtain ⟨n, r, hr⟩ := clear c
      refine ⟨n, f r, ?_, fun _ => ⟨c, r, hr, by simp⟩⟩
      have hh := congrArg F hr
      rw [map_mul, map_pow, hF, hF] at hh
      exact hh
    · intro a
      refine ⟨0, a, by simp [k], fun m => ?_⟩
      obtain ⟨r, hr⟩ := hdense a m
      exact ⟨algebraMap R C r, r, by simp [i], hr⟩
    · rintro d e - - ⟨n, a, ha, hda⟩ ⟨m, b, hb, hdb⟩
      refine ⟨n + m, f x ^ m * a + f x ^ n * b, ?_, fun l => ?_⟩
      · simp only [map_add, map_mul, map_pow]
        change w ^ (n + m) * (d + e) = w ^ m * k a + w ^ n * k b
        rw [pow_add]
        linear_combination w ^ m * ha + w ^ n * hb
      · obtain ⟨c, r, hc, hr⟩ := hda l
        obtain ⟨c', r', hc', hr'⟩ := hdb l
        refine ⟨c + c', x ^ m * r + x ^ n * r', ?_, ?_⟩
        · change v ^ (n + m) * ((c : S) + c') = _
          simp only [map_add, map_mul, map_pow, pow_add]
          linear_combination v ^ m * hc + v ^ n * hc'
        · rw [map_add, map_mul, map_mul, map_pow, map_pow]
          convert (aI ^ l).add_mem (Ideal.mul_mem_left _ (f x ^ m) hr) (Ideal.mul_mem_left _ (f x ^ n) hr') using 1
          ring
    · rintro d e - - ⟨n, a, ha, hda⟩ ⟨m, b, hb, hdb⟩
      refine ⟨n + m, a * b, by rw [map_mul, ← ha, ← hb, pow_add]; ring, fun l => ?_⟩
      obtain ⟨c, r, hc, hr⟩ := hda l
      obtain ⟨c', r', hc', hr'⟩ := hdb l
      refine ⟨c * c', r * r', ?_, ?_⟩
      · change v ^ (n + m) * ((c : S) * c') = _
        rw [map_mul, ← hc, ← hc', pow_add]
        ring
      · rw [map_mul]
        convert (aI ^ l).add_mem (Ideal.mul_mem_right (f r') _ hr)
          (Ideal.mul_mem_left _ a hr') using 1
        ring
  intro _ j
  change (∀ a : D, (∃ b : C, g X ^ j ∣ a - g b)) ∧
    (∀ a : C, g X ^ j ∣ g a → X ^ j ∣ a)
  rw [hXY]
  constructor
  · intro d
    obtain ⟨n, a, ha, h⟩ := hgood d d.property
    obtain ⟨c, r, hc, hr⟩ := h (n + j)
    refine ⟨c, ?_⟩
    have e : Y ^ n * (d - g c) = algebraMap A D (a - f r) := by
      apply Subtype.val_injective
      have hh := congrArg F hc
      rw [map_mul, map_pow, hF, hF] at hh
      change w ^ n * ((d : T) - F c) = k (a - f r)
      rw [map_sub, mul_sub, ha, hh]
    have hm := Ideal.mem_map_of_mem (algebraMap A D) ((aI ^ (n + j)).neg_mem hr)
    rw [neg_sub, hDpow, ← e, Ideal.mem_span_singleton, pow_add] at hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Subtype.val_injective ((hw.pow n).mul_right_inj.mp (by
      change w ^ n * (↑(d - g c) : T) = w ^ n * (↑(Y ^ j * b) : T)
      have e := congrArg (fun z : D => (z : T)) hb
      change w ^ n * (↑(d - g c) : T) = (w ^ n * w ^ j) * (b : T) at e
      rw [mul_assoc] at e
      exact e))⟩
  · rintro c ⟨d, hd⟩
    obtain ⟨n, a, ha, h⟩ := hgood d d.property
    obtain ⟨m, r, hr⟩ := clear c
    have he : k (f (x ^ n * r)) = k (f x ^ (m + j) * a) := by
      have hc := congrArg F hr
      rw [map_mul, map_pow, hF, hF] at hc
      have hcd : F c = w ^ j * (d : T) := by
        exact congrArg Subtype.val hd
      simp only [map_mul, map_pow]
      change w ^ n * k (f r) = w ^ (m + j) * k a
      rw [← hc, hcd, ← ha, pow_add]
      ring
    obtain ⟨z, hz⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f x)) T).mp he
    obtain ⟨p, hp⟩ := z.property
    change f x ^ p = (z : A) at hp
    obtain ⟨b, s, hb, hs⟩ := h (m + n + p + j)
    let e := x ^ (n + p) * r - x ^ (m + p + j) * s
    have heI : f e ∈ aI ^ (m + n + p + j) := by
      have hh : f e = f x ^ (m + p + j) * (a - f s) := by
        simp only [e, map_sub, map_mul, map_pow]
        rw [← hp] at hz
        simp only [map_mul, map_pow] at hz
        rw [pow_add (f x) n p, pow_add (f x) (m + p) j, pow_add (f x) m p]
        rw [pow_add (f x) m j] at hz
        linear_combination hz
      rw [hh]
      exact Ideal.mul_mem_left _ _ (by simpa only [neg_sub] using (aI ^ (m + n + p + j)).neg_mem hs)
    have hcleared : X ^ (m + n + p) * (c - X ^ j * b) = algebraMap R C e := by
      apply Subtype.val_injective
      change v ^ (m + n + p) * ((c : S) - v ^ j * (b : S)) = i e
      simp only [e, map_sub, map_mul, map_pow]
      rw [← hr, ← hb, pow_add v (m + n) p, pow_add v m n,
        pow_add v n p, pow_add v (m + p) j, pow_add v m p]
      ring
    have hm := Ideal.mem_map_of_mem (algebraMap R C) (hreflect e _ heI)
    rw [hCpow, ← hcleared, Ideal.mem_span_singleton, pow_add] at hm
    obtain ⟨z', hz'⟩ := hm
    have hcz : c - X ^ j * b = X ^ j * z' :=
      Subtype.val_injective ((hv.pow (m + n + p)).mul_right_inj.mp (by
        change v ^ (m + n + p) * (↑(c - X ^ j * b) : S) =
          v ^ (m + n + p) * (↑(X ^ j * z') : S)
        have e := congrArg (fun z : C => (z : S)) hz'
        change v ^ (m + n + p) * (↑(c - X ^ j * b) : S) =
          (v ^ (m + n + p) * v ^ j) * (z' : S) at e
        rw [mul_assoc] at e
        exact e))
    exact ⟨z' + b, by linear_combination hcz⟩

end DartLean.J2CompletionChart

/-! ## Descending principality of the exceptional maximal ideal modulo the parameter squared -/

namespace DartLean.J2CompletionChart

open IsLocalRing

universe u

theorem isDVR_of_parameter_sq {L V : Type u} [CommRing L] [IsLocalRing L] [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] (f : L →+* V) [IsLocalHom f] (hJ : IsJ2 L)
    {x : L} (hxm : x ∈ maximalIdeal L) (hx : x ∈ nonZeroDivisors L)
    (hs : ∀ a : V, ∃ b : L, f x ^ 2 ∣ a - f b)
    (hi : ∀ a : L, f x ^ 2 ∣ f a → x ^ 2 ∣ a) :
    ∃ _ : IsDomain L, IsDiscreteValuationRing L := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨t, ht⟩ := hs π
  have hxV : f x ∈ maximalIdeal V :=
    (mem_maximalIdeal _).mpr (fun hu => (mem_maximalIdeal _).mp hxm (IsLocalHom.map_nonunit x hu))
  have hπV : π ∈ maximalIdeal V := (mem_maximalIdeal _).mpr hπ.not_isUnit
  have htm : t ∈ maximalIdeal L := by
    refine (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal _).mp ?_ (hu.map f)
    obtain ⟨c, hc⟩ := ht
    have hh : f x ^ 2 * c ∈ maximalIdeal V :=
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hxV _ (by decide))
    have h := (maximalIdeal V).sub_mem hπV hh
    rwa [← hc, sub_sub_cancel] at h
  have happrox (a : L) (ha : a ∈ maximalIdeal L) : ∃ b c : L, a = t * b + x ^ 2 * c := by
    have hfam : f a ∈ maximalIdeal V :=
      (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal _).mp ha (IsLocalHom.map_nonunit a hu)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.mem_span_singleton] at hfam
    obtain ⟨v, hv⟩ := hfam
    obtain ⟨b, hb⟩ := hs v
    have hdiv : f x ^ 2 ∣ f (a - t * b) := by
      rw [map_sub, map_mul, hv, show π * v - f t * f b =
        (π - f t) * v + f t * (v - f b) by ring]
      exact dvd_add (ht.mul_right _) (hb.mul_left _)
    obtain ⟨c, hc⟩ := hi _ hdiv
    exact ⟨b, c, by linear_combination hc⟩
  obtain ⟨b, c, hbc⟩ := happrox x hxm
  have hu : IsUnit (1 - x * c) := isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).mp (Ideal.mul_mem_right _ _ hxm))
  have htx : t ∣ x := by
    apply hu.dvd_mul_right.mp
    exact ⟨b, by linear_combination hbc⟩
  have hm : maximalIdeal L = Ideal.span {t} := le_antisymm (fun a ha => by
    obtain ⟨d, e, he⟩ := happrox a ha
    rw [he, Ideal.mem_span_singleton]
    exact dvd_add (dvd_mul_right _ _) ((htx.trans (dvd_pow_self x (by decide))).mul_right _))
    ((Ideal.span_singleton_le_iff_mem _).mpr htm)
  obtain ⟨b', hb'⟩ := htx
  have htreg : t ∈ nonZeroDivisors L := isRegular_iff_mem_nonZeroDivisors.mp <|
    IsRegular.of_mul_left (isRegular_iff_mem_nonZeroDivisors.mpr (hb' ▸ hx))
  exact isDVR_of_regular_parameter hJ htreg hm

/-- Isomorphism modulo the parameter squared persists at the corresponding prime stalks. -/
theorem isDVR_localized_of_parameter_sq {B D : Type u} [CommRing B] [CommRing D]
    (g : B →+* D) (q : Ideal D) [q.IsPrime] {x : B}
    (hJ : IsJ2 B) (hx : x ∈ nonZeroDivisors B) (hxq : g x ∈ q)
    [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)]
    (hs : ∀ a : D, ∃ b : B, g x ^ 2 ∣ a - g b)
    (hi : ∀ a : B, g x ^ 2 ∣ g a → x ^ 2 ∣ a) :
    ∃ _ : IsDomain (Localization.AtPrime (q.comap g)),
      IsDiscreteValuationRing (Localization.AtPrime (q.comap g)) := by
  let p := q.comap g
  let L := Localization.AtPrime p
  let V := Localization.AtPrime q
  let j : B →+* L := algebraMap B L
  let k : D →+* V := algebraMap D V
  have hpq : p.primeCompl ≤ q.primeCompl.comap g := le_rfl
  let f : L →+* V := IsLocalization.map V g hpq
  have hf (a : B) : f (j a) = k (g a) := IsLocalization.map_eq _ a
  have hmk (b : B) (s : p.primeCompl) :
      f (IsLocalization.mk' L b s) = IsLocalization.mk' V (g b)  (⟨g s, hpq s.property⟩ : q.primeCompl) :=
    IsLocalization.map_mk' hpq b s
  have : IsLocalHom f := by
    constructor
    intro a ha
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl a
    apply (IsLocalization.AtPrime.isUnit_mk'_iff L p b s).mpr
    apply (IsLocalization.AtPrime.isUnit_mk'_iff V q (g b) ⟨g s, hpq s.property⟩).mp
    rwa [hmk] at ha
  have hxm : j x ∈ maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L p x).mpr hxq
  have hxL : j x ∈ nonZeroDivisors L := IsLocalization.nonZeroDivisors_le_comap p.primeCompl L hx
  refine isDVR_of_parameter_sq f (hJ.of_isLocalization p.primeCompl L) hxm hxL ?_ ?_
  · intro a
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl a
    obtain ⟨b, hb⟩ := hs d
    obtain ⟨r, hr⟩ := hs s
    have hrq : g r ∉ q := by
      intro h
      have hh := (Ideal.mem_span_singleton.mpr hr : (s : D) - g r ∈ Ideal.span {g x ^ 2})
      have hm := (Ideal.span_singleton_le_iff_mem q).mpr (Ideal.pow_mem_of_mem q hxq 2 (by decide)) hh
      exact s.property (show (s : D) ∈ q by simpa only [sub_add_cancel] using q.add_mem hm h)
    let r' : p.primeCompl := ⟨r, hrq⟩
    refine ⟨IsLocalization.mk' L b r', ?_⟩
    rw [hmk, hf]
    have hku := IsLocalization.map_units V s
    have hkv := IsLocalization.map_units V (⟨g r, hrq⟩ : q.primeCompl)
    apply hku.dvd_mul_right.mp
    apply hkv.dvd_mul_right.mp
    have hdiff : g x ^ 2 ∣ d * g r - g b * s := by
      rw [show d * g r - g b * s = (d - g b) * g r - g b * (s - g r) by ring]
      exact dvd_sub (hb.mul_right _) (hr.mul_left _)
    have h := map_dvd k hdiff
    simp only [map_sub, map_mul, map_pow] at h
    convert h using 1
    rw [show (IsLocalization.mk' V d s - IsLocalization.mk' V (g b) ⟨g r, hrq⟩) *
        k s * k (g r) = (IsLocalization.mk' V d s * k s) * k (g r) -
        (IsLocalization.mk' V (g b) ⟨g r, hrq⟩ * k (g r)) * k s by ring]
    rw [IsLocalization.mk'_spec, IsLocalization.mk'_spec]
  · intro a ha
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl a
    rw [hmk, hf] at ha
    have ha' : k (g x) ^ 2 ∣ k (g b) := by
      have h := ha.mul_right (k (g s))
      rwa [IsLocalization.mk'_spec] at h
    have ha'' : k (g b) ∈ (Ideal.span {g x ^ 2}).map k := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, Ideal.mem_span_singleton]
      exact ha'
    obtain ⟨v₀, hvq, hv⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl V _ (g b)).mp ha''
    let v : q.primeCompl := ⟨v₀, hvq⟩
    obtain ⟨r, hr⟩ := hs v
    have hrq : g r ∉ q := by
      intro h
      have hh := (Ideal.mem_span_singleton.mpr hr : (v : D) - g r ∈ Ideal.span {g x ^ 2})
      have hm := (Ideal.span_singleton_le_iff_mem q).mpr (Ideal.pow_mem_of_mem q hxq 2 (by decide)) hh
      exact v.property (show (v : D) ∈ q by simpa only [sub_add_cancel] using q.add_mem hm h)
    have hh : g x ^ 2 ∣ g (r * b) := by
      rw [map_mul, show g r * g b = (v : D) * g b - ((v : D) - g r) * g b by ring]
      exact dvd_sub (Ideal.mem_span_singleton.mp hv) (hr.mul_right _)
    have hh' := map_dvd j (hi _ hh)
    simp only [map_mul, map_pow] at hh'
    have h := (IsLocalization.map_units L (⟨r, hrq⟩ : p.primeCompl)).dvd_mul_left.mp hh'
    apply (IsLocalization.map_units L s).dvd_mul_right.mp
    rwa [IsLocalization.mk'_spec]

end DartLean.J2CompletionChart

/-! ## Lifting a finitely generated exceptional chart to the original ring -/

namespace DartLean.J2CompletionChart

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (I : Ideal R) {x : R}

private theorem map_ratio_ideal_of_le {x : R} {I : Ideal R} (hx : x ∈ I)
    {C : Subalgebra R (Localization.Away x)} (hle : ratioChart I x ≤ C) :
    I.map (algebraMap R C) = Ideal.span {algebraMap R C x} := by
  let j := Subalgebra.inclusion hle
  have h := congrArg (Ideal.map j.toRingHom) (map_ideal_ratioChart hx)
  rwa [Ideal.map_map, Ideal.map_span, Set.image_singleton] at h

theorem regularLocus_nonempty_of_completed_chart (hJ : IsJ2 R) (hfg : I.FG) (hx : x ∈ I)
    (hdense : ∀ (a : A) (n : ℕ), ∃ r : R,
      algebraMap R A r - a ∈ (I.map (algebraMap R A)) ^ n)
    (hreflect : ∀ (r : R) (n : ℕ),
      algebraMap R A r ∈ (I.map (algebraMap R A)) ^ n → r ∈ I ^ n)
    (D : Subalgebra A (Localization.Away (algebraMap R A x)))
    (hle : ratioChart (I.map (algebraMap R A)) (algebraMap R A x) ≤ D) (hDfg : D.FG)
    (q : Ideal D) [q.IsPrime] (hq : algebraMap A D (algebraMap R A x) ∈ q)
    [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)] :
    (regularLocus R).Nonempty := by
  classical
  let f : R →+* A := algebraMap R A
  let aI := I.map f
  let S := Localization.Away x
  let T := Localization.Away (f x)
  let i : R →+* S := algebraMap R S
  let k : A →+* T := algebraMap A T
  let v : S := IsLocalization.Away.invSelf x
  let w : T := IsLocalization.Away.invSelf (f x)
  have hv : i x * v = 1 := IsLocalization.Away.mul_invSelf x
  have hw : k (f x) * w = 1 := IsLocalization.Away.mul_invSelf (f x)
  let F : S →+* T := IsLocalization.Away.map S T f x
  have hF (a : R) : F (i a) = k (f a) := IsLocalization.map_eq _ a
  have hFw : F v = w := by
    have hu := IsLocalization.map_units T (⟨f x, ⟨1, pow_one (f x)⟩⟩ : Submonoid.powers (f x))
    apply hu.mul_right_inj.mp
    have e := congrArg F hv
    rw [map_mul, hF, map_one] at e
    exact e.trans hw.symm
  have hD := map_ratio_ideal_of_le (Ideal.mem_map_of_mem f hx) hle
  obtain ⟨G, hG⟩ := hDfg
  have hrep (z : G) : ∃ (d : ℕ) (a : A), (z : T) = k a * w ^ d := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (f x)) (z : T)
    obtain ⟨n, hn⟩ := s.property
    change f x ^ n = (s : A) at hn
    have hh : (z : T) * k (f x) ^ n = k a := by
      simpa only [← map_pow, hn] using hs
    refine ⟨n, a, ?_⟩
    have e := congrArg (fun y : T => y * w ^ n) hh
    rwa [mul_assoc, ← mul_pow, hw, one_pow, mul_one] at e
  choose n a ha using hrep
  choose r hr using fun z : G => hdense (a z) (n z)
  let b (z : G) : S := i (r z) * v ^ n z
  let B := ratioChart I x
  let C := B ⊔ Algebra.adjoin R (Set.range b)
  have hBC : B ≤ C := le_sup_left
  have hC := map_ratio_ideal_of_le hx hBC
  have hb (z : G) : b z ∈ C := (show Algebra.adjoin R (Set.range b) ≤ C from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_range_self z))
  have hdelta (z : G) : F (b z) - z ∈ ratioChart aI (f x) := by
    let B' := ratioChart aI (f x)
    have hm := Ideal.mem_map_of_mem (algebraMap A B') (hr z)
    rw [Ideal.map_pow, map_ideal_ratioChart (Ideal.mem_map_of_mem f hx),
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    have he : F (b z) - z = (c : T) := by
      have hh := congrArg Subtype.val hc
      change k (f (r z) - a z) = k (f x) ^ n z * (c : T) at hh
      simp only [b, map_mul, map_pow, hF, hFw, ha z]
      rw [← sub_mul, ← map_sub, hh, mul_comm (k (f x) ^ n z), mul_assoc,
        ← mul_pow, hw, one_pow, mul_one]
    rw [he]
    exact c.property
  have hCD : ∀ c : C, F c ∈ D := by
    let F' : S →ₐ[R] T := AlgHom.mk' F fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hF,
        IsScalarTower.algebraMap_apply R A T]
    have hle' : C ≤ (D.restrictScalars R).comap F' := by
      apply sup_le
      · change ratioChart I x ≤ _
        rw [ratioChart_eq_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨y, hy, rfl⟩
        change F (i y * v) ∈ D
        rw [map_mul, hF, hFw]
        apply hle
        rw [ratioChart_eq_adjoin]
        exact Algebra.subset_adjoin ⟨f y, Ideal.mem_map_of_mem f hy, rfl⟩
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨z, rfl⟩
        change F (b z) ∈ D
        have hz : (z : T) ∈ D := hG ▸ Algebra.subset_adjoin z.property
        simpa only [sub_add_cancel] using D.add_mem (hle (hdelta z)) hz
    exact fun c => hle' c.property
  let E := Algebra.adjoin A (Set.range fun c : C => F c)
  have hE : ratioChart aI (f x) ≤ E := by
    let conv : A →ₗ[A] T :=
      { toFun := fun a => k a * w
        map_add' := fun a b => by rw [map_add, add_mul]
        map_smul' := fun a b => by simp [Algebra.smul_def, mul_assoc, k] }
    have hmap : aI ≤ E.toSubmodule.comap conv := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro y hy
      let z : B := ⟨i y * v, by
        change i y * v ∈ ratioChart I x
        rw [ratioChart_eq_adjoin]
        exact Algebra.subset_adjoin ⟨y, hy, rfl⟩⟩
      have he : F (i y * v) ∈ E :=
        Algebra.subset_adjoin (Set.mem_range_self (⟨z, hBC z.property⟩ : C))
      change k (f y) * w ∈ E
      simpa only [map_mul, hF, hFw] using he
    rw [ratioChart_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact hmap hy
  have hgen : E = D := le_antisymm (Algebra.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hCD)) (by
    rw [← hG, Algebra.adjoin_le_iff]
    intro z hz
    let z' : G := ⟨z, hz⟩
    have h₁ : F (b z') ∈ E := Algebra.subset_adjoin (Set.mem_range_self (⟨b z', hb z'⟩ : C))
    have h₂ : F (b z') - z ∈ E := hE (hdelta z')
    change z ∈ E
    simpa only [sub_sub_cancel] using E.sub_mem h₁ h₂)
  let g : C →+* D := (F.comp C.val.toRingHom).codRestrict D.toSubring hCD
  obtain ⟨hs, hi⟩ := compare_chart_quotients I C D F hF hCD hgen hC hD hdense hreflect 2
  have hCx : algebraMap R C x ∈ nonZeroDivisors C :=
    mem_nonZeroDivisors_iff_left.mpr fun y hy => by
      apply Subtype.val_injective
      have hu := IsLocalization.map_units S (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)
      exact hu.mul_right_eq_zero.mp (congrArg Subtype.val hy)
  have hCft : Algebra.FiniteType R C := by
    have hfB : B.FG := (reesAlgebra.fg hfg).map _
    have hfC : C.FG := hfB.sup (Subalgebra.fg_def.mpr ⟨_, Set.finite_range b, rfl⟩)
    exact (Subalgebra.fg_iff_finiteType C).mp hfC
  have hqx : g (algebraMap R C x) ∈ q := by
    rw [show g (algebraMap R C x) = algebraMap A D (f x) from Subtype.ext (hF x)]
    exact hq
  obtain ⟨hdom, -⟩ := isDVR_localized_of_parameter_sq g q (hJ.of_finiteType hCft)
    hCx hqx hs hi
  exact regularLocus_nonempty_of_chart C (q.comap g) (nonZeroDivisors.ne_zero
    (IsLocalization.nonZeroDivisors_le_comap (q.comap g).primeCompl _ hCx))

end DartLean.J2CompletionChart

namespace DartLean

open IsLocalRing J2CompletionChart

universe u

private theorem regularLocus_nonempty_of_isReduced_completion {R : Type u} [CommRing R]
    [IsLocalRing R] (hJ : IsJ2 R)
    (hred : IsReduced (AdicCompletion (maximalIdeal R) R)) : (regularLocus R).Nonempty := by
  let I := maximalIdeal R
  let A := AdicCompletion I R
  let f : R →+* A := algebraMap R A
  let aI := I.map f
  have hfg : I.FG := NotJ2.fg_maximalIdeal_of_isJ2 hJ
  have : IsLocalRing A := AdicCompletion.isLocalRing_of_fg hfg
  have : IsNoetherianRing A := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfg
  have : IsAdicComplete (maximalIdeal A) A := AdicCompletion.isAdicComplete_of_fg hfg
  have hquot (r : R) (a : A) (n : ℕ) :
      f r - a ∈ aI ^ n ↔ Submodule.Quotient.mk r = a.val n := by
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl
  have hdense (a : A) (n : ℕ) : ∃ r : R, f r - a ∈ aI ^ n := by
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
    exact ⟨r, (hquot r a n).2 hr⟩
  have hreflect (r : R) (n : ℕ) (hr : f r ∈ aI ^ n) : r ∈ I ^ n := by
    have hh := (hquot r 0 n).mp (by rwa [sub_zero])
    rwa [show (0 : A).val n = 0 from rfl, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul, Ideal.mul_top] at hh
  have hnak (n : ℕ) (h : I ^ n ≤ I ^ (n + 1)) : I ^ n = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I _ hfg.pow
      (by rw [Ideal.smul_eq_mul, ← pow_succ']; exact h)
      (by rw [ringJacobson_eq_maximalIdeal])
  by_cases hI : I = ⊥
  · have hf := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hI
    let : Field R := hf.toField
    exact ⟨_, FiniteJ0Models.bot_mem_regularLocus R⟩
  have hstrict (n : ℕ) : ¬ I ^ n ≤ I ^ (n + 1) := by
    intro hn
    have hzero : aI ^ n = ⊥ := by rw [← Ideal.map_pow, hnak n hn, Ideal.map_bot]
    have haI : aI = ⊥ := by
      refine eq_bot_iff.mpr fun a ha => Ideal.mem_bot.mpr (IsNilpotent.eq_zero ?_)
      exact ⟨n, Ideal.mem_bot.mp (hzero ▸ Ideal.pow_mem_pow ha n)⟩
    apply hI
    refine (pow_one I).symm.trans (hnak 1 ?_)
    rw [pow_one]
    intro r hr
    have hm := Ideal.mem_map_of_mem f hr
    change f r ∈ aI at hm
    rw [haI] at hm
    exact hreflect r 2 ((bot_le : (⊥ : Ideal A) ≤ aI ^ 2) hm)
  obtain ⟨x, hx, hpow⟩ := exists_generator_avoiding_next_pow I hfg hstrict
  have hAx : f x ∈ aI := Ideal.mem_map_of_mem f hx
  have hApow (n : ℕ) : (f x) ^ n ∉ aI ^ (n + 1) := fun h =>
    hpow n (hreflect (x ^ n) (n + 1) (by rwa [map_pow]))
  have hUJ : TauCeti.Ring.IsUniversallyJapanese A := by
    obtain ⟨_, h⟩ := J2LocalDomain.P_139_of_isAdicComplete A
    constructor
    intro B _ _ _ _
    exact (isN2_iff_isJapanese B).mp (IsN2.of_isJapanese (h B inferInstance inferInstance))
  let B := ratioChart aI (f x)
  have hBfg : B.FG := (reesAlgebra.fg (hfg.map f)).map _
  have : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType B).mp hBfg
  obtain ⟨D, hBD, hDfg, q, hq, hxq, hdom, hDVR⟩ :=
    exists_normalized_chart B (not_isUnit_ratioChart hAx hApow)
  exact regularLocus_nonempty_of_completed_chart I hJ hfg hx hdense hreflect D hBD hDfg q hxq

@[dart_ring_theorem]
theorem T_101870 {R : Type u} [Ring R] : P_134 R ∧ P_120 R → P_142 R := by
  rintro ⟨⟨hc, hJ⟩, ⟨_, hloc, hred⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsLocalRing R := hloc
  exact ⟨hc, regularLocus R, isClosed_compl_iff.mp (hJ R inferInstance),
    regularLocus_nonempty_of_isReduced_completion hJ hred, Set.Subset.rfl⟩

end DartLean
