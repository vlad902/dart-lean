module

public import DartLean.Slop.Injectivity.IkedaNakayama
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.RingTheorems.T_118
public import DartLean.Slop.RingTheorems.T_101036
public import DartLean.Slop.Injectivity.AbelianCSMinimalFactor
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

/-!
# IN rings with ACC on left and on right annihilators are mininjective

Everything is left-handed: `R` is a **left** IN ring (`P_106.left`) with ACC on left and on right
annihilators, and we prove that `R` is **right** mininjective (`P_179.right`).  `T_101917` is the
mirror statement.

Write `Z = Z(_R R)` for the left singular ideal; ACC on left annihilators makes it nilpotent
(Mewborn–Winton; Chatters–Hajarnavis, *Rings with Chain Conditions*, Theorem 1.6).  By
Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000), Theorem 5, a left IN
ring is left quasi-continuous, so `1 = e₁ + ⋯ + eₙ` with orthogonal primitive `eᵢ` and every
`R eᵢ` uniform; the summands are relatively injective (Mohamed–Müller, Proposition 2.10,
`IkedaNakayama.exists_mul_eq_of_annSplit`).  For a primitive `e` (with `f = 1 - e`):

* (`mem_singular_of_mul_eq_zero`) `c ∈ eRe` kills a nonzero element of `R e` on the right only if
  `c ∈ Z`;
* (`zLocal_of_column`) if `f R e ≠ 0`, every `c ∈ eRe ∖ Z` is left invertible in `eRe`, so `eRe`
  is local with radical `eRe ∩ Z`;
* (`central_of_column_eq_zero`) if `f R e = 0`, then also `e R f = 0` (this step uses both ACCs),
  so `e` is central;
* (`zLocal_of_central`) a central `e` with a minimal right ideal `kR ⊆ eR` again has `eRe` local
  with radical `eRe ∩ Z`.

Let `g` be the sum of the `eᵢ` whose corner is local with radical `eᵢReᵢ ∩ Z`.  The others are
central, so `g` is central, and every minimal right ideal lies in `gR`.  The ring `gRg` is
semiperfect with radical inside `Z`, hence semiprimary, so it is left dual by `T_101036_left`,
which gives right mininjectivity of `R`.
-/

@[expose] public section

universe u

namespace DartLean

namespace INAnnStructure

open IkedaNakayama MulOpposite

variable {R : Type u} [Ring R]

/-! ### Elementary lemmas -/

/-- A map `R a → R` given by `x a ↦ x b`, when `l(a) ⊆ l(b)`. -/
theorem exists_linearMap_span_singleton {a b : R} (hker : ∀ x, x * a = 0 → x * b = 0) :
    ∃ f : (Ideal.span {a} : Ideal R) →ₗ[R] R, ∀ (x : R) (hx : x * a ∈ Ideal.span {a}),
      f ⟨x * a, hx⟩ = x * b := by
  classical
  have hex : ∀ y : (Ideal.span {a} : Ideal R), ∃ r : R, r * a = y.val := fun y =>
    Ideal.mem_span_singleton'.mp y.property
  have hwd : ∀ r s : R, r * a = s * a → r * b = s * b := by
    intro r s h
    have := hker (r - s) (by rw [sub_mul, h, sub_self])
    rwa [sub_mul, sub_eq_zero] at this
  refine ⟨{ toFun := fun y => (hex y).choose * b
            map_add' := fun y z => ?_
            map_smul' := fun r y => ?_ }, fun x hx => ?_⟩
  · rw [← add_mul]
    apply hwd
    rw [add_mul, (hex y).choose_spec, (hex z).choose_spec, (hex (y + z)).choose_spec]
    rfl
  · simp only [RingHom.id_apply, smul_eq_mul]
    rw [← mul_assoc]
    apply hwd
    rw [mul_assoc, (hex y).choose_spec, (hex (r • y)).choose_spec]
    rfl
  · exact hwd _ _ (hex _).choose_spec

/-- **Relative injectivity, principal form** (Mohamed–Müller, Proposition 2.10): in a left IN ring,
if `a ∈ R e` and `b ∈ R (1 - e)` with `l(a) ⊆ l(b)`, then `b ∈ a R`. -/
theorem exists_eq_mul_of_relInj (hIN : P_106.left R) {e a b : R} (he : IsIdempotentElem e)
    (hae : a * e = a) (hbe : b * e = 0) (hker : ∀ x, x * a = 0 → x * b = 0) :
    ∃ c, b = a * c := by
  obtain ⟨f, hf⟩ := exists_linearMap_span_singleton hker
  have hXe : ∀ x ∈ (Ideal.span {a} : Ideal R), x * e = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, hae]
  have hφ : ∀ x : (Ideal.span {a} : Ideal R), (f x : R) * e = 0 := by
    intro x
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.property
    have hx : x = ⟨r * a, hr ▸ x.property⟩ := Subtype.ext hr.symm
    rw [hx, hf, mul_assoc, hbe, mul_zero]
  obtain ⟨c, hc⟩ := exists_mul_eq_of_annSplit (isAnnSplitRing_of_p106_left hIN) he hXe f hφ
  refine ⟨c, ?_⟩
  have hmem : 1 * a ∈ (Ideal.span {a} : Ideal R) := by
    rw [one_mul]; exact Ideal.mem_span_singleton_self a
  have h1 := hc ⟨1 * a, hmem⟩
  rw [hf] at h1
  simpa using h1

/-- **Uniform dichotomy.**  If `R e` is uniform and `c ∈ e R` kills a nonzero `w ∈ R e` on the
right, then `c` lies in the left singular ideal. -/
theorem mem_singular_of_mul_eq_zero {e c w : R}
    (hU : IsUniformSubmodule (Ideal.span {e} : Submodule R R))
    (hce : e * c = c) (hw : w * e = w) (hw0 : w ≠ 0) (hwc : w * c = 0) :
    c ∈ singularIdeal R := by
  rw [mem_singularIdeal]
  intro K hK
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  by_cases hke : k * e = 0
  · refine (Submodule.ne_bot_iff _).mpr ⟨k, Submodule.mem_inf.mpr ⟨?_, hkK⟩, hk0⟩
    rw [mem_leftAnnihilator_singleton, ← hce, ← mul_assoc, hke, zero_mul]
  · have h1 : (Ideal.span {k * e} : Submodule R R) ≤ Ideal.span {e} :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_left _ k (Ideal.mem_span_singleton_self e))
    have h2 : (Ideal.span {w} : Submodule R R) ≤ Ideal.span {e} :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨w, hw⟩)
    have hne := hU.2 _ _ h1 h2 (by simpa using hke) (by simpa using hw0)
    obtain ⟨v, ⟨hv1, hv2⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hv2
    refine (Submodule.ne_bot_iff _).mpr ⟨r * k, Submodule.mem_inf.mpr ⟨?_, K.smul_mem r hkK⟩, ?_⟩
    · rw [mem_leftAnnihilator_singleton]
      calc r * k * c = r * (k * e) * c := by
            rw [← mul_assoc r k e, mul_assoc (r * k) e c, hce]
        _ = s * w * c := by rw [hs]
        _ = 0 := by rw [mul_assoc, hwc, mul_zero]
    · intro h0
      apply hv0
      rw [← mul_assoc, h0, zero_mul]

/-- The left singular ideal is nilpotent under ACC on left annihilators (Mewborn–Winton). -/
theorem singular_isNilpotent (hl : P_89.left R) : IsNilpotent (singularIdeal R).asIdeal :=
  isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset hl)
    (fun _ ha r => (singularIdeal R).asIdeal.mul_mem_right r ha)
    (fun _ ha => mem_singularIdeal.mp ha)

theorem isNilpotent_of_mem_singular (hl : P_89.left R) {z : R} (hz : z ∈ singularIdeal R) :
    IsNilpotent z := by
  obtain ⟨n, hn⟩ := singular_isNilpotent hl
  refine ⟨n, ?_⟩
  have hmem := Ideal.pow_mem_pow ((TwoSidedIdeal.mem_asIdeal).mpr hz) n
  simpa [hn] using hmem

/-- A nilpotent element `z` of the corner `eRe` has `e - z` invertible in the corner. -/
theorem exists_corner_inv_sub_of_isNilpotent {e z : R} (he : IsIdempotentElem e)
    (hez : e * z = z) (hze : z * e = z) (hz : IsNilpotent z) :
    ∃ b : R, e * b = b ∧ b * e = b ∧ b * (e - z) = e ∧ (e - z) * b = e := by
  obtain ⟨u, hu⟩ := hz.isUnit_one_sub
  have h1 : (e - z) = (1 - z) * e := by rw [sub_mul, one_mul, hze]
  have h2 : (e - z) = e * (1 - z) := by rw [mul_sub, mul_one, hez]
  have h3 : e * (e - z) = e - z := by rw [mul_sub, he.eq, hez]
  have h4 : (e - z) * e = e - z := by rw [sub_mul, he.eq, hze]
  refine ⟨e * ↑u⁻¹ * e, by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq], ?_, ?_⟩
  · calc e * ↑u⁻¹ * e * (e - z) = e * ↑u⁻¹ * (e * (e - z)) := by rw [mul_assoc]
      _ = e * (↑u⁻¹ * (1 - z)) * e := by rw [h3, h1]; noncomm_ring
      _ = e := by rw [← hu, Units.inv_mul, mul_one, he.eq]
  · calc (e - z) * (e * ↑u⁻¹ * e) = ((e - z) * e) * ↑u⁻¹ * e := by noncomm_ring
      _ = e * ((1 - z) * ↑u⁻¹) * e := by rw [h4, h2]; noncomm_ring
      _ = e := by rw [← hu, Units.mul_inv, mul_one, he.eq]

/-- Stabilization of the chain `r(cⁿ)` from ACC on right annihilators. -/
theorem exists_rightAnn_pow_stable (hr : P_89.right R) (c : R) :
    ∃ N : ℕ, ∀ m : R, c ^ (N + 1) * m = 0 → c ^ N * m = 0 := by
  let f : ℕ → Set Rᵐᵒᵖ := fun n => {a | ∀ x ∈ ({op (c ^ n)} : Set Rᵐᵒᵖ), a * x = 0}
  have hann : ∀ n, ∃ X : Set Rᵐᵒᵖ, f n = {a | ∀ x ∈ X, a * x = 0} := fun n => ⟨_, rfl⟩
  have hmono : ∀ n, f n ⊆ f (n + 1) := by
    intro n a ha x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h := ha (op (c ^ n)) rfl
    have h' : c ^ n * a.unop = 0 := by
      have := congrArg unop h
      simpa using this
    apply unop_injective
    simp only [unop_mul, unop_op, unop_zero]
    rw [pow_succ', mul_assoc, h', mul_zero]
  obtain ⟨N, hN⟩ := hr f hann hmono
  refine ⟨N, fun m hm => ?_⟩
  have hmem : op m ∈ f (N + 1) := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    apply unop_injective
    simpa using hm
  have := hN hmem (op (c ^ N)) rfl
  have := congrArg unop this
  simpa using this


/-! ### Corners of primitive idempotents -/

/-- `e` has a *`Z`-local corner*: every element of `eRe` outside the left singular ideal is left
invertible inside `eRe`. -/
def ZLocal (e : R) : Prop :=
  ∀ c : R, e * c = c → c * e = c → c ∉ singularIdeal R →
    ∃ b, e * b = b ∧ b * e = b ∧ b * c = e

section Corner

variable {e : R} (hU : IsUniformSubmodule (Ideal.span {e} : Submodule R R))
include hU

/-- Right multiplication by `c ∈ e R ∖ Z` is injective on `R e`. -/
theorem eq_zero_of_mul_eq_zero {c w : R} (hce : e * c = c) (hc : c ∉ singularIdeal R)
    (hw : w * e = w) (hwc : w * c = 0) : w = 0 := by
  by_contra hw0
  exact hc (mem_singular_of_mul_eq_zero hU hce hw hw0 hwc)

/-- **Left divisibility of a Peirce column.**  For `c ∈ eRe ∖ Z`, `(1 - e) R e = (1 - e) R e · c`. -/
theorem exists_eq_mul_of_column (hIN : P_106.left R) (he : IsIdempotentElem e) {c y : R}
    (hce : e * c = c) (hec : c * e = c) (hc : c ∉ singularIdeal R)
    (hey : e * y = 0) (hye : y * e = y) :
    ∃ y', e * y' = 0 ∧ y' * e = y' ∧ y = y' * c := by
  classical
  have hinj : ∀ w, w * e = w → w * c = 0 → w = 0 := fun w hw hwc =>
    eq_zero_of_mul_eq_zero hU hce hc hw hwc
  have huniq : ∀ w₁ w₂ : R, w₁ * e = w₁ → w₂ * e = w₂ → w₁ * c = w₂ * c → w₁ = w₂ := by
    intro w₁ w₂ h₁ h₂ h
    have := hinj (w₁ - w₂) (by rw [sub_mul, h₁, h₂]) (by rw [sub_mul, h, sub_self])
    exact sub_eq_zero.mp this
  let X : Ideal R :=
    { carrier := {t | t * e = 0 ∧ ∃ w, t * y = w * c}
      add_mem' := by
        rintro a b ⟨ha, w₁, hw₁⟩ ⟨hb, w₂, hw₂⟩
        exact ⟨by rw [add_mul, ha, hb, add_zero], w₁ + w₂, by rw [add_mul, add_mul, hw₁, hw₂]⟩
      zero_mem' := ⟨zero_mul e, 0, by rw [zero_mul, zero_mul]⟩
      smul_mem' := by
        rintro r a ⟨ha, w, hw⟩
        exact ⟨by rw [smul_eq_mul, mul_assoc, ha, mul_zero], r * w,
          by rw [smul_eq_mul, mul_assoc, hw, mul_assoc]⟩ }
  have hXmem : ∀ t : X, t.val * e = 0 ∧ ∃ w, t.val * y = w * c := fun t => t.property
  let W : X → R := fun t => (hXmem t).2.choose * e
  have hWe : ∀ t, W t * e = W t := fun t => by simp only [W, mul_assoc, he.eq]
  have hWc : ∀ t, W t * c = t.val * y := fun t => by
    simp only [W, mul_assoc, hce]
    exact (hXmem t).2.choose_spec.symm
  let φ : X →ₗ[R] R :=
    { toFun := W
      map_add' := fun t₁ t₂ => huniq _ _ (hWe _) (by rw [add_mul, hWe, hWe])
        (by rw [hWc, add_mul, hWc, hWc]; exact add_mul _ _ _)
      map_smul' := fun r t => huniq _ _ (hWe _) (by rw [smul_eq_mul, mul_assoc, hWe])
        (by rw [hWc, smul_eq_mul, mul_assoc, hWc]; exact mul_assoc _ _ _) }
  have hXe : ∀ t ∈ X, t * (1 - e) = t := fun t ht => by
    rw [mul_sub, mul_one, ht.1, sub_zero]
  have hφ : ∀ t : X, (φ t : R) * (1 - e) = 0 := fun t => by
    change W t * (1 - e) = 0
    rw [mul_sub, mul_one, hWe, sub_self]
  obtain ⟨x, hx⟩ := exists_mul_eq_of_annSplit (isAnnSplitRing_of_p106_left hIN) he.one_sub
    hXe φ hφ
  set x' := (1 - e) * x * e with hx'
  have htx : ∀ t : X, t.val * x' = W t := by
    intro t
    have h1 : t.val * x' = (t.val * (1 - e)) * x * e := by rw [hx']; noncomm_ring
    rw [h1, hXe t.val t.property, ← hx t]
    exact hWe t
  have hex' : e * x' = 0 := by
    rw [hx', ← mul_assoc, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul, zero_mul]
  have hx'e : x' * e = x' := by rw [hx', mul_assoc, he.eq]
  set z := y - x' * c with hz
  have hez : e * z = 0 := by rw [hz, mul_sub, hey, ← mul_assoc, hex', zero_mul, sub_self]
  have hze : z * e = z := by rw [hz, sub_mul, hye, mul_assoc, hec]
  have hz0 : z = 0 := by
    by_contra hz0
    have hc0 : c ≠ 0 := fun h => hc (h ▸ (singularIdeal R).zero_mem)
    have h1 : (Ideal.span {z} : Submodule R R) ≤ Ideal.span {e} :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨z, hze⟩)
    have h2 : (Ideal.span {c} : Submodule R R) ≤ Ideal.span {e} :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨c, hec⟩)
    have hne := hU.2 _ _ h1 h2 (by simpa using hz0) (by simpa using hc0)
    obtain ⟨v, ⟨hv1, hv2⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hv1
    obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp hv2
    set t := s * (1 - e) with ht
    have htz : t * z = v := by
      rw [ht, mul_assoc, sub_mul, one_mul, hez, sub_zero, hs]
    have hty : t * y = (s' + t * x') * c := by
      have : y = z + x' * c := by rw [hz]; abel
      rw [this, mul_add, htz, ← hs']
      simp only [ht]
      noncomm_ring
    have htX : t ∈ X := ⟨by rw [ht, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero],
      _, hty⟩
    have h3 := htx ⟨t, htX⟩
    have h4 := hWc ⟨t, htX⟩
    have : t * z = 0 := by
      rw [hz, mul_sub, ← mul_assoc]
      change t * y - t * x' * c = 0
      rw [h3, h4, sub_self]
    exact hv0 (htz ▸ this)
  exact ⟨x', hex', hx'e, by rw [← sub_eq_zero, ← hz, hz0]⟩

/-- **Local corner** (non-sink case).  If `(1 - e) R e ≠ 0`, the corner `eRe` is `Z`-local. -/
theorem zLocal_of_column (hIN : P_106.left R) (hl : P_89.left R) (he : IsIdempotentElem e)
    {y : R} (hey : e * y = 0) (hye : y * e = y) (hy0 : y ≠ 0) : ZLocal e := by
  intro c hec hce hc
  obtain ⟨y', hey', hy'e, hyy'⟩ := exists_eq_mul_of_column hU hIN he hec hce hc hey hye
  have hl' : ∀ t, t * y = 0 → t * y' = 0 := fun t ht =>
    eq_zero_of_mul_eq_zero hU hec hc (by rw [mul_assoc, hy'e]) (by rw [mul_assoc, ← hyy', ht])
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    (hIN (Ideal.span {1 - e}) (Ideal.span {1 - e + y}) y').mp (by
      intro x hx
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hx).1
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hx).2
      have hte : t * y = 0 := by
        have h1 : x * e = 0 := by rw [← hs, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
        have h2 : x * e = t * y := by
          rw [← ht, mul_assoc, add_mul, sub_mul, one_mul, he.eq, sub_self, zero_add, hye]
        rw [← h2, h1]
      have hx' : x = t * (1 - e) := by rw [← ht, mul_add, hte, add_zero]
      rw [hx', mul_assoc, sub_mul, one_mul, hey', sub_zero]
      exact hl' t hte)
  have hp' : (1 - e) * p = 0 := hp _ (Ideal.mem_span_singleton_self _)
  have hq' : (1 - e + y) * q = 0 := hq _ (Ideal.mem_span_singleton_self _)
  have hy'q : y' = y * (-q) := by
    have h1 : (1 - e) * y' = y' := by rw [sub_mul, one_mul, hey', sub_zero]
    rw [← h1, hpq, mul_add, hp', zero_add, mul_neg]
    rw [add_mul] at hq'
    exact eq_neg_of_add_eq_zero_left hq'
  set d := e * (-q) * e with hd
  have hyd : y * d = y' := by
    rw [hd, ← mul_assoc, ← mul_assoc, hye, ← hy'q, hy'e]
  have hed : e * d = d := by rw [hd, ← mul_assoc, ← mul_assoc, he.eq]
  have hde : d * e = d := by rw [hd, mul_assoc, he.eq]
  have hcorner1 : e * (e - d * c) = e - d * c := by rw [mul_sub, he.eq, ← mul_assoc, hed]
  have hcorner2 : (e - d * c) * e = e - d * c := by rw [sub_mul, he.eq, mul_assoc, hce]
  have hkill : y * (e - d * c) = 0 := by
    rw [mul_sub, hye, ← mul_assoc, hyd, ← hyy', sub_self]
  have hZ := mem_singular_of_mul_eq_zero hU hcorner1 hye hy0 hkill
  obtain ⟨b, heb, hbe, hb, -⟩ := exists_corner_inv_sub_of_isNilpotent he hcorner1 hcorner2
    (isNilpotent_of_mem_singular hl hZ)
  rw [sub_sub_cancel] at hb
  refine ⟨b * d, by rw [← mul_assoc, heb], by rw [mul_assoc, hde], by rw [mul_assoc, hb]⟩

/-- **Right divisibility of a Peirce row.**  For `c ∈ eRe ∖ Z`, `e R (1 - e) = c · e R (1 - e)`. -/
theorem exists_eq_mul_of_row (hIN : P_106.left R) (he : IsIdempotentElem e) {c m : R}
    (hce : e * c = c) (hec : c * e = c) (hc : c ∉ singularIdeal R)
    (hem : e * m = m) (hme : m * e = 0) :
    ∃ x, e * x = x ∧ x * e = 0 ∧ m = c * x := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_mul_of_relInj hIN he hec hme (by
    intro x hx
    have h1 : x * e = 0 := eq_zero_of_mul_eq_zero hU hce hc (by rw [mul_assoc, he.eq])
      (by rw [mul_assoc, hce, hx])
    rw [← hem, ← mul_assoc, h1, zero_mul])
  refine ⟨e * x₀ * (1 - e), by rw [← mul_assoc, ← mul_assoc, he.eq], ?_, ?_⟩
  · rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, hec, ← hx₀, mul_sub, mul_one, hme, sub_zero]

/-- Left multiplication by `c ∈ eRe ∖ Z` is injective on `e R (1 - e)` (uses ACC on right
annihilators). -/
theorem eq_zero_of_row (hIN : P_106.left R) (hr : P_89.right R) (he : IsIdempotentElem e)
    {c m : R} (hce : e * c = c) (hec : c * e = c) (hc : c ∉ singularIdeal R)
    (hem : e * m = m) (hme : m * e = 0) (hcm : c * m = 0) : m = 0 := by
  obtain ⟨N, hN⟩ := exists_rightAnn_pow_stable hr c
  have hdiv : ∀ n : ℕ, ∀ m : R, e * m = m → m * e = 0 →
      ∃ m', e * m' = m' ∧ m' * e = 0 ∧ m = c ^ n * m' := by
    intro n
    induction n with
    | zero => intro m h1 h2; exact ⟨m, h1, h2, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro m h1 h2
      obtain ⟨m₁, h₁, h₂, rfl⟩ := ih m h1 h2
      obtain ⟨x, hx₁, hx₂, rfl⟩ := exists_eq_mul_of_row hU hIN he hce hec hc h₁ h₂
      exact ⟨x, hx₁, hx₂, by rw [pow_succ, mul_assoc]⟩
  obtain ⟨m', -, -, rfl⟩ := hdiv N m hem hme
  rw [hN m' (by rw [pow_succ', mul_assoc, hcm])]

omit hU in
/-- A nonzero `x₀` can be multiplied on the left by a product of elements of `S` into a nonzero
element killed by `S`, when long products of elements of `S` vanish. -/
theorem exists_killed {S : Set R} {n : ℕ}
    (hn : ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = n → l.prod = 0) {x₀ : R} (hx₀ : x₀ ≠ 0) :
    ∃ l : List R, (∀ a ∈ l, a ∈ S) ∧ l.prod * x₀ ≠ 0 ∧ ∀ a ∈ S, a * (l.prod * x₀) = 0 := by
  by_cases h : ∀ a ∈ S, a * x₀ = 0
  · exact ⟨[], by simp, by simpa using hx₀, by simpa using h⟩
  · push Not at h
    obtain ⟨l, hl, ⟨a, ha, hax⟩, hab⟩ := SemiprimaryINDual.exists_deep_left hn h
    refine ⟨a :: l, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hl b hb
    · rwa [List.prod_cons, mul_assoc]
    · intro b hb
      rw [List.prod_cons, mul_assoc]
      exact hab b hb a ha

omit hU in
theorem mul_prod_mul_eq {S : Set R} (hS : ∀ a ∈ S, e * a = a) {x : R} (hx : e * x = x) :
    ∀ l : List R, (∀ a ∈ l, a ∈ S) → e * (l.prod * x) = l.prod * x
  | [], _ => by simpa using hx
  | a :: t, hl => by
    rw [List.prod_cons, mul_assoc, ← mul_assoc, hS a (hl a (by simp))]

/-- **A sink idempotent is central.**  If `(1 - e) R e = 0` then also `e R (1 - e) = 0` (uses both
annihilator chain conditions). -/
theorem row_eq_zero_of_column_eq_zero (hIN : P_106.left R) (hl : P_89.left R)
    (hr : P_89.right R) (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hcol : ∀ y, e * y = 0 → y * e = y → y = 0) {m₀ : R} (hem₀ : e * m₀ = m₀)
    (hm₀e : m₀ * e = 0) : m₀ = 0 := by
  by_contra hm₀
  set S : Set R := {a | e * a = a ∧ a * e = a ∧ a ∈ singularIdeal R} with hS
  obtain ⟨n, hn⟩ := singular_isNilpotent hl
  have hprod : ∀ l : List R, (∀ a ∈ l, a ∈ S) → l.length = n → l.prod = 0 := by
    intro l hl hlen
    have := SemiprimaryINDual.list_prod_mem_pow (I := (singularIdeal R).asIdeal) l
      (fun a ha => TwoSidedIdeal.mem_asIdeal.mpr (hl a ha).2.2)
    rw [hlen, hn, Submodule.zero_eq_bot, Submodule.mem_bot] at this
    exact this
  have hSe : ∀ a ∈ S, e * a = a := fun a ha => ha.1
  obtain ⟨l₁, hl₁, hm0, hmS⟩ := exists_killed hprod hm₀
  set m := l₁.prod * m₀
  have hem : e * m = m := mul_prod_mul_eq hSe hem₀ l₁ hl₁
  have hme : m * e = 0 := by simp only [m, mul_assoc, hm₀e, mul_zero]
  obtain ⟨l₂, hl₂, hx0, hxS⟩ := exists_killed hprod he0
  set x := l₂.prod * e
  have hex : e * x = x := mul_prod_mul_eq hSe he.eq l₂ hl₂
  have hxe : x * e = x := by simp only [x, mul_assoc, he.eq]
  have hcorner : ∀ r : R, e * (r * e) = r * e := by
    intro r
    have := hcol ((1 - e) * r * e) (by rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, he.eq,
      sub_self, zero_mul, zero_mul]) (by rw [mul_assoc, he.eq])
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at this
    rw [← mul_assoc, this]
  obtain ⟨c', hc'⟩ := exists_eq_mul_of_relInj hIN he.one_sub
    (by rw [mul_sub, mul_one, hme, sub_zero]) (by rw [mul_sub, mul_one, hxe, sub_self]) (by
      intro r hrm
      have hre : r * e * m = 0 := by rw [mul_assoc, hem, hrm]
      have hZ : r * e ∈ singularIdeal R := by
        by_contra hZ
        exact hm0 (eq_zero_of_row hU hIN hr he (hcorner r) (by rw [mul_assoc, he.eq]) hZ hem
          hme hre)
      have := hxS (r * e) ⟨hcorner r, by rw [mul_assoc, he.eq], hZ⟩
      rw [mul_assoc, hex] at this
      exact this)
  apply hx0
  have hcol' := hcol ((1 - e) * c' * e) (by rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one,
    he.eq, sub_self, zero_mul, zero_mul]) (by rw [mul_assoc, he.eq])
  calc x = x * e := hxe.symm
    _ = m * c' * e := by rw [hc']
    _ = m * ((1 - e) * c' * e) := by
      rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hme, sub_zero]
    _ = 0 := by rw [hcol', mul_zero]

/-- A central idempotent `e` whose `e R` contains a minimal right ideal `k R` has a `Z`-local
corner. -/
theorem zLocal_of_central (hl : P_89.left R) (he : IsIdempotentElem e)
    (hcent : ∀ r, e * r = r * e) {k : R} (hek : e * k = k) (hk0 : k ≠ 0)
    (hmin : ∀ x, k * x ≠ 0 → ∃ d, k * x * d = k) : ZLocal e := by
  have he0 : e ≠ 0 := fun h => hk0 (by rw [← hek, h, zero_mul])
  have hke : k * e = k := by rw [← hcent, hek]
  have hrinv : ∀ c, e * c = c → c * e = c → c ∉ singularIdeal R →
      ∃ d, e * d = d ∧ d * e = d ∧ c * d = e := by
    intro c hec hce hc
    have hkc : k * c ≠ 0 := fun h => hc (mem_singular_of_mul_eq_zero hU hec hke hk0 h)
    obtain ⟨d₀, hd₀⟩ := hmin c hkc
    set d₁ := e * d₀ * e
    have hd₁e : e * d₁ = d₁ := by simp only [d₁, ← mul_assoc, he.eq]
    have hd₁e' : d₁ * e = d₁ := by simp only [d₁, mul_assoc, he.eq]
    have h1 : e * (e - c * d₁) = e - c * d₁ := by rw [mul_sub, he.eq, ← mul_assoc, hec]
    have h2 : (e - c * d₁) * e = e - c * d₁ := by rw [sub_mul, he.eq, mul_assoc, hd₁e']
    have hkill : k * (e - c * d₁) = 0 := by
      have : k * (c * d₁) = k := by
        simp only [d₁]
        calc k * (c * (e * d₀ * e)) = (k * (c * e)) * d₀ * e := by noncomm_ring
          _ = k := by rw [hce, hd₀, hke]
      rw [mul_sub, hke, this, sub_self]
    have hZ := mem_singular_of_mul_eq_zero hU h1 hke hk0 hkill
    obtain ⟨b, heb, hbe, -, hb⟩ := exists_corner_inv_sub_of_isNilpotent he h1 h2
      (isNilpotent_of_mem_singular hl hZ)
    rw [sub_sub_cancel] at hb
    exact ⟨d₁ * b, by rw [← mul_assoc, hd₁e], by rw [mul_assoc, hbe], by rw [← mul_assoc, hb]⟩
  intro c hec hce hc
  obtain ⟨d, hed, hde, hcd⟩ := hrinv c hec hce hc
  have hd : d ∉ singularIdeal R := by
    intro hd
    have heZ : e ∈ singularIdeal R := hcd ▸ TwoSidedIdeal.mul_mem_left _ c d hd
    obtain ⟨n, hn⟩ := isNilpotent_of_mem_singular hl heZ
    exact he0 (by rw [← he.pow_succ_eq n, pow_succ, hn, zero_mul])
  obtain ⟨d', hed', -, hdd'⟩ := hrinv d hed hde hd
  have hcd' : c = d' := by
    calc c = c * e := hce.symm
      _ = c * d * d' := by rw [mul_assoc, hdd']
      _ = d' := by rw [hcd, hed']
  exact ⟨d, hed, hde, by rw [hcd', hdd']⟩

end Corner


/-- Every primitive idempotent of a left IN ring with ACC on left and right annihilators either
has a `Z`-local corner or is central. -/
theorem zLocal_or_central (hIN : P_106.left R) (hl : P_89.left R) (hr : P_89.right R) {e : R}
    (hprim : TauCeti.IsPrimitiveIdempotent e)
    (hU : IsUniformSubmodule (Ideal.span {e} : Submodule R R)) :
    ZLocal e ∨ ∀ r, e * r = r * e := by
  have he := hprim.isIdempotentElem
  by_cases h : ∃ y, e * y = 0 ∧ y * e = y ∧ y ≠ 0
  · obtain ⟨y, h1, h2, h3⟩ := h
    exact Or.inl (zLocal_of_column hU hIN hl he h1 h2 h3)
  · push Not at h
    have hcol : ∀ y, e * y = 0 → y * e = y → y = 0 := fun y h1 h2 => h y h1 h2
    have hrow : ∀ m, e * m = m → m * e = 0 → m = 0 := fun m h1 h2 =>
      row_eq_zero_of_column_eq_zero hU hIN hl hr he hprim.ne_zero hcol h1 h2
    refine Or.inr fun r => ?_
    have h1 := hcol ((1 - e) * r * e) (by rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, he.eq,
      sub_self, zero_mul, zero_mul]) (by rw [mul_assoc, he.eq])
    have h2 := hrow (e * r * (1 - e)) (by rw [← mul_assoc, ← mul_assoc, he.eq])
      (by rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero])
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h1
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    rw [h2, h1]

/-- A `Z`-local corner satisfies the one-sided local-ring dichotomy. -/
theorem leftInv_dichotomy (hl : P_89.left R) {e : R} (he : IsIdempotentElem e) (hz : ZLocal e)
    (a : R) (hea : e * a = a) (hae : a * e = a) :
    (∃ b : R, e * b = b ∧ b * e = b ∧ b * a = e) ∨
      (∃ b : R, e * b = b ∧ b * e = b ∧ b * (e - a) = e) := by
  by_cases ha : a ∈ singularIdeal R
  · obtain ⟨b, h1, h2, h3, -⟩ :=
      exists_corner_inv_sub_of_isNilpotent he hea hae (isNilpotent_of_mem_singular hl ha)
    exact Or.inr ⟨b, h1, h2, h3⟩
  · exact Or.inl (hz a hea hae ha)

/-! ### Lists of orthogonal idempotents -/

theorem mul_sum_eq_zero {a : R} : ∀ l : List R, (∀ c ∈ l, a * c = 0) → a * l.sum = 0
  | [], _ => by simp
  | c :: t, h => by
    rw [List.sum_cons, mul_add, h c (by simp), mul_sum_eq_zero t (fun d hd => h d (by simp [hd])),
      add_zero]

theorem sum_mul_eq_zero {a : R} : ∀ l : List R, (∀ c ∈ l, c * a = 0) → l.sum * a = 0
  | [], _ => by simp
  | c :: t, h => by
    rw [List.sum_cons, add_mul, h c (by simp), sum_mul_eq_zero t (fun d hd => h d (by simp [hd])),
      add_zero]

theorem mul_sum_mul_eq_zero {y x : R} : ∀ l : List R, (∀ b ∈ l, y * b * x = 0) →
    y * l.sum * x = 0
  | [], _ => by simp
  | c :: t, h => by
    rw [List.sum_cons, mul_add, add_mul, h c (by simp),
      mul_sum_mul_eq_zero t (fun d hd => h d (by simp [hd])), add_zero]

theorem mul_sum_of_mem : ∀ {l : List R}, (∀ a ∈ l, IsIdempotentElem a) →
    l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) →
    ∀ a ∈ l, a * l.sum = a ∧ l.sum * a = a
  | [], _, _, a, ha => by simp at ha
  | c :: t, hid, hpw, a, ha => by
    rw [List.pairwise_cons] at hpw
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨?_, ?_⟩
      · rw [mul_add, (hid a (by simp)).eq,
          mul_sum_eq_zero t (fun d hd => (hpw.1 d hd).1), add_zero]
      · rw [add_mul, (hid a (by simp)).eq,
          sum_mul_eq_zero t (fun d hd => (hpw.1 d hd).2), add_zero]
    · obtain ⟨h1, h2⟩ := mul_sum_of_mem (fun d hd => hid d (by simp [hd])) hpw.2 a ha
      refine ⟨?_, ?_⟩
      · rw [mul_add, (hpw.1 a ha).2, zero_add, h1]
      · rw [add_mul, (hpw.1 a ha).1, zero_add, h2]

theorem sum_filter_add_sum_filter_not (p : R → Prop) [DecidablePred p] :
    ∀ l : List R, (l.filter (fun a => p a)).sum + (l.filter (fun a => ¬ p a)).sum = l.sum
  | [] => by simp
  | c :: t => by
    have ih := sum_filter_add_sum_filter_not p t
    by_cases hc : p c
    · rw [List.filter_cons_of_pos (by simpa using hc), List.filter_cons_of_neg (by simpa using hc),
        List.sum_cons, List.sum_cons, ← ih]
      abel
    · rw [List.filter_cons_of_neg (by simpa using hc), List.filter_cons_of_pos (by simpa using hc),
        List.sum_cons, List.sum_cons, ← ih]
      abel

theorem sum_central : ∀ l : List R, (∀ a ∈ l, ∀ r, a * r = r * a) → ∀ r, l.sum * r = r * l.sum
  | [], _, r => by simp
  | c :: t, h, r => by
    rw [List.sum_cons, add_mul, mul_add, h c (by simp) r,
      sum_central t (fun d hd => h d (by simp [hd])) r]

theorem sum_mem_singular : ∀ l : List R, (∀ a ∈ l, a ∈ singularIdeal R) →
    l.sum ∈ singularIdeal R
  | [], _ => by simp
  | c :: t, h => by
    rw [List.sum_cons]
    exact (singularIdeal R).add_mem (h c (by simp))
      (sum_mem_singular t (fun d hd => h d (by simp [hd])))

/-! ### Essentiality tested on uniform summands -/

/-- If `1 = Σ b` with every `R b` uniform, and the left annihilator of `x` meets each `R b`
nontrivially, then `x` is left singular. -/
theorem mem_singular_of_forall_summand {l : List R} (hsum : l.sum = 1)
    (hU : ∀ b ∈ l, IsUniformSubmodule (Ideal.span {b} : Submodule R R)) {x : R}
    (hx : ∀ b ∈ l, ∃ w, w * b = w ∧ w ≠ 0 ∧ w * x = 0) : x ∈ singularIdeal R := by
  have key : ∀ l' : List R, (∀ b ∈ l', IsUniformSubmodule (Ideal.span {b} : Submodule R R) ∧
      ∃ w, w * b = w ∧ w ≠ 0 ∧ w * x = 0) →
      ∀ k : R, k ≠ 0 → ∃ r, r * k ≠ 0 ∧ ∀ b ∈ l', r * k * b * x = 0 := by
    intro l'
    induction l' with
    | nil => intro _ k hk; exact ⟨1, by rwa [one_mul], by simp⟩
    | cons b t ih =>
      intro h k hk
      obtain ⟨r₁, hr₁, ht⟩ := ih (fun d hd => h d (by simp [hd])) k hk
      obtain ⟨hUb, w, hwb, hw0, hwx⟩ := h b (by simp)
      by_cases hb : r₁ * k * b * x = 0
      · refine ⟨r₁, hr₁, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hb
        · exact ht d hd
      · have hkb : r₁ * k * b ≠ 0 := fun h0 => hb (by rw [h0, zero_mul])
        have h1 : (Ideal.span {r₁ * k * b} : Submodule R R) ≤ Ideal.span {b} :=
          (Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))
        have h2 : (Ideal.span {w} : Submodule R R) ≤ Ideal.span {b} :=
          (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨w, hwb⟩)
        have hne := hUb.2 _ _ h1 h2 (by simpa using hkb) (by simpa using hw0)
        obtain ⟨v, ⟨hv1, hv2⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hv1
        obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp hv2
        refine ⟨s * r₁, fun h0 => hv0 ?_, fun d hd => ?_⟩
        · rw [← hs, show s * (r₁ * k * b) = s * r₁ * k * b by noncomm_ring, h0, zero_mul]
        · rcases List.mem_cons.mp hd with rfl | hd
          · calc s * r₁ * k * d * x = s * (r₁ * k * d) * x := by noncomm_ring
              _ = s' * w * x := by rw [hs, hs']
              _ = 0 := by rw [mul_assoc, hwx, mul_zero]
          · calc s * r₁ * k * d * x = s * (r₁ * k * d * x) := by noncomm_ring
              _ = 0 := by rw [ht d hd, mul_zero]
  rw [mem_singularIdeal]
  intro K hK
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨r, hr, hrb⟩ := key l (fun b hb => ⟨hU b hb, hx b hb⟩) k hk0
  refine (Submodule.ne_bot_iff _).mpr ⟨r * k, Submodule.mem_inf.mpr ⟨?_, K.smul_mem r hkK⟩, hr⟩
  rw [mem_leftAnnihilator_singleton]
  have := mul_sum_mul_eq_zero l hrb
  rwa [hsum, mul_one] at this

/-- For `a` a primitive idempotent with `Z`-local corner in a complete orthogonal family of
primitive idempotents with uniform `R b`, `J(R) a ⊆ Z`. -/
theorem mul_mem_singular_of_mem_jacobson (hIN : P_106.left R) {l : List R}
    (hprim : ∀ a ∈ l, TauCeti.IsPrimitiveIdempotent a)
    (hpw : l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0)) (hsum : l.sum = 1)
    (hU : ∀ b ∈ l, IsUniformSubmodule (Ideal.span {b} : Submodule R R))
    {a : R} (ha : a ∈ l) (hz : ZLocal a) {x : R} (hx : x ∈ Ring.jacobson R) :
    x * a ∈ singularIdeal R := by
  have hai := (hprim a ha).isIdempotentElem
  have hJ : ∀ y z : R, y * x * z ∈ Ring.jacobson R := fun y z =>
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx)
  refine mem_singular_of_forall_summand hsum hU fun b hb => ?_
  by_cases hba : b = a
  · subst hba
    have haxa : b * x * b ∈ singularIdeal R := by
      by_contra hn
      obtain ⟨d, -, -, hd⟩ := hz (b * x * b) (by rw [← mul_assoc, ← mul_assoc, hai.eq])
        (by rw [mul_assoc, hai.eq]) hn
      have hbJ : b ∈ Ring.jacobson R := by
        rw [← hd, ← mul_assoc, ← mul_assoc]
        exact hJ _ _
      exact (hprim b hb).ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson hai hbJ)
    have hess := mem_singularIdeal.mp haxa
    have hne := hess (Ideal.span {b}) (by simpa using (hprim b hb).ne_zero)
    obtain ⟨w, ⟨hw1, hw2⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hw2
    have hwk : s * b * (b * x * b) = 0 := mem_leftAnnihilator_singleton.mp hw1
    refine ⟨s * b, by rw [mul_assoc, hai.eq], hw0, ?_⟩
    calc s * b * (x * b) = s * b * (b * x * b) := by
          rw [show s * b * (b * x * b) = s * (b * b) * (x * b) by noncomm_ring, hai.eq]
      _ = 0 := hwk
  · have hbi := (hprim b hb).isIdempotentElem
    have horth : a * b = 0 ∧ b * a = 0 := by
      have : Std.Symm (fun a b : R => a * b = 0 ∧ b * a = 0) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
      exact hpw.forall ha hb (Ne.symm hba)
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := exists_eq_mul_of_relInj hIN hai (a := b * x * a) (b := b)
      (by rw [mul_assoc, hai.eq]) horth.2 (by
        intro s hs
        by_contra hsb
        exact hcon (s * b) (by rw [mul_assoc, hbi.eq]) hsb
          (by rw [mul_assoc, ← mul_assoc b, ← mul_assoc, mul_assoc s (b * x) a, hs]))
    have hbJ : b ∈ Ring.jacobson R := by
      rw [hc, mul_assoc]
      exact hJ _ _
    exact (hprim b hb).ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson hbi hbJ)


/-! ### The semiprimary block -/

theorem corner_val_sum {g : R} (hg : IsIdempotentElem g) :
    ∀ L : List hg.Corner, (L.sum).val = (L.map (fun x : hg.Corner => x.val)).sum
  | [] => rfl
  | c :: t => by
    simp only [List.sum_cons, List.map_cons]
    rw [← corner_val_sum hg t]
    rfl

theorem sum_mul_eq_self {x : R} : ∀ L : List R, (∀ a ∈ L, a * x = a) → L.sum * x = L.sum
  | [], _ => by simp
  | c :: t, h => by
    rw [List.sum_cons, add_mul, h c (by simp), sum_mul_eq_self t (fun d hd => h d (by simp [hd]))]

theorem mul_sum_mem_singular {y : R} : ∀ L : List R, (∀ a ∈ L, y * a ∈ singularIdeal R) →
    y * L.sum ∈ singularIdeal R
  | [], _ => by simp
  | c :: t, h => by
    rw [List.sum_cons, mul_add]
    exact (singularIdeal R).add_mem (h c (by simp))
      (mul_sum_mem_singular t (fun d hd => h d (by simp [hd])))

/-- The corner `gRg` at the sum `g` of the `Z`-local members of a complete orthogonal family of
primitive idempotents is semiprimary: it is semiperfect (its `1` is a sum of local idempotents),
and its radical lies in the nilpotent ideal `Z`. -/
theorem isSemiprimaryRing_corner (hIN : P_106.left R) (hl : P_89.left R) {l : List R}
    (hprim : ∀ a ∈ l, TauCeti.IsPrimitiveIdempotent a)
    (hpw : l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0)) (hsum : l.sum = 1)
    (hU : ∀ b ∈ l, IsUniformSubmodule (Ideal.span {b} : Submodule R R))
    {lL : List R} (hsub : lL.Sublist l) (hz : ∀ a ∈ lL, ZLocal a)
    {g : R} (hgdef : g = lL.sum) (hg : IsIdempotentElem g) : IsSemiprimaryRing hg.Corner := by
  have hpwL := hpw.sublist hsub
  have hidL : ∀ a ∈ lL, IsIdempotentElem a := fun a ha =>
    (hprim a (hsub.subset ha)).isIdempotentElem
  have hag : ∀ a ∈ lL, a * g = a ∧ g * a = a := by
    subst hgdef; exact mul_sum_of_mem hidL hpwL
  have hmem : ∀ a ∈ lL, a ∈ Subsemigroup.corner g := fun a ha =>
    (Subsemigroup.mem_corner_iff hg).mpr ⟨(hag a ha).2, (hag a ha).1⟩
  let lA : List hg.Corner := lL.attach.map (fun a => ⟨a.val, hmem a.val a.property⟩)
  refine ⟨?_, ?_⟩
  · apply isSemisimpleRing_quotient_of_sum_local (l := lA)
    · intro a' ha'
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := List.mem_map.mp ha'
      right
      have hai := hidL a ha
      have hcorner : ∀ b, a * b = b → b * a = b → b ∈ Subsemigroup.corner g := fun b h1 h2 =>
        (Subsemigroup.mem_corner_iff hg).mpr
          ⟨by rw [← h1, ← mul_assoc, (hag a ha).2], by rw [← h2, mul_assoc, (hag a ha).1]⟩
      apply isLocalIdempotent_of_leftInv_dichotomy
      · exact Subtype.ext hai.eq
      · intro h0
        exact (hprim a (hsub.subset ha)).ne_zero (congrArg Subtype.val h0)
      · intro y hay hya
        rcases leftInv_dichotomy hl hai (hz a ha) y.val (congrArg Subtype.val hay)
            (congrArg Subtype.val hya) with ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩
        · exact Or.inl ⟨⟨b, hcorner b h1 h2⟩, Subtype.ext h1, Subtype.ext h2, Subtype.ext h3⟩
        · exact Or.inr ⟨⟨b, hcorner b h1 h2⟩, Subtype.ext h1, Subtype.ext h2, Subtype.ext h3⟩
    · apply Subtype.ext
      rw [corner_val_sum]
      have : lA.map (fun x : hg.Corner => x.val) = lL := by
        exact List.map_map.trans (List.attach_map_subtype_val lL)
      rw [this, ← hgdef]
      rfl
  · obtain ⟨N, hN⟩ := singular_isNilpotent hl
    have hJZ : ∀ y ∈ Ring.jacobson hg.Corner, y.val ∈ singularIdeal R := by
      intro y hy
      have hyJ : y.val ∈ Ring.jacobson R := hg.mem_jacobson_corner_iff.mp hy
      have hyg : y.val * g = y.val := ((Subsemigroup.mem_corner_iff hg).mp y.property).2
      have key : y.val * lL.sum ∈ singularIdeal R :=
        mul_sum_mem_singular lL fun a ha =>
          mul_mem_singular_of_mem_jacobson hIN hprim hpw hsum hU (hsub.subset ha) (hz a ha) hyJ
      rwa [← hgdef, hyg] at key
    have hpow : ∀ n : ℕ, ∀ y ∈ Ring.jacobson hg.Corner ^ n,
        y.val ∈ (singularIdeal R).asIdeal ^ n := by
      intro n
      induction n with
      | zero => intro y _; simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ n ih =>
        intro y hy
        rw [Ideal.IsTwoSided.pow_succ] at hy
        refine Submodule.mul_induction_on hy (fun j hj b hb => ?_) (fun a b ha hb => ?_)
        · change j.val * b.val ∈ _
          rw [Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul (TwoSidedIdeal.mem_asIdeal.mpr (hJZ j hj)) (ih b hb)
        · change a.val + b.val ∈ _
          exact add_mem ha hb
    refine ⟨N, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff]
    intro y hy
    have := hpow N y hy
    rw [hN, Submodule.zero_eq_bot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).mpr (Subtype.ext this)

/-! ### The main theorem -/

/-- **A left IN ring with ACC on left and on right annihilators is right mininjective.** -/
theorem P_179_right_of (hIN : P_106.left R) (hl : P_89.left R) (hr : P_89.right R) :
    P_179.right R := by
  classical
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one (T_118 (Or.inl hl))
  have hcs := isCSRing_of_p106_left hIN
  have hU : ∀ a ∈ l, IsUniformSubmodule (Ideal.span {a} : Submodule R R) := fun a ha =>
    CSOrthFinite.isUniformSubmodule_span hcs (hprim a ha)
  set lL := l.filter (fun a => ZLocal a) with hlL
  set lC := l.filter (fun a => ¬ ZLocal a) with hlC
  have hzL : ∀ a ∈ lL, ZLocal a := fun a ha => by simpa using (List.mem_filter.mp ha).2
  have hnzC : ∀ a ∈ lC, ¬ ZLocal a := fun a ha => by simpa using (List.mem_filter.mp ha).2
  have hCl : ∀ a ∈ lC, a ∈ l := fun a ha => (List.mem_filter.mp ha).1
  have hcentC : ∀ a ∈ lC, ∀ r, a * r = r * a := fun a ha =>
    (zLocal_or_central hIN hl hr (hprim a (hCl a ha)) (hU a (hCl a ha))).resolve_left (hnzC a ha)
  set g := lL.sum with hgdef
  have hsplit : g + lC.sum = 1 := by
    rw [hgdef, hlL, hlC, sum_filter_add_sum_filter_not, hsum]
  have hsub : lL.Sublist l := List.filter_sublist
  have hag : ∀ a ∈ lL, a * g = a ∧ g * a = a :=
    mul_sum_of_mem (fun a ha => (hprim a (hsub.subset ha)).isIdempotentElem) (hpw.sublist hsub)
  have hg : IsIdempotentElem g := by
    exact sum_mul_eq_self lL (fun a ha => (hag a ha).1)
  have hgc : ∀ r, g * r = r * g := by
    intro r
    have h1 : g = 1 - lC.sum := eq_sub_of_add_eq hsplit
    rw [h1, sub_mul, mul_sub, one_mul, mul_one, sum_central lC hcentC r]
  have hsp := isSemiprimaryRing_corner hIN hl hprim hpw hsum hU hsub hzL hgdef hg
  have hINA : P_106.left hg.Corner := AbelianCSMinimalFactor.left_corner_of_MP_100001 MP_100001_P_106 hg hgc hIN
  have hdual : P_91.left hg.Corner := T_101036_left ⟨hsp, hINA⟩
  change P_179.left Rᵐᵒᵖ
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  set k := a.unop with hk
  have hk0 : k ≠ 0 := by
    intro h
    apply ha.1
    have : a = 0 := by rw [← op_unop a, ← hk, h, op_zero]
    rw [this, Ideal.span_singleton_eq_bot]
  have hmin : ∀ x, k * x ≠ 0 → ∃ d, k * x * d = k := by
    intro x hx
    have hs : op x * a ∈ Ideal.span ({a} : Set Rᵐᵒᵖ) :=
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)
    have hs0 : op x * a ≠ 0 := fun h => hx (by
      have := congrArg unop h
      simpa [hk] using this)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (MinInjKasch.mem_span_of_isAtom ha hs hs0)
    refine ⟨d.unop, ?_⟩
    have := congrArg unop hd
    simpa [hk, mul_assoc] using this
  have hCk : ∀ c ∈ lC, c * k = 0 := by
    intro c hc
    by_contra hck
    have hci := (hprim c (hCl c hc)).isIdempotentElem
    have hkc : k * c ≠ 0 := by rwa [← hcentC c hc k]
    obtain ⟨d, hd⟩ := hmin c hkc
    have hck' : c * k = k := by
      calc c * k = c * (k * c * d) := by rw [hd]
        _ = k * (c * c) * d := by rw [← mul_assoc, ← mul_assoc, hcentC c hc k, mul_assoc k c c]
        _ = k := by rw [hci.eq, hd]
    exact hnzC c hc (zLocal_of_central (hU c (hCl c hc)) hl hci (hcentC c hc) hck' hk0 hmin)
  have hgk : g * k = k := by
    have h1 : lC.sum * k = 0 := sum_mul_eq_zero lC hCk
    calc g * k = (g + lC.sum) * k := by rw [add_mul, h1, add_zero]
      _ = k := by rw [hsplit, one_mul]
  have hkg : k * g = k := by rw [← hgc, hgk]
  set b' := b.unop with hb'
  have hb'' : ∀ x, k * x = 0 → b' * x = 0 := by
    intro x hx
    have h1 := hb (op x) (by
      apply unop_injective
      simpa [hk] using hx)
    have := congrArg unop h1
    simpa [hb'] using this
  have hb'g : b' * g = b' := by
    have := hb'' (1 - g) (by rw [mul_sub, mul_one, hkg, sub_self])
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hgb' : g * b' = b' := by rw [hgc, hb'g]
  let kA : hg.Corner := ⟨k, (Subsemigroup.mem_corner_iff hg).mpr ⟨hgk, hkg⟩⟩
  let bA : hg.Corner := ⟨b', (Subsemigroup.mem_corner_iff hg).mpr ⟨hgb', hb'g⟩⟩
  have hmem : bA ∈ {x : hg.Corner | ∀ y : hg.Corner,
      (∀ c ∈ (Ideal.span {kA} : Ideal hg.Corner), c * y = 0) → x * y = 0} := by
    intro y hy
    have h1 := hy kA (Ideal.mem_span_singleton_self kA)
    exact Subtype.ext (hb'' y.val (congrArg Subtype.val h1))
  rw [hdual (Ideal.span {kA})] at hmem
  obtain ⟨cA, hcA⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨op cA.val, ?_⟩
  have h1 : cA.val * k = b' := congrArg Subtype.val hcA
  apply unop_injective
  simp only [unop_mul, unop_op]
  rw [← hk, h1]

end INAnnStructure

end DartLean
