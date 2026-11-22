module

public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingTheorems.T_100144

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Right P-injective rings whose indecomposable rows extend maps are left CS

Engine of `T_101170` and `T_101185`.  Everything is stated for a ring `A` with
**left** modules; the DaRT rules are about `R = Aᵐᵒᵖ`, so "left P-injective, right CS" for `R` is
"right P-injective (`RPInj A`), left CS (`IsCSRing A`)" here.

Right P-injectivity, elementwise (`RPInj`): `r(a) ⊆ r(b) ⟹ b ∈ A a`.

* `exists_eq_mul_of_ob` (mirrored): for `c = c e`, `d e = 0`, `l(c) ⊆ l(d)`
  and `dA` simple, `d ∈ c A`.
* `exists_eq_mul_of_kasch` (mirrored): if `e` is local and `0 ≠ s ∈ l(J) e`
  (right Kasch supplies one), then `s ∈ A x` for every `0 ≠ x ∈ A e`; so `A e` is uniform.
* `mul_mem_span_of_mem_socle`: every element `x` of the left socle has `x e ∈ A s`; in particular
  `J x = 0 ⟹ x e J = 0`.
* `isCSRing_of_extends`: let `1 = Σ εᵢ` be complete orthogonal idempotents with every `A εᵢ`
  uniform, and suppose every map `X → A (1 - εᵢ)` out of a submodule `X ≤ A εᵢ` extends to `A εᵢ`
  (`ExtProp`).  Then `A` is left CS.  First the extension property spreads to sums of rows
  (`ExtProp` for `Σ_{k ∈ T} ε_k`, `extProp_sum`), then a graph argument: if `N ∩ A εᵢ = 0` for
  some row, the unit `1 + y` (`y ∈ e_{T'} A εᵢ`, `y² = 0`) moves `N` into the other rows;
  otherwise `N` meets every uniform row essentially.  This replaces Dung–Huynh–Smith–Wisbauer,
  *Extending Modules* (1994), Prop. 7.10 in the case at hand.
* `extProp_of_lchain` (mirrored): if `A εᵢ` is uniserial the extension property
  holds, by induction on the nilpotency of `J`.
-/

namespace PInjCS

variable {A : Type u} [Ring A]

local notation "J" => Ring.jacobson A

/-- **Right principal injectivity, elementwise**: `r(a) ⊆ r(b)` implies `b ∈ A a`. -/
def RPInj (A : Type u) [Ring A] : Prop :=
  ∀ a b : A, (∀ x : A, a * x = 0 → b * x = 0) → ∃ c : A, b = c * a

theorem rPInj_of_P_95_right (h : P_95.right A) : RPInj A := by
  intro a b hab
  obtain ⟨c, hc⟩ := (P_95_iff Aᵐᵒᵖ).1 h (op a) (op b) fun x hx => by
    have h1 : a * x.unop = 0 := by simpa using congrArg unop hx
    have h2 : b * x.unop = 0 := hab _ h1
    have h3 : x * op b = op (b * x.unop) := by simp
    rw [h3, h2, op_zero]
  exact ⟨c.unop, by simpa using congrArg unop hc⟩

/-! ### Elementwise lemmas -/

/-- **Cancellation from a simple right ideal, mirrored.**  If `c = c e`, `d e = 0`, `l(c) ⊆ l(d)` and `d A` is a
simple right ideal, then `d ∈ c A`. -/
theorem exists_eq_mul_of_ob (hP : RPInj A) {e c d : A} (hce : c * e = c) (hde : d * e = 0)
    (hl : ∀ y : A, y * c = 0 → y * d = 0)
    (hsimp : ∀ w : A, d * w ≠ 0 → ∃ v : A, d * w * v = d) : ∃ y : A, d = c * y := by
  by_contra hno
  push Not at hno
  have hr : ∀ x : A, (c + d) * x = 0 → d * x = 0 := by
    intro x hx
    by_contra hdx
    obtain ⟨v, hv⟩ := hsimp x hdx
    have hdx' : d * x = -(c * x) := by
      rw [add_mul] at hx; exact eq_neg_of_add_eq_zero_right hx
    exact hno (-(x * v)) (by rw [← hv, hdx']; noncomm_ring)
  obtain ⟨t, ht⟩ := hP (c + d) d hr
  have htc : t * c = 0 := by
    have : d * e = t * c := by rw [ht, mul_assoc, add_mul, hce, hde, add_zero]
    rw [← this, hde]
  have htd : t * d = 0 := hl t htc
  have hd0 : d = 0 := by rw [ht, mul_add, htc, htd, add_zero]
  exact hno 0 (by rw [hd0, mul_zero])

/-- **Local-idempotent rows are uniform, mirrored.**  If `e` is local and `s ∈ l(J) e`, then `s ∈ A x` for every
nonzero `x ∈ A e`. -/
theorem exists_eq_mul_of_kasch (hP : RPInj A) {e s x : A} (he : IsLocalIdempotent e)
    (hse : s * e = s) (hsJ : ∀ j ∈ J, s * j = 0) (hxe : x * e = x) (hx0 : x ≠ 0) :
    ∃ t : A, s = t * x := by
  refine hP x s fun z hz => ?_
  by_cases hez : e * z ∈ J
  · rw [← hse, mul_assoc]; exact hsJ _ hez
  · obtain ⟨t, ht⟩ := SemiprimaryINDual.exists_mul_eq_right he hez
    exfalso; apply hx0
    calc x = x * (e * z * t) := by rw [ht, hxe]
      _ = (x * e) * z * t := by simp only [mul_assoc]
      _ = 0 := by rw [hxe, hz, zero_mul]

/-- **Right Kasch, elementwise**: for a local `e` there is `0 ≠ s ∈ l(J) e`. -/
theorem exists_kasch_elt (hK : P_81.right A) {e : A} (he : IsLocalIdempotent e) :
    ∃ s : A, s ≠ 0 ∧ s * e = s ∧ ∀ j ∈ J, s * j = 0 := by
  have he' := KaschCS.isLocalIdempotent_op he
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _
    (ContKasch.span_one_sub_ne_top he'.isIdempotentElem he'.ne_zero)
  obtain ⟨a, ha0, hann⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch (R := Aᵐᵒᵖ) hK hm
  refine ⟨a.unop, fun h => ha0 (by simpa using congrArg op h), ?_, ?_⟩
  · have h1 := congrArg unop (hann _ (hle (Ideal.mem_span_singleton_self _)))
    simp only [unop_mul, unop_sub, unop_one, unop_op, unop_zero, mul_sub, mul_one] at h1
    exact (sub_eq_zero.mp h1).symm
  · intro j hj
    have hj' : op j ∈ Ring.jacobson Aᵐᵒᵖ := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj
    have h1 := congrArg unop (hann _ (Ring.jacobson_le_of_isMaximal m hj'))
    simpa using h1

/-- Every element `x` of the left socle has `x e ∈ A s`, where `0 ≠ s ∈ l(J) e` and `e` is
local: a simple left ideal `L` maps into `A e` either to `0` or onto a simple submodule, which
must contain `s` and hence be `A s`. -/
theorem mul_mem_span_of_mem_socle (hP : RPInj A) {e s : A} (he : IsLocalIdempotent e)
    (hs0 : s ≠ 0) (hse : s * e = s) (hsJ : ∀ j ∈ J, s * j = 0) {x : A}
    (hx : x ∈ Ring.socle A) : x * e ∈ (Ideal.span {s} : Ideal A) := by
  have hle : Ring.socle A ≤ Submodule.comap (LinearMap.toSpanSingleton A A e) (Ideal.span {s} : Ideal A) := by
    refine TauCeti.socle_le fun m hm l hl => ?_
    simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    by_cases hle0 : l * e = 0
    · rw [hle0]; exact zero_mem _
    obtain ⟨t, ht⟩ := exists_eq_mul_of_kasch hP he hse hsJ (by rw [mul_assoc, he.isIdempotentElem.eq])
      hle0
    have htl : t * l ≠ 0 := fun h0 => hs0 (by rw [ht, ← mul_assoc, h0, zero_mul])
    obtain ⟨-, hsurj⟩ := (isSimpleModule_iff_toSpanSingleton_surjective).1 hm
    obtain ⟨a, ha⟩ := hsurj ⟨t * l, m.smul_mem t hl⟩ (fun h => htl (congrArg Subtype.val h))
      ⟨l, hl⟩
    have hal : a * (t * l) = l := by
      have := congrArg Subtype.val ha
      simpa [LinearMap.toSpanSingleton_apply] using this
    refine Ideal.mem_span_singleton'.2 ⟨a, ?_⟩
    calc a * s = a * (t * l) * e := by rw [ht]; simp only [mul_assoc]
      _ = l * e := by rw [hal]
  exact hle hx

/-- `J x = 0` and `x ∈ A e` force `x J = 0` (left socle ⊆ right socle, row by row). -/
theorem mul_jacobson_eq_zero (hP : RPInj A) [IsSemisimpleRing (A ⧸ Ring.jacobson A)]
    {e s : A} (he : IsLocalIdempotent e)
    (hs0 : s ≠ 0) (hse : s * e = s) (hsJ : ∀ j ∈ J, s * j = 0) {x : A} (hxe : x * e = x)
    (hJx : ∀ j ∈ J, j * x = 0) : ∀ j ∈ J, x * j = 0 := by
  have hxs : x ∈ Ring.socle A :=
    rightAnnihilatorIdeal_jacobson_le_socle A (show x ∈ rightAnnihilatorIdeal (Ring.jacobson A)
      from hJx)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (mul_mem_span_of_mem_socle hP he hs0 hse hsJ hxs)
  intro j hj
  rw [← hxe, ← ha, mul_assoc, hsJ j hj, mul_zero]

/-! ### Rows: the extension property and its spread to sums of rows -/

/-- **Extension property of a row** `A e`, in factored form: every `A`-linear `f : N → A(1 - e)`
that factors through `p : N → A e` (`ker p ≤ ker f`) is `f n = p n · y` for a single `y`.  For
`N = X ≤ A e` and `p` the inclusion this says that every map `X → A (1 - e)` extends to `A e`. -/
def ExtProp (e : A) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module A N] (p f : N →ₗ[A] A),
    (∀ n, p n * e = p n) → (∀ n, p n = 0 → f n = 0) → (∀ n, f n * e = 0) →
      ∃ y : A, ∀ n, f n = p n * y

section Rows

variable {ι : Type*} {ε : ι → A}

/-- `e_T = Σ_{k ∈ T} ε_k`. -/
abbrev eT (ε : ι → A) (T : Finset ι) : A := ∑ k ∈ T, ε k

theorem eT_mul_of_mem (hε : OrthogonalIdempotents ε) {T : Finset ι} {i : ι} (hi : i ∈ T) :
    eT ε T * ε i = ε i := by
  classical
  simp [eT, Finset.sum_mul, hε.mul_eq, hi]

theorem eT_mul_of_notMem (hε : OrthogonalIdempotents ε) {T : Finset ι} {i : ι} (hi : i ∉ T) :
    eT ε T * ε i = 0 := by
  classical
  simp [eT, Finset.sum_mul, hε.mul_eq, hi]

theorem eT_mul_eT_of_subset (hε : OrthogonalIdempotents ε) {S T : Finset ι} (h : S ⊆ T) :
    eT ε T * eT ε S = eT ε S := by
  rw [eT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => eT_mul_of_mem hε (h hk)

theorem eT_mul_eT_of_subset' (hε : OrthogonalIdempotents ε) {S T : Finset ι} (h : S ⊆ T) :
    eT ε S * eT ε T = eT ε S := by
  rw [eT, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => hε.mul_sum_of_mem (h hk)

theorem isIdempotentElem_eT (hε : OrthogonalIdempotents ε) (T : Finset ι) :
    IsIdempotentElem (eT ε T) :=
  hε.isIdempotentElem_sum

/-- **The extension property spreads from the rows to every sum of rows** (the relative
injectivity of a finite direct sum, Anderson–Fuller 16.13, in factored form). -/
theorem extProp_sum (hε : OrthogonalIdempotents ε) (hEP : ∀ i, ExtProp (ε i))
    (T : Finset ι) : ExtProp (eT ε T) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro N _ _ p f hp hk _
    refine ⟨0, fun n => ?_⟩
    have h0 : p n = 0 := by rw [← hp n]; simp [eT]
    rw [hk n h0, h0, zero_mul]
  | insert k T hkT ih =>
    intro N _ _ p f hp hk hf
    have hsum : eT ε (insert k T) = ε k + eT ε T := Finset.sum_insert hkT
    have hEk : eT ε (insert k T) * ε k = ε k := eT_mul_of_mem hε (Finset.mem_insert_self k T)
    have hET : eT ε (insert k T) * eT ε T = eT ε T :=
      eT_mul_eT_of_subset hε (Finset.subset_insert k T)
    have hfk : ∀ n, f n * ε k = 0 := fun n => by rw [← hEk, ← mul_assoc, hf n, zero_mul]
    have hfT : ∀ n, f n * eT ε T = 0 := fun n => by rw [← hET, ← mul_assoc, hf n, zero_mul]
    have hf1 : ∀ n, f n = f n * (1 - eT ε (insert k T)) := fun n => by
      rw [mul_sub, mul_one, hf n, sub_zero]
    let q : N →ₗ[A] A := (LinearMap.toSpanSingleton A A (eT ε T)).comp p
    have hq : ∀ n, q n = p n * eT ε T := fun n => rfl
    have hpk : ∀ n, q n = 0 → p n * ε k = p n := fun n h => by
      rw [hq] at h
      calc p n * ε k = p n * ε k + p n * eT ε T := by rw [h, add_zero]
        _ = p n * eT ε (insert k T) := by rw [hsum, mul_add]
        _ = p n := hp n
    obtain ⟨yk, hyk⟩ := hEP k (LinearMap.ker q) (p.comp (LinearMap.ker q).subtype)
      (f.comp (LinearMap.ker q).subtype) (fun n => hpk n n.property) (fun n h => hk n h)
      (fun n => hfk n)
    set yh := yk * (1 - eT ε (insert k T)) with hyh
    let f' : N →ₗ[A] A := f - (LinearMap.toSpanSingleton A A (ε k * yh)).comp p
    have hf' : ∀ n, f' n = f n - p n * (ε k * yh) := fun n => rfl
    have hyhT : yh * eT ε T = 0 := by
      rw [hyh, mul_assoc, sub_mul, one_mul, hET, sub_self, mul_zero]
    obtain ⟨y', hy'⟩ := ih N q f'
      (fun n => by rw [hq, mul_assoc, (isIdempotentElem_eT hε T).eq])
      (fun n h => by
        have h2 := hyk ⟨n, h⟩
        simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
        have h1 : f n = p n * yh := by rw [hf1 n, h2, hyh, mul_assoc]
        rw [hf', h1, ← mul_assoc (p n) (ε k) yh, hpk n h, sub_self])
      (fun n => by rw [hf', sub_mul, hfT n, mul_assoc, mul_assoc, hyhT, mul_zero, mul_zero,
        sub_zero])
    refine ⟨ε k * yh + eT ε T * y', fun n => ?_⟩
    have := hy' n
    rw [hf', hq] at this
    rw [mul_add, ← mul_assoc (p n) (eT ε T), ← this]
    abel

theorem mem_span_eT_iff (hε : OrthogonalIdempotents ε) (T : Finset ι) {x : A} :
    x ∈ (Ideal.span {eT ε T} : Ideal A) ↔ x * eT ε T = x :=
  TauCeti.mem_span_singleton_iff_mul_eq_self (isIdempotentElem_eT hε T)

/-- `A e_{insert i S} = A εᵢ ⊕ A e_S`. -/
theorem span_eT_insert [DecidableEq ι] (hε : OrthogonalIdempotents ε) {i : ι} {S : Finset ι}
    (hi : i ∉ S) :
    (Ideal.span {eT ε (insert i S)} : Ideal A) =
      Ideal.span {ε i} ⊔ Ideal.span {eT ε S} := by
  have hsum : eT ε (insert i S) = ε i + eT ε S := Finset.sum_insert hi
  have hiS : ε i * eT ε S = 0 := hε.mul_sum_of_notMem hi
  have hSi : eT ε S * ε i = 0 := eT_mul_of_notMem hε hi
  have hi2 := hε.idem i
  have hS2 := isIdempotentElem_eT hε S
  apply le_antisymm
  · intro x hx
    rw [mem_span_eT_iff hε, hsum] at hx
    rw [← hx, mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · refine sup_le ?_ ?_ <;> rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_span_eT_iff hε, hsum]
    · rw [mul_add, hi2.eq, hiS, add_zero]
    · rw [mul_add, hSi, hS2.eq, zero_add]

theorem disjoint_span_eT (hε : OrthogonalIdempotents ε) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    Disjoint (Ideal.span {ε i} : Ideal A) (Ideal.span {eT ε S}) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self (hε.idem i)] at hx1
  rw [mem_span_eT_iff hε] at hx2
  calc x = x * eT ε S := hx2.symm
    _ = x * ε i * eT ε S := by rw [hx1]
    _ = 0 := by rw [mul_assoc, hε.mul_sum_of_notMem hi, mul_zero]

/-- **CS for a sum of uniform rows with the extension property.**  Every left ideal `N ≤ A e_T`
is essential in a direct summand `D` of `A e_T`. -/
theorem exists_summand (hε : OrthogonalIdempotents ε)
    (hU : ∀ i, ∀ x y : A, x * ε i = x → y * ε i = y → x ≠ 0 → y ≠ 0 →
      ∃ a b : A, a * x = b * y ∧ a * x ≠ 0)
    (hEP : ∀ i, ExtProp (ε i)) (T : Finset ι) :
    ∀ N : Ideal A, N ≤ Ideal.span {eT ε T} → ∃ D D' : Ideal A, D ⊓ D' = ⊥ ∧
      D ⊔ D' = Ideal.span {eT ε T} ∧ IsEssentialIn N D := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  intro N hNT
  by_cases hA : ∃ i ∈ T, N ⊓ Ideal.span {ε i} = ⊥
  · obtain ⟨i, hiT, hNi⟩ := hA
    set T' := T.erase i with hT'
    have hiT' : i ∉ T' := Finset.notMem_erase i T
    set e := eT ε T' with he_def
    set f := ε i with hf_def
    have hsum : eT ε T = f + e := (Finset.add_sum_erase T ε hiT).symm
    have he2 : e * e = e := (isIdempotentElem_eT hε T').eq
    have hf2 : f * f = f := (hε.idem i).eq
    have hef : e * f = 0 := eT_mul_of_notMem hε hiT'
    have hfe : f * e = 0 := hε.mul_sum_of_notMem hiT'
    have hNmem : ∀ n ∈ N, n * f + n * e = n := fun n hn => by
      rw [← mul_add, ← hsum]; exact (mem_span_eT_iff hε T).1 (hNT hn)
    obtain ⟨y, hy⟩ := extProp_sum hε hEP T' ↥N
      ((LinearMap.toSpanSingleton A A e).comp N.subtype)
      ((LinearMap.toSpanSingleton A A f).comp N.subtype)
      (fun n => by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_assoc, he2])
      (fun n h => by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.toSpanSingleton_apply, smul_eq_mul] at h ⊢
        have hn := hNmem n n.property
        rw [h, add_zero] at hn
        have hmem : (n : A) ∈ N ⊓ Ideal.span {ε i} :=
          ⟨n.property, Ideal.mem_span_singleton'.2 ⟨n, hn⟩⟩
        rw [hNi, Submodule.mem_bot] at hmem
        rw [hmem, zero_mul])
      (fun n => by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_assoc, hfe, mul_zero])
    set y' := e * y * f with hy'
    have hy'y' : y' * y' = 0 := by
      rw [hy']; simp only [mul_assoc]; rw [← mul_assoc f e, hfe, zero_mul, mul_zero, mul_zero]
    have hfy' : f * y' = 0 := by rw [hy', ← mul_assoc, ← mul_assoc, hfe, zero_mul, zero_mul]
    have hy'e : y' * e = 0 := by rw [hy', mul_assoc, hfe, mul_zero]
    have hy'f : y' * f = y' := by rw [hy', mul_assoc, hf2]
    set u := 1 + y' with hu
    set v := 1 - y' with hv
    have huv1 : u * v = 1 := by
      have : (1 + y') * (1 - y') = 1 - y' * y' := by noncomm_ring
      rw [hu, hv, this, hy'y', sub_zero]
    have hvu1 : v * u = 1 := by
      have : (1 - y') * (1 + y') = 1 - y' * y' := by noncomm_ring
      rw [hu, hv, this, hy'y', sub_zero]
    have huv : ∀ x : A, x * u * v = x := fun x => by rw [mul_assoc, huv1, mul_one]
    have hvu : ∀ x : A, x * v * u = x := fun x => by rw [mul_assoc, hvu1, mul_one]
    have hfu : f * u = f := by rw [hu, mul_add, mul_one, hfy', add_zero]
    have hfv : f * v = f := by rw [hv, mul_sub, mul_one, hfy', sub_zero]
    have hNv : ∀ n ∈ N, n * v = n * e := fun n hn => by
      have h1 : n * f = n * e * y' := by
        have := hy ⟨n, hn⟩
        simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.toSpanSingleton_apply, smul_eq_mul] at this
        calc n * f = n * f * f := by rw [mul_assoc, hf2]
          _ = n * e * y * f := by rw [this]
          _ = n * e * y' := by
            rw [hy']; simp only [mul_assoc]; rw [← mul_assoc e e, he2]
      have h2 : n = n * e * u := by
        rw [hu, mul_add, mul_one, ← h1, add_comm]; exact (hNmem n hn).symm
      conv_lhs => rw [h2]
      exact huv _
    let ρ : A →ₗ[A] A := LinearMap.toSpanSingleton A A u
    let σ : A →ₗ[A] A := LinearMap.toSpanSingleton A A v
    have hρ : ∀ x, ρ x = x * u := fun x => rfl
    have hσ : ∀ x, σ x = x * v := fun x => rfl
    have hN'le : Submodule.map σ N ≤ Ideal.span {e} := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hx
      rw [hσ, hNv n hn]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    obtain ⟨D₀, D₀', hD0, hDsup, hess⟩ := ih T' (Finset.erase_ssubset hiT) _ hN'le
    have hD₀e : ∀ d ∈ D₀, d * e = d := fun d hd =>
      (mem_span_eT_iff hε T').1 (hDsup ▸ Submodule.mem_sup_left hd)
    have hD₀'e : ∀ d ∈ D₀', d * e = d := fun d hd =>
      (mem_span_eT_iff hε T').1 (hDsup ▸ Submodule.mem_sup_right hd)
    have hdf : ∀ d : A, d * e = d → d * f = 0 := fun d hd => by
      rw [← hd, mul_assoc, hef, mul_zero]
    have hdu : ∀ d : A, d * e = d → d * u * eT ε T = d * u := fun d hd => by
      have h1 : u * (f + e) = f + e + y' := by
        rw [hu, add_mul, one_mul, mul_add, hy'f, hy'e, add_zero]
      rw [hsum, mul_assoc, h1, mul_add, mul_add, hdf d hd, hd, zero_add, hu, mul_add, mul_one]
    refine ⟨Submodule.map ρ D₀, Submodule.map ρ D₀' ⊔ Ideal.span {f}, ?_, ?_, ?_⟩
    · -- disjointness
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨d₀, hd₀, rfl⟩ := Submodule.mem_map.1 hx1
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.1 hx2
      obtain ⟨d₀', hd₀', rfl⟩ := Submodule.mem_map.1 hz
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hw
      rw [hρ] at hzw ⊢
      rw [hρ] at hzw
      have h1 : d₀ = d₀' + a * f := by
        have := congrArg (· * v) hzw
        simp only [add_mul, huv, mul_assoc, hfv] at this
        exact this.symm
      have h2 : a * f = 0 := by
        have := congrArg (· * f) h1
        simp only [add_mul, hdf d₀ (hD₀e d₀ hd₀), hdf d₀' (hD₀'e d₀' hd₀'), mul_assoc, hf2,
          zero_add] at this
        exact this.symm
      rw [h2, add_zero] at h1
      have : d₀ ∈ D₀ ⊓ D₀' := ⟨hd₀, h1 ▸ hd₀'⟩
      rw [hD0, Submodule.mem_bot] at this
      rw [this, zero_mul]
    · apply le_antisymm
      · refine sup_le ?_ (sup_le ?_ ?_)
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.1 hx
          rw [mem_span_eT_iff hε, hρ]; exact hdu d (hD₀e d hd)
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.1 hx
          rw [mem_span_eT_iff hε, hρ]; exact hdu d (hD₀'e d hd)
        · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_eT_iff hε, hsum,
            mul_add, hf2, hfe, add_zero]
      · intro z hz
        rw [mem_span_eT_iff hε, hsum] at hz
        have hze : z * v * e ∈ D₀ ⊔ D₀' := by
          rw [hDsup]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
        obtain ⟨d₀, hd₀, d₀', hd₀', hdd⟩ := Submodule.mem_sup.1 hze
        have hv1 : v * (f + e) = f + e - y' := by
          rw [hv, sub_mul, one_mul, mul_add, hy'f, hy'e, add_zero]
        have hzv : z * v = z * v * e + z * v * f := by
          rw [← mul_add, add_comm e f, mul_assoc, hv1, mul_sub z (f + e) y', hz, hv, mul_sub, mul_one]
        have hzexp : z = d₀ * u + (d₀' * u + z * v * f) := by
          calc z = z * v * u := (hvu z).symm
            _ = (d₀ + d₀' + z * v * f) * u := by rw [hdd, ← hzv]
            _ = d₀ * u + (d₀' * u + z * v * f) := by
              rw [add_mul, add_mul, mul_assoc (z * v) f u, hfu]; abel
        rw [hzexp]
        exact Submodule.add_mem_sup (Submodule.mem_map.2 ⟨d₀, hd₀, rfl⟩)
          (Submodule.add_mem_sup (Submodule.mem_map.2 ⟨d₀', hd₀', rfl⟩)
            (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    · refine ⟨fun n hn => Submodule.mem_map.2 ⟨n * v, hess.1 (Submodule.mem_map.2 ⟨n, hn, rfl⟩),
        by rw [hρ, hvu]⟩, fun K hK hK0 => ?_⟩
      have hK'le : Submodule.map σ K ≤ D₀ := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.1 hx
        obtain ⟨d, hd, hdk⟩ := Submodule.mem_map.1 (hK hk)
        rw [hσ, ← hdk, hρ, huv]; exact hd
      have hK'0 : Submodule.map σ K ≠ ⊥ := by
        obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
        intro h
        have : k * v ∈ Submodule.map σ K := Submodule.mem_map.2 ⟨k, hk, rfl⟩
        rw [h, Submodule.mem_bot] at this
        exact hk0 (by rw [← hvu k, this, zero_mul])
      have hne := hess.2 _ hK'le hK'0
      obtain ⟨z, ⟨hzN, hzK⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hzN
      obtain ⟨k, hk, hkz⟩ := Submodule.mem_map.1 hzK
      intro hbot
      have hnk : n = k := by
        rw [hσ, hσ] at hkz
        rw [← hvu n, ← hvu k, hkz]
      have : n ∈ N ⊓ K := ⟨hn, hnk ▸ hk⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hz0 (by rw [hσ, this, zero_mul])
  · push Not at hA
    refine ⟨Ideal.span {eT ε T}, ⊥, inf_bot_eq _, sup_bot_eq _, ?_⟩
    have hS : ∀ S ⊆ T, IsEssentialIn (S.sup fun i => N ⊓ Ideal.span {ε i})
        (Ideal.span {eT ε S}) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sup_empty, eT, Finset.sum_empty, Ideal.span_singleton_eq_bot.2 rfl]
        exact ⟨le_rfl, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩
      | insert i S hiS ihS =>
        intro hsub
        rw [Finset.sup_insert, span_eT_insert hε hiS]
        refine IsEssentialIn.sup_disjoint ?_ (ihS ((Finset.subset_insert i S).trans hsub))
          (disjoint_span_eT hε hiS)
        refine ⟨inf_le_right, fun K hK hK0 hcon => ?_⟩
        obtain ⟨x, ⟨hxN, hxi⟩, hx0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (hA i (hsub (Finset.mem_insert_self i S)))
        obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
        have hxi' := (TauCeti.mem_span_singleton_iff_mul_eq_self (hε.idem i)).1 hxi
        have hki := (TauCeti.mem_span_singleton_iff_mul_eq_self (hε.idem i)).1 (hK hk)
        obtain ⟨a, b, hab, hne⟩ := hU i x k hxi' hki hx0 hk0
        have hmem : a * x ∈ (N ⊓ Ideal.span {ε i}) ⊓ K :=
          ⟨⟨N.mul_mem_left a hxN, Ideal.mul_mem_left _ a hxi⟩,
            hab ▸ K.smul_mem b hk⟩
        rw [hcon, Submodule.mem_bot] at hmem
        exact hne hmem
    exact (hS T subset_rfl).mono_left (Finset.sup_le fun i _ => inf_le_left) hNT

/-- **Uniform rows with the extension property give a left CS ring.** -/
theorem isCSRing_of_extends [Fintype ι] (hε : CompleteOrthogonalIdempotents ε)
    (hU : ∀ i, ∀ x y : A, x * ε i = x → y * ε i = y → x ≠ 0 → y ≠ 0 →
      ∃ a b : A, a * x = b * y ∧ a * x ≠ 0)
    (hEP : ∀ i, ExtProp (ε i)) : IsCSRing A := by
  intro N
  have h1 : eT ε Finset.univ = 1 := hε.complete
  obtain ⟨D, D', hD0, hDsup, hess⟩ := exists_summand hε.toOrthogonalIdempotents hU hEP
    Finset.univ N (by rw [h1, Ideal.span_singleton_one]; exact le_top)
  rw [h1, Ideal.span_singleton_one] at hDsup
  exact ⟨D, ⟨D', ⟨disjoint_iff.2 hD0, codisjoint_iff.2 hDsup⟩⟩, hess⟩

end Rows

/-! ### Uniserial rows have the extension property -/

section LemmaC

variable {ι : Type*} [Fintype ι] {ε : ι → A}

/-- **Socle case** (`J d = 0`): split `d` along the rows; each nonzero piece `d ε_k`
generates a simple right ideal (`mul_jacobson_eq_zero` and locality of `ε_k`), so
`exists_eq_mul_of_ob` puts it in `c A`. -/
theorem exists_eq_mul_base (hP : RPInj A) [IsSemisimpleRing (A ⧸ Ring.jacobson A)]
    (hε : CompleteOrthogonalIdempotents ε)
    (hK : ∀ k, ε k ≠ 0 → IsLocalIdempotent (ε k) ∧
      ∃ s : A, s ≠ 0 ∧ s * ε k = s ∧ ∀ j ∈ J, s * j = 0)
    {i : ι} {c d : A} (hce : c * ε i = c) (hde : d * ε i = 0)
    (hl : ∀ y : A, y * c = 0 → y * d = 0) (hJd : ∀ j ∈ J, j * d = 0) :
    ∃ y : A, d = c * y := by
  have hcomp : ∀ k, ∃ yk : A, d * ε k = c * yk := by
    intro k
    by_cases hdk : d * ε k = 0
    · exact ⟨0, by rw [hdk, mul_zero]⟩
    have hk0 : ε k ≠ 0 := fun h => hdk (by rw [h, mul_zero])
    obtain ⟨hloc, s, hs0, hse, hsJ⟩ := hK k hk0
    have hdkk : d * ε k * ε k = d * ε k := by rw [mul_assoc, (hε.idem k).eq]
    have hJdk : ∀ j ∈ J, j * (d * ε k) = 0 := fun j hj => by
      rw [← mul_assoc, hJd j hj, zero_mul]
    have hdkJ := mul_jacobson_eq_zero hP hloc hs0 hse hsJ hdkk hJdk
    refine exists_eq_mul_of_ob hP (e := ε i) hce ?_
      (fun y hy => by rw [← mul_assoc, hl y hy, zero_mul]) ?_
    · by_cases hki : k = i
      · rw [hki, mul_assoc, (hε.idem i).eq, hde]
      · rw [mul_assoc, hε.ortho hki, mul_zero]
    · intro w hw
      have hkw : ε k * w ∉ J := fun hJ => hw (by
        rw [← hdkk, mul_assoc (d * ε k), hdkJ _ hJ])
      obtain ⟨t, ht⟩ := SemiprimaryINDual.exists_mul_eq_right hloc hkw
      refine ⟨t, ?_⟩
      calc d * ε k * w * t = d * ε k * ε k * w * t := by rw [hdkk]
        _ = d * ε k * (ε k * w * t) := by simp only [mul_assoc]
        _ = d * ε k := by rw [ht, hdkk]
  choose yk hyk using hcomp
  refine ⟨∑ k, yk k, ?_⟩
  calc d = d * ∑ k, ε k := by rw [hε.complete, mul_one]
    _ = ∑ k, c * yk k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hyk k
    _ = c * ∑ k, yk k := (Finset.mul_sum _ _ _).symm

/-- A finitely generated submodule of a uniserial `A e` is cyclic. -/
theorem exists_span_eq_of_lchain {e : A} (hch : PIRSerial.LChain e) {N : Ideal A}
    (hN : N ≤ Ideal.span {e}) (hfg : N.FG) : ∃ w : A, N = Ideal.span {w} := by
  classical
  obtain ⟨S, rfl⟩ := hfg
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S haS ih =>
    have hS : Submodule.span A (↑S : Set A) ≤ Ideal.span {e} :=
      le_trans (Submodule.span_mono (by simp)) hN
    obtain ⟨w, hw⟩ := ih hS
    have ha : (Ideal.span {a} : Ideal A) ≤ Ideal.span {e} :=
      le_trans (Submodule.span_mono (by simp)) hN
    have hw' : Ideal.span (↑S : Set A) = Ideal.span {w} := hw
    rw [Finset.coe_insert, Ideal.span_insert, hw']
    rcases hch (Ideal.span {a}) (Ideal.span {w}) ha (hw ▸ hS) with h | h
    · exact ⟨w, sup_eq_right.2 h⟩
    · exact ⟨a, sup_eq_left.2 h⟩

/-- **Extension for uniserial rows, mirrored.**  If `A εᵢ` is uniserial, `c ∈ A εᵢ`, `d ∈ A (1 - εᵢ)` and
`l(c) ⊆ l(d)`, then `d ∈ c A`.  Induction on `k` with `J^k c = 0`: `J c = A z c` is cyclic, the
induction hypothesis matches `z d`, and the correction `d - c y₁` is killed by `J`. -/
theorem exists_eq_mul_of_lchain (hP : RPInj A) [IsSemisimpleRing (A ⧸ Ring.jacobson A)]
    [IsNoetherianRing A] (hε : CompleteOrthogonalIdempotents ε)
    (hK : ∀ k, ε k ≠ 0 → IsLocalIdempotent (ε k) ∧
      ∃ s : A, s ≠ 0 ∧ s * ε k = s ∧ ∀ j ∈ J, s * j = 0)
    {i : ι} (hch : PIRSerial.LChain (ε i)) :
    ∀ k : ℕ, ∀ c d : A, c * ε i = c → (∀ x ∈ J ^ k, x * c = 0) → d * ε i = 0 →
      (∀ y : A, y * c = 0 → y * d = 0) → ∃ y : A, d = c * y := by
  intro k
  induction k with
  | zero =>
    intro c d _ hc _ hl
    have hc0 : c = 0 := by
      simpa using hc 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
    exact ⟨0, by simpa [hc0] using hl 1 (by simp [hc0])⟩
  | succ k ih =>
    intro c d hce hc hde hl
    set Jc : Ideal A := Submodule.map (LinearMap.toSpanSingleton A A c) J with hJcdef
    have hJc : Jc ≤ Ideal.span {ε i} := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Submodule.mem_map.1 hx
      refine (TauCeti.mem_span_singleton_iff_mul_eq_self (hε.idem i)).2 ?_
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_assoc, hce]
    obtain ⟨w, hw⟩ := exists_span_eq_of_lchain hch hJc (IsNoetherian.noetherian Jc)
    have hwJc : w ∈ Jc := hw ▸ Ideal.mem_span_singleton_self w
    obtain ⟨z, hz, hzw⟩ := Submodule.mem_map.1 hwJc
    have hzw' : z * c = w := hzw
    obtain ⟨y₁, hy₁⟩ := ih (z * c) (z * d) (by rw [mul_assoc, hce])
      (fun x hx => by
        rw [← mul_assoc]
        exact hc _ (by rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul hx hz))
      (by rw [mul_assoc, hde, mul_zero])
      (fun y hy => by rw [← mul_assoc]; exact hl _ (by rw [mul_assoc]; exact hy))
    set y₁' := y₁ - y₁ * ε i with hy₁'
    have hy₁e : y₁' * ε i = 0 := by rw [hy₁', sub_mul, mul_assoc, (hε.idem i).eq, sub_self]
    have hzd : z * c * y₁' = z * d := by
      rw [hy₁', mul_sub, ← hy₁, ← mul_assoc, ← hy₁, mul_assoc, hde, mul_zero, sub_zero]
    set d₂ := d - c * y₁' with hd₂
    have hd₂e : d₂ * ε i = 0 := by rw [hd₂, sub_mul, hde, mul_assoc, hy₁e, mul_zero, sub_zero]
    have hl₂ : ∀ y : A, y * c = 0 → y * d₂ = 0 := fun y hy => by
      rw [hd₂, mul_sub, hl y hy, ← mul_assoc, hy, zero_mul, sub_zero]
    have hJd₂ : ∀ j ∈ J, j * d₂ = 0 := by
      intro j hj
      have hjc : j * c ∈ Jc := Submodule.mem_map.2 ⟨j, hj, rfl⟩
      rw [hw] at hjc
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hjc
      have h1 : (j - a * z) * c = 0 := by rw [sub_mul, ← ha, ← hzw', mul_assoc, sub_self]
      have h2 := hl₂ _ h1
      rw [sub_mul, sub_eq_zero] at h2
      rw [h2, mul_assoc, hd₂, mul_sub, ← mul_assoc z c, hzd, sub_self, mul_zero]
    obtain ⟨y₂, hy₂⟩ := exists_eq_mul_base hP hε hK hce hd₂e hl₂ hJd₂
    refine ⟨y₁' + y₂, ?_⟩
    rw [mul_add, ← hy₂, hd₂, add_sub_cancel]

/-- **Uniserial rows have the extension property.** -/
theorem extProp_of_lchain (hP : RPInj A) [IsArtinianRing A]
    (hε : CompleteOrthogonalIdempotents ε)
    (hK : ∀ k, ε k ≠ 0 → IsLocalIdempotent (ε k) ∧
      ∃ s : A, s ≠ 0 ∧ s * ε k = s ∧ ∀ j ∈ J, s * j = 0)
    {i : ι} (hch : PIRSerial.LChain (ε i)) : ExtProp (ε i) := by
  intro N _ _ p f hp hk hf
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hrange : LinearMap.range p ≤ Ideal.span {ε i} := by
    intro x hx
    obtain ⟨n, rfl⟩ := LinearMap.mem_range.1 hx
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hε.idem i)).2 (hp n)
  obtain ⟨c, hc⟩ := exists_span_eq_of_lchain hch hrange (IsNoetherian.noetherian _)
  have hcr : c ∈ LinearMap.range p := hc ▸ Ideal.mem_span_singleton_self c
  obtain ⟨n₀, hn₀⟩ := LinearMap.mem_range.1 hcr
  have hfac : ∀ n, ∃ a : A, p n = a * c ∧ f n = a * f n₀ := by
    intro n
    have hpn : p n ∈ (Ideal.span {c} : Ideal A) := hc ▸ LinearMap.mem_range_self p n
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hpn
    refine ⟨a, ha.symm, ?_⟩
    have h0 : p (n - a • n₀) = 0 := by rw [map_sub, map_smul, hn₀, smul_eq_mul, ha, sub_self]
    have h1 := hk _ h0
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  obtain ⟨y, hy⟩ := exists_eq_mul_of_lchain hP hε hK hch m c (f n₀)
    (by rw [← hn₀]; exact hp n₀)
    (fun x hx => by
      rw [hm, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
      rw [hx, zero_mul])
    (hf n₀)
    (fun y hy => by
      have h0 : p (y • n₀) = 0 := by rw [map_smul, hn₀, smul_eq_mul, hy]
      have h1 := hk _ h0
      rwa [map_smul, smul_eq_mul] at h1)
  refine ⟨y, fun n => ?_⟩
  obtain ⟨a, ha1, ha2⟩ := hfac n
  rw [ha2, hy, ha1, mul_assoc]

end LemmaC

/-! ### Assembly -/

/-- A semiprimary ring has essential right socle. -/
theorem P_101_right_of_isSemiprimaryRing [IsSemiprimaryRing A] : P_101.right A := by
  have h20 : P_20 A := ‹IsSemiprimaryRing A›
  have : IsSemiprimaryRing Aᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' A P_20).mp h20
  intro K hK hcon
  obtain ⟨N, hNK, hN0, hNs⟩ := SemiprimaryINDual.exists_simple (R := Aᵐᵒᵖ) K hK
  exact hN0 (eq_bot_iff.2 fun x hx => hcon ▸ ⟨TauCeti.le_socle hNs hx, hNK hx⟩)

/-- **Right Kasch data**: a left Artinian right P-injective ring is right Kasch (T_100144), so every
local idempotent `e` has `0 ≠ s ∈ l(J) e`. -/
theorem kasch_data [IsArtinianRing A] (h95 : P_95.right A) {e : A} (he : IsLocalIdempotent e) :
    ∃ s : A, s ≠ 0 ∧ s * e = s ∧ ∀ j ∈ J, s * j = 0 := by
  have h25 : P_25 A := KaschACCP.P_25_of_isSemiperfectRing IsSemiprimaryRing.isSemiperfectRing
  obtain ⟨⟨-, hK81⟩, -, -⟩ := T_100144 (R := A) ⟨h95, h25, P_101_right_of_isSemiprimaryRing⟩
  exact exists_kasch_elt hK81 he

/-- Rows `A e` with `e` local are uniform in a left Artinian right P-injective ring. -/
theorem uniform_row [IsArtinianRing A] (h95 : P_95.right A) {e : A}
    (hloc : e ≠ 0 → IsLocalIdempotent e) :
    ∀ x y : A, x * e = x → y * e = y → x ≠ 0 → y ≠ 0 → ∃ a b : A, a * x = b * y ∧ a * x ≠ 0 := by
  intro x y hx hy hx0 hy0
  have he0 : e ≠ 0 := fun h => hx0 (by rw [← hx, h, mul_zero])
  have hP := rPInj_of_P_95_right h95
  obtain ⟨s, hs0, hse, hsJ⟩ := kasch_data h95 (hloc he0)
  obtain ⟨t, ht⟩ := exists_eq_mul_of_kasch hP (hloc he0) hse hsJ hx hx0
  obtain ⟨t', ht'⟩ := exists_eq_mul_of_kasch hP (hloc he0) hse hsJ hy hy0
  exact ⟨t, t', by rw [← ht, ← ht'], by rw [← ht]; exact hs0⟩

/-- **T_101170 in left-module form**: a left Artinian, left serial, right P-injective ring is left
CS. -/
theorem isCSRing_of_serial [IsArtinianRing A] (h77 : P_77.left A) (h95 : P_95.right A) :
    IsCSRing A := by
  classical
  have hP := rPInj_of_P_95_right h95
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s, c, hcmem, hsum, hidem, horth⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  let ε : s → A := fun l => c l
  have hε : CompleteOrthogonalIdempotents ε :=
    ⟨⟨fun l => hidem l l.property, fun l k hlk => horth l l.property k (fun h => hlk (Subtype.ext h.symm))⟩,
      by rw [Finset.sum_coe_sort s c]; exact hsum⟩
  have hchain : ∀ l : s, PIRSerial.LChain (ε l) := fun l N N' hN hN' =>
    hch l N N' (hN.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l l.property))))
      (hN'.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l l.property))))
  have hloc : ∀ l : s, ε l ≠ 0 → IsLocalIdempotent (ε l) := fun l h0 =>
    isLocalIdempotent_of_chain (hidem l l.property) h0 (hchain l)
  have hK : ∀ l : s, ε l ≠ 0 → IsLocalIdempotent (ε l) ∧
      ∃ t : A, t ≠ 0 ∧ t * ε l = t ∧ ∀ j ∈ J, t * j = 0 := fun l h0 =>
    ⟨hloc l h0, kasch_data h95 (hloc l h0)⟩
  exact isCSRing_of_extends hε (fun l => uniform_row h95 (hloc l))
    (fun l => extProp_of_lchain hP hε hK (hchain l))

end PInjCS

end DartLean
