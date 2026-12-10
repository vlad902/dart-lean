module

public import DartLean.Slop.Injectivity.RightMininjectiveHelpers
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingTheorems.T_151
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # Left Bezout, orthogonally finite, right nonsingular ⟹ right mininjective (`T_101894`)

This project's own argument; no published source is known.  Nicholson–Yousif,
*Quasi-Frobenius Rings* (CUP 2003), Lemma 2.1 supplies the elementwise criterion used below.

Throughout `R` is left Bezout (`IsBezout R`: finitely generated left ideals are principal).

* `BezoutOrthMin.mul_mul_eq_zero_of_semicentral` (**Lemma G**): if moreover `R` is Dedekind
  finite and `E` is an idempotent with `E R (1 - E) = 0`, then `(1 - E) R E = 0`.  Put
  `f = 1 - E`, take `0 ≠ x ∈ f R E` and write `R f + R x = R w`, `w = a₀ + q` with
  `a₀ ∈ R f = f R f`, `q ∈ R x ⊆ f R E`.  From `f = c w` and `x = d w` one reads off
  `c a₀ = f`, `d a₀ = 0`, `d q = x`; Dedekind finiteness of `R` applied to
  `(f c f + E)(a₀ + E) = 1` gives `a₀ c f = f`, so `d f = 0` and `x = d q = d f q = 0`.
* `BezoutOrthMin.exists_good_of_P_39`: if `e R` is a simple right ideal (`e² = e`), call an
  idempotent `E` *good* if `e E = e` and `e R y = 0 ⟹ E y = 0` (i.e. `E` lies in the two-sided
  ideal `R e R`).  If `e R (1 - E) ≠ 0`, then `e r (1 - E) z = e` for some `r, z`; with
  `p = e r (1 - E)`, `q = (1 - E) z e` we get `p q = e`, and `g = q p` is a nonzero idempotent
  orthogonal to `E` with `E + g` good.  Iterating from `E = e` would produce an infinite family of
  nonzero orthogonal idempotents, so by orthogonal finiteness some good `E` has `e R (1 - E) = 0`.
* `BezoutOrthMin.exists_mul_eq_of_simple`: for such `e`, every `0 ≠ x ∈ R e` has `e ∈ R x`,
  i.e. `R e` is a simple left ideal.  Lemma G (with `E R (1 - E) ⊆ R e R (1 - E) = 0`) forces
  `x = E x`, so `e s x ≠ 0` for some `s`, and `e s x` is invertible in the division ring `e R e`.
* `BezoutOrthMin.P_179_right`: let `k R` be a minimal right ideal.  Right nonsingularity gives
  `a ≠ 0` with `a R ∩ r(k) = 0`; from `k a z = k`, `e = a z` is an idempotent with `r(e) = r(k)`.
  So `e R ≅ k R` is simple, `y ∈ l r(k)` satisfies `y = y e`, and `k = k e ∈ R e` gives
  `e ∈ R k`, hence `y ∈ R k` (elementwise right mininjectivity, Nicholson–Yousif Lemma 2.1).
-/

namespace BezoutOrthMin

variable {R : Type u} [Ring R]

/-- In a left Bezout, Dedekind-finite ring, an idempotent `E` with `E R (1 - E) = 0` also has
`(1 - E) R E = 0`. -/
theorem mul_mul_eq_zero_of_semicentral (hB : IsBezout R) (hdf : IsDedekindFiniteMonoid R)
    {E : R} (hE : IsIdempotentElem E) (hEf : ∀ r : R, E * r * (1 - E) = 0) (x : R) :
    (1 - E) * x * E = 0 := by
  have hf : IsIdempotentElem (1 - E) := hE.one_sub
  have hfE : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hE.eq, sub_self]
  have hEf' : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  -- every element of `R (1 - E)` lies in `(1 - E) R (1 - E)`
  have hRf : ∀ r : R, r * (1 - E) = (1 - E) * (r * (1 - E)) := by
    intro r
    have := hEf r
    rw [sub_mul, one_mul, ← mul_assoc, this, sub_zero]
  set f := 1 - E with hfdef
  set y := f * x * E with hy
  by_contra hy0
  obtain ⟨w, hw⟩ := (hB.isPrincipal_of_FG (Ideal.span {f, y})
    (Submodule.fg_span (Set.toFinite _))).principal
  have hwmem : w ∈ Ideal.span {f, y} := hw ▸ Ideal.mem_span_singleton_self w
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hwmem
  have hfmem : f ∈ Ideal.span {w} := by
    have : f ∈ Ideal.span {f, y} := Ideal.subset_span (by simp)
    rwa [hw] at this
  have hymem : y ∈ Ideal.span {w} := by
    have : y ∈ Ideal.span {f, y} := Ideal.subset_span (by simp)
    rwa [hw] at this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hfmem
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hymem
  rw [smul_eq_mul, smul_eq_mul] at hαβ
  set a₀ := α * f with ha₀
  set q := β * y with hq
  have hyE : y * E = y := by rw [hy, mul_assoc, hE.eq]
  have hyf : y * f = 0 := by rw [hy, mul_assoc, hEf', mul_zero]
  have hfy : f * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, hf.eq]
  have hqE : q * E = q := by rw [hq, mul_assoc, hyE]
  have hqf : q * f = 0 := by rw [hq, mul_assoc, hyf, mul_zero]
  have ha₀E : a₀ * E = 0 := by rw [ha₀, mul_assoc, hfE, mul_zero]
  have ha₀f : a₀ * f = a₀ := by rw [ha₀, mul_assoc, hf.eq]
  have hfa₀ : f * a₀ = a₀ := by rw [ha₀, ← hRf α]
  have hfq : f * q = q := by
    calc f * q = f * (β * (f * y)) := by rw [hfy]
      _ = f * (β * f) * y := by simp only [mul_assoc]
      _ = q := by rw [← hRf β, mul_assoc, hfy]
  have hEa₀ : E * a₀ = 0 := by rw [← hfa₀, ← mul_assoc, hEf', zero_mul]
  -- `f = c a₀ + c q` and `y = d a₀ + d q`
  rw [← hαβ] at hc hd
  have hcq : c * q = 0 := by
    have := congrArg (· * E) hc
    simp only [mul_add, add_mul, mul_assoc, ha₀E, hqE, mul_zero, zero_add, hfE] at this
    exact this
  have hca₀ : c * a₀ = f := by rw [← hc, mul_add, hcq, add_zero]
  have hda₀ : d * a₀ = 0 := by
    have := congrArg (· * f) hd
    simp only [mul_add, add_mul, mul_assoc, ha₀f, hqf, mul_zero, add_zero, hyf] at this
    exact this
  -- Dedekind finiteness: `(f c f + E) (a₀ + E) = 1`
  have hCA : (f * c * f + E) * (a₀ + E) = 1 := by
    have h1 : f * c * f * a₀ = f := by rw [mul_assoc, hfa₀, mul_assoc, hca₀, hf.eq]
    have h2 : f * c * f * E = 0 := by rw [mul_assoc, hfE, mul_zero]
    rw [add_mul, mul_add, mul_add, h1, h2, hEa₀, hE.eq, add_zero, zero_add, hfdef,
      sub_add_cancel]
  have hAC := hdf.mul_eq_one_symm hCA
  have hac : a₀ * c * f = f := by
    have h1 : a₀ * (f * c * f) = a₀ * c * f := by rw [← mul_assoc, ← mul_assoc, ha₀f]
    have h2 : E * (f * c * f) = 0 := by rw [← mul_assoc, ← mul_assoc, hEf', zero_mul, zero_mul]
    rw [mul_add, add_mul, add_mul, h1, h2, ha₀E, hE.eq] at hAC
    simp only [add_zero, zero_add] at hAC
    exact (eq_sub_of_add_eq hAC).trans hfdef.symm
  have hdf0 : d * f = 0 := by rw [← hac, ← mul_assoc, ← mul_assoc, hda₀, zero_mul, zero_mul]
  apply hy0
  rw [← hd, mul_add, hda₀, zero_add, ← hfq, ← mul_assoc, hdf0, zero_mul]

/-- An idempotent `E` is *good* for `e` if `e E = e` and `E` kills everything `e R` kills
(equivalently, `E ∈ R e R`). -/
def Good (e E : R) : Prop :=
  IsIdempotentElem E ∧ e * E = e ∧ ∀ y : R, (∀ s : R, e * s * y = 0) → E * y = 0

theorem good_self {e : R} (he : IsIdempotentElem e) : Good e e :=
  ⟨he, he.eq, fun y hy => by simpa using hy 1⟩

/-- **Extension step.** If `e R` is simple, `E` is good and `e R (1 - E) ≠ 0`, then there is a
nonzero idempotent `g` orthogonal to `E` with `E + g` good. -/
theorem exists_extend {e E : R} (he : IsIdempotentElem e)
    (hmin : ∀ x : R, e * x ≠ 0 → ∃ z, e * x * z = e) (hG : Good e E) {r : R}
    (hr : e * r * (1 - E) ≠ 0) :
    ∃ g : R, IsIdempotentElem g ∧ g ≠ 0 ∧ E * g = 0 ∧ g * E = 0 ∧ Good e (E + g) := by
  obtain ⟨hE, heE, hkill⟩ := hG
  obtain ⟨f, hfdef⟩ : ∃ f, f = 1 - E := ⟨_, rfl⟩
  rw [← hfdef] at hr
  have hf : f * f = f := by rw [hfdef]; exact hE.one_sub.eq
  have hfE : f * E = 0 := by rw [hfdef, sub_mul, one_mul, hE.eq, sub_self]
  have hEf : E * f = 0 := by rw [hfdef, mul_sub, mul_one, hE.eq, sub_self]
  have hef : e * f = 0 := by rw [hfdef, mul_sub, mul_one, heE, sub_self]
  obtain ⟨p, hp⟩ : ∃ p, p = e * r * f := ⟨_, rfl⟩
  rw [← hp] at hr
  have hep : e * p = p := by rw [hp, ← mul_assoc, ← mul_assoc, he.eq]
  have hpf : p * f = p := by rw [hp, mul_assoc, hf]
  obtain ⟨z, hz⟩ := hmin p (by rwa [hep])
  rw [hep] at hz
  obtain ⟨q, hq⟩ : ∃ q, q = f * z * e := ⟨_, rfl⟩
  have hpq : p * q = e := by rw [hq, ← mul_assoc, ← mul_assoc, hpf, hz, he.eq]
  have hqe : q * e = q := by rw [hq, mul_assoc, he.eq]
  have hEq : E * q = 0 := by rw [hq, ← mul_assoc, ← mul_assoc, hEf, zero_mul, zero_mul]
  have heq0 : e * q = 0 := by rw [hq, ← mul_assoc, ← mul_assoc, hef, zero_mul, zero_mul]
  have hpE : p * E = 0 := by rw [← hpf, mul_assoc, hfE, mul_zero]
  have hpy : ∀ y : R, (∀ s : R, e * s * y = 0) → p * y = 0 := fun y hy => by
    rw [hp, mul_assoc e r f]; exact hy _
  have hgg : q * p * (q * p) = q * p := by
    rw [mul_assoc, ← mul_assoc p, hpq, ← mul_assoc, hqe]
  have hEg : E * (q * p) = 0 := by rw [← mul_assoc, hEq, zero_mul]
  have hgE : q * p * E = 0 := by rw [mul_assoc, hpE, mul_zero]
  refine ⟨q * p, hgg, ?_, hEg, hgE, ?_, ?_, ?_⟩
  · intro h0
    have h1 : p * (q * p) * q = e := by rw [← mul_assoc, hpq, mul_assoc, hpq, he.eq]
    rw [h0, mul_zero, zero_mul] at h1
    exact hr (by rw [← hep, ← h1, zero_mul])
  · change (E + q * p) * (E + q * p) = E + q * p
    rw [add_mul, mul_add, mul_add, hE.eq, hEg, hgE, hgg, add_zero, zero_add]
  · rw [mul_add, heE, ← mul_assoc, heq0, zero_mul, add_zero]
  · intro y hy
    rw [add_mul, hkill y hy, mul_assoc, hpy y hy, mul_zero, add_zero]

/-- **Termination via orthogonal finiteness.** If `e R` is simple, some good `E` has
`e R (1 - E) = 0`. -/
theorem exists_good_of_P_39 (h39 : P_39 R) {e : R} (he : IsIdempotentElem e)
    (hmin : ∀ x : R, e * x ≠ 0 → ∃ z, e * x * z = e) :
    ∃ E : R, Good e E ∧ ∀ r : R, e * r * (1 - E) = 0 := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ E : {E : R // Good e E}, ∃ g : R,
      (IsIdempotentElem g ∧ g ≠ 0 ∧ E.val * g = 0 ∧ g * E.val = 0) ∧ Good e (E.val + g) := by
    intro E
    obtain ⟨r, hr⟩ := hcon E.val E.property
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_extend he hmin E.property hr
    exact ⟨g, ⟨h1, h2, h3, h4⟩, h5⟩
  choose G hG hGood using hstep
  obtain ⟨F, hF⟩ : ∃ F : ℕ → {E : R // Good e E},
      ∀ n, (F (n + 1)).val = (F n).val + G (F n) :=
    ⟨fun n => Nat.rec ⟨e, good_self he⟩ (fun _ E => ⟨E.val + G E, hGood E⟩) n, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → R, ∀ n, g n = G (F n) := ⟨fun n => G (F n), fun _ => rfl⟩
  have hgi : ∀ n, IsIdempotentElem (g n) := fun n => hg n ▸ (hG (F n)).1
  have hFg : ∀ n, (F n).val * g n = 0 := fun n => hg n ▸ (hG (F n)).2.2.1
  have hgF : ∀ n, g n * (F n).val = 0 := fun n => hg n ▸ (hG (F n)).2.2.2
  have hF' : ∀ n, (F (n + 1)).val = (F n).val + g n := fun n => by rw [hF, hg]
  have habs : ∀ m k, (F (m + k + 1)).val * g m = g m ∧ g m * (F (m + k + 1)).val = g m := by
    intro m k
    induction k with
    | zero =>
      rw [Nat.add_zero, hF', add_mul, mul_add, hFg, hgF, (hgi m).eq]
      simp
    | succ k ih =>
      rw [show m + (k + 1) + 1 = m + k + 1 + 1 by omega, hF', add_mul, mul_add, ih.1, ih.2]
      refine ⟨?_, ?_⟩
      · rw [← ih.1, ← mul_assoc, hgF, zero_mul, add_zero, ih.1]
      · rw [← ih.2, mul_assoc, hFg, mul_zero, add_zero, ih.2]
  have hlt : ∀ i j, i < j → g i * g j = 0 ∧ g j * g i = 0 := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨?_, ?_⟩
    · rw [← (habs i k).2, mul_assoc, hFg, mul_zero]
    · rw [← (habs i k).1, ← mul_assoc, hgF, zero_mul]
  refine h39 ⟨g, ⟨hgi, fun i j hij => ?_⟩, fun n => hg n ▸ (hG (F n)).2.1⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (hlt i j h).1
  · exact (hlt j i h).2

/-- In a left Bezout, orthogonally finite ring, if `e² = e` and `e R` is a simple right ideal,
then `R e` is a simple left ideal: every `0 ≠ x ∈ R e` has `e ∈ R x`. -/
theorem exists_mul_eq_of_simple (hB : IsBezout R) (h39 : P_39 R) {e : R}
    (he : IsIdempotentElem e) (hmin : ∀ x : R, e * x ≠ 0 → ∃ z, e * x * z = e) {x : R}
    (hx : x * e = x) (hx0 : x ≠ 0) : ∃ t : R, t * x = e := by
  have hdf : IsDedekindFiniteMonoid R := T_151 h39
  obtain ⟨E, ⟨hE, heE, hkill⟩, hER⟩ := exists_good_of_P_39 h39 he hmin
  have hEf : ∀ r : R, E * r * (1 - E) = 0 := fun r => by
    rw [mul_assoc]
    exact hkill _ fun s => by rw [← mul_assoc, mul_assoc e s r]; exact hER (s * r)
  have hG := mul_mul_eq_zero_of_semicentral hB hdf hE hEf x
  have hxE : x * E = x := by rw [← hx, mul_assoc, heE]
  rw [mul_assoc, hxE, sub_mul, one_mul, sub_eq_zero] at hG
  -- `x = E x`, so `e s x ≠ 0` for some `s`
  obtain ⟨s, hs⟩ : ∃ s, e * s * x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (by rw [hG, hkill x h])
  set d := e * s * x with hd
  have hed : e * d = d := by rw [hd, ← mul_assoc, ← mul_assoc, he.eq]
  have hde : d * e = d := by rw [hd, mul_assoc, hx]
  obtain ⟨z, hz⟩ := hmin (s * x) (by rwa [← mul_assoc])
  rw [← mul_assoc, ← hd] at hz
  set w := e * z * e with hw
  have hdw : d * w = e := by rw [hw, ← mul_assoc, ← mul_assoc, hde, hz, he.eq]
  have hew : e * w = w := by rw [hw, ← mul_assoc, ← mul_assoc, he.eq]
  have hw0 : e * w ≠ 0 := by
    rw [hew]
    intro h0
    apply hs
    rw [← hde, ← hdw, h0, mul_zero, mul_zero]
  obtain ⟨z', hz'⟩ := hmin w hw0
  rw [hew] at hz'
  set v := e * z' * e with hv
  have hwe : w * e = w := by rw [hw, mul_assoc, he.eq]
  have hwv : w * v = e := by rw [hv, ← mul_assoc, ← mul_assoc, hwe, hz', he.eq]
  have hdv : d = v := by
    rw [← hde, ← hwv, ← mul_assoc, hdw, hv, ← mul_assoc, ← mul_assoc, he.eq]
  refine ⟨w * e * s, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc e, ← hd, hdv, hwv]

/-- **Left Bezout ∧ orthogonally finite ∧ right nonsingular ⟹ right mininjective.** -/
theorem P_179_right (h73 : P_73.right R) (h67 : P_67.left R) (h39 : P_39 R) :
    P_179.right R := by
  have hB : IsBezout R := h67
  have hns : IsLeftNonsingular Rᵐᵒᵖ := h73
  apply RightMin.P_179_right_of_elem
  intro k y hk0 hmin hy
  -- `r(k)` is not essential: some `a ≠ 0` has `a R ∩ r(k) = 0`
  have hne : ¬ IsEssential (leftAnnihilator ({MulOpposite.op k} : Set Rᵐᵒᵖ)) := fun h =>
    hk0 (MulOpposite.op_injective (by simpa using hns _ h))
  unfold IsEssential at hne
  push Not at hne
  obtain ⟨K, hK, hKinf⟩ := hne
  obtain ⟨a', haK, ha0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  set a := a'.unop with ha
  have ha0 : a ≠ 0 := fun h => ha0' (by rw [← MulOpposite.op_unop a', ← ha, h,
    MulOpposite.op_zero])
  have hkill : ∀ r : R, k * (a * r) = 0 → a * r = 0 := by
    intro r hr
    have hmem : MulOpposite.op (a * r) ∈
        leftAnnihilator ({MulOpposite.op k} : Set Rᵐᵒᵖ) ⊓ K := by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, hr, MulOpposite.op_zero]
      · rw [MulOpposite.op_mul, ha, MulOpposite.op_unop]
        exact K.smul_mem _ haK
    rw [hKinf] at hmem
    exact MulOpposite.op_injective ((Submodule.mem_bot _).mp hmem)
  have hka : k * a ≠ 0 := fun h => ha0 (by simpa using hkill 1 (by simpa using h))
  obtain ⟨z, hz⟩ := hmin a hka
  set e := a * z with he_def
  have hke : k * e = k := by rw [he_def, ← mul_assoc, hz]
  have he : IsIdempotentElem e := by
    have h1 : k * (a * (z * a * z - z)) = 0 := by
      simp only [mul_sub, ← mul_assoc, hz, sub_self]
    have h2 := hkill _ h1
    rw [mul_sub, sub_eq_zero] at h2
    change a * z * (a * z) = a * z
    simpa [mul_assoc] using h2
  have hr : ∀ m : R, k * m = 0 ↔ e * m = 0 := by
    intro m
    refine ⟨fun h => ?_, fun h => by rw [← hke, mul_assoc, h, mul_zero]⟩
    have := hkill (z * m) (by rw [← mul_assoc, ← mul_assoc, hz, h])
    rw [he_def, mul_assoc, this]
  have hmin_e : ∀ x : R, e * x ≠ 0 → ∃ z', e * x * z' = e := by
    intro x hx
    obtain ⟨z', hz'⟩ := hmin x (fun h => hx ((hr x).mp h))
    refine ⟨z', ?_⟩
    have h1 : k * (x * z' - 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hz', sub_self]
    have h2 := (hr _).mp h1
    rwa [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h2
  obtain ⟨t, ht⟩ := exists_mul_eq_of_simple hB h39 he hmin_e hke hk0
  have hye : y * (1 - e) = 0 := hy _ (by rw [mul_sub, mul_one, hke, sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at hye
  exact ⟨y * t, by rw [mul_assoc, ht, ← hye]⟩

end BezoutOrthMin

end DartLean
