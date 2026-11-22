module

public import DartLean.Slop.Rings.R_31.HalfTranslation

@[expose] public section

namespace DartLean

universe u

/-! # The `T`-basis of `RING_000031` and the absorption lemma

Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics **44**, Pitman
(1980), Example 1.36, p. 28, describe `R = KS/cKS` as "the `K`-algebra which has the elements of
`T` as a `K`-basis".  `DartLean/Slop/Rings/R_31/HalfTranslation.lean` already records the two
halves that individual cells have needed so far (`basisElem s ≠ 0` for `s ∈ T`, and the
vanishing of the `T`-coefficients on `cKS`).  This file adds the missing converse,

* `mk_eq_zero_iff` — `mk f = 0` iff every `T`-coefficient of `f` vanishes,

and, on top of it, the **absorption lemma** which is the engine of p. 29's uniform-dimension
argument:

> Let `I` be a non-zero right ideal of `R`.  We shall show that `I` contains an element of `T`.

Formalized as `exists_mul_right_eq_basisElem`: for every `x ≠ 0` in `R` there are `t ∈ T` and
`r ∈ R` with `x * r = basisElem t`.  `exists_mul_left_eq_basisElem` is the left-handed mirror
(p. 30: *"The corresponding left-handed properties can be proved similarly, basically by replacing
the ordering `f ⪰ g` used above by the ordering defined by `f ⪰ g` if and only if
`g⁻¹(p) ≥ f⁻¹(p)`"*).

## Three real-valued invariants of `s ∈ S`

The book compares elements of `G` by their values at the separating point `p`.  Three such
comparisons occur, and all three are *injective* on `G` precisely because `p` separates `G`:

* `valP s = s(p)` — the book's own order `⪰`; `s ∈ T` iff `valP s < p + 1`;
* `qP s = s⁻¹(p + 1)` — the invariant that governs products: `a * b ∈ T ↔ valP b < qP a`
  (`mul_mem_T_iff`), so `qP` ranks the *left* factors and `valP` the right ones;
* `nP s = s⁻¹(p)` — the invariant governing divisibility on the left
  (`basisElem_eq_mul_right`), i.e. exactly the p. 30 ordering quoted above.

The absorption argument multiplies `x` by a single basis element `w` chosen so that exactly one
term of `x`'s `T`-expansion survives; `w` is built from the *second*-extreme element of the
support, as `t₂⁻¹c` on the right (Chatters–Hajarnavis' own multiplier, p. 29) and `c t₂⁻¹` on the
left.
-/

namespace R_31

open AnalyticTrans

variable {prm : Param.{u}}

/-! ### The three invariants -/

/-- `valP s = s(p)`: Chatters–Hajarnavis' order `⪰` on `W`, read off at the separating point. -/
def valP (s : S prm) : ℝ := (s : AnalyticTrans) prm.p

/-- `qP s = s⁻¹(p + 1)`. -/
noncomputable def qP (s : S prm) : ℝ := ((s : AnalyticTrans)⁻¹) (prm.p + 1)

/-- `nP s = s⁻¹(p)`. -/
noncomputable def nP (s : S prm) : ℝ := ((s : AnalyticTrans)⁻¹) prm.p

theorem valP_def (s : S prm) : valP s = (s : AnalyticTrans) prm.p := rfl

theorem apply_qP (s : S prm) : (s : AnalyticTrans) (qP s) = prm.p + 1 :=
  AnalyticTrans.apply_inv_apply _ _

theorem apply_nP (s : S prm) : (s : AnalyticTrans) (nP s) = prm.p :=
  AnalyticTrans.apply_inv_apply _ _

theorem p_le_valP (s : S prm) : prm.p ≤ valP s := s.property.1

theorem mem_T_iff_valP {s : S prm} : s ∈ T prm ↔ valP s < prm.p + 1 := Iff.rfl

theorem valP_lt_of_mem_T {s : S prm} (hs : s ∈ T prm) : valP s < prm.p + 1 := hs

theorem valP_mul (a b : S prm) : valP (a * b) = (a : AnalyticTrans) (valP b) := rfl

theorem apply_add_one (s : S prm) : (s : AnalyticTrans) (prm.p + 1) = valP s + 1 :=
  AnalyticTrans.map_add_one _ _

@[simp] theorem valP_one : valP (1 : S prm) = prm.p := rfl

@[simp] theorem qP_one : qP (1 : S prm) = prm.p + 1 := by
  change (((1 : S prm) : AnalyticTrans)⁻¹) (prm.p + 1) = prm.p + 1
  rw [Submonoid.coe_one, inv_one, AnalyticTrans.one_apply]

@[simp] theorem nP_one : nP (1 : S prm) = prm.p := by
  change (((1 : S prm) : AnalyticTrans)⁻¹) prm.p = prm.p
  rw [Submonoid.coe_one, inv_one, AnalyticTrans.one_apply]

/-- `qP s ≤ p + 1` for every `s ∈ S`. -/
theorem qP_le (s : S prm) : qP s ≤ prm.p + 1 := by
  refine AnalyticTrans.le_iff_le (f := (s : AnalyticTrans)).mp ?_
  rw [apply_qP, apply_add_one]
  linarith [p_le_valP s]

/-- `nP s ≤ p` for every `s ∈ S`. -/
theorem nP_le (s : S prm) : nP s ≤ prm.p := by
  refine AnalyticTrans.le_iff_le (f := (s : AnalyticTrans)).mp ?_
  rw [apply_nP]
  exact p_le_valP s

/-- `p < qP s` for `s ∈ T`. -/
theorem p_lt_qP_of_mem_T {s : S prm} (hs : s ∈ T prm) : prm.p < qP s := by
  refine AnalyticTrans.lt_iff_lt (f := (s : AnalyticTrans)).mp ?_
  rw [apply_qP]
  exact hs

theorem nP_lt_of_p_lt_valP {s : S prm} (hs : prm.p < valP s) : nP s < prm.p := by
  refine AnalyticTrans.lt_iff_lt (f := (s : AnalyticTrans)).mp ?_
  rw [apply_nP]
  exact hs

/-- `p - 1 ≤ nP s` whenever `valP s ≤ p + 1`; in particular for every `s ∈ T`. -/
theorem sub_one_le_nP {s : S prm} (hs : valP s ≤ prm.p + 1) : prm.p - 1 ≤ nP s := by
  have hs' : (s : AnalyticTrans) prm.p ≤ prm.p + 1 := hs
  refine AnalyticTrans.le_iff_le (f := (s : AnalyticTrans)).mp ?_
  rw [apply_nP, AnalyticTrans.map_sub_one]
  linarith

/-! ### The separating point makes the invariants injective -/

theorem coe_mem_bergmanG (s : S prm) : (s : AnalyticTrans) ∈ BergmanG := s.property.2

theorem valP_injective {s s' : S prm} (h : valP s = valP s') : s = s' :=
  Subtype.ext (by
    by_contra hne
    exact prm.hp _ (coe_mem_bergmanG s) _ (coe_mem_bergmanG s') hne h)

theorem qP_injective {s s' : S prm} (h : qP s = qP s') : s = s' := by
  have hmem : ∀ a : S prm, ((a : AnalyticTrans)⁻¹ * AnalyticTrans.c) ∈ BergmanG := fun a =>
    mul_mem (inv_mem (coe_mem_bergmanG a)) AnalyticTrans.c_mem_bergmanG
  have hval : ∀ a : S prm, ((a : AnalyticTrans)⁻¹ * AnalyticTrans.c) prm.p = qP a := fun _ => rfl
  have heq : ((s : AnalyticTrans)⁻¹ * AnalyticTrans.c)
      = ((s' : AnalyticTrans)⁻¹ * AnalyticTrans.c) := by
    by_contra hne
    exact prm.hp _ (hmem s) _ (hmem s') hne (by rw [hval, hval, h])
  exact Subtype.ext (inv_injective (mul_right_cancel heq))

theorem nP_injective {s s' : S prm} (h : nP s = nP s') : s = s' := by
  have heq : (s : AnalyticTrans)⁻¹ = (s' : AnalyticTrans)⁻¹ := by
    by_contra hne
    exact prm.hp _ (inv_mem (coe_mem_bergmanG s)) _ (inv_mem (coe_mem_bergmanG s')) hne h
  exact Subtype.ext (inv_injective heq)

/-! ### When is a product in `T`? -/

/-- **The membership criterion for products**: `a * b ∈ T` iff `valP b < qP a`.  Read with `a`
varying it ranks left factors by `qP`; with `b` varying it ranks right factors by `valP`. -/
theorem mul_mem_T_iff (a b : S prm) : a * b ∈ T prm ↔ valP b < qP a := by
  constructor
  · intro h
    refine AnalyticTrans.lt_iff_lt (f := (a : AnalyticTrans)).mp ?_
    rw [apply_qP]
    exact h
  · intro h
    have h2 := (AnalyticTrans.lt_iff_lt (f := (a : AnalyticTrans))).mpr h
    rw [apply_qP] at h2
    exact h2

/-- If `a ∉ T` then `qP a ≤ p`. -/
theorem qP_le_p_of_notMem_T {a : S prm} (ha : a ∉ T prm) : qP a ≤ prm.p := by
  refine AnalyticTrans.le_iff_le (f := (a : AnalyticTrans)).mp ?_
  rw [apply_qP]
  exact not_lt.1 ha

theorem mul_notMem_T_of_left {a : S prm} (ha : a ∉ T prm) (b : S prm) : a * b ∉ T prm := by
  rw [mul_mem_T_iff]
  exact not_lt.2 ((qP_le_p_of_notMem_T ha).trans (p_le_valP b))

theorem mul_notMem_T_of_right (a : S prm) {b : S prm} (hb : b ∉ T prm) : a * b ∉ T prm := by
  rw [mul_mem_T_iff]
  exact not_lt.2 ((qP_le a).trans (not_lt.1 hb))

/-! ### Cancellation in `S` -/

theorem mul_right_cancel' {a b c : S prm} (h : a * c = b * c) : a = b :=
  Subtype.ext (mul_right_cancel (b := (c : AnalyticTrans)) (congrArg Subtype.val h))

theorem mul_left_cancel' {a b c : S prm} (h : a * b = a * c) : b = c :=
  Subtype.ext (mul_left_cancel (a := (a : AnalyticTrans)) (congrArg Subtype.val h))

/-! ### `mk f = 0` is exactly the vanishing of the `T`-coefficients -/

/-- The converse of `coeff_eq_zero_of_mem_cKS`: an element of `KS` all of whose `T`-coefficients
vanish is supported on `cS`, hence lies in `cKS`. -/
theorem mem_cKS_of_coeff_T_eq_zero {f : KS prm} (hf : ∀ t ∈ T prm, f.coeff t = 0) :
    f ∈ cKS prm := by
  classical
  have hrep : f = ∑ s ∈ f.coeff.support, MonoidAlgebra.single s (f.coeff s) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    simp [Finsupp.sum]
  rw [hrep]
  refine sum_mem fun s hs => ?_
  have hsT : s ∉ T prm := fun hc => (Finsupp.mem_support_iff.1 hs) (hf s hc)
  obtain ⟨t', hst⟩ := exists_eq_cS_mul_of_notMem_T hsT
  refine mem_cKS_iff.2 ⟨MonoidAlgebra.single t' (f.coeff s), ?_⟩
  rw [cAlg_def, MonoidAlgebra.single_mul_single, mul_one, ← cS_mul_comm t', ← hst]

/-- **`mk f = 0` iff every `T`-coefficient of `f` vanishes.** -/
theorem mk_eq_zero_iff (f : KS prm) : mk prm f = 0 ↔ ∀ t ∈ T prm, f.coeff t = 0 :=
  ⟨fun h _ ht => coeff_eq_zero_of_mem_cKS (Ideal.Quotient.eq_zero_iff_mem.1 h) ht,
    fun h => Ideal.Quotient.eq_zero_iff_mem.2 (mem_cKS_of_coeff_T_eq_zero h)⟩

/-! ### Choosing the multiplier -/

/-- The multiplier for the right-handed absorption: `w ∈ T` whose value at `p` separates the
`qP`-largest element `t₁` of a finite `D ⊆ T` from all the others.  For `D = {t₁}` take `w = 1`;
otherwise `w = t₂⁻¹c` for the `qP`-largest `t₂ ∈ D \ {t₁}` (Chatters–Hajarnavis, p. 29). -/
theorem exists_separating_mul_right (D : Finset (S prm)) (hDT : ∀ s ∈ D, s ∈ T prm)
    {t₁ : S prm} (ht₁ : t₁ ∈ D) (hmax : ∀ s ∈ D, qP s ≤ qP t₁) :
    ∃ w : S prm, w ∈ T prm ∧ valP w < qP t₁ ∧ ∀ s ∈ D, s ≠ t₁ → qP s ≤ valP w := by
  classical
  rcases (D.erase t₁).eq_empty_or_nonempty with hE | hE
  · refine ⟨1, one_mem_T, ?_, fun s hs hst => ?_⟩
    · rw [valP_one]
      exact p_lt_qP_of_mem_T (hDT _ ht₁)
    · have : s ∈ D.erase t₁ := Finset.mem_erase.2 ⟨hst, hs⟩
      rw [hE] at this
      exact absurd this (Finset.notMem_empty s)
  obtain ⟨t₂, ht₂, ht₂max⟩ := (D.erase t₁).exists_max_image qP hE
  have ht₂D : t₂ ∈ D := Finset.mem_of_mem_erase ht₂
  have ht₂ne : t₂ ≠ t₁ := (Finset.mem_erase.1 ht₂).1
  have ht₂T : t₂ ∈ T prm := hDT _ ht₂D
  have hlt : qP t₂ < qP t₁ :=
    lt_of_le_of_ne (hmax _ ht₂D) fun h => ht₂ne (qP_injective h)
  have hmemS : ((t₂ : AnalyticTrans)⁻¹ * AnalyticTrans.c) ∈ S prm := by
    refine mem_S_of ?_ (mul_mem (inv_mem (coe_mem_bergmanG t₂)) AnalyticTrans.c_mem_bergmanG)
    exact le_of_lt (p_lt_qP_of_mem_T ht₂T)
  have hvw : valP (⟨_, hmemS⟩ : S prm) = qP t₂ := rfl
  refine ⟨⟨_, hmemS⟩, mem_T_iff_valP.2 ?_, ?_, ?_⟩
  · rw [hvw]
    exact lt_of_lt_of_le hlt (qP_le t₁)
  · rw [hvw]; exact hlt
  · intro s hs hst
    rw [hvw]
    exact ht₂max s (Finset.mem_erase.2 ⟨hst, hs⟩)

/-- The mirror multiplier for the left-handed absorption: `w = c t₂⁻¹` for the `valP`-smallest
`t₂ ∈ D \ {t₁}`, where `t₁` is the `valP`-smallest element of `D`. -/
theorem exists_separating_mul_left (D : Finset (S prm)) (hDT : ∀ s ∈ D, s ∈ T prm)
    {t₁ : S prm} (ht₁ : t₁ ∈ D) (hmin : ∀ s ∈ D, valP t₁ ≤ valP s) :
    ∃ w : S prm, w ∈ T prm ∧ valP t₁ < qP w ∧ ∀ s ∈ D, s ≠ t₁ → qP w ≤ valP s := by
  classical
  rcases (D.erase t₁).eq_empty_or_nonempty with hE | hE
  · refine ⟨1, one_mem_T, ?_, fun s hs hst => ?_⟩
    · rw [qP_one]
      exact valP_lt_of_mem_T (hDT _ ht₁)
    · have : s ∈ D.erase t₁ := Finset.mem_erase.2 ⟨hst, hs⟩
      rw [hE] at this
      exact absurd this (Finset.notMem_empty s)
  obtain ⟨t₂, ht₂, ht₂min⟩ := (D.erase t₁).exists_min_image valP hE
  have ht₂D : t₂ ∈ D := Finset.mem_of_mem_erase ht₂
  have ht₂ne : t₂ ≠ t₁ := (Finset.mem_erase.1 ht₂).1
  have ht₂T : t₂ ∈ T prm := hDT _ ht₂D
  have hlt : valP t₁ < valP t₂ :=
    lt_of_le_of_ne (hmin _ ht₂D) fun h => ht₂ne (valP_injective h).symm
  have hp_lt : prm.p < valP t₂ := lt_of_le_of_lt (p_le_valP t₁) hlt
  have hnlt : nP t₂ < prm.p := nP_lt_of_p_lt_valP hp_lt
  have hmemS : (AnalyticTrans.c * (t₂ : AnalyticTrans)⁻¹) ∈ S prm := by
    refine mem_S_of ?_ (mul_mem AnalyticTrans.c_mem_bergmanG (inv_mem (coe_mem_bergmanG t₂)))
    have h1 : (AnalyticTrans.c * (t₂ : AnalyticTrans)⁻¹) prm.p = nP t₂ + 1 := rfl
    have h2 : prm.p - 1 ≤ nP t₂ := sub_one_le_nP (le_of_lt (valP_lt_of_mem_T ht₂T))
    rw [h1]; linarith
  have hvw : valP (⟨_, hmemS⟩ : S prm) = nP t₂ + 1 := rfl
  have hqw : qP (⟨_, hmemS⟩ : S prm) = valP t₂ := by
    have h1 : ((⟨_, hmemS⟩ : S prm) : AnalyticTrans)⁻¹
        = (t₂ : AnalyticTrans) * AnalyticTrans.c⁻¹ := by
      change (AnalyticTrans.c * (t₂ : AnalyticTrans)⁻¹)⁻¹ = _
      rw [mul_inv_rev, inv_inv]
    change ((⟨_, hmemS⟩ : S prm) : AnalyticTrans)⁻¹ (prm.p + 1) = valP t₂
    rw [h1]
    change (t₂ : AnalyticTrans) ((AnalyticTrans.c⁻¹) (prm.p + 1)) = (t₂ : AnalyticTrans) prm.p
    rw [AnalyticTrans.c_inv_apply, add_sub_cancel_right]
  refine ⟨⟨_, hmemS⟩, mem_T_iff_valP.2 ?_, ?_, ?_⟩
  · rw [hvw]; linarith
  · rw [hqw]; exact hlt
  · intro s hs hst
    rw [hqw]
    exact ht₂min s (Finset.mem_erase.2 ⟨hst, hs⟩)

/-! ### The absorption lemma -/

/-- **Every nonzero `x ∈ R` absorbs on the right to a basis element**: there are `t ∈ T` and
`r ∈ R` with `x * r = basisElem t`.  This is Chatters–Hajarnavis, p. 29: *"Let `I` be a non-zero
right ideal of `R`.  We shall show that `I` contains an element of `T`."* -/
theorem exists_mul_right_eq_basisElem {x : R_31 prm} (hx : x ≠ 0) :
    ∃ t ∈ T prm, ∃ r : R_31 prm, x * r = basisElem prm t := by
  classical
  obtain ⟨f, hfx⟩ := Ideal.Quotient.mk_surjective (I := cKS prm) x
  have hxf : x = mk prm f := hfx.symm
  subst hxf
  set D : Finset (S prm) := f.coeff.support.filter (fun s => s ∈ T prm) with hDdef
  have hDT : ∀ s ∈ D, s ∈ T prm := fun s hs => (Finset.mem_filter.1 hs).2
  have hDsupp : ∀ s ∈ D, s ∈ f.coeff.support := fun s hs => (Finset.mem_filter.1 hs).1
  have hDne : D.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    refine hx ((mk_eq_zero_iff f).2 fun t ht => ?_)
    by_contra hne
    have hmem : t ∈ D := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, ht⟩
    rw [hcon] at hmem
    exact Finset.notMem_empty t hmem
  obtain ⟨t₁, ht₁D, ht₁max⟩ := D.exists_max_image qP hDne
  obtain ⟨w, hwT, hwlt, hwge⟩ := exists_separating_mul_right D hDT ht₁D ht₁max
  set a : prm.K := f.coeff t₁ with hadef
  have hane : a ≠ 0 := Finsupp.mem_support_iff.1 (hDsupp _ ht₁D)
  have hkey : ∀ s ∈ f.coeff.support, s ≠ t₁ → s * w ∉ T prm := by
    intro s hs hst
    by_cases hsT : s ∈ T prm
    · rw [mul_mem_T_iff]
      exact not_lt.2 (hwge s (Finset.mem_filter.2 ⟨hs, hsT⟩) hst)
    · exact mul_notMem_T_of_left hsT w
  refine ⟨t₁ * w, (mul_mem_T_iff t₁ w).2 hwlt, mk prm (MonoidAlgebra.single w a⁻¹), ?_⟩
  rw [basisElem, ← map_mul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  intro t htT
  have hsub : (f * MonoidAlgebra.single w a⁻¹ - MonoidAlgebra.single (t₁ * w) (1 : prm.K)).coeff t
      = (f * MonoidAlgebra.single w a⁻¹).coeff t
        - (MonoidAlgebra.single (t₁ * w) (1 : prm.K)).coeff t := by
    simp
  rw [hsub]
  by_cases ht : t = t₁ * w
  · subst ht
    have hH : ∀ m' ∈ f.coeff.support, m' * w = t₁ * w ↔ m' = t₁ := fun m' _ =>
      ⟨fun h => mul_right_cancel' h, fun h => by rw [h]⟩
    rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := f) (r := a⁻¹) (m := w)
      (m₁ := t₁ * w) t₁ hH, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      ← hadef, mul_inv_cancel₀ hane, sub_self]
  · have h1 : (f * MonoidAlgebra.single w a⁻¹).coeff t = 0 := by
      by_contra hne
      have hmem : t ∈ (f * MonoidAlgebra.single w a⁻¹).coeff.support :=
        Finsupp.mem_support_iff.2 hne
      obtain ⟨s, hs, hsw⟩ := Finset.mem_image.1
        (MonoidAlgebra.support_coeff_mul_single_subset f a⁻¹ w hmem)
      by_cases hst : s = t₁
      · exact ht (by rw [← hsw, hst])
      · exact hkey s hs hst (hsw ▸ htT)
    have h2 : (MonoidAlgebra.single (t₁ * w) (1 : prm.K)).coeff t = 0 := by
      rw [MonoidAlgebra.coeff_single]
      exact Finsupp.single_apply_eq_zero.2 fun h => absurd h ht
    rw [h1, h2, sub_zero]

/-- **Every nonzero `x ∈ R` absorbs on the left to a basis element** — the mirror of
`exists_mul_right_eq_basisElem` (Chatters–Hajarnavis, p. 30). -/
theorem exists_mul_left_eq_basisElem {x : R_31 prm} (hx : x ≠ 0) :
    ∃ t ∈ T prm, ∃ r : R_31 prm, r * x = basisElem prm t := by
  classical
  obtain ⟨f, hfx⟩ := Ideal.Quotient.mk_surjective (I := cKS prm) x
  have hxf : x = mk prm f := hfx.symm
  subst hxf
  set D : Finset (S prm) := f.coeff.support.filter (fun s => s ∈ T prm) with hDdef
  have hDT : ∀ s ∈ D, s ∈ T prm := fun s hs => (Finset.mem_filter.1 hs).2
  have hDsupp : ∀ s ∈ D, s ∈ f.coeff.support := fun s hs => (Finset.mem_filter.1 hs).1
  have hDne : D.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    refine hx ((mk_eq_zero_iff f).2 fun t ht => ?_)
    by_contra hne
    have hmem : t ∈ D := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, ht⟩
    rw [hcon] at hmem
    exact Finset.notMem_empty t hmem
  obtain ⟨t₁, ht₁D, ht₁min⟩ := D.exists_min_image valP hDne
  obtain ⟨w, hwT, hwlt, hwge⟩ := exists_separating_mul_left D hDT ht₁D ht₁min
  set a : prm.K := f.coeff t₁ with hadef
  have hane : a ≠ 0 := Finsupp.mem_support_iff.1 (hDsupp _ ht₁D)
  have hkey : ∀ s ∈ f.coeff.support, s ≠ t₁ → w * s ∉ T prm := by
    intro s hs hst
    by_cases hsT : s ∈ T prm
    · rw [mul_mem_T_iff]
      exact not_lt.2 (hwge s (Finset.mem_filter.2 ⟨hs, hsT⟩) hst)
    · exact mul_notMem_T_of_right w hsT
  refine ⟨w * t₁, (mul_mem_T_iff w t₁).2 hwlt, mk prm (MonoidAlgebra.single w a⁻¹), ?_⟩
  rw [basisElem, ← map_mul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  intro t htT
  have hsub : (MonoidAlgebra.single w a⁻¹ * f - MonoidAlgebra.single (w * t₁) (1 : prm.K)).coeff t
      = (MonoidAlgebra.single w a⁻¹ * f).coeff t
        - (MonoidAlgebra.single (w * t₁) (1 : prm.K)).coeff t := by
    simp
  rw [hsub]
  by_cases ht : t = w * t₁
  · subst ht
    have hH : ∀ m' ∈ f.coeff.support, w * m' = w * t₁ ↔ m' = t₁ := fun m' _ =>
      ⟨fun h => mul_left_cancel' h, fun h => by rw [h]⟩
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := f) (r := a⁻¹) (m := w)
      (m₁ := w * t₁) t₁ hH, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      ← hadef, inv_mul_cancel₀ hane, sub_self]
  · have h1 : (MonoidAlgebra.single w a⁻¹ * f).coeff t = 0 := by
      by_contra hne
      have hmem : t ∈ (MonoidAlgebra.single w a⁻¹ * f).coeff.support :=
        Finsupp.mem_support_iff.2 hne
      obtain ⟨s, hs, hsw⟩ := Finset.mem_image.1
        (MonoidAlgebra.support_coeff_single_mul_subset f a⁻¹ w hmem)
      by_cases hst : s = t₁
      · exact ht (by rw [← hsw, hst])
      · exact hkey s hs hst (hsw ▸ htT)
    have h2 : (MonoidAlgebra.single (w * t₁) (1 : prm.K)).coeff t = 0 := by
      rw [MonoidAlgebra.coeff_single]
      exact Finsupp.single_apply_eq_zero.2 fun h => absurd h ht
    rw [h1, h2, sub_zero]


/-! ### The `T`-coefficient functionals

`T` is a `K`-basis of `R`, so every `t ∈ T` gives a `K`-valued coefficient functional on `R`.
Rather than build the basis, the functional is read off a chosen `KS`-representative; it is
well defined precisely by `mk_eq_zero_iff`.  Only additivity and the values on basis elements are
needed. -/

/-- A chosen `KS`-representative of an element of `R`. -/
noncomputable def rep (prm : Param.{u}) (x : R_31 prm) : KS prm :=
  (Ideal.Quotient.mk_surjective (I := cKS prm) x).choose

@[simp] theorem mk_rep (prm : Param.{u}) (x : R_31 prm) : mk prm (rep prm x) = x :=
  (Ideal.Quotient.mk_surjective (I := cKS prm) x).choose_spec

/-- The coefficient of `x ∈ R` at the basis element `t ∈ T`. -/
noncomputable def Tcoeff (t : S prm) (x : R_31 prm) : prm.K := (rep prm x).coeff t

/-- **Well-definedness**: the `T`-coefficients can be read off *any* representative. -/
theorem Tcoeff_eq {t : S prm} (ht : t ∈ T prm) {f : KS prm} {x : R_31 prm}
    (hf : mk prm f = x) : Tcoeff t x = f.coeff t := by
  have h : mk prm (rep prm x - f) = 0 := by rw [map_sub, mk_rep, hf, sub_self]
  have h2 := (mk_eq_zero_iff _).1 h t ht
  have h3 : (rep prm x - f).coeff t = (rep prm x).coeff t - f.coeff t := by simp
  rw [h3] at h2
  exact sub_eq_zero.1 h2

theorem Tcoeff_zero {t : S prm} (ht : t ∈ T prm) : Tcoeff t (0 : R_31 prm) = 0 := by
  rw [Tcoeff_eq ht (f := 0) (map_zero _)]
  simp

theorem Tcoeff_add {t : S prm} (ht : t ∈ T prm) (x y : R_31 prm) :
    Tcoeff t (x + y) = Tcoeff t x + Tcoeff t y := by
  rw [Tcoeff_eq ht (f := rep prm x + rep prm y) (by rw [map_add, mk_rep, mk_rep])]
  simp [Tcoeff]

theorem Tcoeff_sub {t : S prm} (ht : t ∈ T prm) (x y : R_31 prm) :
    Tcoeff t (x - y) = Tcoeff t x - Tcoeff t y := by
  rw [Tcoeff_eq ht (f := rep prm x - rep prm y) (by rw [map_sub, mk_rep, mk_rep])]
  simp [Tcoeff]

theorem Tcoeff_sum {t : S prm} (ht : t ∈ T prm) {ι : Type*} (s : Finset ι) (g : ι → R_31 prm) :
    Tcoeff t (∑ i ∈ s, g i) = ∑ i ∈ s, Tcoeff t (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using Tcoeff_zero ht
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Tcoeff_add ht, ih]

theorem Tcoeff_basisElem_self {t : S prm} (ht : t ∈ T prm) :
    Tcoeff t (basisElem prm t) = 1 := by
  rw [Tcoeff_eq ht (x := basisElem prm t) (f := MonoidAlgebra.single t 1) rfl,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem Tcoeff_basisElem_of_ne {t s : S prm} (ht : t ∈ T prm) (h : s ≠ t) :
    Tcoeff t (basisElem prm s) = 0 := by
  rw [Tcoeff_eq ht (x := basisElem prm s) (f := MonoidAlgebra.single s 1) rfl,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h.symm]

/-- If `t` is not of the form `s * r`, then `t` does not occur in `basisElem s * y`. -/
theorem Tcoeff_basisElem_mul {t s : S prm} (ht : t ∈ T prm) (y : R_31 prm)
    (h : ∀ r : S prm, t ≠ s * r) : Tcoeff t (basisElem prm s * y) = 0 := by
  classical
  have hf : mk prm (MonoidAlgebra.single s (1 : prm.K) * rep prm y) = basisElem prm s * y := by
    rw [map_mul, mk_rep]; rfl
  rw [Tcoeff_eq ht hf]
  by_contra hne
  obtain ⟨r, -, hr⟩ := Finset.mem_image.1
    (MonoidAlgebra.support_coeff_single_mul_subset (rep prm y) (1 : prm.K) s
      (Finsupp.mem_support_iff.2 hne))
  exact h r hr.symm

/-- Every `x ∈ R` has only finitely many nonzero `T`-coefficients. -/
theorem Tcoeff_ne_zero_mem_support {t : S prm} {x : R_31 prm} (h : Tcoeff t x ≠ 0) :
    t ∈ (rep prm x).coeff.support :=
  Finsupp.mem_support_iff.2 h

/-! ### Products of basis elements -/

theorem basisElem_mul_eq (a b : S prm) :
    basisElem prm a * basisElem prm b = basisElem prm (a * b) := by
  rw [basisElem, basisElem, basisElem, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]

@[simp] theorem basisElem_one : basisElem prm 1 = 1 := by
  rw [basisElem]
  exact map_one (mk prm)

theorem basisElem_pow (a : S prm) (n : ℕ) : basisElem prm a ^ n = basisElem prm (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, basisElem_mul_eq]

/-! ### Divisibility between basis elements

Chatters–Hajarnavis, p. 29: *"if `u, v ∈ T` then `v ⪰ u` if and only if `u⁻¹v ∈ T`, i.e. if and
only if `vR ⊆ uR`."* -/

/-- For `t, u ∈ S` with `valP u ≤ valP t`, the basis element `t` lies in `u · R`.  (No `T`
membership is needed: `u⁻¹t ∈ S` already follows from `valP u ≤ valP t`.) -/
theorem basisElem_eq_mul_left {t u : S prm} (h : valP u ≤ valP t) :
    ∃ r : R_31 prm, basisElem prm t = basisElem prm u * r := by
  have hmemS : ((u : AnalyticTrans)⁻¹ * (t : AnalyticTrans)) ∈ S prm := by
    refine mem_S_of ?_ (mul_mem (inv_mem (coe_mem_bergmanG u)) (coe_mem_bergmanG t))
    refine AnalyticTrans.le_iff_le (f := (u : AnalyticTrans)).mp ?_
    change (u : AnalyticTrans) prm.p
      ≤ (u : AnalyticTrans) (((u : AnalyticTrans)⁻¹) ((t : AnalyticTrans) prm.p))
    rw [AnalyticTrans.apply_inv_apply]
    exact h
  refine ⟨basisElem prm ⟨_, hmemS⟩, ?_⟩
  have hmul : u * (⟨_, hmemS⟩ : S prm) = t := Subtype.ext (by
    change (u : AnalyticTrans) * ((u : AnalyticTrans)⁻¹ * (t : AnalyticTrans))
      = (t : AnalyticTrans)
    rw [mul_inv_cancel_left])
  rw [basisElem, basisElem, basisElem, ← map_mul, MonoidAlgebra.single_mul_single, mul_one, hmul]

/-- For `t, u ∈ S` with `nP t ≤ nP u`, the basis element `t` lies in `R · u` (the left-handed
order of p. 30: `f ⪰ g` iff `g⁻¹(p) ≥ f⁻¹(p)`).  No `T` membership is needed. -/
theorem basisElem_eq_mul_right {t u : S prm} (h : nP t ≤ nP u) :
    ∃ r : R_31 prm, basisElem prm t = r * basisElem prm u := by
  have hmemS : ((t : AnalyticTrans) * (u : AnalyticTrans)⁻¹) ∈ S prm := by
    refine mem_S_of ?_ (mul_mem (coe_mem_bergmanG t) (inv_mem (coe_mem_bergmanG u)))
    have hle : (t : AnalyticTrans) (nP t) ≤ (t : AnalyticTrans) (nP u) :=
      AnalyticTrans.le_iff_le.mpr h
    rw [apply_nP] at hle
    exact hle
  refine ⟨basisElem prm ⟨_, hmemS⟩, ?_⟩
  have hmul : (⟨_, hmemS⟩ : S prm) * u = t := Subtype.ext (by
    change ((t : AnalyticTrans) * (u : AnalyticTrans)⁻¹) * (u : AnalyticTrans)
      = (t : AnalyticTrans)
    rw [inv_mul_cancel_right])
  rw [basisElem, basisElem, basisElem, ← map_mul, MonoidAlgebra.single_mul_single, mul_one, hmul]

end R_31

end DartLean
