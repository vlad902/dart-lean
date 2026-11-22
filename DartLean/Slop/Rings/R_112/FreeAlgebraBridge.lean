module

public import DartLean.Slop.Rings.R_112.FreeAlgebraShapeDescent
import Mathlib.Tactic.NoncommRing
public import DartLean.Slop.Rings.R_112.Sides

@[expose] public section

/-!
# The free-algebra bridge for `RING_000112`

`R_112 = ℚ⟨a, b⟩/(a²)` is the quotient of the free algebra `F = ℚ⟨a, b⟩` by the span of the
words containing `aa`.  `NormalForm.lean` realises it concretely: `ev : R_112 → (Word →₀ ℚ)` is
injective with image the vectors supported on the **reduced** (`aa`-free) words.

This file transports that picture into `FA ℚ (Fin 2) = MonoidAlgebra ℚ (FreeMonoid (Fin 2))`:

* `R_112.piR : FA ℚ (Fin 2) →ₐ[ℚ] R_112` — the quotient map;
* `R_112.toFA : R_112 →ₗ[ℚ] FA ℚ (Fin 2)` — the normal form, a section of `piR`;
* `R_112.shapeRel_of_mul_eq_zero` — **the bridge (F1)**: if `y * x = 0` in `R_112` then the
  last-letter/first-letter splittings of `toFA y` and `toFA x` satisfy the relation
  `Z_b · X_a + Z · X_b = 0` in the *free* algebra.

Combined with `DartLean.FA.eq_zero_of_shapeRel` this gives `R_112.mem_of_mul_eq_zero`:
`y * x = 0` with `y, x ≠ 0` forces every word of `y` to end in `a` and every word of `x` to
begin with `a`, i.e. `y ∈ R·a` and `x ∈ a·R`.
-/

namespace DartLean

namespace R_112

open Finsupp MonoidAlgebra

/-- Shorthand for the ambient free algebra. -/
abbrev FAQ : Type := FA ℚ (Fin 2)

/-! ### Reduced words (moved here from `Regular.lean`) -/

instance decidableReduced (l : Word) : Decidable (Reduced l) :=
  inferInstanceAs (Decidable (List.IsChain _ l))

theorem mon_append (p q : Word) : mon (p ++ q) = mon p * mon q := by
  rw [mon, mon, mon, List.map_append, List.prod_append]

/-- Two reduced words concatenate to a non-reduced word only in the forbidden case: the first
ends in `a` and the second starts with `a`. -/
theorem reduced_append_of_getLast_ne {p q : Word} (hp : Reduced p) (hq : Reduced q)
    (h : p.getLast? ≠ some 0) : Reduced (p ++ q) := by
  cases hl : p.getLast? with
  | none =>
      have : p = [] := by
        cases p with
        | nil => rfl
        | cons i l => simp [List.getLast?_eq_some_getLast] at hl
      subst this; simpa using hq
  | some i =>
      have hi : i = 1 := by
        rcases (by fin_cases i <;> simp_all : i = 0 ∨ i = 1) with rfl | rfl
        · exact absurd hl h
        · rfl
      subst hi; exact reduced_append hp hq hl

/-- Mirror of `reduced_append_of_getLast_ne`: if the second word does not start with `a`, the
concatenation is reduced. -/
theorem reduced_append_of_head_ne {p q : Word} (hp : Reduced p) (hq : Reduced q)
    (h : q.head? ≠ some 0) : Reduced (p ++ q) := by
  cases hl : q.head? with
  | none =>
      have : q = [] := by cases q with | nil => rfl | cons i l => simp at hl
      subst this; simpa using hp
  | some i =>
      have hi : i = 1 := by
        rcases (by fin_cases i <;> simp_all : i = 0 ∨ i = 1) with rfl | rfl
        · exact absurd hl h
        · rfl
      subst hi; exact reduced_append_of_head hp hq hl

/-- A word ending in `a` kills a word starting with `a`. -/
theorem repV_mon_single_of_getLast_zero :
    ∀ (l : Word), l.getLast? = some 0 → ∀ (w : Word) (c : ℚ), w.head? = some 0 →
      repV (mon l) (Finsupp.single w c) = 0 := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons i l ih =>
      intro hl w c hw
      cases l with
      | nil =>
          have hi : i = 0 := by simpa using hl
          subst hi
          rw [show mon [(0 : Fin 2)] = FreeAlgebra.ι ℚ 0 by simp [mon],
            show repV (FreeAlgebra.ι ℚ 0) = opA from repV_A0, opA_single, ite_eq_left hw]
      | cons j l' =>
          rw [List.getLast?_cons_cons] at hl
          rw [mon_cons, map_mul, mul_apply_eq_comp, ih hl w c hw, map_zero]

/-- The action of a word on a single word: concatenate, or `0` if that creates an `aa`. -/
theorem repV_mon_single' {l w : Word} (hl : Reduced l) (hw : Reduced w) (c : ℚ) :
    repV (mon l) (Finsupp.single w c) =
      if Reduced (l ++ w) then Finsupp.single (l ++ w) c else 0 := by
  split_ifs with h
  · exact repV_mon_single l w c h
  · refine repV_mon_single_of_getLast_zero l ?_ w c ?_
    · by_contra hc; exact h (reduced_append_of_getLast_ne hl hw hc)
    · by_contra hc; exact h (reduced_append_of_head_ne hl hw hc)

/-! ### `repV` kills the non-reduced monomials -/

theorem repV_mon_eq_zero_of_not_reduced : ∀ {w : Word}, ¬ Reduced w → repV (mon w) = 0 := by
  intro w
  induction w with
  | nil => intro h; exact absurd reduced_nil h
  | cons i l ih =>
    intro h
    by_cases hl : Reduced l
    · have hi : i = 0 := by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with h0 | h1
        · exact h0
        · exact absurd (h1 ▸ reduced_cons_one hl) h
      subst hi
      have hh : l.head? = some 0 := by
        by_contra hc
        exact h (reduced_cons_zero hl hc)
      obtain ⟨l', rfl⟩ : ∃ l', l = 0 :: l' := by
        cases l with
        | nil => simp at hh
        | cons j l' =>
          refine ⟨l', ?_⟩
          have : j = 0 := by simpa using hh
          rw [this]
      rw [mon_cons, mon_cons, map_mul, map_mul, ← mul_assoc,
        show repV (FreeAlgebra.ι ℚ (0 : Fin 2)) = opA from repV_A0, opA_mul_opA, zero_mul]
    · rw [mon_cons, map_mul, ih hl, mul_zero]

/-! ### The quotient map `FA ℚ (Fin 2) →ₐ[ℚ] R_112` -/

/-- The canonical surjection from the free algebra (as a monoid algebra on words) onto
`R_112`. -/
noncomputable def piR : FAQ →ₐ[ℚ] R_112 :=
  MonoidAlgebra.lift ℚ R_112 (FreeMonoid (Fin 2))
    (FreeMonoid.lift fun i => R_112.mk (FreeAlgebra.ι ℚ i))

theorem piR_single (w : FreeMonoid (Fin 2)) (c : ℚ) :
    piR (MonoidAlgebra.single w c) = c • R_112.mk (mon (FreeMonoid.toList w)) := by
  rw [piR, MonoidAlgebra.lift_single]
  congr 1
  rw [FreeMonoid.lift_apply, mon, map_list_prod, List.map_map]
  rfl

theorem ev_smul (c : ℚ) (y : R_112) : ev (c • y) = c • ev y := by
  rw [ev, map_smul, ev]
  rfl

/-- The `ℚ`-linear map underlying `ev`. -/
noncomputable def evL : R_112 →ₗ[ℚ] V where
  toFun := ev
  map_add' := ev_add
  map_smul' := ev_smul

@[simp] theorem evL_apply (y : R_112) : evL y = ev y := rfl

theorem ev_piR_single (w : FreeMonoid (Fin 2)) (c : ℚ) :
    ev (piR (MonoidAlgebra.single w c))
      = if Reduced (FreeMonoid.toList w) then Finsupp.single (FreeMonoid.toList w) c else 0 := by
  rw [piR_single, ev_smul, ev, repQ_mk]
  by_cases h : Reduced (FreeMonoid.toList w)
  · rw [ite_eq_left h, repV_mon_single _ [] 1 (by simpa using h)]
    simp
  · rw [ite_eq_right h, repV_mon_eq_zero_of_not_reduced h]
    simp

/-! ### `ev ∘ piR` is the projection onto the reduced words -/

theorem ev_piR (T : FAQ) :
    ev (piR T) = T.coeff.sum fun w c =>
      (if Reduced (FreeMonoid.toList w) then Finsupp.single (FreeMonoid.toList w) c else 0) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single T]
  rw [map_finsuppSum piR, ← evL_apply, map_finsuppSum evL]
  exact Finsupp.sum_congr fun w _ => by rw [evL_apply, ev_piR_single]

theorem ev_piR_apply (T : FAQ) {u : Word} (hu : Reduced u) :
    ev (piR T) u = T.coeff (FreeMonoid.ofList u) := by
  classical
  rw [ev_piR, Finsupp.sum, Finsupp.finsetSum_apply]
  have hterm : ∀ w ∈ T.coeff.support,
      ((if Reduced (FreeMonoid.toList w) then Finsupp.single (FreeMonoid.toList w)
          (T.coeff w) else 0) : V) u
        = if w = FreeMonoid.ofList u then T.coeff w else 0 := by
    intro w _
    by_cases hw : Reduced (FreeMonoid.toList w)
    · rw [ite_eq_left hw, Finsupp.single_apply]
      by_cases hwu : FreeMonoid.toList w = u
      · rw [ite_eq_left hwu, ite_eq_left (by rw [← hwu])]
      · rw [ite_eq_right hwu, ite_eq_right (fun hc => hwu (by rw [hc]))]
    · rw [ite_eq_right hw]
      have : w ≠ FreeMonoid.ofList u := by
        intro hc
        exact hw (by rw [hc]; simpa using hu)
      rw [ite_eq_right this]
      rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T.coeff.support (FreeMonoid.ofList u)]
  by_cases hmem : FreeMonoid.ofList u ∈ T.coeff.support
  · rw [ite_eq_left hmem]
  · rw [ite_eq_right hmem]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- An element supported on non-reduced words dies in `R_112`. -/
theorem piR_eq_zero_of_not_reduced {T : FAQ}
    (h : ∀ u ∈ T.coeff.support, ¬ Reduced (FreeMonoid.toList u)) : piR T = 0 := by
  rw [← ev_eq_zero_iff, ev_piR, Finsupp.sum]
  exact Finset.sum_eq_zero fun w hw => by rw [ite_eq_right (h w hw)]

/-- An element supported on reduced words is determined by its image in `R_112`. -/
theorem eq_zero_of_piR_eq_zero {T : FAQ}
    (h : ∀ u ∈ T.coeff.support, Reduced (FreeMonoid.toList u)) (h0 : piR T = 0) : T = 0 := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun u => ?_)
  by_cases hu : u ∈ T.coeff.support
  · have := ev_piR_apply T (h u hu)
    rw [h0] at this
    simp only [ev, map_zero] at this
    rw [show FreeMonoid.ofList (FreeMonoid.toList u) = u from rfl] at this
    simpa using this.symm
  · simpa using Finsupp.notMem_support_iff.mp hu

/-! ### The normal form as an element of the free algebra -/

/-- The **normal form** of `y : R_112` as an element of the free algebra `ℚ⟨a, b⟩`. -/
noncomputable def toFA (y : R_112) : FAQ :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm (Finsupp.equivMapDomain FreeMonoid.toListEquiv.symm (ev y))

@[simp] theorem coeff_toFA (y : R_112) (u : FreeMonoid (Fin 2)) :
    (toFA y).coeff u = ev y (FreeMonoid.toList u) := by
  simp [toFA, Finsupp.equivMapDomain_apply]
  rfl

theorem reduced_of_mem_support_toFA {y : R_112} {u : FreeMonoid (Fin 2)}
    (hu : u ∈ (toFA y).coeff.support) : Reduced (FreeMonoid.toList u) := by
  refine reduced_of_mem_support_ev (y := y) (Finsupp.mem_support_iff.mpr ?_)
  rw [← coeff_toFA]
  exact Finsupp.mem_support_iff.mp hu

theorem ev_injective : Function.Injective (ev : R_112 → V) := by
  intro u v huv
  have h0 : ev (u - v) = 0 := by
    have : evL (u - v) = 0 := by rw [map_sub, evL_apply, evL_apply, huv, sub_self]
    exact this
  exact sub_eq_zero.mp (ev_eq_zero_iff.mp h0)

@[simp] theorem piR_toFA (y : R_112) : piR (toFA y) = y := by
  refine ev_injective ?_
  rw [ev_piR, toFA]
  have hcoeff : ((MonoidAlgebra.coeffLinearEquiv ℚ).symm
      (Finsupp.equivMapDomain FreeMonoid.toListEquiv.symm (ev y)) : FAQ).coeff
      = Finsupp.equivMapDomain FreeMonoid.toListEquiv.symm (ev y) := by
    simp
  rw [hcoeff, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index]
  · conv_rhs => rw [← Finsupp.sum_single (ev y)]
    refine Finsupp.sum_congr fun l hl => ?_
    rw [show (FreeMonoid.toListEquiv.symm l).toList = l from rfl,
      ite_eq_left (reduced_of_mem_support_ev hl)]
  · intro w
    by_cases hw : Reduced (FreeMonoid.toList w) <;> simp [hw]
  · intro w m₁ m₂
    by_cases hw : Reduced (FreeMonoid.toList w) <;> simp [hw]

theorem toFA_eq_zero_iff {y : R_112} : toFA y = 0 ↔ y = 0 := by
  constructor
  · intro h
    rw [← piR_toFA y, h, map_zero]
  · intro h
    rw [h]
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun u => ?_)
    simp [ev]

/-! ### The last-letter and first-letter splittings -/

/-- The part of `Z` supported on words **ending in** `a`. -/
noncomputable def endA (Z : FAQ) : FAQ :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm (Z.coeff.filter (FA.EndsIn 0))

/-- The part of `Z` supported on words **not** ending in `a`. -/
noncomputable def notEndA (Z : FAQ) : FAQ :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm (Z.coeff.filter fun w => ¬ FA.EndsIn 0 w)

/-- The part of `X` supported on words **beginning with** `a`. -/
noncomputable def startA (X : FAQ) : FAQ :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm (X.coeff.filter (FA.BeginsIn 0))

/-- The part of `X` supported on words **not** beginning with `a`. -/
noncomputable def notStartA (X : FAQ) : FAQ :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm (X.coeff.filter fun w => ¬ FA.BeginsIn 0 w)

@[simp] theorem coeff_endA (Z : FAQ) : (endA Z).coeff = Z.coeff.filter (FA.EndsIn 0) := by
  simp [endA]

@[simp] theorem coeff_notEndA (Z : FAQ) :
    (notEndA Z).coeff = Z.coeff.filter (fun w => ¬ FA.EndsIn 0 w) := by simp [notEndA]

@[simp] theorem coeff_startA (X : FAQ) : (startA X).coeff = X.coeff.filter (FA.BeginsIn 0) := by
  simp [startA]

@[simp] theorem coeff_notStartA (X : FAQ) :
    (notStartA X).coeff = X.coeff.filter (fun w => ¬ FA.BeginsIn 0 w) := by simp [notStartA]

theorem notEndA_add_endA (Z : FAQ) : notEndA Z + endA Z = Z := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun u => ?_)
  rw [MonoidAlgebra.coeff_add, coeff_notEndA, coeff_endA]
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  by_cases h : FA.EndsIn 0 u <;> simp [h]

theorem startA_add_notStartA (X : FAQ) : startA X + notStartA X = X := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun u => ?_)
  rw [MonoidAlgebra.coeff_add, coeff_startA, coeff_notStartA]
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  by_cases h : FA.BeginsIn 0 u <;> simp [h]

theorem mem_support_endA {Z : FAQ} {u : FreeMonoid (Fin 2)} (hu : u ∈ (endA Z).coeff.support) :
    u ∈ Z.coeff.support ∧ FA.EndsIn 0 u := by
  rw [coeff_endA, Finsupp.support_filter, Finset.mem_filter] at hu
  exact hu

theorem mem_support_notEndA {Z : FAQ} {u : FreeMonoid (Fin 2)}
    (hu : u ∈ (notEndA Z).coeff.support) : u ∈ Z.coeff.support ∧ ¬ FA.EndsIn 0 u := by
  rw [coeff_notEndA, Finsupp.support_filter, Finset.mem_filter] at hu
  exact hu

theorem mem_support_startA {X : FAQ} {u : FreeMonoid (Fin 2)} (hu : u ∈ (startA X).coeff.support) :
    u ∈ X.coeff.support ∧ FA.BeginsIn 0 u := by
  rw [coeff_startA, Finsupp.support_filter, Finset.mem_filter] at hu
  exact hu

theorem mem_support_notStartA {X : FAQ} {u : FreeMonoid (Fin 2)}
    (hu : u ∈ (notStartA X).coeff.support) : u ∈ X.coeff.support ∧ ¬ FA.BeginsIn 0 u := by
  rw [coeff_notStartA, Finsupp.support_filter, Finset.mem_filter] at hu
  exact hu

/-! ### Concatenation across an `a`–`a` junction is never reduced -/

theorem not_reduced_append {p q : Word} (hp : p.getLast? = some 0) (hq : q.head? = some 0) :
    ¬ Reduced (p ++ q) := by
  obtain ⟨p', rfl⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨q', rfl⟩ : ∃ q', q = 0 :: q' := by
    cases q with
    | nil => simp at hq
    | cons j q' =>
      refine ⟨q', ?_⟩
      have : j = 0 := by simpa using hq
      rw [this]
  intro hred
  have h2 : Reduced ((0 : Fin 2) :: 0 :: q') := by
    have : p' ++ [(0 : Fin 2)] ++ (0 :: q') = p' ++ ((0 : Fin 2) :: 0 :: q') := by simp
    rw [this] at hred
    exact Reduced.of_append hred
  exact head?_ne_zero_of_reduced_cons h2 rfl

/-! ### The bridge (F1) -/

/-- Words of a product of two reduced-supported factors are reduced as soon as no junction
creates an `aa`. -/
theorem reduced_of_mem_support_mul {P Q : FAQ}
    (hPQ : ∀ p ∈ P.coeff.support, ∀ q ∈ Q.coeff.support,
      Reduced (FreeMonoid.toList p ++ FreeMonoid.toList q)) :
    ∀ v ∈ (P * Q).coeff.support, Reduced (FreeMonoid.toList v) := by
  classical
  intro v hv
  obtain ⟨p, hp, q, hq, rfl⟩ :=
    Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset P Q hv)
  exact hPQ p hp q hq

/-- **The bridge (F1), in split form.** -/
theorem shapeRel_of_piR_mul_eq_zero {Z Zb Za X Xa Xb : FAQ}
    (hZ : Z = Zb + Za) (hX : X = Xa + Xb)
    (hZb : ∀ p ∈ Zb.coeff.support, Reduced (FreeMonoid.toList p) ∧ ¬ FA.EndsIn 0 p)
    (hZa : ∀ p ∈ Za.coeff.support, Reduced (FreeMonoid.toList p) ∧ FA.EndsIn 0 p)
    (hXa : ∀ q ∈ Xa.coeff.support, Reduced (FreeMonoid.toList q) ∧ FA.BeginsIn 0 q)
    (hXb : ∀ q ∈ Xb.coeff.support, Reduced (FreeMonoid.toList q) ∧ ¬ FA.BeginsIn 0 q)
    (h : piR Z * piR X = 0) : Zb * Xa + Z * Xb = 0 := by
  classical
  refine eq_zero_of_piR_eq_zero ?_ ?_
  · intro u hu
    have hW : Zb * Xa + Z * Xb = Za * Xb + (Zb * Xa + Zb * Xb) := by
      rw [hZ]; noncomm_ring
    rw [hW] at hu
    rcases FA.mem_support_add hu with hu | hu
    · refine reduced_of_mem_support_mul (fun p hp q hq => ?_) u hu
      refine reduced_append_of_head_ne (hZa p hp).1 (hXb q hq).1 fun hc => ?_
      exact (hXb q hq).2 (FA.beginsIn_iff_head.mpr hc)
    · rcases FA.mem_support_add hu with hu | hu
      · refine reduced_of_mem_support_mul (fun p hp q hq => ?_) u hu
        refine reduced_append_of_getLast_ne (hZb p hp).1 (hXa q hq).1 fun hc => ?_
        exact (hZb p hp).2 (FA.endsIn_iff_getLast.mpr hc)
      · refine reduced_of_mem_support_mul (fun p hp q hq => ?_) u hu
        refine reduced_append_of_getLast_ne (hZb p hp).1 (hXb q hq).1 fun hc => ?_
        exact (hZb p hp).2 (FA.endsIn_iff_getLast.mpr hc)
  · have hZX : Zb * Xa + Z * Xb = Z * X - Za * Xa := by
      rw [hZ, hX]; noncomm_ring
    have hzero : piR (Za * Xa) = 0 := by
      refine piR_eq_zero_of_not_reduced fun u hu => ?_
      obtain ⟨p, hp, q, hq, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset Za Xa hu)
      exact not_reduced_append (FA.endsIn_iff_getLast.mp (hZa p hp).2)
        (FA.beginsIn_iff_head.mp (hXa q hq).2)
    rw [hZX, map_sub, map_mul, h, hzero, sub_zero]

/-- **The bridge.**  If `y · x = 0` in `R_112` then, in the free algebra `ℚ⟨a, b⟩`, the
last-letter splitting of the normal form of `y` and the first-letter splitting of the normal form
of `x` satisfy `Z_b · X_a + Z · X_b = 0`. -/
theorem shapeRel_of_mul_eq_zero {y x : R_112} (h : y * x = 0) :
    notEndA (toFA y) * startA (toFA x) + toFA y * notStartA (toFA x) = 0 := by
  refine shapeRel_of_piR_mul_eq_zero (notEndA_add_endA _).symm (startA_add_notStartA _).symm
    (fun p hp => ⟨reduced_of_mem_support_toFA (mem_support_notEndA hp).1,
      (mem_support_notEndA hp).2⟩)
    (fun p hp => ⟨reduced_of_mem_support_toFA (mem_support_endA hp).1, (mem_support_endA hp).2⟩)
    (fun q hq => ⟨reduced_of_mem_support_toFA (mem_support_startA hq).1,
      (mem_support_startA hq).2⟩)
    (fun q hq => ⟨reduced_of_mem_support_toFA (mem_support_notStartA hq).1,
      (mem_support_notStartA hq).2⟩) ?_
  rw [piR_toFA, piR_toFA, h]

/-! ### The zero-divisor theorem for `R_112` -/

theorem mul_a_eq_zero_of_getLast {y : R_112} (h : ∀ l ∈ (ev y).support, l.getLast? = some 0) :
    y * R_112.a = 0 := by
  rw [← ev_eq_zero_iff, ev_mul, ev_a, Finsupp.sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [repV_mon_single' (reduced_of_mem_support_ev hp) (by decide) 1,
    ite_eq_right (not_reduced_append (h p hp) rfl), smul_zero]

theorem a_mul_eq_zero_of_head {x : R_112} (h : ∀ l ∈ (ev x).support, l.head? = some 0) :
    R_112.a * x = 0 := by
  rw [← ev_eq_zero_iff, ev_a_mul]
  conv_lhs => rw [← Finsupp.sum_single (ev x)]
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [opA_single, ite_eq_left (h p hp)]

/-- **The zero-divisor theorem for `RING_000112`.**  If `y · x = 0` with `y, x ≠ 0` then
`y ∈ R·a` and `x ∈ a·R` (equivalently `y·a = 0` and `a·x = 0`): the only relations in
`ℚ⟨a,b⟩/(a²)` are those forced by `a² = 0`.

This is Bergman's Corollary 2.16(ii) (*Modules over coproducts of rings*, Trans. AMS **200**
(1974) 1–32) for the coproduct `ℚ[a]/(a²) ∗_ℚ ℚ[b]`, proved here by the shape descent
`DartLean.FA.eq_zero_of_shapeRel` in the free algebra. -/
theorem mul_a_and_a_mul_eq_zero {y x : R_112} (h : y * x = 0) (hy : y ≠ 0) (hx : x ≠ 0) :
    y * R_112.a = 0 ∧ R_112.a * x = 0 := by
  obtain ⟨h1, h2⟩ := FA.shapeRel_eq_zero (K := ℚ) (σ := Fin 2) 0
      (Z := toFA y) (Zb := notEndA (toFA y)) (Za := endA (toFA y))
      (X := toFA x) (Xa := startA (toFA x)) (Xb := notStartA (toFA x))
      (notEndA_add_endA _).symm (fun w hw => (mem_support_notEndA hw).2)
      (fun w hw => (mem_support_endA hw).2) (startA_add_notStartA _).symm
      (fun w hw => (mem_support_startA hw).2) (fun w hw => (mem_support_notStartA hw).2)
      (shapeRel_of_mul_eq_zero h) (fun hc => hx (toFA_eq_zero_iff.mp hc))
      (fun hc => hy (toFA_eq_zero_iff.mp hc))
  constructor
  · refine mul_a_eq_zero_of_getLast fun l hl => ?_
    by_contra hc
    have hne : ¬ FA.EndsIn 0 (FreeMonoid.ofList l) := fun hcc =>
      hc (FA.endsIn_iff_getLast.mp hcc)
    have hval : (notEndA (toFA y)).coeff (FreeMonoid.ofList l) = ev y l := by
      rw [coeff_notEndA, Finsupp.filter_apply, ite_eq_left hne, coeff_toFA]
    rw [h1] at hval
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hval
    exact (Finsupp.mem_support_iff.mp hl) hval.symm
  · refine a_mul_eq_zero_of_head fun l hl => ?_
    by_contra hc
    have hne : ¬ FA.BeginsIn 0 (FreeMonoid.ofList l) := fun hcc =>
      hc (FA.beginsIn_iff_head.mp hcc)
    have hval : (notStartA (toFA x)).coeff (FreeMonoid.ofList l) = ev x l := by
      rw [coeff_notStartA, Finsupp.filter_apply, ite_eq_left hne, coeff_toFA]
    rw [h2] at hval
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hval
    exact (Finsupp.mem_support_iff.mp hl) hval.symm

end R_112

end DartLean
