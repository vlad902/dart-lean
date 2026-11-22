module

public import DartLean.Slop.Rings.R_112.Op
public import DartLean.Slop.Rings.R_112.FreeAlgebraBridge

@[expose] public section

namespace DartLean

namespace R_112

open Finsupp

/-! # Zero divisors in `RING_000112 = ℚ⟨a, b⟩/(a²)`

DART's reason for `PROP_000089` (ACC on annihilators) on `RING_000112` is

> *by considering a general element `q + ar + bs`, one can see it is left regular or else its
> left annihilator is `Ra`.*

This file is that sentence.  Everything rests on the **extreme-degree lemma** `ev_mul_coeff`:
if a word `w₀` of `y` and a word `w₁` of `x` are the *only* pair of words of `y`, `x` whose
concatenation is `w₀ ++ w₁` — which happens as soon as `w₀`, `w₁` both have maximal length, or
both have minimal length — and `w₀ ++ w₁` is reduced, then the coefficient of `w₀ ++ w₁` in
`y · x` is exactly the product of the two coefficients: **no cancellation is possible**.
-/

/-! ### Concatenation of reduced words -/

/-! ### The extreme-degree lemma -/

/-- The expansion of `repV (mon p)` applied to `ev d`. -/
theorem repV_mon_ev (p : Word) (hp : Reduced p) (d : R_112) :
    repV (mon p) (ev d) =
      (ev d).sum fun q c => if Reduced (p ++ q) then Finsupp.single (p ++ q) c else 0 := by
  conv_lhs => rw [← Finsupp.sum_single (ev d)]
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun q hq => repV_mon_single' hp (reduced_of_mem_support_ev hq) _

/-- **The no-cancellation lemma.**  If `(w₀, w₁)` is the only pair of words of `y` and `x` that
concatenates to `w₀ ++ w₁`, and that concatenation is reduced, then its coefficient in `y·x` is
the product of the coefficients of `w₀` in `y` and `w₁` in `x`. -/
theorem ev_mul_coeff {y x : R_112} {w₀ w₁ : Word}
    (huniq : ∀ p ∈ (ev y).support, ∀ q ∈ (ev x).support, p ++ q = w₀ ++ w₁ → p = w₀)
    (hred : Reduced (w₀ ++ w₁)) :
    ev (y * x) (w₀ ++ w₁) = (ev y) w₀ * (ev x) w₁ := by
  rw [ev_mul, Finsupp.sum, Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ (ev y).support,
      ((ev y) p • repV (mon p) (ev x)) (w₀ ++ w₁)
        = ∑ q ∈ (ev x).support,
            (if p ++ q = w₀ ++ w₁ then (ev y) p * (ev x) q else 0) := by
    intro p hp
    rw [repV_mon_ev p (reduced_of_mem_support_ev hp), Finsupp.smul_apply, Finsupp.sum,
      Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases hpq : p ++ q = w₀ ++ w₁
    · have hr : Reduced (p ++ q) := by rw [hpq]; exact hred
      rw [ite_eq_left hr, Finsupp.single_apply, ite_eq_left hpq, ite_eq_left hpq]
    · rw [ite_eq_right hpq]
      split_ifs with hr
      · rw [Finsupp.single_apply, ite_eq_right hpq, mul_zero]
      · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hw₀ : w₀ ∈ (ev y).support
  · rw [Finset.sum_eq_single_of_mem w₀ hw₀]
    · by_cases hw₁ : w₁ ∈ (ev x).support
      · rw [Finset.sum_eq_single_of_mem w₁ hw₁ ?_, ite_eq_left rfl]
        intro q _ hqne
        exact ite_eq_right fun hc => hqne (List.append_inj hc rfl).2
      · rw [Finsupp.notMem_support_iff.mp hw₁, mul_zero]
        refine Finset.sum_eq_zero fun q hq => ?_
        refine ite_eq_right fun hc => hw₁ ?_
        have : q = w₁ := (List.append_inj hc rfl).2
        rwa [this] at hq
    · intro p hp hpne
      exact Finset.sum_eq_zero fun q hq => ite_eq_right fun hc => hpne (huniq p hp q hq hc)
  · rw [Finsupp.notMem_support_iff.mp hw₀, zero_mul]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ite_eq_right fun hc => ?_
    exact hw₀ (huniq p hp q hq hc ▸ hp)

/-! ### No cancellation at either extreme degree -/

theorem support_nonempty {y : R_112} (hy : y ≠ 0) : (ev y).support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h => hy (ev_eq_zero_iff.mp h)

theorem uniq_of_max {y x : R_112} {w₀ w₁ : Word}
    (h0 : ∀ p ∈ (ev y).support, p.length ≤ w₀.length)
    (h1 : ∀ q ∈ (ev x).support, q.length ≤ w₁.length) :
    ∀ p ∈ (ev y).support, ∀ q ∈ (ev x).support, p ++ q = w₀ ++ w₁ → p = w₀ := by
  intro p hp q hq hc
  have hlen : p.length = w₀.length := by
    have := congrArg List.length hc
    simp only [List.length_append] at this
    have := h0 p hp; have := h1 q hq
    omega
  exact (List.append_inj hc hlen).1

theorem uniq_of_min {y x : R_112} {w₀ w₁ : Word}
    (h0 : ∀ p ∈ (ev y).support, w₀.length ≤ p.length)
    (h1 : ∀ q ∈ (ev x).support, w₁.length ≤ q.length) :
    ∀ p ∈ (ev y).support, ∀ q ∈ (ev x).support, p ++ q = w₀ ++ w₁ → p = w₀ := by
  intro p hp q hq hc
  have hlen : p.length = w₀.length := by
    have := congrArg List.length hc
    simp only [List.length_append] at this
    have := h0 p hp; have := h1 q hq
    omega
  exact (List.append_inj hc hlen).1

/-- The shape of all four extreme-degree corollaries: a single reduced concatenation whose
coefficient cannot cancel. -/
theorem mul_ne_zero_of_coeff {y x : R_112} {w₀ w₁ : Word}
    (hw₀ : w₀ ∈ (ev y).support) (hw₁ : w₁ ∈ (ev x).support)
    (huniq : ∀ p ∈ (ev y).support, ∀ q ∈ (ev x).support, p ++ q = w₀ ++ w₁ → p = w₀)
    (hred : Reduced (w₀ ++ w₁)) : y * x ≠ 0 := by
  intro hzero
  have hc := ev_mul_coeff huniq hred
  rw [ev_eq_zero_iff.mpr hzero] at hc
  exact (mul_ne_zero (Finsupp.mem_support_iff.mp hw₀) (Finsupp.mem_support_iff.mp hw₁))
    (by simpa using hc.symm)

/-- **A longest word of `y` not ending in `a` makes `y` left regular.** -/
theorem mul_ne_zero_of_max_getLast_ne {y x : R_112} {w₀ : Word} (hw₀ : w₀ ∈ (ev y).support)
    (hmax : ∀ p ∈ (ev y).support, p.length ≤ w₀.length) (hne : w₀.getLast? ≠ some 0)
    (hx : x ≠ 0) : y * x ≠ 0 := by
  obtain ⟨w₁, hw₁, hw₁max⟩ := Finset.exists_max_image (ev x).support List.length
    (support_nonempty hx)
  exact mul_ne_zero_of_coeff hw₀ hw₁ (uniq_of_max hmax hw₁max)
    (reduced_append_of_getLast_ne (reduced_of_mem_support_ev hw₀)
      (reduced_of_mem_support_ev hw₁) hne)

/-- **A shortest word of `y` not ending in `a` makes `y` left regular.** -/
theorem mul_ne_zero_of_min_getLast_ne {y x : R_112} {w₀ : Word} (hw₀ : w₀ ∈ (ev y).support)
    (hmin : ∀ p ∈ (ev y).support, w₀.length ≤ p.length) (hne : w₀.getLast? ≠ some 0)
    (hx : x ≠ 0) : y * x ≠ 0 := by
  obtain ⟨w₁, hw₁, hw₁min⟩ := Finset.exists_min_image (ev x).support List.length
    (support_nonempty hx)
  exact mul_ne_zero_of_coeff hw₀ hw₁ (uniq_of_min hmin hw₁min)
    (reduced_append_of_getLast_ne (reduced_of_mem_support_ev hw₀)
      (reduced_of_mem_support_ev hw₁) hne)

/-- **A longest word of `x` not starting with `a` makes `x` right regular.** -/
theorem mul_ne_zero_of_max_head_ne {y x : R_112} {w₁ : Word} (hw₁ : w₁ ∈ (ev x).support)
    (hmax : ∀ q ∈ (ev x).support, q.length ≤ w₁.length) (hne : w₁.head? ≠ some 0)
    (hy : y ≠ 0) : y * x ≠ 0 := by
  obtain ⟨w₀, hw₀, hw₀max⟩ := Finset.exists_max_image (ev y).support List.length
    (support_nonempty hy)
  exact mul_ne_zero_of_coeff hw₀ hw₁ (uniq_of_max hw₀max hmax)
    (reduced_append_of_head_ne (reduced_of_mem_support_ev hw₀)
      (reduced_of_mem_support_ev hw₁) hne)

/-- **A shortest word of `x` not starting with `a` makes `x` right regular.** -/
theorem mul_ne_zero_of_min_head_ne {y x : R_112} {w₁ : Word} (hw₁ : w₁ ∈ (ev x).support)
    (hmin : ∀ q ∈ (ev x).support, w₁.length ≤ q.length) (hne : w₁.head? ≠ some 0)
    (hy : y ≠ 0) : y * x ≠ 0 := by
  obtain ⟨w₀, hw₀, hw₀min⟩ := Finset.exists_min_image (ev y).support List.length
    (support_nonempty hy)
  exact mul_ne_zero_of_coeff hw₀ hw₁ (uniq_of_min hw₀min hmin)
    (reduced_append_of_head_ne (reduced_of_mem_support_ev hw₀)
      (reduced_of_mem_support_ev hw₁) hne)

/-- **An element with a nonzero constant term is left regular.** -/
theorem mul_ne_zero_of_const_left {y x : R_112} (h : ev y [] ≠ 0) (hx : x ≠ 0) : y * x ≠ 0 :=
  mul_ne_zero_of_min_getLast_ne (Finsupp.mem_support_iff.mpr h) (fun _ _ => Nat.zero_le _)
    (by simp) hx

/-- **An element with a nonzero constant term is right regular.** -/
theorem mul_ne_zero_of_const_right {y x : R_112} (h : ev x [] ≠ 0) (hy : y ≠ 0) : y * x ≠ 0 :=
  mul_ne_zero_of_min_head_ne (w₁ := []) (Finsupp.mem_support_iff.mpr h)
    (fun _ _ => Nat.zero_le _) (by simp) hy

/-! ### The decomposition `R = ℚ ⊕ aR ⊕ bR`

Every reduced word is either empty, or starts with `a`, or starts with `b`; chopping off that
first letter is the linear map `chop`, and `ch i y` is the corresponding element of `R_112`. -/

/-- `ev` and `Phi` are mutually inverse between `R_112` and the reduced-word-supported vectors. -/
theorem ev_Phi (v : V) (hv : v ∈ redSupp) : ev (Phi v) = v := by
  rw [redSupp, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rw [Phi_single, one_smul, ev, repQ_mk,
        repV_mon_single w [] 1 (by simpa using hw), List.append_nil]
  | zero => rw [map_zero, ev, map_zero, LinearMap.zero_apply]
  | add y z _ _ hy hz => rw [map_add, ev_add, hy, hz]
  | smul c y _ hy =>
      rw [map_smul, ev, map_smul, LinearMap.smul_apply, ← ev, hy]

/-- The words starting with the letter `i`. -/
def HeadIs (i : Fin 2) (w : Word) : Prop := w.head? = Option.some i

instance (i : Fin 2) : DecidablePred (HeadIs i) := fun w => by
  unfold HeadIs; infer_instance

theorem eq_cons_of_headIs {i : Fin 2} {w : Word} (h : HeadIs i w) : ∃ l, w = i :: l := by
  cases w with
  | nil => simp [HeadIs] at h
  | cons j l =>
      refine ⟨l, ?_⟩
      have : j = i := by simpa [HeadIs] using h
      rw [this]

/-- Chop the first letter off the words starting with `i`, and discard the rest. -/
noncomputable def chop (i : Fin 2) : Module.End ℚ V :=
  Finsupp.linearCombination ℚ fun w => if HeadIs i w then Finsupp.single w.tail 1 else 0

@[simp] theorem chop_single (i : Fin 2) (w : Word) (c : ℚ) :
    chop i (Finsupp.single w c) = if HeadIs i w then Finsupp.single w.tail c else 0 := by
  rw [chop, Finsupp.linearCombination_single]
  split_ifs with h
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [smul_zero]

theorem chop_mem_redSupp (i : Fin 2) : ∀ t ∈ redSupp, chop i t ∈ redSupp :=
  map_redSupp (chop i) fun w hw => by
    rw [chop_single]
    split_ifs with h
    · refine single_mem_redSupp ?_ _
      cases w with
      | nil => simpa using hw
      | cons j l => exact hw.tail
    · exact zero_mem _

/-- The `aR`- and `bR`-parts of `y`, with the leading letter removed. -/
noncomputable def ch (i : Fin 2) (y : R_112) : R_112 := Phi (chop i (ev y))

theorem ev_ch (i : Fin 2) (y : R_112) : ev (ch i y) = chop i (ev y) :=
  ev_Phi _ (chop_mem_redSupp i _ (ev_mem_redSupp y))

/-- Every word of `ch i y` comes from the word `i :: ·` of `y`. -/
theorem mem_support_ch {i : Fin 2} {y : R_112} {w : Word} (hw : w ∈ (ev (ch i y)).support) :
    (i :: w) ∈ (ev y).support := by
  rw [ev_ch] at hw
  by_contra hc
  rw [Finsupp.notMem_support_iff] at hc
  refine (Finsupp.mem_support_iff.mp hw) ?_
  have hexp : chop i (ev y) = (ev y).sum fun p c =>
      if HeadIs i p then Finsupp.single p.tail c else 0 := by
    conv_lhs => rw [← Finsupp.sum_single (ev y)]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun q _ => chop_single i q _
  rw [hexp, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases hh : HeadIs i p
  · rw [ite_eq_left hh]
    obtain ⟨l, rfl⟩ := eq_cons_of_headIs hh
    rw [Finsupp.single_apply]
    refine ite_eq_right fun hc' => ?_
    rw [List.tail_cons] at hc'
    rw [hc'] at hp
    exact (Finsupp.mem_support_iff.mp hp) hc
  · rw [ite_eq_right hh]; rfl

theorem opA_chop (v : V) (hv : v ∈ redSupp) :
    opA (chop 0 v) = Finsupp.filter (HeadIs 0) v := by
  rw [redSupp, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      change opA (chop 0 (Finsupp.single w 1)) = Finsupp.filter (HeadIs 0) (Finsupp.single w 1)
      rw [chop_single]
      by_cases hh : HeadIs 0 w
      · obtain ⟨l, rfl⟩ := eq_cons_of_headIs hh
        rw [ite_eq_left hh, List.tail_cons, opA_single,
          ite_eq_right (head?_ne_zero_of_reduced_cons hw), Finsupp.filter_single_of_pos _ hh]
      · rw [ite_eq_right hh, map_zero, Finsupp.filter_single_of_neg _ hh]
  | zero => rw [map_zero, map_zero, Finsupp.filter_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, Finsupp.filter_add]
  | smul c y _ hy => rw [map_smul, map_smul, hy, Finsupp.filter_smul]

theorem opB_chop (v : V) : opB (chop 1 v) = Finsupp.filter (HeadIs 1) v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.filter_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, Finsupp.filter_add]
  | single w c =>
      rw [chop_single]
      by_cases hh : HeadIs 1 w
      · obtain ⟨l, rfl⟩ := eq_cons_of_headIs hh
        rw [ite_eq_left hh, List.tail_cons, opB_single, Finsupp.filter_single_of_pos _ hh]
      · rw [ite_eq_right hh, map_zero, Finsupp.filter_single_of_neg _ hh]

theorem ev_algebraMap (c : ℚ) : ev (algebraMap ℚ R_112 c) = Finsupp.single ([] : Word) c := by
  rw [show algebraMap ℚ R_112 c = c • (1 : R_112) by rw [Algebra.smul_def, mul_one], ev,
    map_smul, LinearMap.smul_apply, ← ev, ev_one, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem single_add_filter (v : V) :
    Finsupp.single ([] : Word) (v []) + Finsupp.filter (HeadIs 0) v
      + Finsupp.filter (HeadIs 1) v = v := by
  ext w
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.filter_apply]
  cases w with
  | nil => simp [HeadIs]
  | cons i l => fin_cases i <;> simp [HeadIs]

/-- **The decomposition `y = c + a·u + b·v`**, with `c` the constant term of `y`. -/
theorem decomp (y : R_112) :
    y = algebraMap ℚ R_112 (ev y []) + R_112.a * ch 0 y + R_112.b * ch 1 y := by
  refine ev_injective ?_
  rw [ev_add, ev_add, ev_algebraMap, ev_a_mul, ev_b_mul, ev_ch, ev_ch,
    opA_chop _ (ev_mem_redSupp y), opB_chop, single_add_filter]

/-! ### `ℚ·a ⊕ a·b·R` is a direct sum -/

theorem ev_algebraMap_mul_a (c : ℚ) :
    ev (algebraMap ℚ R_112 c * R_112.a) = Finsupp.single [(0 : Fin 2)] c := by
  rw [← Algebra.smul_def, ev, map_smul, LinearMap.smul_apply, ← ev, ev_a, Finsupp.smul_single,
    smul_eq_mul, mul_one]

theorem ev_a_mul_b_mul (W : R_112) :
    ev (R_112.a * (R_112.b * W)) = Finsupp.mapDomain (fun w => (0 : Fin 2) :: (1 : Fin 2) :: w)
      (ev W) := by
  rw [ev_a_mul, ev_b_mul, opA_of_startSupp_one _ (opB_mem_startSupp _), opB_eq_mapDomain,
    ← Finsupp.mapDomain_comp]
  rfl

/-- The words `a` and `ab·w` are distinct, so `ℚ·a` and `a·b·R` meet only in `0`. -/
theorem eq_zero_of_a_add_ab {c : ℚ} {W : R_112}
    (h : algebraMap ℚ R_112 c * R_112.a + R_112.a * (R_112.b * W) = 0) : c = 0 ∧ W = 0 := by
  have h0 : Finsupp.single [(0 : Fin 2)] c
      + Finsupp.mapDomain (fun w => (0 : Fin 2) :: (1 : Fin 2) :: w) (ev W) = 0 := by
    rw [← ev_algebraMap_mul_a, ← ev_a_mul_b_mul, ← ev_add, h, ev, map_zero,
      LinearMap.zero_apply]
  have hinj : Function.Injective (fun w : Word => (0 : Fin 2) :: (1 : Fin 2) :: w) := by
    intro u v huv
    simpa using huv
  have hc : c = 0 := by
    have := congrArg (fun t : V => t [(0 : Fin 2)]) h0
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨u, hu⟩; simp at hu)] at this
    simpa using this
  refine ⟨hc, ?_⟩
  rw [hc, map_zero, zero_mul, zero_add] at h
  have : Finsupp.mapDomain (fun w : Word => (0 : Fin 2) :: (1 : Fin 2) :: w) (ev W) = 0 := by
    rw [← ev_a_mul_b_mul, h, ev, map_zero, LinearMap.zero_apply]
  exact ev_eq_zero_iff.mp (by simpa using Finsupp.mapDomain_injective hinj this)

/-! ### The residual case

Everything above reduces DART's reason to the statement `mul_ne_neg` below: there is no
`x = a·u + b·v` with `v ≠ 0` admitting a `w` with `w·x = -v`.  Half of it is proved here — if
`w·a = 0` then `(1 + w·b)·v = 0`, and `1 + w·b` has constant term `1`, hence is left regular.  The
other half, `w·a ≠ 0`, is the zero-divisor theorem `R_112.mul_a_and_a_mul_eq_zero` of
`FreeAlgebraBridge.lean`. -/

theorem ev_one_add_mul_b (w : R_112) : ev (1 + w * R_112.b) [] = 1 := by
  rw [ev_add, ev_mul_b]
  simp only [Finsupp.add_apply, ev_one]
  rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨l, hl⟩; simp at hl), add_zero]

/-- **(D), the residual half.**  With `w · a ≠ 0` — equivalently `w ∉ l.ann(a) = R·a` — there is
no `x = a·u + b·v` with `v ≠ 0` and `w·x = -v`.

This is now a corollary of the **zero-divisor theorem** `R_112.mul_a_and_a_mul_eq_zero`
(`FreeAlgebraBridge.lean`): if `y·x = 0` with `y, x ≠ 0` then `y·a = 0` and `a·x = 0`.  Apply it
to `y = a·(1 + b·w)`: from `w·x = -v` one gets `(1 + b·w)·x = a·u`, hence `y·x = a·(a·u) = 0`,
while `y ≠ 0` because `y·a = a·(b·(w·a))` and `w·a ≠ 0`.  The conclusion `a·x = 0` then reads
`a·(b·v) = 0`, i.e. `v = 0`.

The zero-divisor theorem is Bergman's Corollary 2.16(ii) (*Modules over coproducts of rings*,
Trans. AMS **200** (1974) 1–32) for `ℚ[a]/(a²) ∗_ℚ ℚ[b]`; the proof in this repository is not
Bergman's but the **shape descent** `DartLean.FA.eq_zero_of_shapeRel` inside the free algebra
`ℚ⟨a,b⟩` — see the module docstring of `DartLean/Slop/Rings/R_112/FreeAlgebraShapeDescent.lean`. -/
theorem mul_ne_neg_of_mul_a_ne_zero (u v w x : R_112) (hx : x = R_112.a * u + R_112.b * v)
    (hv : v ≠ 0) (hwa : w * R_112.a ≠ 0) : w * x ≠ -v := by
  intro hwx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hwx
    exact hv (neg_eq_zero.mp hwx.symm)
  have haau : ∀ t : R_112, R_112.a * (R_112.a * t) = 0 := fun t => by
    rw [← mul_assoc, R_112.a_mul_a, zero_mul]
  have hkey : (1 + R_112.b * w) * x = R_112.a * u := by
    rw [add_mul, one_mul, mul_assoc, hwx, mul_neg]
    conv_lhs => rw [hx]
    rw [add_assoc, add_neg_cancel, add_zero]
  have hzx : R_112.a * (1 + R_112.b * w) * x = 0 := by
    rw [mul_assoc, hkey, haau]
  have hz0 : R_112.a * (1 + R_112.b * w) ≠ 0 := by
    intro h0
    refine hwa (a_mul_b_mul_eq_zero ?_)
    have hza : R_112.a * (1 + R_112.b * w) * R_112.a = 0 := by rw [h0, zero_mul]
    rw [mul_assoc, add_mul, one_mul, mul_add, R_112.a_mul_a, zero_add, mul_assoc] at hza
    exact hza
  have hax := (mul_a_and_a_mul_eq_zero hzx hz0 hx0).2
  rw [hx, mul_add, haau, zero_add] at hax
  exact hv (a_mul_b_mul_eq_zero hax)

/-- **(D)** There is no `x = a·u + b·v` with `v ≠ 0` admitting `w` with `w·x = -v`. -/
theorem mul_ne_neg (u v w x : R_112) (hx : x = R_112.a * u + R_112.b * v) (hv : v ≠ 0) :
    w * x ≠ -v := by
  by_cases hwa : w * R_112.a = 0
  · intro h
    refine mul_ne_zero_of_const_left (y := 1 + w * R_112.b) (by rw [ev_one_add_mul_b]; norm_num)
      hv ?_
    have hwau : w * (R_112.a * u) = 0 := by rw [← mul_assoc, hwa, zero_mul]
    have hwbv : w * (R_112.b * v) = -v := by rw [← h, hx, mul_add, hwau, zero_add]
    rw [add_mul, one_mul, mul_assoc, hwbv, add_neg_cancel]
  · exact mul_ne_neg_of_mul_a_ne_zero u v w x hx hv hwa

/-! ### Every element not in `aR` is right regular -/

theorem aux (x : R_112) (hx : R_112.a * x ≠ 0) :
    ∀ n : ℕ, ∀ z : R_112, (∀ w ∈ (ev z).support, w.length ≤ n) → z * x = 0 → z = 0 := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, mul_zero])
  intro n
  induction n with
  | zero =>
      intro z hz hzx
      have hconst : ev z [] = 0 := by
        by_contra hc
        exact mul_ne_zero_of_const_left hc hx0 hzx
      refine ev_eq_zero_iff.mp (Finsupp.ext fun w => ?_)
      by_cases hw : w ∈ (ev z).support
      · have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hz w hw))
        rw [this]; simpa using hconst
      · simpa using Finsupp.notMem_support_iff.mp hw
  | succ n ih =>
      intro z hz hzx
      have hconst : ev z [] = 0 := by
        by_contra hc
        exact mul_ne_zero_of_const_left hc hx0 hzx
      set p := ch 0 z with hp_def
      set t := ch 1 z with ht_def
      have hzd : z = R_112.a * p + R_112.b * t := by
        conv_lhs => rw [decomp z]
        rw [hconst, map_zero, zero_add]
      -- split the two halves of `z * x`
      have hsplit : R_112.a * (p * x) + R_112.b * (t * x) = 0 := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← hzd, hzx]
      have hA : R_112.a * (p * x) = 0 :=
        a_mul_eq_zero_of_eq_b_mul (z := -(t * x)) (by
          rw [mul_neg, eq_neg_iff_add_eq_zero]; exact hsplit)
      have hB : t * x = 0 := by
        rw [hA, zero_add] at hsplit
        exact b_mul_eq_zero hsplit
      have ht0 : t = 0 := ih t (fun w hw => by
        have h1 := hz (1 :: w) (mem_support_ch hw)
        simpa using h1) hB
      have hz' : z = R_112.a * p := by rw [hzd, ht0, mul_zero, add_zero]
      -- decompose `p` and `x` by their first letter
      set μ := ev p [] with hμdef
      set q := ch 1 p with hqdef
      set p₀ := ch 0 p with hp0def
      have hpd : p = algebraMap ℚ R_112 μ + R_112.a * p₀ + R_112.b * q := decomp p
      set ν := ev x [] with hνdef
      set x₀ := ch 0 x with hx0def
      set x₁ := ch 1 x with hx1def
      have hxd : x = algebraMap ℚ R_112 ν + R_112.a * x₀ + R_112.b * x₁ := decomp x
      have hcentral : ∀ (c : ℚ) (y v : R_112),
          algebraMap ℚ R_112 c * (y * v) = y * (algebraMap ℚ R_112 c * v) := by
        intro c y v; rw [← mul_assoc, Algebra.commutes, mul_assoc]
      have haa : ∀ w : R_112, R_112.a * (R_112.a * w) = 0 := fun w => by
        rw [← mul_assoc, R_112.a_mul_a, zero_mul]
      have e1 : p * x
          = algebraMap ℚ R_112 μ * x + R_112.a * (p₀ * x) + R_112.b * (q * x) := by
        conv_lhs => rw [hpd]
        rw [add_mul, add_mul, mul_assoc, mul_assoc]
      have e2 : R_112.a * x
          = algebraMap ℚ R_112 ν * R_112.a + R_112.a * (R_112.b * x₁) := by
        conv_lhs => rw [hxd]
        rw [mul_add, mul_add, haa, (Algebra.commutes ν R_112.a).symm, add_zero]
      have e3 : R_112.a * (p * x)
          = algebraMap ℚ R_112 μ * (R_112.a * x) + R_112.a * (R_112.b * (q * x)) := by
        rw [e1, mul_add, mul_add, haa, add_zero, hcentral]
      have key : R_112.a * (p * x)
          = algebraMap ℚ R_112 (μ * ν) * R_112.a
            + R_112.a * (R_112.b * (algebraMap ℚ R_112 μ * x₁ + q * x)) := by
        rw [e3, e2, mul_add, ← mul_assoc, ← map_mul, hcentral, hcentral, mul_add, add_assoc,
          mul_add]
      rw [key] at hA
      obtain ⟨hμν, hQ⟩ := eq_zero_of_a_add_ab hA
      by_cases hμ0 : μ = 0
      · rw [hμ0, map_zero, zero_mul, zero_add] at hQ
        have hq0 : q = 0 := ih q (fun w hw => by
          have h1 := hz (0 :: 1 :: w) (mem_support_ch (mem_support_ch hw))
          simp only [List.length_cons] at h1
          omega) hQ
        rw [hz']
        conv_lhs => rw [hpd]
        rw [hμ0, hq0, map_zero, mul_zero, add_zero, zero_add, haa]
      · exfalso
        have hν0 : ν = 0 := by
          rcases mul_eq_zero.mp hμν with h | h
          · exact absurd h hμ0
          · exact h
        have hx1 : x₁ ≠ 0 := by
          intro h
          refine hx ?_
          conv_lhs => rw [hxd]
          rw [hν0, h, map_zero, mul_zero, add_zero, zero_add, haa]
        refine mul_ne_neg x₀ x₁ (algebraMap ℚ R_112 μ⁻¹ * q) x ?_ hx1 ?_
        · conv_lhs => rw [hxd]
          rw [hν0, map_zero, zero_add]
        · have hqx : q * x = -(algebraMap ℚ R_112 μ * x₁) := by
            rw [eq_neg_iff_add_eq_zero, add_comm]
            exact hQ
          rw [mul_assoc, hqx, mul_neg, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ0, map_one,
            one_mul]

/-- **Every `x` with `a·x ≠ 0` is right regular.** -/
theorem eq_zero_of_mul_eq_zero {z x : R_112} (hx : R_112.a * x ≠ 0) (h : z * x = 0) : z = 0 :=
  aux x hx ((ev z).support.sup List.length) z (fun _ hw => Finset.le_sup hw) h

/-- **Every `y` with `y·a ≠ 0` is left regular** — the mirror of `eq_zero_of_mul_eq_zero`
through the word-reversal anti-automorphism `R_112.rev`. -/
theorem eq_zero_of_mul_eq_zero' {y x : R_112} (hy : y * R_112.a ≠ 0) (h : y * x = 0) : x = 0 := by
  have hrev : R_112.a * R_112.rev y ≠ 0 := by
    intro hc
    refine hy (R_112.rev_eq_zero_iff.mp ?_)
    rw [R_112.rev_mul, R_112.rev_a, hc]
  have h2 : R_112.rev x * R_112.rev y = 0 := by
    rw [← R_112.rev_mul, h, R_112.rev_eq_zero_iff.mpr rfl]
  exact R_112.rev_eq_zero_iff.mp (eq_zero_of_mul_eq_zero hrev h2)

/-! ### `l.ann(a) = R·a` and `r.ann(a) = a·R`, and the three annihilators -/

/-- `r.ann(a) = a·R`. -/
theorem eq_a_mul_of_a_mul_eq_zero {w : R_112} (h : R_112.a * w = 0) : ∃ u, w = R_112.a * u := by
  have haa : ∀ v : R_112, R_112.a * (R_112.a * v) = 0 := fun v => by
    rw [← mul_assoc, R_112.a_mul_a, zero_mul]
  have hexp : algebraMap ℚ R_112 (ev w []) * R_112.a
      + R_112.a * (R_112.b * ch 1 w) = 0 := by
    rw [← h]
    conv_rhs => rw [decomp w]
    rw [mul_add, mul_add, haa, add_zero, (Algebra.commutes (ev w []) R_112.a).symm]
  obtain ⟨hc, hv⟩ := eq_zero_of_a_add_ab hexp
  refine ⟨ch 0 w, ?_⟩
  conv_lhs => rw [decomp w]
  rw [hc, hv, map_zero, mul_zero, add_zero, zero_add]

/-- `l.ann(a) = R·a`, by reversing words. -/
theorem eq_mul_a_of_mul_a_eq_zero {z : R_112} (h : z * R_112.a = 0) : ∃ u, z = u * R_112.a := by
  have h' : R_112.a * R_112.rev z = 0 := by
    rw [← R_112.rev_a, ← R_112.rev_mul, h]
    exact R_112.rev_eq_zero_iff.mpr rfl
  obtain ⟨u, hu⟩ := eq_a_mul_of_a_mul_eq_zero h'
  refine ⟨R_112.rev u, ?_⟩
  rw [← R_112.rev_a, ← R_112.rev_mul, ← hu, R_112.rev_rev]

/-- The product of an element of `l.ann(a)` and an element of `r.ann(a)` vanishes. -/
theorem mul_eq_zero_of_ann {z x : R_112} (hz : z * R_112.a = 0) (hx : R_112.a * x = 0) :
    z * x = 0 := by
  obtain ⟨u, rfl⟩ := eq_mul_a_of_mul_a_eq_zero hz
  obtain ⟨v, rfl⟩ := eq_a_mul_of_a_mul_eq_zero hx
  rw [mul_assoc, ← mul_assoc R_112.a, R_112.a_mul_a, zero_mul, mul_zero]

/-- **The left annihilator of any subset of `R_112` is `0`, `l.ann(a) = R·a`, or `R`.**  This is
DART's reason for `PROP_000089` on `RING_000112`. -/
theorem leftAnnihilator_cases (X : Set R_112) :
    {y : R_112 | ∀ x ∈ X, y * x = 0} = {0} ∨
      {y : R_112 | ∀ x ∈ X, y * x = 0} = {y : R_112 | y * R_112.a = 0} ∨
      {y : R_112 | ∀ x ∈ X, y * x = 0} = Set.univ := by
  by_cases hX : ∀ x ∈ X, x = (0 : R_112)
  · refine Or.inr (Or.inr ?_)
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro x hx
    rw [hX x hx, mul_zero]
  push Not at hX
  obtain ⟨x₀, hx₀X, hx₀⟩ := hX
  by_cases hzero : ∀ y ∈ {y : R_112 | ∀ x ∈ X, y * x = 0}, y = 0
  · refine Or.inl ?_
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨fun x _ => zero_mul x, hzero⟩
  push Not at hzero
  obtain ⟨y₀, hy₀mem, hy₀⟩ := hzero
  refine Or.inr (Or.inl ?_)
  have hstart : ∀ x ∈ X, R_112.a * x = 0 := by
    intro x hx
    by_contra hc
    exact hy₀ (eq_zero_of_mul_eq_zero hc (hy₀mem x hx))
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy
    by_contra hc
    exact hx₀ (eq_zero_of_mul_eq_zero' hc (hy x₀ hx₀X))
  · intro hy x hx
    exact mul_eq_zero_of_ann hy (hstart x hx)

end R_112

end DartLean
