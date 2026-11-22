module

public import DartLean.Slop.Rings.R_112.NormalForm

@[expose] public section

namespace DartLean

namespace R_112

/-! # First and last letters in the normal form of `RING_000112 = ℚ⟨a, b⟩/(a²)`

`NormalForm.lean` identifies `R_112` with the span of the *reduced* words (no factor `aa`) via the
faithful action `ev` on `V = Word →₀ ℚ`.  This file records the two obvious consequences of that
description that separate the two generators:

* every word of `y·a` ends in `a`, every word of `y·b` ends in `b` — so `R a ∩ R b = 0`;
* every word of `a·y` starts with `a`, every word of `b·y` starts with `b` — so `aR ∩ bR = 0`.

Together with the regularity of `b` (left multiplication by `b` prepends a letter, right
multiplication appends one, and both are injective) these give DART's `PROP_000105` (not uniform),
`PROP_000094` (not Ore) and `PROP_000095` (not principally injective) for this ring, on both sides.
-/

/-! ### A transport lemma for `Finsupp.supported` -/

/-- The `redSupp`-style transport lemma, for an arbitrary set of words. -/
theorem map_supported (S : Set Word) (L : Module.End ℚ V)
    (h : ∀ w ∈ S, L (Finsupp.single w 1) ∈ Finsupp.supported ℚ ℚ S) :
    ∀ t ∈ Finsupp.supported ℚ ℚ S, L t ∈ Finsupp.supported ℚ ℚ S := by
  intro t ht
  rw [Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | mem y hy => obtain ⟨w, hw, rfl⟩ := hy; exact h w hw
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-! ### Last letters -/

/-- The words ending in the letter `i`. -/
def EndsIn (i : Fin 2) : Set Word := {w | w.getLast? = some i}

/-- The span of the words ending in the letter `i`. -/
noncomputable def endSupp (i : Fin 2) : Submodule ℚ V := Finsupp.supported ℚ ℚ (EndsIn i)

theorem single_mem_endSupp {i : Fin 2} {w : Word} (h : w.getLast? = some i) (c : ℚ) :
    Finsupp.single w c ∈ endSupp i := Finsupp.single_mem_supported ℚ c h

theorem getLast?_cons {i j : Fin 2} {w : Word} (h : w.getLast? = some j) :
    (i :: w).getLast? = some j := by
  cases w with
  | nil => simp at h
  | cons c w' => rw [List.getLast?_cons_cons]; exact h

theorem opA_mem_endSupp (i : Fin 2) : ∀ t ∈ endSupp i, opA t ∈ endSupp i :=
  map_supported _ opA fun w hw => by
    rw [opA_single]
    split_ifs
    · exact zero_mem _
    · exact single_mem_endSupp (getLast?_cons hw) _

theorem opB_mem_endSupp (i : Fin 2) : ∀ t ∈ endSupp i, opB t ∈ endSupp i :=
  map_supported _ opB fun w hw => by
    rw [opB_single]
    exact single_mem_endSupp (getLast?_cons hw) _

theorem repV_mem_endSupp (z : R_112Free) (i : Fin 2) : ∀ t ∈ endSupp i, repV z t ∈ endSupp i := by
  induction z using FreeAlgebra.induction with
  | grade0 r =>
      intro t ht
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ r ht
  | grade1 k =>
      intro t ht
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      rcases hk with rfl | rfl
      · rw [show repV (FreeAlgebra.ι ℚ 0) = opA from repV_A0]
        exact opA_mem_endSupp i t ht
      · rw [show repV (FreeAlgebra.ι ℚ 1) = opB from repV_B0]
        exact opB_mem_endSupp i t ht
  | mul p q hp hq =>
      intro t ht
      rw [map_mul, mul_apply_eq_comp]
      exact hp _ (hq _ ht)
  | add p q hp hq =>
      intro t ht
      rw [map_add, LinearMap.add_apply]
      exact add_mem (hp t ht) (hq t ht)

/-! ### First letters -/

/-- The words starting with the letter `i`. -/
def StartsWith (i : Fin 2) : Set Word := {w | w.head? = some i}

/-- The span of the words starting with the letter `i`. -/
noncomputable def startSupp (i : Fin 2) : Submodule ℚ V := Finsupp.supported ℚ ℚ (StartsWith i)

theorem opA_mem_startSupp (t : V) : opA t ∈ startSupp 0 := by
  induction t using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single w c =>
      rw [opA_single]
      split_ifs
      · exact zero_mem _
      · exact Finsupp.single_mem_supported ℚ c (by simp [StartsWith])

theorem opB_mem_startSupp (t : V) : opB t ∈ startSupp 1 := by
  induction t using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single w c => rw [opB_single]; exact Finsupp.single_mem_supported ℚ c (by simp [StartsWith])

/-! ### `ev` of the generators, and of the four one-sided products -/

theorem ev_a : ev R_112.a = Finsupp.single [(0 : Fin 2)] 1 := by
  rw [ev, R_112.a, repQ_mk, repV_A0, opA_single]
  simp

theorem ev_b : ev R_112.b = Finsupp.single [(1 : Fin 2)] 1 := by
  rw [ev, R_112.b, repQ_mk, repV_B0, opB_single]

theorem ev_mul_a_mem (y : R_112) : ev (y * R_112.a) ∈ endSupp 0 := by
  obtain ⟨z, rfl⟩ := R_112.mk_surjective y
  rw [ev_mul_apply, ev_a, repQ_mk]
  exact repV_mem_endSupp z 0 _ (single_mem_endSupp (by simp) 1)

theorem ev_mul_b_mem (y : R_112) : ev (y * R_112.b) ∈ endSupp 1 := by
  obtain ⟨z, rfl⟩ := R_112.mk_surjective y
  rw [ev_mul_apply, ev_b, repQ_mk]
  exact repV_mem_endSupp z 1 _ (single_mem_endSupp (by simp) 1)

theorem ev_a_mul (y : R_112) : ev (R_112.a * y) = opA (ev y) := by
  rw [ev_mul_apply, R_112.a, repQ_mk, repV_A0]

theorem ev_b_mul (y : R_112) : ev (R_112.b * y) = opB (ev y) := by
  rw [ev_mul_apply, R_112.b, repQ_mk, repV_B0]

/-! ### `Ra ∩ Rb = 0` and `aR ∩ bR = 0` -/

theorem eq_zero_of_supported_disjoint {t : V} (S T : Set Word) (hS : t ∈ Finsupp.supported ℚ ℚ S)
    (hT : t ∈ Finsupp.supported ℚ ℚ T) (h : ∀ w, w ∈ S → w ∈ T → False) : t = 0 := by
  rw [← Finsupp.support_eq_empty]
  by_contra hne
  obtain ⟨w, hw⟩ := Finset.nonempty_of_ne_empty hne
  exact h w ((Finsupp.mem_supported ℚ t).1 hS hw) ((Finsupp.mem_supported ℚ t).1 hT hw)

/-- **`Ra ∩ Rb = 0`**: a word cannot end in both `a` and `b`. -/
theorem mul_a_eq_zero_of_eq_mul_b {y z : R_112} (h : y * R_112.a = z * R_112.b) :
    y * R_112.a = 0 := by
  refine ev_eq_zero_iff.mp
    (eq_zero_of_supported_disjoint (EndsIn 0) (EndsIn 1) (ev_mul_a_mem y) ?_ ?_)
  · rw [h]; exact ev_mul_b_mem z
  · intro w h0 h1
    have e0 : w.getLast? = some 0 := h0
    have e1 : w.getLast? = some 1 := h1
    rw [e0] at e1
    exact absurd e1 (by decide)

/-- **`aR ∩ bR = 0`**: a word cannot start with both `a` and `b`. -/
theorem a_mul_eq_zero_of_eq_b_mul {y z : R_112} (h : R_112.a * y = R_112.b * z) :
    R_112.a * y = 0 := by
  refine ev_eq_zero_iff.mp (eq_zero_of_supported_disjoint (t := ev (R_112.a * y))
    (StartsWith 0) (StartsWith 1) ?_ ?_ ?_)
  · rw [ev_a_mul]; exact opA_mem_startSupp _
  · rw [h, ev_b_mul]; exact opB_mem_startSupp _
  · intro w h0 h1
    have e0 : w.head? = some 0 := h0
    have e1 : w.head? = some 1 := h1
    rw [e0] at e1
    exact absurd e1 (by decide)

/-! ### Regularity of `b`, `b·a` and `a·b` -/

theorem opB_eq_mapDomain (t : V) : opB t = Finsupp.mapDomain (fun w => (1 : Fin 2) :: w) t := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.mapDomain_add]
  | single w c => rw [opB_single, Finsupp.mapDomain_single]

/-- `b` is left regular: `b·y = 0 → y = 0`. -/
theorem b_mul_eq_zero {y : R_112} (h : R_112.b * y = 0) : y = 0 := by
  refine ev_eq_zero_iff.mp ?_
  have := ev_eq_zero_iff.mpr h
  rw [ev_b_mul, opB_eq_mapDomain] at this
  simpa using Finsupp.mapDomain_injective (fun p q hpq => by simpa using hpq) this

/-- `b` is right regular: `y·b = 0 → y = 0`. -/
theorem mul_b_eq_zero {y : R_112} (h : y * R_112.b = 0) : y = 0 := by
  refine ev_eq_zero_iff.mp ?_
  have := ev_eq_zero_iff.mpr h
  rw [ev_mul_b] at this
  simpa using Finsupp.mapDomain_injective (fun p q hpq => by simpa using hpq) this

theorem opA_of_startSupp_one : ∀ t ∈ startSupp 1,
    opA t = Finsupp.mapDomain (fun w => (0 : Fin 2) :: w) t := by
  intro t ht
  rw [startSupp, Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rw [opA_single, ite_eq_right (by rw [show w.head? = some 1 from hw]; decide),
        Finsupp.mapDomain_single]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, Finsupp.mapDomain_add]
  | smul c y _ hy => rw [map_smul, hy, Finsupp.mapDomain_smul]

/-- `a·b` is left regular: `(a·b)·y = 0 → y = 0`.  (Every word of `b·y` starts with `b`, so
multiplying by `a` on the left creates no `aa` and just prepends a letter.) -/
theorem a_mul_b_mul_eq_zero {y : R_112} (h : R_112.a * (R_112.b * y) = 0) : y = 0 := by
  have hstart : ev (R_112.b * y) ∈ startSupp 1 := by
    rw [ev_b_mul]; exact opB_mem_startSupp _
  have h0 : ev (R_112.a * (R_112.b * y)) = 0 := ev_eq_zero_iff.mpr h
  rw [ev_a_mul, opA_of_startSupp_one _ hstart] at h0
  refine b_mul_eq_zero (ev_eq_zero_iff.mp ?_)
  simpa using Finsupp.mapDomain_injective (fun p q hpq => by simpa using hpq) h0

/-- Right multiplication by `a` appends the letter `a`, provided every word already ends in `b`. -/
theorem ev_mul_a_of_endSupp_one {y : R_112} (h : ev y ∈ endSupp 1) :
    ev (y * R_112.a) = Finsupp.mapDomain (· ++ [(0 : Fin 2)]) (ev y) := by
  rw [ev_mul, ev_a, Finsupp.mapDomain]
  refine Finsupp.sum_congr fun p hp => ?_
  have hlast : p.getLast? = some 1 := (Finsupp.mem_supported ℚ (ev y)).1 h hp
  rw [repV_mon_single p [0] 1
    (reduced_append (reduced_of_mem_support_ev hp) (by simp [Reduced]) hlast)]
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `b·a` is right regular: `y·(b·a) = 0 → y = 0`. -/
theorem mul_b_mul_a_eq_zero {y : R_112} (h : y * R_112.b * R_112.a = 0) : y = 0 := by
  have h0 : ev (y * R_112.b * R_112.a) = 0 := ev_eq_zero_iff.mpr h
  rw [ev_mul_a_of_endSupp_one (ev_mul_b_mem y)] at h0
  refine mul_b_eq_zero (ev_eq_zero_iff.mp ?_)
  simpa using Finsupp.mapDomain_injective (fun p q hpq => by simpa using hpq) h0

/-! ### `b` is neither left nor right invertible -/

theorem b_mul_ne_one (c : R_112) : R_112.b * c ≠ 1 := by
  intro h
  have h0 : ev (R_112.b * c) = Finsupp.single ([] : Word) 1 := by rw [h, ev_one]
  rw [ev_b_mul] at h0
  have hmem : ([] : Word) ∈ (opB (ev c)).support := by
    rw [h0]; simp
  have := (Finsupp.mem_supported ℚ _).1 (opB_mem_startSupp (ev c)) hmem
  simp [StartsWith] at this

theorem mul_b_ne_one (c : R_112) : c * R_112.b ≠ 1 := by
  intro h
  have h0 : ev (c * R_112.b) = Finsupp.single ([] : Word) 1 := by rw [h, ev_one]
  have hmem : ([] : Word) ∈ (ev (c * R_112.b)).support := by
    rw [h0]; simp
  have := (Finsupp.mem_supported ℚ _).1 (ev_mul_b_mem c) hmem
  simp [EndsIn] at this

/-! ### A top-degree product lemma

If every word of `u` ends in `b`, then concatenating a word of `u` with a word of anything else
never creates an `aa`, so the coefficient of `w₀ ++ w₁` in `u·d` — for `w₀`, `w₁` words of maximal
length in `u`, `d` — is the product of the two leading coefficients.  In particular `u·d ≠ 0`.
This is the degree argument already used for `R_112_jacobson_eq`, isolated for reuse. -/

theorem ev_mul_top_coeff {u d : R_112} (hu : ev u ∈ endSupp 1) {w₀ w₁ : Word}
    (hw₀ : w₀ ∈ (ev u).support) (hw₁ : w₁ ∈ (ev d).support)
    (hw₀max : ∀ p ∈ (ev u).support, p.length ≤ w₀.length)
    (hw₁max : ∀ q ∈ (ev d).support, q.length ≤ w₁.length) :
    ev (u * d) (w₀ ++ w₁) = (ev u) w₀ * (ev d) w₁ := by
  have hlast : ∀ p ∈ (ev u).support, p.getLast? = some 1 := fun p hp =>
    (Finsupp.mem_supported ℚ (ev u)).1 hu hp
  rw [ev_mul, Finsupp.sum, Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ (ev u).support,
      ((ev u) p • repV (mon p) (ev d)) (w₀ ++ w₁)
        = ∑ q ∈ (ev d).support, (if p ++ q = w₀ ++ w₁ then (ev u) p * (ev d) q else 0) := by
    intro p hp
    have hpr : Reduced p := reduced_of_mem_support_ev hp
    have hexp : repV (mon p) (ev d) = (ev d).sum fun q c => Finsupp.single (p ++ q) c := by
      conv_lhs => rw [← Finsupp.sum_single (ev d)]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun q hq => ?_
      exact repV_mon_single p q _
        (reduced_append hpr (reduced_of_mem_support_ev hq) (hlast p hp))
    rw [hexp, Finsupp.smul_apply, Finsupp.sum, Finsupp.finsetSum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single_of_mem w₀ hw₀]
  · rw [Finset.sum_eq_single_of_mem w₁ hw₁]
    · rw [ite_eq_left rfl]
    · intro q _ hqne
      exact ite_eq_right fun hc => hqne (List.append_inj hc rfl).2
  · intro p hp hpne
    refine Finset.sum_eq_zero fun q hq => ite_eq_right fun hc => hpne ?_
    have hlen : p.length = w₀.length := by
      have := congrArg List.length hc
      simp only [List.length_append] at this
      have h0 := hw₀max p hp
      have h1 := hw₁max q hq
      omega
    exact (List.append_inj hc hlen).1

/-- **If every word of `u` ends in `b`, then `u` is not a left zero divisor.** -/
theorem mul_ne_zero_of_endSupp_one {u d : R_112} (hu : ev u ∈ endSupp 1) (hu0 : u ≠ 0)
    (hd0 : d ≠ 0) : u * d ≠ 0 := by
  have hune : (ev u).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hu0 (ev_eq_zero_iff.mp h)
  have hdne : (ev d).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hd0 (ev_eq_zero_iff.mp h)
  obtain ⟨w₀, hw₀, hw₀max⟩ := Finset.exists_max_image (ev u).support List.length hune
  obtain ⟨w₁, hw₁, hw₁max⟩ := Finset.exists_max_image (ev d).support List.length hdne
  intro hzero
  have hconv := ev_mul_top_coeff hu hw₀ hw₁ hw₀max hw₁max
  rw [ev_eq_zero_iff.mpr hzero] at hconv
  exact (mul_ne_zero (Finsupp.mem_support_iff.mp hw₀) (Finsupp.mem_support_iff.mp hw₁))
    (by simpa using hconv.symm)

end R_112

end DartLean
