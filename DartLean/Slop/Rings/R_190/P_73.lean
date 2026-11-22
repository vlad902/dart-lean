module

public import DartLean.Slop.Rings.R_190.P_87
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Rings.R_190.DualQuotient

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

namespace R_190

open R_190

theorem expand_evL (x : (R_190 prm)) :
    evL_190 prm x = ∑ ω ∈ (evL_190 prm x).support, Finsupp.single ω (evL_190 prm x ω) :=
  (Finsupp.sum_single _).symm

theorem betaOp_support_false (w : W190 prm) :
    ∀ ω ∈ (betaOp190 prm w).support, ∃ m d t, ω = some (false, m, d, t) := by
  have h : betaOp190 prm w ∈ Finsupp.supported (RatFunc ℚ) ℚ (FalseSet190 prm) :=
    RS190_le (fun i hi => Finsupp.single_mem_supported ℚ _ hi) (betaOp190_mem w)
  intro ω hω
  by_contra hc
  exact (Finsupp.mem_support_iff.mp hω) ((Finsupp.mem_supported' ℚ _).mp h ω hc)

/-- **Step A**: a nonzero element of `J` has a nonzero left multiple all of whose normal-form
words start with `b`. -/
theorem stepA {z : (R_190 prm)} (hz : z ≠ 0) (hJ : augQ_190 prm z = 0) :
    ∃ r : (R_190 prm), r * z ≠ 0 ∧
      ∀ ω ∈ (evL_190 prm (r * z)).support, ∃ m d t, ω = some (false, m, d, t) := by
  classical
  by_cases h : ∃ ω ∈ (evL_190 prm z).support, ∃ l d s, ω = some (true, l, d, s)
  · obtain ⟨_, hω, l0, δ0, s0, rfl⟩ := h
    set e0 := evL_190 prm z (some (true, l0, δ0, s0)) with he0
    have he0ne : e0 ≠ 0 := Finsupp.mem_support_iff.mp hω
    set K := wBound190 (evL_190 prm z) with hK
    have hl0 : l0.val.length ≤ K := length_le_wBound190 hω
    have hgood0 := bridge_good_190 nilGL190 l0 (by simp [nilGL190]) hl0
    have hgood : (∀ i ∈ (K + 1) :: l0.val, 0 < i) ∧ ¬ BadL190 ((K + 1) :: l0.val) := by
      simpa [nilGL190] using hgood0
    set c' : RatFunc ℚ := ((xinv_S190 prm (K + 1) : SIdx190 prm) : RatFunc ℚ) * e0⁻¹ with hc'
    refine ⟨b_R190 prm * ιR_190 prm c', ?_, ?_⟩
    · intro h0
      have hcoef := congrArg (fun w => w (some (false, (⟨(K + 1) :: l0.val, hgood⟩ : GL190),
        δ0, s0))) (congrArg (evL_190 prm) h0)
      simp only [map_zero, Finsupp.zero_apply] at hcoef
      rw [evL_mul_190, map_mul, mul_apply_eq_comp, rhoR_190_b, rhoR_190_ιR, expand_evL z,
        map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single
          (some (true, l0, δ0, s0))] at hcoef
      · change (betaOp190 prm (c' • Finsupp.single _ e0)) _ = 0 at hcoef
        rw [Finsupp.smul_single, smul_eq_mul, betaOp_coeff_190 prm (by omega) _ hgood,
          consW190_coeff_eq_190 prm hgood, mul_one, hc', mul_assoc, inv_mul_cancel₀ he0ne, mul_one,
          muS_190_basis_self, map_one] at hcoef
        exact one_ne_zero hcoef
      · intro ω hωs hne
        change (betaOp190 prm (c' • Finsupp.single _ _)) _ = 0
        rw [Finsupp.smul_single]
        rcases ω with _ | ⟨ε, m', d', t'⟩
        · rw [evL_190_none, hJ, smul_zero, Finsupp.single_zero, map_zero, Finsupp.zero_apply]
        · cases ε
          · rw [betaOp_false_190]; rfl
          · rw [betaOp_coeff_190 prm (by omega) _ hgood, consW190_coeff_ne_190 hgood, mul_zero]
            rintro ⟨hl, rfl, rfl⟩
            apply hne
            have : m' = l0 := Subtype.ext (by simpa using hl.symm)
            rw [this]
      · intro h'; exact absurd hω h'
    · intro ω hω'
      rw [evL_mul_190, map_mul, mul_apply_eq_comp, rhoR_190_b] at hω'
      exact betaOp_support_false _ ω hω'
  · push Not at h
    refine ⟨1, by rwa [one_mul], fun ω hω => ?_⟩
    rw [one_mul] at hω
    rcases ω with _ | ⟨ε, m, d, t⟩
    · rw [Finsupp.mem_support_iff, evL_190_none, hJ] at hω; exact absurd rfl hω
    · cases ε
      · exact ⟨m, d, t, rfl⟩
      · exact absurd rfl (h _ hω m d t)

/-- The block length of a word. -/
def lenIdx (prm : R_190.Param) : Idx190 prm → ℕ
  | none => 0
  | some (_, l, _, _) => l.val.length

/-- The block exponent of the right coefficient (`0` if it is not some `X⁻ʲ`). -/
noncomputable def sBlk (prm : R_190.Param) : Idx190 prm → ℕ
  | none => 0
  | some (_, _, _, s) => (blockIdx190 s).getD 0

/-- **Step B**: if all words of `z' ≠ 0` start with `b`, some nonzero left multiple of `z'` is
killed by `a`. -/
theorem stepB {z' : (R_190 prm)} (hz' : z' ≠ 0)
    (hfalse : ∀ ω ∈ (evL_190 prm z').support, ∃ m d t, ω = some (false, m, d, t)) :
    ∃ r : (R_190 prm), r * z' ≠ 0 ∧ r * z' * a_R190 prm = 0 := by
  classical
  set w := evL_190 prm z' with hw
  have hexp : w = ∑ ω ∈ w.support, Finsupp.single ω (w ω) := (Finsupp.sum_single w).symm
  by_cases hsurv : ∀ ω ∈ w.support, surv190 prm ω = none
  · refine ⟨1, by rwa [one_mul], ?_⟩
    rw [one_mul]
    apply evL_190_injective prm
    rw [evL_mul_a_190, map_zero, ← hw, hexp, map_sum]
    exact Finset.sum_eq_zero fun ω hω => by rw [ρa190_single, tgtA190_of_not_surv (hsurv ω hω)]
  push Not at hsurv
  set S := w.support.filter fun ω => surv190 prm ω ≠ none with hS
  have hSne : S.Nonempty := by
    obtain ⟨ω, hω, h⟩ := hsurv
    exact ⟨ω, Finset.mem_filter.mpr ⟨hω, h⟩⟩
  obtain ⟨t0, ht0S, ht0min⟩ := S.exists_min_image (lenIdx prm) hSne
  obtain ⟨ht0w, ht0s⟩ := Finset.mem_filter.mp ht0S
  obtain ⟨ω', hω'⟩ := Option.ne_none_iff_exists'.mp ht0s
  obtain ⟨l0, d0, s0, rfl⟩ := hfalse t0 ht0w
  rcases surv190_eq_some hω' with ⟨h, -⟩ | ⟨ε, l, s, i0, hg0, heq, hs0, -⟩
  · exact absurd h (by simp)
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨-, rfl, rfl, rfl⟩ := heq
  set e0 := w (some (false, l0, true, s0)) with he0
  have he0ne : e0 ≠ 0 := Finsupp.mem_support_iff.mp ht0w
  set L := l0.val.length with hL
  set k := wBound190 w + w.support.sup (sBlk prm) + 1 with hk
  have hLk : L < k := by have := length_le_wBound190 ht0w; omega
  have hk1 : 1 ≤ k := by omega
  have hkpow : k < 2 ^ k := Nat.lt_two_pow_self
  set N := 2 ^ k + 1 - L with hN
  have hN1 : 1 ≤ N := by omega
  set rep := List.replicate N k with hrep
  have hreppos : ∀ j ∈ rep, 0 < j := fun j hj => by rw [List.eq_of_mem_replicate hj]; omega
  have hrepne : rep ≠ [] := by simp [hrep]; omega
  refine ⟨coreProd_190 prm rep * ιR_190 prm e0⁻¹, ?_, ?_⟩
  · -- the word `β_k^N w₀` survives with coefficient `1`
    have hgood : (∀ i ∈ rep ++ l0.val, 0 < i) ∧ ¬ BadL190 (rep ++ l0.val) := by
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases List.mem_append.mp hi with h | h
        · exact hreppos i h
        · exact l0.prop.1 i h
      · have hsplit : rep ++ l0.val = List.replicate (N - 1) k ++ k :: l0.val := by
          rw [hrep, show N = (N - 1) + 1 by omega, List.replicate_succ', List.append_assoc]
          simp
        rw [hsplit]
        refine not_badL190_bridge (replicate_not_bad (by omega)) l0.prop.2 ?_
        simp only [List.length_replicate]; omega
    intro h0
    have hcoef := congrArg (fun v => v (some (false, (⟨rep ++ l0.val, hgood⟩ : GL190), true, s0)))
      (congrArg (evL_190 prm) h0)
    simp only [map_zero, Finsupp.zero_apply] at hcoef
    rw [evL_mul_190, map_mul, mul_apply_eq_comp, rhoR_190_ιR, ← hw, hexp,
      map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single
        (some (false, l0, true, s0))] at hcoef
    · change (rhoR_190 prm (coreProd_190 prm rep) (e0⁻¹ • Finsupp.single _ e0)) _ = 0 at hcoef
      rw [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ he0ne,
        coreProdAct_c_190 hreppos hrepne _ _ _ _ hgood, Finsupp.single_eq_same,
        show (1 : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) 1 from (map_one _).symm,
        mu1_190_algebraMap, map_one] at hcoef
      exact one_ne_zero hcoef
    · intro ω hω hne
      obtain ⟨m, d, t, rfl⟩ := hfalse ω hω
      change (rhoR_190 prm (coreProd_190 prm rep) (e0⁻¹ • Finsupp.single _ _)) _ = 0
      rw [Finsupp.smul_single]
      by_cases hg : (∀ i ∈ rep ++ m.val, 0 < i) ∧ ¬ BadL190 (rep ++ m.val)
      · rw [coreProdAct_c_190 hreppos hrepne _ _ _ _ hg, Finsupp.single_apply]
        split_ifs with heq
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨-, hml, rfl, rfl⟩ := heq
          exfalso
          apply hne
          have := congrArg Subtype.val hml
          simp only [List.append_cancel_left_eq] at this
          rw [Subtype.ext this]
        · rfl
      · have hbad : BadL190 (rep ++ m.val) := by
          by_contra hb
          refine hg ⟨fun i hi => ?_, hb⟩
          rcases List.mem_append.mp hi with h | h
          · exact hreppos i h
          · exact m.prop.1 i h
        rw [coreProdAct_bad_190 prm hreppos _ hbad]
        rfl
    · intro h'; exact absurd ht0w h'
  · -- every surviving word is lengthened past a bad window
    apply evL_190_injective prm
    rw [map_zero, evL_mul_a_190, evL_mul_190, ← mul_apply_eq_comp, ← rhoR_190_comm_ρa190,
      mul_apply_eq_comp, ← hw, hexp, map_sum, map_sum]
    refine Finset.sum_eq_zero fun ω hω => ?_
    rw [ρa190_single]
    rcases hsω : surv190 prm ω with _ | ω''
    · rw [tgtA190_of_not_surv hsω, map_zero]
    · rw [tgtA190_of_surv hsω]
      obtain ⟨m, d, t, rfl⟩ := hfalse ω hω
      rcases surv190_eq_some hsω with ⟨h, -⟩ | ⟨ε', l, s, j, hgj, heq, hsj, rfl⟩
      · exact absurd h (by simp)
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hmin : L ≤ m.val.length := ht0min _ (Finset.mem_filter.mpr ⟨hω, by rw [hsω]; simp⟩)
      have hbad : BadL190 (rep ++ (m.val ++ [j])) := by
        refine ⟨k, hk1, (rep ++ (m.val ++ [j])).take (2 ^ k + 2), (List.take_prefix _ _).isInfix,
          ?_, fun x hx => ?_⟩
        · rw [List.length_take]
          simp only [List.length_append, List.length_replicate, List.length_singleton, hrep]
          omega
        · have hx' := List.mem_of_mem_take hx
          rcases List.mem_append.mp hx' with h | h
          · rw [List.eq_of_mem_replicate h]
          · rcases List.mem_append.mp h with h | h
            · have := entry_le_wBound190 hω h; omega
            · rw [List.mem_singleton] at h
              subst h
              have h1 : sBlk prm (some (false, m, true, t)) ≤ w.support.sup (sBlk prm) :=
                Finset.le_sup (f := sBlk prm) hω
              simp only [sBlk, hsj, Option.getD_some] at h1
              omega
      rw [map_mul, mul_apply_eq_comp, rhoR_190_ιR]
      change rhoR_190 prm (coreProd_190 prm rep) (e0⁻¹ • Finsupp.single _ _) = 0
      rw [Finsupp.smul_single]
      exact coreProdAct_bad_190 prm (m := ⟨m.val ++ [j], hgj⟩) hreppos _ hbad

end R_190

open R_190 in
/-- **`PROP_000073` (nonsingular) fails on the left for `RING_000190`** (Rowen's ring): `l(a)` is
essential, so `a ≠ 0` lies in the left singular ideal.  A unit `x` has `a x⁻¹ · x = a`, killed by
`a`; a nonzero `x ∈ J` is first multiplied (by `b X⁻ᴺ e₀⁻¹`) to a nonzero element all of whose
words start with `b`, and then either already killed by `a`, or multiplied by `β_k^N e₀⁻¹`,
which keeps the shortest surviving word alive but pushes every surviving word `w b X⁻ʲ` past a
bad window once `a` is appended. -/
@[dart_ring_property]
theorem not_P_73_left_R_190 (prm : R_190.Param) : ¬ P_73.left (R_190 prm) := by
  intro h
  apply a_R190_ne_zero prm
  refine h (a_R190 prm) (isEssential_of_forall_exists_smul fun x hx => ?_)
  by_cases hJ : augQ_190 prm x = 0
  · obtain ⟨r1, hr1, hfalse⟩ := stepA hx hJ
    obtain ⟨r2, hr2, hr2a⟩ := stepB hr1 hfalse
    refine ⟨r2 * r1, by rwa [smul_eq_mul, mul_assoc], ?_⟩
    rw [mem_leftAnnihilator]
    rintro _ rfl
    change r2 * r1 * x * a_R190 prm = 0
    rwa [mul_assoc r2 r1 x]
  · obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 hJ
    refine ⟨a_R190 prm * ↑u⁻¹, ?_, ?_⟩
    · rw [smul_eq_mul, mul_assoc, u.inv_mul, mul_one]; exact a_R190_ne_zero prm
    · rw [mem_leftAnnihilator]
      rintro _ rfl
      change a_R190 prm * ↑u⁻¹ * ↑u * a_R190 prm = 0
      rw [mul_assoc (a_R190 prm) (↑u⁻¹ : (R_190 prm)), u.inv_mul, mul_one, a_R190_sq]

end DartLean
