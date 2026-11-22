module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

namespace DartLean

/-! # Left FI-injective rings: when complements are summands

Engine for entries **`T_100746`** and **`T_100750`**.  Everything is left-handed.

* Uses `exists_isIdempotentElem_of_split` / `isCSRing_of_split` (`DartLean/Slop/CSContinuous/Continuous.lean`): the argument of
  Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Theorem 6.31 (4) ⟹ (1), localised to one pair.
* `FICS.split_of_P_85_left` — in a left FI-injective ring of finite left uniform dimension every
  mutual-complement pair splits (FI on `C ⊕ D' → D'` and `C' ⊕ D → C'` with `C' ≤ C`, `D' ≤ D`
  finitely generated essential; `u = γ + δ` is a unit since `1 - u` kills the essential `C' ⊕ D'`
  and `Z_l = J` for left P-injective rings).
* `FICS.eq_zero_of_mul_rightAnnihilator` — if `K ⊕ C` is essential in a left FI ring,
  `l(r(K) + r(C)) = 0`.
* `FICS.isAnnSplitRing_of_P_81_right` — left FI ∧ right Kasch ⟹ `IsAnnSplitRing`
  (N–Y Theorem 6.31 (4)); the method of N–Y Proposition 6.36 with
  `eq_zero_of_mul_rightAnnihilator` in place of right
  simple-injectivity.
-/

variable {R : Type u} [Ring R]

namespace FICS

/-- **T_100746 key step** (left-handed): in a left FI-injective ring of finite left uniform dimension,
mutual complements `C`, `D` split: `1 = b + c` with `C b = 0` and `D c = 0`. -/
theorem split_of_P_85_left (h : P_108.left R) (h85 : P_85.left R) {C D : Ideal R}
    (hD : Maximal (fun X : Ideal R => Disjoint C X) D) :
    ∃ b c : R, (∀ x ∈ C, x * b = 0) ∧ (∀ x ∈ D, x * c = 0) ∧ (1 : R) = b + c := by
  have hCD : Disjoint C D := hD.1
  obtain ⟨C', hC'fg, hC'⟩ := exists_fg_isEssentialIn h85 C
  obtain ⟨D', hD'fg, hD'⟩ := exists_fg_isEssentialIn h85 D
  -- `γ`: zero on `C`, identity on `D'`; `δ`: zero on `D`, identity on `C'`.
  obtain ⟨γ, hγC, hγD'⟩ :=
    FIInjective.exists_mul_of_disjoint h (hCD.mono_right hD'.le) hD'fg
  obtain ⟨δ, hδD, hδC'⟩ :=
    FIInjective.exists_mul_of_disjoint h (hCD.symm.mono_right hC'.le) hC'fg
  set u := γ + δ with hu
  have hess : IsEssential (C' ⊔ D') :=
    isEssentialIn_top_iff.mp ((hC'.sup_disjoint hD' hCD).trans
      (isEssentialIn_top_iff.mpr (isEssential_sup_of_maximal_disjoint hD)))
  have hann : IsEssential (leftAnnihilator ({1 - u} : Set R)) := by
    refine hess.mono fun x hx => mem_leftAnnihilator_singleton.mpr ?_
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 := hγC c (hC'.le hc)
    have h2 := hδC' c hc
    have h3 := hγD' d hd
    have h4 := hδD d (hD'.le hd)
    calc (c + d) * (1 - u) = c + d - (c * γ + c * δ + d * γ + d * δ) := by
          rw [hu]; noncomm_ring
      _ = 0 := by rw [h1, h2, h3, h4]; abel
  have hU : IsUnit u := by
    have := isUnit_one_sub_of_isEssential_pInjective (T_160 h) hann
    rwa [sub_sub_cancel] at this
  obtain ⟨v, hv⟩ := hU.exists_right_inv
  refine ⟨γ * v, δ * v, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [← mul_assoc, hγC x hx, zero_mul]
  · rw [← mul_assoc, hδD x hx, zero_mul]
  · rw [← add_mul, ← hu, hv]

/-- In a left FI-injective ring, if `K ⊕ C` is essential then
`l(r(K) + r(C)) = 0`. -/
theorem eq_zero_of_mul_rightAnnihilator (h : P_108.left R) {K C : Ideal R} (hKC : Disjoint K C)
    (hess : IsEssential (K ⊔ C)) {x : R} (hxK : ∀ b : R, (∀ k ∈ K, k * b = 0) → x * b = 0)
    (hxC : ∀ b : R, (∀ c ∈ C, c * b = 0) → x * b = 0) : x = 0 := by
  by_contra hx0
  have hspan : (Ideal.span ({x} : Set R)) ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hx0
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hspan)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp hz1
  have hkill : ∀ b : R, ((∀ k ∈ K, k * b = 0) ∨ (∀ c ∈ C, c * b = 0)) → (k + c) * b = 0 := by
    rintro b hb
    rw [hkc, mul_assoc]
    rcases hb with hb | hb
    · rw [hxK b hb, mul_zero]
    · rw [hxC b hb, mul_zero]
  have hc0 : c = 0 := by
    have hdisj : Disjoint K (Ideal.span {c}) :=
      hKC.mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hc)
    obtain ⟨y, hyK, hyc⟩ :=
      FIInjective.exists_mul_of_disjoint h hdisj (Submodule.fg_span_singleton c)
    have h1 := hkill y (Or.inl hyK)
    rwa [add_mul, hyK k hk, hyc c (Ideal.mem_span_singleton_self c), zero_add] at h1
  have hk0 : k = 0 := by
    have hdisj : Disjoint C (Ideal.span {k}) :=
      hKC.symm.mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hk)
    obtain ⟨y, hyC, hyk⟩ :=
      FIInjective.exists_mul_of_disjoint h hdisj (Submodule.fg_span_singleton k)
    have h1 := hkill y (Or.inr hyC)
    rwa [add_mul, hyC c hc, hyk k (Ideal.mem_span_singleton_self k), add_zero] at h1
  exact hz0 (by rw [← hkc, hk0, hc0, add_zero])

open MulOpposite in
/-- **Left FI ∧ right Kasch ⟹ N–Y Theorem 6.31 (4)** (left-handed). -/
theorem isAnnSplitRing_of_P_81_right (h : P_108.left R) (h81 : P_81.right R) :
    IsAnnSplitRing R := by
  classical
  intro P Q hPQ
  obtain ⟨K, hPK, hKmax⟩ := exists_maximal_disjoint_of_le (a := P) (b := Q) hPQ.symm
  obtain ⟨C, hQC, hCmax⟩ := exists_maximal_disjoint_of_le (a := Q) (b := K) hKmax.1.symm
  have hKC : Disjoint K C := hCmax.1
  have hess : IsEssential (K ⊔ C) := isEssential_sup_of_maximal_disjoint hCmax
  -- the right ideal `r(K) + r(C)`, as a left ideal of `Rᵐᵒᵖ`
  let A : Ideal Rᵐᵒᵖ :=
    { carrier := {z | ∃ b c : R, (∀ x ∈ K, x * b = 0) ∧ (∀ x ∈ C, x * c = 0) ∧ z.unop = b + c}
      add_mem' := by
        rintro _ _ ⟨b, c, hb, hc, h⟩ ⟨b', c', hb', hc', h'⟩
        refine ⟨b + b', c + c', fun x hx => ?_, fun x hx => ?_, ?_⟩
        · rw [mul_add, hb x hx, hb' x hx, add_zero]
        · rw [mul_add, hc x hx, hc' x hx, add_zero]
        · rw [unop_add, h, h']; abel
      zero_mem' := ⟨0, 0, fun _ _ => mul_zero _, fun _ _ => mul_zero _, by simp⟩
      smul_mem' := by
        rintro s _ ⟨b, c, hb, hc, h⟩
        refine ⟨b * s.unop, c * s.unop, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · rw [← mul_assoc, hb x hx, zero_mul]
        · rw [← mul_assoc, hc x hx, zero_mul]
        · rw [smul_eq_mul, unop_mul, h, add_mul] }
  by_cases hA : A = ⊤
  · obtain ⟨b, c, hb, hc, h1⟩ : op (1 : R) ∈ A := hA ▸ Submodule.mem_top
    exact ⟨b, c, fun x hx => hb x (hPK hx), fun x hx => hc x (hQC hx), by simpa using h1⟩
  obtain ⟨T, hT, hAT⟩ := Ideal.exists_le_maximal A hA
  obtain ⟨y, hy0, hy⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hT
  have hkill : ∀ b c : R, (∀ x ∈ K, x * b = 0) → (∀ x ∈ C, x * c = 0) →
      y.unop * (b + c) = 0 := fun b c hb hc => by
    have := hy (op (b + c)) (hAT ⟨b, c, hb, hc, rfl⟩)
    simpa using congrArg unop this
  have : y.unop = 0 :=
    eq_zero_of_mul_rightAnnihilator h hKC hess
      (fun b hb => by simpa using hkill b 0 hb (fun _ _ => mul_zero _))
      (fun b hb => by simpa using hkill 0 b (fun _ _ => mul_zero _) hb)
  exact (hy0 (unop_injective (by simpa using this))).elim

end FICS

end DartLean
