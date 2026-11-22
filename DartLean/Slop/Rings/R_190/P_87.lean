module

public import DartLean.Slop.Rings.R_190.RightA
public import DartLean.Slop.Rings.R_190.Opposite
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

namespace R_190

theorem replicate_not_bad {K n : ℕ} (hn : n ≤ 2 ^ K + 1) : ¬ BadL190 (List.replicate n K) := by
  rintro ⟨k, hk, t, ht, hlen, hle⟩
  have htne : t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil t htne
  have hiK : i = K := List.eq_of_mem_replicate (ht.subset hi)
  have hKk : K ≤ k := hiK ▸ hle i hi
  have h1 : t.length ≤ n := by simpa using ht.length_le
  have h2 : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hKk
  omega

theorem replicate_bad {K : ℕ} (hK : 1 ≤ K) : BadL190 (List.replicate (2 ^ K + 2) K) :=
  ⟨K, hK, _, List.infix_refl _, by simp, fun i hi => (List.eq_of_mem_replicate hi).le⟩

theorem replicate_good {K : ℕ} (hK : 1 ≤ K) :
    (∀ i ∈ List.replicate (2 ^ K + 1) K, 0 < i) ∧ ¬ BadL190 (List.replicate (2 ^ K + 1) K) :=
  ⟨fun i hi => by rw [List.eq_of_mem_replicate hi]; omega, replicate_not_bad le_rfl⟩

/-- `β_K^{2^K+1}`. -/
def lK (K : ℕ) (hK : 1 ≤ K) : GL190 := ⟨List.replicate (2 ^ K + 1) K, replicate_good hK⟩

/-- The normal-form index of `W_K = β_K^{2^K+1} b X⁻ᴷ`. -/
noncomputable def ωK (prm : R_190.Param) (K : ℕ) (hK : 1 ≤ K) : Idx190 prm := some (false, lK K hK, true, xinv_S190 prm K)

/-- `W_K = β_K^{2^K+1} b X⁻ᴷ`. -/
noncomputable def WK (prm : R_190.Param) (K : ℕ) (hK : 1 ≤ K) : (R_190 prm) :=
  core_190 prm 0 (lK K hK).val 1 * ιR_190 prm ((xinv_S190 prm K : SIdx190 prm) : RatFunc ℚ)

theorem evL_WK (prm : R_190.Param) (K : ℕ) (hK : 1 ≤ K) : evL_190 prm (WK prm K hK) = Finsupp.single (ωK prm K hK) 1 :=
  evL_word_false_true_190 _ _

theorem WK_mul_a (prm : R_190.Param) (K : ℕ) (hK : 1 ≤ K) : WK prm K hK * a_R190 prm = 0 := by
  apply evL_190_injective prm
  rw [evL_mul_a_190, evL_WK, map_zero, ρa190_single, ωK]
  refine tgtA190_of_not_surv (surv190_true_bad (blockIdx190_xinv prm (by omega)) ?_) 1
  rintro ⟨-, hb⟩
  apply hb
  have : (lK K hK).val ++ [K] = List.replicate (2 ^ K + 2) K := by
    simp [lK, List.replicate_succ']
  rw [this]; exact replicate_bad hK

/-- The left annihilator of `a`. -/
noncomputable def lannA (prm : R_190.Param) : Ideal (R_190 prm) where
  carrier := {x | x * a_R190 prm = 0}
  add_mem' {x y} hx hy := by
    change (x + y) * a_R190 prm = 0
    rw [add_mul, hx, hy, add_zero]
  zero_mem' := zero_mul _
  smul_mem' c x hx := by
    change c * x * a_R190 prm = 0
    rw [mul_assoc, hx, mul_zero]

theorem mem_lannA (prm : R_190.Param) {x : (R_190 prm)} : x ∈ lannA prm ↔ x * a_R190 prm = 0 := Iff.rfl

/-- The sum of the block exponents of a word. -/
def idxSum (prm : R_190.Param) : Idx190 prm → ℕ
  | none => 0
  | some (_, l, _, _) => l.val.sum

/-- **`l(a)` is not finitely generated.** -/
theorem not_fg_lannA (prm : R_190.Param) : ¬ (lannA prm).FG := by
  classical
  rintro ⟨Gs, hGs⟩
  set B := Gs.sup fun g => (evL_190 prm g).support.sup (idxSum prm) with hB
  set K := B + 1 with hKdef
  have hK : 1 ≤ K := by omega
  have hW : WK prm K hK ∈ Submodule.span (R_190 prm) (Gs : Set (R_190 prm)) := by
    change WK prm K hK ∈ Ideal.span (Gs : Set (R_190 prm))
    rw [hGs]; exact WK_mul_a prm K hK
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hW
  have hcoef := congrArg (fun x => evL_190 prm x (ωK prm K hK)) hf
  simp only [evL_WK, Finsupp.single_eq_same, map_sum, map_smul, Finsupp.finsetSum_apply] at hcoef
  obtain ⟨g, hg, hg0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Gs)
    (f := fun i => (f i • evL_190 prm i) (ωK prm K hK)) (by rw [hcoef]; exact one_ne_zero)
  have hgA : g * a_R190 prm = 0 := by
    have : g ∈ lannA prm := hGs ▸ Submodule.subset_span hg
    exact this
  rw [smul_def_190, ← Finsupp.sum_single (evL_190 prm g), Finsupp.sum, map_sum,
    Finsupp.finsetSum_apply] at hg0
  obtain ⟨ω, hω, hω0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg0
  have hsurv := surv190_eq_none_of_mul_a hgA hω
  rcases ω with _ | ⟨ε, l, δ, s⟩
  · exact absurd hsurv (by simp [surv190])
  have hext := rhoR_190_mem_ExtSub190 l.val δ s (f g)
    (single_mem_ExtSub190 prm (ε := ε) (List.suffix_refl _) ((evL_190 prm g) (some (ε, l, δ, s))))
  obtain ⟨ε', l', heq, hsuf⟩ : ωK prm K hK ∈ ExtSet190 l.val δ s := by
    by_contra hc
    exact hω0 ((Finsupp.mem_supported' ℚ _).mp hext _ hc)
  simp only [ωK, Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨-, rfl, rfl, rfl⟩ := heq
  have hl : l.val = List.replicate l.val.length K :=
    List.eq_replicate_iff.mpr ⟨rfl, fun b hb => List.eq_of_mem_replicate (hsuf.subset hb)⟩
  have hlen : l.val.length ≤ 2 ^ K + 1 := by simpa [lK] using hsuf.length_le
  have hbad : ¬ ((∀ i ∈ l.val ++ [K], 0 < i) ∧ ¬ BadL190 (l.val ++ [K])) := by
    intro hgood
    rw [surv190_true_some (blockIdx190_xinv prm (by omega)) hgood] at hsurv
    exact absurd hsurv (by simp)
  have hlong : 2 ^ K + 1 ≤ l.val.length := by
    by_contra hlt
    apply hbad
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases List.mem_append.mp hi with h | h
      · exact l.prop.1 i h
      · simp at h; omega
    · rw [hl, ← List.replicate_succ']
      exact replicate_not_bad (by omega)
  have hKmem : K ∈ l.val := by
    rw [hl]; exact List.mem_replicate.mpr ⟨by have := Nat.one_le_two_pow (n := K); omega, rfl⟩
  have h1 : K ≤ l.val.sum := List.le_sum_of_mem hKmem
  have h2 : idxSum prm (some (ε, l, true, xinv_S190 prm K)) ≤ B :=
    (Finset.le_sup (f := idxSum prm) hω).trans
      (Finset.le_sup (f := fun g => (evL_190 prm g).support.sup (idxSum prm)) hg)
  simp only [idxSum] at h2
  omega

end R_190

open R_190 in
/-- **`PROP_000087` (coherent) fails on the left for `RING_000190`** (Rowen's ring): the cyclic
left ideal `R a ≅ R / l(a)` is not finitely presented, since `l(a)` is spanned by the normal-form
words killed by `a` (`surv190_eq_none_of_mul_a`), left multiplication only lengthens words on
the left (`rhoR_190_mem_ExtSub190`), and `W_K = β_K^{2^K+1} b X⁻ᴷ ∈ l(a)` has no proper
suffix killed by `a`, so a finite generating set would need block indices `K` for every `K`. -/
@[dart_ring_property]
theorem not_P_87_left_R_190 (prm : R_190.Param) : ¬ P_87.left (R_190 prm) := by
  intro h
  have hfp := h (Ideal.span {a_R190 prm}) (Submodule.fg_span_singleton _)
  let l : (R_190 prm) →ₗ[(R_190 prm)] Ideal.span {a_R190 prm} :=
    { toFun := fun r => ⟨r * a_R190 prm, Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self _)⟩
      map_add' := fun x y => Subtype.ext (add_mul x y (a_R190 prm))
      map_smul' := fun r x => Subtype.ext (mul_assoc r x (a_R190 prm)) }
  have hl : Function.Surjective l := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, rfl⟩
  have hker := Module.FinitePresentation.fg_ker l hl
  have : LinearMap.ker l = lannA prm := by
    ext x
    rw [LinearMap.mem_ker, mem_lannA]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [this] at hker
  exact not_fg_lannA prm hker

/-- **`PROP_000087` (coherent) fails on the right for `RING_000190`**, by the anti-automorphism
`opEquiv_190`. -/
@[dart_ring_property]
theorem not_P_87_right_R_190 (prm : R_190.Param) : ¬ P_87.right (R_190 prm) := fun h =>
  not_P_87_left_R_190 prm (P_87.well_defined (opEquiv_190 prm).symm h)

end DartLean
