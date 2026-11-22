module

public import DartLean.Slop.Rings.R_191.RowSpace

@[expose] public section

namespace DartLean

variable {prm : R_191.Param}

/-! # From `R_190`-cyclic submodules to the `β`-word model

The normal-form module `W190 = Idx190 →₀ ℚ(X)` is `ℚ(X) ⊗_ℚ Y191`: expanding every coefficient in
DART's basis `S` gives coordinates `cq191 σ : W190 → Y191` (`σ ∈ S`), and `inc191 : Y191 → W190`
is `1 ⊗ -`.  On vectors without an empty-word component, left multiplication by `a` and `b` lands
in `1 ⊗ Y191` and is given by the monomial operators of `ClosureQ.lean`:
`a · w = 1 ⊗ (a·)(w₁)` and `b · w = 1 ⊗ Σ_σ (b X⁻ʲ⁽σ⁾·)(w_σ)`.

For `v ∈ J²` (`W`-level) put `G₀ = {(a e v)₁, (b e v)₁ : e ∈ ℚ(X)}` and `L = LQ191 G₀`.  Then
`R_190 · v = ℚ(X) v + ℚ(X) ⊗ L`, `ℚ(X) ⊗ L` is closed by the Closure Theorem, and the `ℚ(X)`-line
lemma shows that `R_190 · v` is closed (`closedW191`).  Pulling back along the injective normal
form `evL_190` gives `Closure191`, hence left ACCP of `R_191`.
-/

/-- Classical decidable equality on DART's basis `S`, for the coordinate case splits below. -/
noncomputable local instance decEqSIdx191 : DecidableEq (SIdx190 prm) := Classical.decEq _

/-! ### Coordinates -/

/-- The `σ`-coordinate of a normal form. -/
noncomputable def cq191 (σ : SIdx190 prm) : W190 prm →ₗ[ℚ] (Y191 prm) :=
  Finsupp.mapRange.linearMap (muS_190 σ)

@[simp] theorem cq191_apply (σ : SIdx190 prm) (w : W190 prm) (ω : Idx190 prm) :
    cq191 σ w ω = muS_190 σ (w ω) := rfl

/-- `1 ⊗ -`. -/
noncomputable def inc191 (y : Y191 prm) : W190 prm := y.mapRange (algebraMap ℚ (RatFunc ℚ)) (map_zero _)

@[simp] theorem inc191_apply (y : Y191 prm) (ω : Idx190 prm) :
    inc191 y ω = algebraMap ℚ (RatFunc ℚ) (y ω) := rfl

theorem inc191_add (y z : Y191 prm) : inc191 (y + z) = inc191 y + inc191 z := by
  ext ω; simp

theorem inc191_zero (prm : R_190.Param) : inc191 (0 : Y191 prm) = 0 := by ext ω; simp

theorem inc191_sum {ι : Type*} (s : Finset ι) (f : ι → Y191 prm) :
    inc191 (∑ i ∈ s, f i) = ∑ i ∈ s, inc191 (f i) := by
  ext ω; simp [Finsupp.finsetSum_apply]

theorem inc191_single (ω : Idx190 prm) (c : ℚ) :
    inc191 (Finsupp.single ω c) = Finsupp.single ω (algebraMap ℚ (RatFunc ℚ) c) := by
  exact Finsupp.mapRange_single

theorem muS_190_algebraMap (σ : SIdx190 prm) (c : ℚ) :
    muS_190 σ (algebraMap ℚ (RatFunc ℚ) c) = if σ = one_S190 prm then c else 0 := by
  have h := muS_190_algMul σ c 1
  rw [mul_one] at h
  rw [h]
  by_cases hσ : σ = one_S190 prm
  · subst hσ
    rw [show (1 : RatFunc ℚ) = ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) from rfl, muS_190_basis_self]
    simp
  · rw [show (1 : RatFunc ℚ) = ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) from rfl,
      muS_190_basis_ne (Ne.symm hσ)]
    simp [hσ]

theorem cq191_inc (σ : SIdx190 prm) (y : Y191 prm) :
    cq191 σ (inc191 y) = if σ = one_S190 prm then y else 0 := by
  ext ω
  simp only [cq191_apply, inc191_apply, muS_190_algebraMap]
  split_ifs <;> simp

/-- The basis elements occurring in the coefficients of `w`. -/
noncomputable def sSupp191 (w : W190 prm) : Finset (SIdx190 prm) :=
  w.support.biUnion fun ω => ((basis_190 prm).repr (w ω)).support

theorem cq191_eq_zero_of_not_mem {σ : SIdx190 prm} {w : W190 prm} (h : σ ∉ sSupp191 w) :
    cq191 σ w = 0 := by
  ext ω
  rw [cq191_apply, muS_190_apply, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  apply h
  refine Finset.mem_biUnion.mpr ⟨ω, ?_, Finsupp.mem_support_iff.mpr hne⟩
  rw [Finsupp.mem_support_iff]
  intro h0
  rw [h0, map_zero] at hne
  exact hne rfl

/-- **Basis expansion** `w = Σ_σ σ ⊗ w_σ`. -/
theorem expand191 (w : W190 prm) {F : Finset (SIdx190 prm)} (hF : sSupp191 w ⊆ F) :
    ∑ σ ∈ F, ((σ : RatFunc ℚ)) • inc191 (cq191 σ w) = w := by
  ext ω
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, inc191_apply, cq191_apply, smul_eq_mul, muS_190_apply]
  have hsub : ((basis_190 prm).repr (w ω)).support ⊆ F := by
    intro σ hσ
    apply hF
    refine Finset.mem_biUnion.mpr ⟨ω, ?_, hσ⟩
    rw [Finsupp.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hσ
    simp at hσ
  conv_rhs => rw [← (basis_190 prm).linearCombination_repr (w ω)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [basis_190_apply, Algebra.smul_def, mul_comm]
  · intro σ _; simp

theorem inc191_smul (c : ℚ) (y : Y191 prm) : inc191 (c • y) = c • inc191 y := by
  ext ω
  simp only [inc191_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
  rw [Algebra.smul_def]

/-- The block index of a basis element, `0` if it is not some `X⁻ʲ`. -/
noncomputable def jOf191 (σ : SIdx190 prm) : ℕ := (blockIdx190 σ).getD 0

theorem monoW191_true_false_zero (ω : Idx190 prm) : monoW191 prm true false [0] ω = 0 := by
  rcases ω with _ | ⟨ε, l, d, s⟩
  · rfl
  · have : appGL191 [0] l = none := by
      rw [appGL191_eq_none_iff]
      rintro ⟨hpos, -⟩
      exact absurd (hpos 0 (by simp)) (by omega)
    simp [monoW191, this]

theorem monoY191_none (i o : Bool) (V : List ℕ) (y : Y191 prm) : monoY191 prm i o V y none = 0 := by
  rw [monoY191, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [Finsupp.smul_apply]
  rcases ω with _ | ⟨ε, l, d, s⟩
  · simp [monoW191]
  · simp only [monoW191]
    split_ifs
    · rcases appGL191 V l with _ | l'
      · simp
      · simp
    · simp

/-! ### `a·` and `b·` in coordinates -/

theorem alphaOp191_single {ω : Idx190 prm} (hω : ω ≠ none) (e : RatFunc ℚ) :
    alphaOp190 prm (Finsupp.single ω e) =
      inc191 (monoY191 prm false true [] (cq191 (one_S190 prm) (Finsupp.single ω e))) := by
  rcases ω with _ | ⟨ε, l, d, s⟩
  · exact absurd rfl hω
  · have hcq : cq191 (one_S190 prm) (Finsupp.single (some (ε, l, d, s)) e) =
        Finsupp.single (some (ε, l, d, s)) (mu1_190 prm e) := by
      ext ω'
      simp only [cq191_apply, Finsupp.single_apply]
      split_ifs <;> simp [muS_190_one_eq]
    rw [hcq, monoY191_single, alphaOp190_single]
    cases ε
    · simp only [alphaTgt190, mu1Of190_apply, monoW191, ite_true, appGL191_nil, Option.elim_some]
      rw [inc191_smul, inc191_single, map_one]
    · simp [alphaTgt190, monoW191, inc191_zero]

theorem betaOp191_single {ω : Idx190 prm} (hω : ω ≠ none) (e : RatFunc ℚ) {F : Finset (SIdx190 prm)}
    (hF : ((basis_190 prm).repr e).support ⊆ F) :
    betaOp190 prm (Finsupp.single ω e) =
      inc191 (∑ τ ∈ F, monoY191 prm true false [jOf191 τ] (cq191 τ (Finsupp.single ω e))) := by
  rcases ω with _ | ⟨ε, l, d, s⟩
  · exact absurd rfl hω
  · have hcq : ∀ τ, cq191 τ (Finsupp.single (some (ε, l, d, s)) e) =
        Finsupp.single (some (ε, l, d, s)) (muS_190 τ e) := by
      intro τ
      ext ω'
      simp only [cq191_apply, Finsupp.single_apply]
      split_ifs <;> simp
    simp only [hcq, monoY191_single]
    rw [inc191_sum, betaOp190_single]
    cases ε
    · simp [betaTgt190, monoW191, inc191_zero]
    · simp only [betaTgt190, lsumOf190_apply]
      rw [Finsupp.sum_of_support_subset _ hF]
      · refine Finset.sum_congr rfl fun τ _ => ?_
        rw [inc191_smul, muS_190_apply]
        congr 1
        simp only [monoW191, ite_true]
        rcases hb : blockIdx190 τ with _ | j
        · have : jOf191 τ = 0 := by simp [jOf191, hb]
          rw [this]
          have h0 := monoW191_true_false_zero (some (true, l, d, s))
          simp only [monoW191, ite_true] at h0
          rw [h0, inc191_zero]
          rfl
        · have : jOf191 τ = j := by simp [jOf191, hb]
          rw [this]
          simp only [Option.elim_some]
          rw [consW190]
          unfold appGL191
          by_cases hc : (∀ i ∈ j :: l.val, 0 < i) ∧ ¬ BadL190 (j :: l.val)
          · rw [dite_eq_left_of_eq_true (eq_true hc)]
            have hc' : (∀ i ∈ [j] ++ l.val, 0 < i) ∧ ¬ BadL190 ([j] ++ l.val) := hc
            rw [dite_eq_left_of_eq_true (eq_true hc')]
            simp [inc191_single]
          · rw [dite_eq_right_of_eq_false (eq_false hc)]
            have hc' : ¬ ((∀ i ∈ [j] ++ l.val, 0 < i) ∧ ¬ BadL190 ([j] ++ l.val)) := hc
            rw [dite_eq_right_of_eq_false (eq_false hc')]
            simp [inc191_zero]
      · intro τ _; simp

theorem sum_single_of_none191 (w : W190 prm) :
    ∑ ω ∈ w.support, Finsupp.single ω (w ω) = w := by
  have := Finsupp.sum_single w
  rw [Finsupp.sum] at this
  exact this

theorem mem_support_ne_none191 {w : W190 prm} (hw : w none = 0) {ω : Idx190 prm} (hω : ω ∈ w.support) :
    ω ≠ none := by
  rintro rfl; exact (Finsupp.mem_support_iff.mp hω) hw

/-- `a · w = 1 ⊗ (a·)(w₁)` for `w` without empty-word component. -/
theorem alphaOp191 {w : W190 prm} (hw : w none = 0) :
    alphaOp190 prm w = inc191 (monoY191 prm false true [] (cq191 (one_S190 prm) w)) := by
  conv_lhs => rw [← sum_single_of_none191 w]
  conv_rhs => rw [← sum_single_of_none191 w]
  rw [map_sum, map_sum, map_sum, inc191_sum]
  exact Finset.sum_congr rfl fun ω hω => alphaOp191_single (mem_support_ne_none191 hw hω) _

/-- `b · w = 1 ⊗ Σ_σ (b X⁻ʲ⁽σ⁾·)(w_σ)` for `w` without empty-word component. -/
theorem betaOp191 {w : W190 prm} (hw : w none = 0) {F : Finset (SIdx190 prm)} (hF : sSupp191 w ⊆ F) :
    betaOp190 prm w = inc191 (∑ τ ∈ F, monoY191 prm true false [jOf191 τ] (cq191 τ w)) := by
  conv_lhs => rw [← sum_single_of_none191 w]
  have hrhs : ∑ τ ∈ F, monoY191 prm true false [jOf191 τ] (cq191 τ w) =
      ∑ ω ∈ w.support, ∑ τ ∈ F,
        monoY191 prm true false [jOf191 τ] (cq191 τ (Finsupp.single ω (w ω))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← map_sum, ← map_sum, sum_single_of_none191 w]
  rw [hrhs, map_sum, inc191_sum]
  refine Finset.sum_congr rfl fun ω hω => betaOp191_single (mem_support_ne_none191 hw hω) _ ?_
  intro τ hτ
  exact hF (Finset.mem_biUnion.mpr ⟨ω, hω, hτ⟩)

theorem cq191_smul_inc (σ : SIdx190 prm) (e : RatFunc ℚ) (y : Y191 prm) :
    cq191 σ (e • inc191 y) = muS_190 σ e • y := by
  ext ω
  simp only [cq191_apply, Finsupp.smul_apply, inc191_apply, smul_eq_mul]
  rw [mul_comm, muS_190_algMul, mul_comm]

/-- `ℚ(X)`-scalars in coordinates. -/
theorem cq191_smul (σ : SIdx190 prm) (e : RatFunc ℚ) {w : W190 prm} {F : Finset (SIdx190 prm)}
    (hF : sSupp191 w ⊆ F) :
    cq191 σ (e • w) = ∑ τ ∈ F, muS_190 σ (e * (τ : RatFunc ℚ)) • cq191 τ w := by
  conv_lhs => rw [← expand191 w hF]
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [smul_smul, cq191_smul_inc]

/-! ### Pairs -/

abbrev WP191 (prm : R_190.Param) : Type := Fin 2 → W190 prm

noncomputable def cqX191 (σ : SIdx190 prm) : WP191 prm →ₗ[ℚ] (X191 prm) :=
  LinearMap.pi fun k => cq191 σ ∘ₗ LinearMap.proj k

@[simp] theorem cqX191_apply (σ : SIdx190 prm) (w : WP191 prm) (k : Fin 2) :
    cqX191 σ w k = cq191 σ (w k) := rfl

noncomputable def incX191 (x : X191 prm) : WP191 prm := fun k => inc191 (x k)

noncomputable def sSuppP191 (w : WP191 prm) : Finset (SIdx190 prm) := sSupp191 (w 0) ∪ sSupp191 (w 1)

theorem sSupp191_le_P (w : WP191 prm) (k : Fin 2) : sSupp191 (w k) ⊆ sSuppP191 w := by
  fin_cases k
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem smul_WP191_apply (r : (R_190 prm)) (w : WP191 prm) (k : Fin 2) :
    (r • w) k = rhoR_190 prm r (w k) := rfl

theorem expandP191 (w : WP191 prm) :
    ∑ σ ∈ sSuppP191 w, ιR_190 prm (σ : RatFunc ℚ) • incX191 (cqX191 σ w) = w := by
  funext k
  rw [Finset.sum_apply]
  simp only [smul_WP191_apply, rhoR_190_ιR, scalOp190_apply, incX191, cqX191_apply]
  exact expand191 (w k) (sSupp191_le_P w k)

theorem eq_zero_of_cq191 {c : RatFunc ℚ} (h : ∀ σ : SIdx190 prm, muS_190 σ c = 0) : c = 0 := by
  apply (basis_190 prm).repr.injective
  ext σ
  simpa [muS_190_apply] using h σ

/-! ### `ℚ(X) ⊗ L` -/

/-- `ℚ(X) ⊗ L`, inside the vectors without empty-word component. -/
def KT191 (L : Submodule ℚ (X191 prm)) : Set (WP191 prm) :=
  {w | (∀ k, w k none = 0) ∧ ∀ σ, cqX191 σ w ∈ L}

theorem KT191_add {L : Submodule ℚ (X191 prm)} {w w' : WP191 prm} (hw : w ∈ KT191 L) (hw' : w' ∈ KT191 L) :
    w + w' ∈ KT191 L :=
  ⟨fun k => by simp [hw.1 k, hw'.1 k], fun σ => by rw [map_add]; exact L.add_mem (hw.2 σ) (hw'.2 σ)⟩

theorem KT191_zero (L : Submodule ℚ (X191 prm)) : (0 : WP191 prm) ∈ KT191 L :=
  ⟨fun k => rfl, fun σ => by rw [map_zero]; exact L.zero_mem⟩

theorem KT191_neg {L : Submodule ℚ (X191 prm)} {w : WP191 prm} (hw : w ∈ KT191 L) : -w ∈ KT191 L :=
  ⟨fun k => by simp [hw.1 k], fun σ => by rw [map_neg]; exact L.neg_mem (hw.2 σ)⟩

theorem KT191_sub {L : Submodule ℚ (X191 prm)} {w w' : WP191 prm} (hw : w ∈ KT191 L) (hw' : w' ∈ KT191 L) :
    w - w' ∈ KT191 L := by
  rw [sub_eq_add_neg]; exact KT191_add hw (KT191_neg hw')

theorem KT191_smul_ιR {L : Submodule ℚ (X191 prm)} {w : WP191 prm} (hw : w ∈ KT191 L) (e : RatFunc ℚ) :
    ιR_190 prm e • w ∈ KT191 L := by
  refine ⟨fun k => ?_, fun σ => ?_⟩
  · rw [smul_WP191_apply, rhoR_190_ιR, scalOp190_apply, Finsupp.smul_apply, hw.1 k, smul_zero]
  · have : cqX191 σ (ιR_190 prm e • w) =
        ∑ τ ∈ sSuppP191 w, muS_190 σ (e * (τ : RatFunc ℚ)) • cqX191 τ w := by
      funext k
      rw [Finset.sum_apply, cqX191_apply, smul_WP191_apply, rhoR_190_ιR, scalOp190_apply]
      exact cq191_smul σ e (sSupp191_le_P w k)
    rw [this]
    exact L.sum_mem fun τ _ => L.smul_mem _ (hw.2 τ)

theorem KT191_smul_a {L : Submodule ℚ (X191 prm)}
    (hL : ∀ x ∈ L, monoX191 prm false true [] x ∈ L) {w : WP191 prm} (hw : w ∈ KT191 L) :
    a_R190 prm • w ∈ KT191 L := by
  have hrep : ∀ k, (a_R190 prm • w) k = inc191 (monoY191 prm false true [] (cq191 (one_S190 prm) (w k))) := by
    intro k
    rw [smul_WP191_apply, rhoR_190_a]
    exact alphaOp191 (hw.1 k)
  refine ⟨fun k => by rw [hrep, inc191_apply, monoY191_none, map_zero], fun σ => ?_⟩
  have : cqX191 σ (a_R190 prm • w) =
      if σ = one_S190 prm then monoX191 prm false true [] (cqX191 (one_S190 prm) w) else 0 := by
    funext k
    rw [cqX191_apply, hrep, cq191_inc]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · exact hL _ (hw.2 _)
  · exact L.zero_mem

theorem KT191_smul_b {L : Submodule ℚ (X191 prm)}
    (hL : ∀ j, ∀ x ∈ L, monoX191 prm true false [j] x ∈ L) {w : WP191 prm} (hw : w ∈ KT191 L) :
    b_R190 prm • w ∈ KT191 L := by
  have hrep : ∀ k, (b_R190 prm • w) k = inc191 (∑ τ ∈ sSuppP191 w,
      monoY191 prm true false [jOf191 τ] (cq191 τ (w k))) := by
    intro k
    rw [smul_WP191_apply, rhoR_190_b]
    exact betaOp191 (hw.1 k) (sSupp191_le_P w k)
  refine ⟨fun k => ?_, fun σ => ?_⟩
  · rw [hrep, inc191_apply, Finsupp.finsetSum_apply]
    simp [monoY191_none]
  · have : cqX191 σ (b_R190 prm • w) = if σ = one_S190 prm then
        ∑ τ ∈ sSuppP191 w, monoX191 prm true false [jOf191 τ] (cqX191 τ w) else 0 := by
      funext k
      rw [cqX191_apply, hrep, cq191_inc]
      split_ifs
      · rw [Finset.sum_apply]; rfl
      · rfl
    rw [this]
    split_ifs
    · exact L.sum_mem fun τ _ => hL _ _ (hw.2 τ)
    · exact L.zero_mem

/-- `ℚ(X) ⊗ L` is an `R_190`-submodule when `L` is stable under `a·` and `b X⁻ʲ·`. -/
theorem KT191_smul {L : Submodule ℚ (X191 prm)} (hLa : ∀ x ∈ L, monoX191 prm false true [] x ∈ L)
    (hLb : ∀ j, ∀ x ∈ L, monoX191 prm true false [j] x ∈ L) (r : (R_190 prm)) {w : WP191 prm}
    (hw : w ∈ KT191 L) : r • w ∈ KT191 L := by
  let T : Subring (R_190 prm) :=
    { carrier := {r | ∀ w ∈ KT191 L, r • w ∈ KT191 L}
      mul_mem' := fun {x y} hx hy w hw => by rw [mul_smul]; exact hx _ (hy w hw)
      one_mem' := fun w hw => by rw [one_smul]; exact hw
      add_mem' := fun {x y} hx hy w hw => by
        have : (x + y) • w = x • w + y • w := by
          funext k; simp only [smul_WP191_apply, Pi.add_apply, map_add, LinearMap.add_apply]
        rw [this]; exact KT191_add (hx w hw) (hy w hw)
      zero_mem' := fun w _ => by
        have : (0 : (R_190 prm)) • w = 0 := by
          funext k; simp only [smul_WP191_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply]
        rw [this]; exact KT191_zero L
      neg_mem' := fun {x} hx w hw => by
        have : (-x) • w = -(x • w) := by
          funext k; simp only [smul_WP191_apply, Pi.neg_apply, map_neg, LinearMap.neg_apply]
        rw [this]; exact KT191_neg (hx w hw) }
  have hT : Subring.closure (Set.range (ιR_190 prm) ∪ {a_R190 prm, b_R190 prm}) ≤ T := by
    rw [Subring.closure_le]
    rintro x (⟨e, rfl⟩ | hx)
    · exact fun w hw => KT191_smul_ιR hw e
    · rcases hx with rfl | hx
      · exact fun w hw => KT191_smul_a hLa hw
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact fun w hw => KT191_smul_b hLb hw
  rw [R_190_gen] at hT
  exact hT (Subring.mem_top r) w hw

/-! ### Arithmetic of the `R_190`-action on pairs -/

theorem add_smul_WP191 (x y : (R_190 prm)) (w : WP191 prm) : (x + y) • w = x • w + y • w := by
  funext k; simp only [smul_WP191_apply, Pi.add_apply, map_add, LinearMap.add_apply]

theorem mul_smul_WP191 (x y : (R_190 prm)) (w : WP191 prm) : (x * y) • w = x • (y • w) := by
  funext k; simp only [smul_WP191_apply, map_mul, mul_apply_eq_comp]

theorem smul_add_WP191 (x : (R_190 prm)) (w w' : WP191 prm) : x • (w + w') = x • w + x • w' := by
  funext k; simp only [smul_WP191_apply, Pi.add_apply, map_add]

theorem smul_sub_WP191 (x : (R_190 prm)) (w w' : WP191 prm) : x • (w - w') = x • w - x • w' := by
  funext k; simp only [smul_WP191_apply, Pi.sub_apply, map_sub]

theorem sub_smul_WP191 (x y : (R_190 prm)) (w : WP191 prm) : (x - y) • w = x • w - y • w := by
  funext k; simp only [smul_WP191_apply, Pi.sub_apply, map_sub, LinearMap.sub_apply]

theorem zero_smul_WP191 (w : WP191 prm) : (0 : (R_190 prm)) • w = 0 := by
  funext k; simp only [smul_WP191_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply]

theorem one_smul_WP191 (w : WP191 prm) : (1 : (R_190 prm)) • w = w := by
  funext k; simp only [smul_WP191_apply, map_one, one_apply_eq_self]

theorem neg_smul_WP191 (x : (R_190 prm)) (w : WP191 prm) : (-x) • w = -(x • w) := by
  funext k; simp only [smul_WP191_apply, Pi.neg_apply, map_neg, LinearMap.neg_apply]

theorem rat_smul_WP191 (q : ℚ) (w : WP191 prm) :
    ιR_190 prm (algebraMap ℚ (RatFunc ℚ) q) • w = q • w := by
  funext k
  rw [smul_WP191_apply, rhoR_190_ιR, scalOp190_apply, Pi.smul_apply]
  ext ω
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def]

/-! ### Realizing the monomial operators by ring elements -/

theorem incX191_none (x : X191 prm) (k : Fin 2) : incX191 x k none = 0 ↔ x k none = 0 := by
  simp [incX191]

theorem incX191_monoX_a {x : X191 prm} (hx : ∀ k, x k none = 0) :
    incX191 (monoX191 prm false true [] x) = a_R190 prm • incX191 x := by
  funext k
  change inc191 (monoY191 prm false true [] (x k)) = rhoR_190 prm (a_R190 prm) (inc191 (x k))
  rw [rhoR_190_a, alphaOp191 (by simp [hx k]), cq191_inc]
  simp

theorem cq191_xinv_inc (j : ℕ) (σ : SIdx190 prm) (y : Y191 prm) :
    cq191 σ (((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) • inc191 y) =
      if σ = xinv_S190 prm j then y else 0 := by
  rw [cq191_smul_inc]
  rw [show (RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ)) = ((xinv_S190 prm j : SIdx190 prm) : RatFunc ℚ) from rfl]
  by_cases h : σ = xinv_S190 prm j
  · subst h; rw [muS_190_basis_self, one_smul]; simp
  · rw [muS_190_basis_ne (Ne.symm h), zero_smul]; simp [h]

theorem incX191_monoX_b {j : ℕ} (hj : 0 < j) {x : X191 prm} (hx : ∀ k, x k none = 0) :
    incX191 (monoX191 prm true false [j] x) =
      (b_R190 prm * ιR_190 prm ((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ)))) • incX191 x := by
  funext k
  rw [mul_smul_WP191, smul_WP191_apply, rhoR_190_b, smul_WP191_apply, rhoR_190_ιR,
    scalOp190_apply]
  change inc191 (monoY191 prm true false [j] (x k)) = betaOp190 prm (_ • inc191 (x k))
  set w := ((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) • inc191 (x k)
  have hw : w none = 0 := by simp [w, hx k]
  rw [betaOp191 hw (Finset.subset_union_left (s₂ := {xinv_S190 prm j}))]
  simp only [w, cq191_xinv_inc]
  rw [Finset.sum_eq_single (xinv_S190 prm j)]
  · have : jOf191 (xinv_S190 prm j) = j := by simp [jOf191, blockIdx190_xinv prm hj]
    simp only [↓reduceIte, this]
  · intro τ _ hτ; simp [hτ]
  · intro h; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h

theorem monoX191_none (i o : Bool) (V : List ℕ) (x : X191 prm) (k : Fin 2) :
    monoX191 prm i o V x k none = 0 := monoY191_none i o V (x k)

/-- Each `true`-input monomial operator with one block is a ring element. -/
theorem exists_smul_incX_single191 (o : Bool) (j : ℕ) {x : X191 prm} (hx : ∀ k, x k none = 0) :
    ∃ r : (R_190 prm), incX191 (monoX191 prm true o [j] x) = r • incX191 x := by
  have hb : ∃ r : (R_190 prm), incX191 (monoX191 prm true false [j] x) = r • incX191 x := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨0, ?_⟩
      rw [zero_smul_WP191]
      funext k
      have : monoX191 prm true false [0] x k = 0 := by
        ext ω
        simp only [monoX191, liftX191_apply, monoY191, Finsupp.linearCombination_apply,
          Finsupp.sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun ω' _ => ?_
        rw [Finsupp.smul_apply, monoW191_true_false_zero]; simp
      simp [incX191, this, inc191_zero]
    · exact ⟨_, incX191_monoX_b hj hx⟩
  cases o
  · exact hb
  · obtain ⟨r, hr⟩ := hb
    refine ⟨a_R190 prm * r, ?_⟩
    have hcomp : monoX191 prm true true [j] x = monoX191 prm false true [] (monoX191 prm true false [j] x) := by
      rw [monoX191_apply_comp]; simp
    rw [hcomp, incX191_monoX_a (monoX191_none _ _ _ _), hr, mul_smul_WP191]

/-- **Valid monomial operators are ring elements.** -/
theorem exists_smul_incX191 (prm : R_190.Param) : ∀ (V : List ℕ) (i o : Bool), Valid191 i o V →
    ∀ {x : X191 prm}, (∀ k, x k none = 0) →
      ∃ r : (R_190 prm), incX191 (monoX191 prm i o V x) = r • incX191 x
  | [], i, o, hv, x, hx => by
      rcases hv with h | ⟨rfl, rfl⟩
      · exact absurd rfl h
      · exact ⟨a_R190 prm, incX191_monoX_a hx⟩
  | j :: V', i, o, _, x, hx => by
      by_cases hV' : V' = []
      · subst hV'
        cases i
        · have hcomp : monoX191 prm false o [j] x = monoX191 prm true o [j] (monoX191 prm false true [] x) := by
            rw [monoX191_apply_comp]; simp
          obtain ⟨r, hr⟩ := exists_smul_incX_single191 o j (monoX191_none false true [] x)
          refine ⟨r * a_R190 prm, ?_⟩
          rw [hcomp, hr, incX191_monoX_a hx, mul_smul_WP191]
        · exact exists_smul_incX_single191 o j hx
      · have hcomp : monoX191 prm i o (j :: V') x = monoX191 prm true o [j] (monoX191 prm i true V' x) := by
          rw [monoX191_apply_comp]; simp
        obtain ⟨r₁, hr₁⟩ := exists_smul_incX191 prm V' i true (Or.inl hV') hx
        obtain ⟨r₂, hr₂⟩ := exists_smul_incX_single191 o j (monoX191_none i true V' x)
        refine ⟨r₂ * r₁, ?_⟩
        rw [hcomp, hr₂, hr₁, mul_smul_WP191]

/-! ### The cyclic submodule `R_190 · v` -/

section Main

variable (v : WP191 prm)

/-- `R_190 · v`. -/
def Sv191 : Set (WP191 prm) := {w | ∃ r : (R_190 prm), w = r • v}

theorem Sv191_add {w w' : WP191 prm} (hw : w ∈ Sv191 v) (hw' : w' ∈ Sv191 v) : w + w' ∈ Sv191 v := by
  obtain ⟨r, rfl⟩ := hw; obtain ⟨r', rfl⟩ := hw'
  exact ⟨r + r', (add_smul_WP191 _ _ _).symm⟩

theorem Sv191_smul (r : (R_190 prm)) {w : WP191 prm} (hw : w ∈ Sv191 v) : r • w ∈ Sv191 v := by
  obtain ⟨r', rfl⟩ := hw
  exact ⟨r * r', (mul_smul_WP191 _ _ _).symm⟩

theorem Sv191_zero : (0 : WP191 prm) ∈ Sv191 v := ⟨0, (zero_smul_WP191 v).symm⟩

theorem Sv191_qsmul (q : ℚ) {w : WP191 prm} (hw : w ∈ Sv191 v) : q • w ∈ Sv191 v := by
  rw [← rat_smul_WP191]; exact Sv191_smul v _ hw

/-- The words of `v`, with both `a`-flags. -/
def flagI191 (prm : R_190.Param) (b : Bool) : Idx190 prm → Idx190 prm
  | none => none
  | some (_, l, d, s) => some (b, l, d, s)

theorem flagI191_flagI191 (b b' : Bool) (ω : Idx190 prm) :
    flagI191 prm b (flagI191 prm b' ω) = flagI191 prm b ω := by
  rcases ω with _ | ⟨_, _, _, _⟩ <;> rfl

noncomputable def suppP191 : Finset (Idx190 prm) := (v 0).support ∪ (v 1).support

noncomputable def flagSet191 : Finset (Idx190 prm) :=
  (suppP191 v).image (flagI191 prm true) ∪ (suppP191 v).image (flagI191 prm false)

noncomputable def XiV191 : Submodule ℚ (X191 prm) :=
  subX191 (Finsupp.supported ℚ ℚ ↑(flagSet191 v))

noncomputable def N0V191 : ℕ := ∑ ω ∈ suppP191 v, (lettersI191 prm ω).sum

/-- The relators `(a e v)₁` and `(b e v)₁`. -/
def G0V191 : Set (X191 prm) :=
  {x | ∃ e, x = cqX191 (one_S190 prm) (a_R190 prm • (ιR_190 prm e • v))} ∪
    {x | ∃ e, x = cqX191 (one_S190 prm) (b_R190 prm • (ιR_190 prm e • v))}

theorem XiV191_small : XiV191 v ≤ subX191 (YS191 prm (N0V191 v)) := by
  refine subX191_mono fun y hy => ?_
  rw [YS191, Finsupp.mem_supported]
  rw [Finsupp.mem_supported] at hy
  intro ω hω
  have h := hy hω
  rw [Finset.mem_coe, flagSet191, Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
  obtain ⟨ω', hω', hfl⟩ : ∃ ω' ∈ suppP191 v, lettersI191 prm ω = lettersI191 prm ω' := by
    rcases h with ⟨ω', h1, rfl⟩ | ⟨ω', h1, rfl⟩ <;>
    · refine ⟨ω', h1, ?_⟩
      rcases ω' with _ | ⟨ε, l, d, s⟩ <;> rfl
  intro j hj
  rw [hfl] at hj
  exact le_trans (List.le_sum_of_mem hj)
    (Finset.single_le_sum (f := fun ω => (lettersI191 prm ω).sum) (fun _ _ => Nat.zero_le _) hω')

theorem XiV191_le_span : XiV191 v ≤ Submodule.span ℚ
    ((fun p : Fin 2 × (Idx190 prm) => (Pi.single p.1 (Finsupp.single p.2 1) : X191 prm)) ''
      (Set.univ ×ˢ ↑(flagSet191 v))) := by
  intro x hx
  have hx' := (mem_subX191 prm).mp hx
  have hsum : x = ∑ k : Fin 2, ∑ ω ∈ flagSet191 v,
      x k ω • (Pi.single k (Finsupp.single ω 1) : X191 prm) := by
    funext k'
    rw [Finset.sum_apply]
    ext ω'
    rw [Finsupp.finsetSum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Finsupp.coe_finsetSum, Finsupp.smul_apply]
    rw [Finset.sum_eq_single k']
    · simp only [Pi.single_eq_same, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      by_cases h : ω' ∈ flagSet191 v
      · rw [Finset.sum_eq_single ω']
        · simp
        · intro b _ hb; simp [hb]
        · intro h'; exact absurd h h'
      · have := (Finsupp.mem_supported ℚ (x k')).mp (hx' k')
        have h0 : x k' ω' = 0 := by
          by_contra hne
          exact h (this (Finsupp.mem_support_iff.mpr hne))
        rw [h0]
        refine (Finset.sum_eq_zero fun b hb => ?_).symm
        have : b ≠ ω' := fun hbω => h (hbω ▸ hb)
        simp [this]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun ω hω => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨(k, ω), ⟨Set.mem_univ _, hω⟩, rfl⟩

instance : FiniteDimensional ℚ (XiV191 v) := by
  have : FiniteDimensional ℚ (Submodule.span ℚ
      ((fun p : Fin 2 × (Idx190 prm) => (Pi.single p.1 (Finsupp.single p.2 1) : X191 prm)) ''
        (Set.univ ×ˢ ↑(flagSet191 v)))) :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_univ.prod (Finset.finite_toSet _)).image _)
  exact Submodule.finiteDimensional_of_le (XiV191_le_span v)

theorem supported_flag_self {ω : Idx190 prm} (hω : ω ∈ suppP191 v) : ω ∈ flagSet191 v := by
  rcases ω with _ | ⟨ε, l, d, s⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨none, hω, rfl⟩)
  · cases ε
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hω, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hω, rfl⟩)

theorem mem_supp_of_smul {e : RatFunc ℚ} {σ : SIdx190 prm} (k : Fin 2) {ω : Idx190 prm}
    (hω : ω ∈ (cq191 σ ((ιR_190 prm e • v) k)).support) : ω ∈ suppP191 v := by
  rw [Finsupp.mem_support_iff, cq191_apply, smul_WP191_apply, rhoR_190_ιR, scalOp190_apply,
    Finsupp.smul_apply] at hω
  have : v k ω ≠ 0 := by intro h; rw [h, smul_zero, map_zero] at hω; exact hω rfl
  fin_cases k
  · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr this)
  · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr this)

theorem cqX_smul_mem_XiV (e : RatFunc ℚ) (σ : SIdx190 prm) :
    cqX191 σ (ιR_190 prm e • v) ∈ XiV191 v := by
  refine (mem_subX191 prm).mpr fun k => ?_
  rw [Finsupp.mem_supported]
  intro ω hω
  exact supported_flag_self v (mem_supp_of_smul v k hω)

variable {v}

theorem none_smul (hv : ∀ k, v k none = 0) (e : RatFunc ℚ) (k : Fin 2) :
    (ιR_190 prm e • v) k none = 0 := by
  rw [smul_WP191_apply, rhoR_190_ιR, scalOp190_apply, Finsupp.smul_apply, hv k, smul_zero]

theorem cqX_a_eq (hv : ∀ k, v k none = 0) (e : RatFunc ℚ) :
    cqX191 (one_S190 prm) (a_R190 prm • (ιR_190 prm e • v)) =
      monoX191 prm false true [] (cqX191 (one_S190 prm) (ιR_190 prm e • v)) := by
  funext k
  rw [cqX191_apply, smul_WP191_apply, rhoR_190_a, alphaOp191 (none_smul hv e k), cq191_inc]
  simp only [↓reduceIte]
  rfl

theorem cqX_b_eq (hv : ∀ k, v k none = 0) (e : RatFunc ℚ) :
    cqX191 (one_S190 prm) (b_R190 prm • (ιR_190 prm e • v)) =
      ∑ τ ∈ sSuppP191 (ιR_190 prm e • v), monoX191 prm true false [jOf191 τ] (cqX191 τ (ιR_190 prm e • v)) := by
  funext k
  rw [cqX191_apply, smul_WP191_apply, rhoR_190_b,
    betaOp191 (none_smul hv e k) (sSupp191_le_P _ k), cq191_inc]
  simp only [↓reduceIte]
  rw [Finset.sum_apply]
  rfl

theorem monoY191_flag_supported {S : Finset (Idx190 prm)} {i o : Bool} {y : Y191 prm}
    (hy : y ∈ Finsupp.supported ℚ ℚ (↑S : Set (Idx190 prm))) :
    monoY191 prm i o [] y ∈ Finsupp.supported ℚ ℚ (↑(S.image (flagI191 prm o)) : Set (Idx190 prm)) := by
  rw [Finsupp.mem_supported] at hy
  rw [monoY191, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun ω hω => Submodule.smul_mem _ _ ?_
  rcases ω with _ | ⟨ε, l, d, s⟩
  · simp [monoW191]
  · simp only [monoW191, appGL191_nil, Option.elim_some]
    split_ifs
    · exact Finsupp.single_mem_supported ℚ _ (Finset.mem_image.mpr ⟨_, hy hω, rfl⟩)
    · exact Submodule.zero_mem _

theorem G0V191_sub (hv : ∀ k, v k none = 0) :
    G0V191 v ⊆ (XiV191 v : Set (X191 prm)) ∪ (BX191 (XiV191 v) : Set (X191 prm)) := by
  rintro x (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · left
    rw [SetLike.mem_coe, cqX_a_eq hv]
    refine (mem_subX191 prm).mpr fun k => ?_
    have h1 := (mem_subX191 prm).mp (cqX_smul_mem_XiV v e (one_S190 prm)) k
    have h2 := monoY191_flag_supported (i := false) (o := true) h1
    refine Finsupp.supported_mono ?_ h2
    intro ω hω
    rw [Finset.coe_image] at hω
    obtain ⟨ω', hω', rfl⟩ := hω
    rw [Finset.mem_coe] at hω' ⊢
    simp only [flagSet191, Finset.mem_union, Finset.mem_image] at hω'
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
    rcases hω' with ⟨ω'', h'', rfl⟩ | ⟨ω'', h'', rfl⟩
    · exact ⟨ω'', h'', (flagI191_flagI191 _ _ _).symm⟩
    · exact ⟨ω'', h'', (flagI191_flagI191 _ _ _).symm⟩
  · right
    rw [SetLike.mem_coe, cqX_b_eq hv]
    exact Submodule.sum_mem _ fun τ _ =>
      Submodule.subset_span ⟨_, _, cqX_smul_mem_XiV v e τ, rfl⟩

/-! ### `R_190 · v = ℚ(X) v + ℚ(X) ⊗ L` -/

/-- The degree filtration on pairs of normal forms. -/
def DW191 (prm : R_190.Param) (n : ℕ) : Set (WP191 prm) := {d | ∀ k, d k ∈ DegSub190 prm n}

theorem DW191_anti {m n : ℕ} (h : m ≤ n) {d : WP191 prm} (hd : d ∈ DW191 prm n) : d ∈ DW191 prm m :=
  fun k => DegSub190_anti prm h (hd k)

theorem DW191_sub {n : ℕ} {d d' : WP191 prm} (hd : d ∈ DW191 prm n) (hd' : d' ∈ DW191 prm n) :
    d - d' ∈ DW191 prm n := fun k => (DegSub190 prm n).sub_mem (hd k) (hd' k)

theorem DW191_smul_ιR {n : ℕ} (e : RatFunc ℚ) {d : WP191 prm} (hd : d ∈ DW191 prm n) :
    ιR_190 prm e • d ∈ DW191 prm n := by
  intro k
  rw [smul_WP191_apply, rhoR_190_ιR]
  exact scalOp190_mem_DegSub190 e (hd k)

theorem cq191_mem_YL (σ : SIdx190 prm) {s : ℕ} {w : W190 prm} (hw : w ∈ DegSub190 prm (2 * s + 2)) :
    cq191 σ w ∈ YL191 prm s := by
  rw [YL191, Finsupp.mem_supported]
  intro ω hω
  have hω' : ω ∈ w.support := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hω
    rw [Finsupp.mem_support_iff]
    intro h; rw [cq191_apply, h, map_zero] at hω; exact hω rfl
  have hd := (mem_DegSub190 prm).mp hw ω hω'
  rcases ω with _ | ⟨ε, l, d, t⟩
  · simp [deg190] at hd
  · simp only [Set.mem_ofPred_eq, lenI191, lettersI191]
    simp only [deg190] at hd
    cases ε <;> cases d <;> simp at hd <;> omega

theorem KT191_none_of_DW {n : ℕ} (hn : 1 ≤ n) {d : WP191 prm} (hd : d ∈ DW191 prm n) (k : Fin 2) :
    d k none = 0 := by
  by_contra hne
  have := (mem_DegSub190 prm).mp (hd k) none (Finsupp.mem_support_iff.mpr hne)
  simp [deg190] at this; omega

variable (v)

/-- `L = LQ191 G₀`. -/
noncomputable abbrev LV191 : Submodule ℚ (X191 prm) := LQ191 (G0V191 v)

theorem LV191_a : ∀ x ∈ LV191 v, monoX191 prm false true [] x ∈ LV191 v :=
  fun _ hx => monoX191_mem_LQ (Or.inr ⟨rfl, rfl⟩) hx

theorem LV191_b : ∀ j, ∀ x ∈ LV191 v, monoX191 prm true false [j] x ∈ LV191 v :=
  fun _ _ hx => monoX191_mem_LQ (Or.inl (by simp)) hx

variable {v}

/-- **`ℚ(X) ⊗ L` is closed** (the Closure Theorem). -/
theorem KT191_closed (hv : ∀ k, v k none = 0) {w : WP191 prm}
    (hw : ∀ n, ∃ u ∈ KT191 (LV191 v), w - u ∈ DW191 prm n) : w ∈ KT191 (LV191 v) := by
  refine ⟨fun k => ?_, fun σ => ?_⟩
  · obtain ⟨u, hu, hd⟩ := hw 1
    have h1 := KT191_none_of_DW le_rfl hd k
    rw [Pi.sub_apply, Finsupp.sub_apply, hu.1 k, sub_zero] at h1
    exact h1
  · refine closure_LQ191 (XiV191_small v) (G0V191_sub hv) fun s => ?_
    obtain ⟨u, hu, hd⟩ := hw (2 * s + 2)
    have : cqX191 σ w = cqX191 σ u + cqX191 σ (w - u) := by rw [map_sub]; abel
    rw [this]
    refine Submodule.add_mem_sup (hu.2 σ) ((mem_subX191 prm).mpr fun k => ?_)
    exact cq191_mem_YL σ (hd k)

/-- The relators lie in `R_190 · v`. -/
theorem incX_G0_mem (hv : ∀ k, v k none = 0) {g : X191 prm} (hg : g ∈ G0V191 v) :
    incX191 g ∈ Sv191 v := by
  rcases hg with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · have : incX191 (cqX191 (one_S190 prm) (a_R190 prm • (ιR_190 prm e • v))) = a_R190 prm • (ιR_190 prm e • v) := by
      funext k
      change inc191 (cq191 (one_S190 prm) ((a_R190 prm • (ιR_190 prm e • v)) k)) = _
      rw [smul_WP191_apply, rhoR_190_a, alphaOp191 (none_smul hv e k), cq191_inc]
      simp only [↓reduceIte]
    rw [this]
    exact ⟨a_R190 prm * ιR_190 prm e, (mul_smul_WP191 _ _ _).symm⟩
  · have : incX191 (cqX191 (one_S190 prm) (b_R190 prm • (ιR_190 prm e • v))) = b_R190 prm • (ιR_190 prm e • v) := by
      funext k
      change inc191 (cq191 (one_S190 prm) ((b_R190 prm • (ιR_190 prm e • v)) k)) = _
      rw [smul_WP191_apply, rhoR_190_b, betaOp191 (none_smul hv e k) (sSupp191_le_P _ k),
        cq191_inc]
      simp only [↓reduceIte]
    rw [this]
    exact ⟨b_R190 prm * ιR_190 prm e, (mul_smul_WP191 _ _ _).symm⟩

theorem LQ191_none {G : Set (X191 prm)} (hG : ∀ g ∈ G, ∀ k, g k none = 0) {x : X191 prm}
    (hx : x ∈ LQ191 G) (k : Fin 2) : x k none = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      rcases hy with hy | ⟨i, o, V, g, -, -, rfl⟩
      · exact hG y hy k
      · exact monoX191_none i o V g k
  | zero => rfl
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]

theorem G0V191_none (hv : ∀ k, v k none = 0) : ∀ g ∈ G0V191 v, ∀ k, g k none = 0 := by
  rintro g (⟨e, rfl⟩ | ⟨e, rfl⟩) k
  · rw [cqX_a_eq hv]; exact monoX191_none _ _ _ _ k
  · rw [cqX_b_eq hv, Finset.sum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun τ _ => monoX191_none _ _ _ _ k

/-- `1 ⊗ L ⊆ R_190 · v`. -/
theorem incX_LV_mem (hv : ∀ k, v k none = 0) {ℓ : X191 prm} (hℓ : ℓ ∈ LV191 v) :
    incX191 ℓ ∈ Sv191 v := by
  induction hℓ using Submodule.span_induction with
  | mem y hy =>
      rcases hy with hy | ⟨i, o, V, g, hg, hval, rfl⟩
      · exact incX_G0_mem hv hy
      · obtain ⟨r, hr⟩ := exists_smul_incX191 prm V i o hval (G0V191_none hv g hg)
        rw [hr]
        exact Sv191_smul v r (incX_G0_mem hv hg)
  | zero =>
      have : incX191 (0 : X191 prm) = 0 := by funext k; exact inc191_zero prm
      rw [this]; exact Sv191_zero v
  | add y z _ _ hy hz =>
      have : incX191 (y + z) = incX191 y + incX191 z := by funext k; exact inc191_add _ _
      rw [this]; exact Sv191_add v hy hz
  | smul a y _ hy =>
      have : incX191 (a • y) = a • incX191 y := by funext k; exact inc191_smul _ _
      rw [this]; exact Sv191_qsmul v a hy

/-- `ℚ(X) ⊗ L ⊆ R_190 · v`. -/
theorem KT191_sub_Sv (hv : ∀ k, v k none = 0) {w : WP191 prm} (hw : w ∈ KT191 (LV191 v)) :
    w ∈ Sv191 v := by
  rw [← expandP191 w]
  refine Finset.sum_induction _ (· ∈ Sv191 v) (fun _ _ h1 h2 => Sv191_add v h1 h2)
    (Sv191_zero v) fun σ _ => Sv191_smul v _ (incX_LV_mem hv (hw.2 σ))

theorem a_smul_v_mem_KT (hv : ∀ k, v k none = 0) (e : RatFunc ℚ) :
    a_R190 prm • (ιR_190 prm e • v) ∈ KT191 (LV191 v) := by
  have hrep : ∀ k, (a_R190 prm • (ιR_190 prm e • v)) k =
      inc191 (cqX191 (one_S190 prm) (a_R190 prm • (ιR_190 prm e • v)) k) := by
    intro k
    rw [cqX191_apply, smul_WP191_apply, rhoR_190_a, alphaOp191 (none_smul hv e k), cq191_inc]
    simp only [↓reduceIte]
  refine ⟨fun k => by
    rw [hrep, inc191_apply, G0V191_none hv _ (Or.inl ⟨e, rfl⟩) k, map_zero], fun σ => ?_⟩
  have : cqX191 σ (a_R190 prm • (ιR_190 prm e • v)) =
      if σ = one_S190 prm then cqX191 (one_S190 prm) (a_R190 prm • (ιR_190 prm e • v)) else 0 := by
    funext k
    rw [cqX191_apply, hrep, cq191_inc]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · exact subset_LQ191 _ (Or.inl ⟨e, rfl⟩)
  · exact Submodule.zero_mem _

theorem b_smul_v_mem_KT (hv : ∀ k, v k none = 0) (e : RatFunc ℚ) :
    b_R190 prm • (ιR_190 prm e • v) ∈ KT191 (LV191 v) := by
  have hrep : ∀ k, (b_R190 prm • (ιR_190 prm e • v)) k =
      inc191 (cqX191 (one_S190 prm) (b_R190 prm • (ιR_190 prm e • v)) k) := by
    intro k
    rw [cqX191_apply, smul_WP191_apply, rhoR_190_b,
      betaOp191 (none_smul hv e k) (sSupp191_le_P _ k), cq191_inc]
    simp only [↓reduceIte]
  refine ⟨fun k => by
    rw [hrep, inc191_apply, G0V191_none hv _ (Or.inr ⟨e, rfl⟩) k, map_zero], fun σ => ?_⟩
  have : cqX191 σ (b_R190 prm • (ιR_190 prm e • v)) =
      if σ = one_S190 prm then cqX191 (one_S190 prm) (b_R190 prm • (ιR_190 prm e • v)) else 0 := by
    funext k
    rw [cqX191_apply, hrep, cq191_inc]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · exact subset_LQ191 _ (Or.inr ⟨e, rfl⟩)
  · exact Submodule.zero_mem _

/-- `R_190 · v ⊆ ℚ(X) v + ℚ(X) ⊗ L`. -/
theorem Sv_sub_KT191 (hv : ∀ k, v k none = 0) (r : (R_190 prm)) :
    ∃ e : RatFunc ℚ, r • v - ιR_190 prm e • v ∈ KT191 (LV191 v) := by
  set KT := KT191 (LV191 v)
  have hKT : ∀ (r : (R_190 prm)) {w : WP191 prm}, w ∈ KT → r • w ∈ KT :=
    fun r _ hw => KT191_smul (LV191_a v) (LV191_b v) r hw
  let T : Subring (R_190 prm) :=
    { carrier := {r | ∀ w : WP191 prm, (∃ e, w - ιR_190 prm e • v ∈ KT) → ∃ e, r • w - ιR_190 prm e • v ∈ KT}
      mul_mem' := fun {x y} hx hy w hw => by
        obtain ⟨e, he⟩ := hx _ (hy w hw)
        exact ⟨e, by rw [mul_smul_WP191]; exact he⟩
      one_mem' := fun w hw => by rw [one_smul_WP191]; exact hw
      add_mem' := fun {x y} hx hy w hw => by
        obtain ⟨e₁, h₁⟩ := hx w hw
        obtain ⟨e₂, h₂⟩ := hy w hw
        refine ⟨e₁ + e₂, ?_⟩
        have : (x + y) • w - ιR_190 prm (e₁ + e₂) • v =
            (x • w - ιR_190 prm e₁ • v) + (y • w - ιR_190 prm e₂ • v) := by
          rw [add_smul_WP191, map_add, add_smul_WP191]; abel
        rw [this]; exact KT191_add h₁ h₂
      zero_mem' := fun w _ => ⟨0, by
        rw [zero_smul_WP191, map_zero, zero_smul_WP191, sub_zero]; exact KT191_zero _⟩
      neg_mem' := fun {x} hx w hw => by
        obtain ⟨e, he⟩ := hx w hw
        refine ⟨-e, ?_⟩
        have : (-x) • w - ιR_190 prm (-e) • v = -(x • w - ιR_190 prm e • v) := by
          rw [neg_smul_WP191, map_neg, neg_smul_WP191]; abel
        rw [this]; exact KT191_neg he }
  have hT : Subring.closure (Set.range (ιR_190 prm) ∪ {a_R190 prm, b_R190 prm}) ≤ T := by
    rw [Subring.closure_le]
    rintro x (⟨e', rfl⟩ | hx)
    · rintro w ⟨e, he⟩
      refine ⟨e' * e, ?_⟩
      have : ιR_190 prm e' • w - ιR_190 prm (e' * e) • v = ιR_190 prm e' • (w - ιR_190 prm e • v) := by
        rw [smul_sub_WP191, map_mul, mul_smul_WP191]
      rw [this]; exact hKT _ he
    · rcases hx with rfl | hx
      · rintro w ⟨e, he⟩
        refine ⟨0, ?_⟩
        have : a_R190 prm • w - ιR_190 prm 0 • v =
            a_R190 prm • (w - ιR_190 prm e • v) + a_R190 prm • (ιR_190 prm e • v) := by
          rw [map_zero, zero_smul_WP191, sub_zero, smul_sub_WP191]; abel
        rw [this]; exact KT191_add (hKT _ he) (a_smul_v_mem_KT hv e)
      · rw [Set.mem_singleton_iff] at hx; subst hx
        rintro w ⟨e, he⟩
        refine ⟨0, ?_⟩
        have : b_R190 prm • w - ιR_190 prm 0 • v =
            b_R190 prm • (w - ιR_190 prm e • v) + b_R190 prm • (ιR_190 prm e • v) := by
          rw [map_zero, zero_smul_WP191, sub_zero, smul_sub_WP191]; abel
        rw [this]; exact KT191_add (hKT _ he) (b_smul_v_mem_KT hv e)
  rw [R_190_gen] at hT
  exact hT (Subring.mem_top r) v ⟨1, by rw [map_one, one_smul_WP191, sub_self]; exact KT191_zero _⟩

theorem inv_trick191 {c : RatFunc ℚ} (hc : c ≠ 0) (v Y : WP191 prm) :
    v - ιR_190 prm c⁻¹ • Y = ιR_190 prm c⁻¹ • (ιR_190 prm c • v - Y) := by
  rw [smul_sub_WP191, ← mul_smul_WP191, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul_WP191]

/-- **Cyclic submodules of `J²`-pairs are closed** (`ℚ(X)`-line lemma + Closure Theorem). -/
theorem closedW191 (hv : ∀ k, v k none = 0) {h : WP191 prm}
    (hh : ∀ n, ∃ r : (R_190 prm), h - r • v ∈ DW191 prm n) : ∃ r : (R_190 prm), h = r • v := by
  set KT := KT191 (LV191 v)
  have hKT : ∀ (r : (R_190 prm)) {w : WP191 prm}, w ∈ KT → r • w ∈ KT :=
    fun r _ hw => KT191_smul (LV191_a v) (LV191_b v) r hw
  by_cases hA : ∀ n, ∃ u ∈ KT, v - u ∈ DW191 prm n
  · -- `v ∈ ℚ(X) ⊗ L`, so `R_190 · v ⊆ ℚ(X) ⊗ L`
    have hvKT := KT191_closed hv hA
    have hhKT : h ∈ KT := KT191_closed hv fun n => by
      obtain ⟨r, hr⟩ := hh n
      exact ⟨r • v, hKT r hvKT, hr⟩
    exact KT191_sub_Sv hv hhKT
  · push Not at hA
    obtain ⟨n₁, hn₁⟩ := hA
    choose r hr using hh
    choose e he using fun n => Sv_sub_KT191 hv (r n)
    -- the `ℚ(X)`-coefficient stabilizes
    have hconst : ∀ n, n₁ ≤ n → e n = e n₁ := by
      intro n hn
      by_contra hne
      have hδ : e n - e n₁ ≠ 0 := sub_ne_zero.mpr hne
      apply hn₁ (ιR_190 prm (e n - e n₁)⁻¹ • ((r n₁ • v - ιR_190 prm (e n₁) • v) -
        (r n • v - ιR_190 prm (e n) • v))) (hKT _ (KT191_sub (he n₁) (he n)))
      have hd : ιR_190 prm (e n - e n₁) • v - ((r n₁ • v - ιR_190 prm (e n₁) • v) -
          (r n • v - ιR_190 prm (e n) • v)) = (h - r n₁ • v) - (h - r n • v) := by
        rw [map_sub, sub_smul_WP191]; abel
      rw [inv_trick191 hδ, hd]
      exact DW191_smul_ιR _ (DW191_sub (hr n₁) (DW191_anti hn (hr n)))
    have hhe : h - ιR_190 prm (e n₁) • v ∈ KT := KT191_closed hv fun n => by
      refine ⟨r (max n n₁) • v - ιR_190 prm (e n₁) • v, ?_, ?_⟩
      · rw [← hconst _ (le_max_right _ _)]; exact he _
      · have : h - ιR_190 prm (e n₁) • v - (r (max n n₁) • v - ιR_190 prm (e n₁) • v)
            = h - r (max n n₁) • v := by abel
        rw [this]; exact DW191_anti (le_max_left _ _) (hr _)
    obtain ⟨r', hr'⟩ := KT191_sub_Sv hv hhe
    refine ⟨r' + ιR_190 prm (e n₁), ?_⟩
    rw [add_smul_WP191, ← hr']; abel

end Main

/-- **The Closure Lemma holds**: `R_190 g` is closed in `R_190²` for `g ∈ J²`. -/
theorem closure191 (prm : R_190.Param) : Closure191 prm := by
  intro g hg h hcl
  set v : WP191 prm := fun k => evL_190 prm (g k)
  have hv : ∀ k, v k none = 0 := fun k => by simp [v, evL_190_none, hg k]
  obtain ⟨r, hr⟩ := closedW191 hv (h := fun k => evL_190 prm (h k)) fun n => by
    obtain ⟨s, hs⟩ := hcl n
    refine ⟨s, fun k => ?_⟩
    have := (mem_FD191 prm).mp hs k
    rw [mem_F190] at this
    rw [show ((fun k => evL_190 prm (h k)) - s • v) k = evL_190 prm ((h - s • g) k) by
      rw [Pi.sub_apply, smul_WP191_apply, Pi.sub_apply, map_sub, Pi.smul_apply, smul_eq_mul,
        evL_mul_190]]
    exact this
  refine ⟨r, funext fun k => evL_190_injective prm ?_⟩
  have := congrFun hr k
  rw [smul_WP191_apply] at this
  rw [this, Pi.smul_apply, smul_eq_mul, evL_mul_190]

end DartLean
