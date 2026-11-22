module

public import DartLean.Slop.Socle.LoewySeries
public import DartLean.Slop.Regular.OreIBN
public import Mathlib.LinearAlgebra.InvariantBasisNumber

@[expose] public section

universe u

namespace DartLean

/-! # Simple left socle versus the right socle (T_100678/T_100679)

Let `L = soc(_R R)` be a minimal left ideal.  It is two-sided (`isTwoSided_socle`), so right
multiplication by `r` is an endomorphism of the simple module `L`; it is therefore `0` or
injective (`SimpleSocle.mul_eq_zero_of_mem`), and when injective it is onto
(`SimpleSocle.exists_mul_eq`).  For `0 ≠ ℓ ∈ L`:

* if every `ℓ r ≠ 0` has `ℓ ∈ ℓ r R`, then `ℓ R` is a minimal right ideal
  (`socle_op_ne_bot_of_cyclic`, which needs no socle hypothesis);
* so if the right socle is `0` there is `r` with `ℓ r ≠ 0` and `ℓ ∉ ℓ r R`, and then the
  preimages `ℓ_{j+1} r = ℓ_j` give a strictly ascending chain of principal right ideals
  `ℓ_j R` (`exists_strictMono_principal_op`).
-/

namespace SimpleSocle

variable {R : Type u} [Ring R]

/-- **A cyclic right ideal all of whose nonzero elements regenerate it is minimal**, so the right
socle is nonzero. -/
theorem socle_op_ne_bot_of_cyclic {x : R} (hx : x ≠ 0)
    (h : ∀ r : R, x * r ≠ 0 → ∃ s : R, x * r * s = x) : Ring.socle Rᵐᵒᵖ ≠ ⊥ := by
  set I : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op x} with hI
  have hatom : IsAtom I := by
    refine ⟨fun h0 => hx ?_, fun J hJ => ?_⟩
    · have : MulOpposite.op x ∈ I := Ideal.mem_span_singleton_self _
      rw [h0, Ideal.mem_bot] at this
      exact MulOpposite.op_injective (by simpa using this)
    by_contra hJ0
    obtain ⟨z, hzJ, hz0⟩ := (Submodule.ne_bot_iff J).mp hJ0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hJ.le hzJ)
    have hxr : x * c.unop ≠ 0 := by
      intro h0
      apply hz0
      rw [← hc]
      exact MulOpposite.unop_injective (by simpa using h0)
    obtain ⟨s, hs⟩ := h _ hxr
    have hxJ : MulOpposite.op x ∈ J := by
      have : MulOpposite.op s * z ∈ J := J.smul_mem _ hzJ
      convert this using 1
      calc MulOpposite.op x = MulOpposite.op (x * c.unop * s) := by rw [hs]
        _ = MulOpposite.op s * z := by rw [← hc]; rfl
    exact hJ.ne (le_antisymm hJ.le ((Ideal.span_singleton_le_iff_mem _).mpr hxJ))
  intro h0
  have : I ≤ Ring.socle Rᵐᵒᵖ := by
    rw [socle_eq_sSup_atoms]; exact le_sSup hatom
  rw [h0, le_bot_iff] at this
  exact hatom.1 this

variable (hL : IsAtom (Ring.socle R))
include hL

/-- **Right multiplication on a minimal two-sided socle is `0` or injective.** -/
theorem mul_eq_zero_of_mem {r ℓ₀ : R} (h₀ : ℓ₀ ∈ Ring.socle R) (h₀0 : ℓ₀ ≠ 0)
    (h₀r : ℓ₀ * r = 0) {ℓ : R} (hℓ : ℓ ∈ Ring.socle R) : ℓ * r = 0 := by
  let K : Ideal R := Ring.socle R ⊓ LinearMap.ker (LinearMap.toSpanSingleton R R r)
  have hK : K ≤ Ring.socle R := inf_le_left
  have hK0 : K ≠ ⊥ := by
    intro h0
    have : ℓ₀ ∈ K := ⟨h₀, by simpa [toSpanSingleton_apply_mul] using h₀r⟩
    rw [h0, Submodule.mem_bot] at this
    exact h₀0 this
  have hKL : K = Ring.socle R := (hL.le_iff_eq hK0).mp hK
  have : ℓ ∈ K := hKL ▸ hℓ
  simpa [toSpanSingleton_apply_mul] using this.2

/-- Injectivity in usable form. -/
theorem mul_ne_zero_of_mem {r ℓ : R} (hℓ : ℓ ∈ Ring.socle R) (hℓr : ℓ * r ≠ 0) {m : R}
    (hm : m ∈ Ring.socle R) (hm0 : m ≠ 0) : m * r ≠ 0 :=
  fun h => hℓr (mul_eq_zero_of_mem hL hm hm0 h hℓ)

/-- **An injective right multiplication on the minimal socle is onto.** -/
theorem exists_mul_eq {r ℓ : R} (hℓ : ℓ ∈ Ring.socle R) (hℓr : ℓ * r ≠ 0) {m : R}
    (hm : m ∈ Ring.socle R) : ∃ m' ∈ Ring.socle R, m' * r = m := by
  let K : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R r) (Ring.socle R)
  have hK : K ≤ Ring.socle R := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [toSpanSingleton_apply_mul] using Ideal.mul_mem_right r _ hy
  have hK0 : K ≠ ⊥ := by
    intro h0
    have : ℓ * r ∈ K := ⟨ℓ, hℓ, by simp⟩
    rw [h0, Submodule.mem_bot] at this
    exact hℓr this
  have hKL : K = Ring.socle R := (hL.le_iff_eq hK0).mp hK
  obtain ⟨m', hm', hmm⟩ := (hKL ▸ hm : m ∈ K)
  exact ⟨m', hm', by simpa [toSpanSingleton_apply_mul] using hmm⟩

/-- **Zero right socle under a minimal left socle gives a strictly ascending chain of principal
right ideals** (principal left ideals of `Rᵐᵒᵖ`). -/
theorem exists_strictMono_principal_op (hR : Ring.socle Rᵐᵒᵖ = ⊥) :
    ∃ f : ℕ → {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}, StrictMono f := by
  obtain ⟨ℓ, hℓL, hℓ0⟩ := (Submodule.ne_bot_iff _).mp hL.1
  -- some `r` with `ℓ r ≠ 0` and `ℓ ∉ ℓ r R`
  obtain ⟨r, hr0, hrs⟩ : ∃ r : R, ℓ * r ≠ 0 ∧ ∀ s : R, ℓ * r * s ≠ ℓ := by
    by_contra h
    push Not at h
    exact socle_op_ne_bot_of_cyclic hℓ0 h hR
  -- preimages under right multiplication by `r`
  have hpre : ∀ m : Ring.socle R, ∃ m' : Ring.socle R, m'.val * r = m.val := fun m => by
    obtain ⟨m', hm', h⟩ := exists_mul_eq hL hℓL hr0 m.property
    exact ⟨⟨m', hm'⟩, h⟩
  choose g hg using hpre
  let seq : ℕ → Ring.socle R := fun j => g^[j] ⟨ℓ, hℓL⟩
  have hseq : ∀ j, (seq (j + 1)).val * r = (seq j).val := fun j => by
    simp only [seq, Function.iterate_succ_apply']
    exact hg _
  have hne : ∀ j, (seq j).val ≠ 0 := by
    intro j
    induction j with
    | zero => exact hℓ0
    | succ j ih =>
      intro h0
      apply ih
      rw [← hseq j, h0, zero_mul]
  let f : ℕ → {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := fun j =>
    ⟨Ideal.span {MulOpposite.op (seq j).val}, ⟨⟨_, rfl⟩⟩⟩
  refine ⟨f, strictMono_nat_of_lt_succ fun j => ?_⟩
  change Ideal.span {MulOpposite.op (seq j).val} < Ideal.span {MulOpposite.op (seq (j + 1)).val}
  refine lt_of_le_of_ne ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨MulOpposite.op r, by rw [← hseq j]; rfl⟩
  · intro heq
    have hmem : MulOpposite.op (seq (j + 1)).val ∈ Ideal.span {MulOpposite.op (seq j).val} :=
      heq ▸ Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    -- `ℓ_{j+1} = ℓ_j c' = ℓ_{j+1} r c'`
    have h1 : (seq (j + 1)).val * (1 - r * c.unop) = 0 := by
      have : (seq (j + 1)).val = (seq j).val * c.unop := by
        have := congrArg MulOpposite.unop hc
        simpa using this.symm
      rw [mul_sub, mul_one, ← mul_assoc, hseq j, ← this, sub_self]
    have h2 := mul_eq_zero_of_mem hL (seq (j + 1)).property (hne (j + 1)) h1 hℓL
    apply hrs c.unop
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    rw [mul_assoc, ← h2]

end SimpleSocle

/-! # Non-IBN rings with nonzero socle (T_100683/T_100684)

Let `W` be a minimal left ideal of `R`.

* `NonIBNSocle.invariantBasisNumber_of_ann` (**the shared lemma**): if finitely many
  `u₁, …, uₙ ∈ W` already have `l(u₁, …, uₙ) = l(W)`, then `R` has IBN.  Indeed `l(W)` is a
  two-sided ideal and `a ↦ (a uᵢ)ᵢ` embeds `R / l(W)` into `Wⁿ`, so the ring `R / l(W)` is left
  Noetherian (and nontrivial), hence has IBN, and IBN pulls back along `R → R / l(W)`.  This is
  the statement "`W` is infinite-dimensional over `End(W)` when `R` lacks IBN" in a form that
  needs neither the density theorem nor dimension theory.
* `NonIBNSocle.exists_next`: hence in a non-IBN ring, for every finite `F ⊆ W` there are
  `0 ≠ w ∈ W` and `a ∈ l(F)` with `a w = w` (as `l(F) w = W ∋ w`).
-/

namespace NonIBNSocle

variable {R : Type u} [Ring R]

/-- A nonzero socle contains a minimal left ideal. -/
theorem exists_isAtom (hsoc : Ring.socle R ≠ ⊥) : ∃ W : Ideal R, IsAtom W := by
  by_contra h
  push Not at h
  apply hsoc
  have : {p : Ideal R | IsAtom p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [socle_eq_sSup_atoms, this, sSup_empty]

/-- The left annihilator of a finite set, as a left ideal. -/
def annF (F : Finset R) : Ideal R :=
  LinearMap.ker (LinearMap.pi fun i : F => LinearMap.toSpanSingleton R R i.val)

theorem mem_annF {F : Finset R} {a : R} : a ∈ annF F ↔ ∀ x ∈ F, a * x = 0 := by
  simp [annF, LinearMap.mem_ker, funext_iff]

/-- **The shared lemma.**  If the left annihilator of a finite subset `F` of a minimal left ideal
`W` already annihilates `W`, then `R` has IBN. -/
theorem invariantBasisNumber_of_ann {W : Ideal R} (hW : IsAtom W) (F : Finset R)
    (hF : ∀ x ∈ F, x ∈ W) (hann : ∀ a : R, (∀ x ∈ F, a * x = 0) → ∀ w ∈ W, a * w = 0) :
    InvariantBasisNumber R := by
  have : IsSimpleModule R W := isSimpleModule_iff_isAtom.mpr hW
  let Φ : R →ₗ[R] (F → W) :=
    LinearMap.pi fun i => LinearMap.toSpanSingleton R W ⟨i.val, hF i.val i.property⟩
  have hker : ∀ a, a ∈ LinearMap.ker Φ ↔ ∀ x ∈ F, a * x = 0 := by
    intro a
    simp only [Φ, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply,
      LinearMap.toSpanSingleton_apply, Pi.zero_apply, Subtype.ext_iff, Submodule.coe_smul,
      smul_eq_mul, Submodule.coe_zero, Subtype.forall]
  let I : Ideal R := LinearMap.ker Φ
  have : I.IsTwoSided := ⟨fun b ha => (hker _).mpr fun x hx => by
    rw [mul_assoc]; exact hann _ ((hker _).mp ha) _ (W.smul_mem b (hF x hx))⟩
  have : IsNoetherian R (R ⧸ I) :=
    isNoetherian_of_injective ((Submodule.subtype _).comp Φ.quotKerEquivRange.toLinearMap)
      (Subtype.val_injective.comp Φ.quotKerEquivRange.injective)
  have : IsNoetherianRing (R ⧸ I) := isNoetherian_of_tower R ‹_›
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW.1
  have h1 : (1 : R) ∉ I := fun h => hw0 (by
    simpa using hann 1 ((hker 1).mp h) w hwW)
  have : Nontrivial (R ⧸ I) :=
    ⟨⟨Ideal.Quotient.mk I 1, 0, fun h => h1 (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩⟩
  exact invariantBasisNumber_of_ringHom (Ideal.Quotient.mk I)

/-- **The step**: in a non-IBN ring, past any finite `F ⊆ W` there is `0 ≠ w ∈ W` and an
`a ∈ l(F)` with `a w = w`. -/
theorem exists_next {W : Ideal R} (hW : IsAtom W) (hnot : ¬ InvariantBasisNumber R)
    (F : Finset R) (hF : ∀ x ∈ F, x ∈ W) :
    ∃ w ∈ W, ∃ a : R, (∀ x ∈ F, a * x = 0) ∧ a * w = w ∧ w ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hnot
  refine invariantBasisNumber_of_ann hW F hF fun a ha w hw => ?_
  by_contra haw
  let K : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R w) (annF F)
  have hK : K ≤ W := by
    rintro _ ⟨b, -, rfl⟩
    simpa [toSpanSingleton_apply_mul] using W.smul_mem b hw
  have hK0 : K ≠ ⊥ := by
    intro h0
    have : a * w ∈ K := ⟨a, mem_annF.mpr ha, by simp⟩
    rw [h0, Submodule.mem_bot] at this
    exact haw this
  have hKW : K = W := (hW.le_iff_eq hK0).mp hK
  obtain ⟨a', ha', ha'w⟩ := (hKW ▸ hw : w ∈ K)
  simp only [toSpanSingleton_apply_mul] at ha'w
  exact haw (by rw [hc w hw a' (mem_annF.mp ha') ha'w, mul_zero])

/-- The sequence built from `exists_next`: finite sets `S k ⊆ W`, new elements `w k ∈ W ∖ 0`,
and `a k ∈ l(S k)` with `a k * w k = w k`, where `S (k + 1) = S k ∪ {w k}`. -/
theorem exists_seq {W : Ideal R} (hW : IsAtom W) (hnot : ¬ InvariantBasisNumber R) :
    ∃ (w a : ℕ → R), (∀ k, w k ∈ W) ∧ (∀ k, w k ≠ 0) ∧ (∀ k, a k * w k = w k) ∧
      ∀ j k, j < k → a k * w j = 0 := by
  classical
  have hstep : ∀ F : Finset R, ∃ w a : R, (∀ x ∈ F, x ∈ W) →
      (w ∈ W ∧ (∀ x ∈ F, a * x = 0) ∧ a * w = w ∧ w ≠ 0) := by
    intro F
    by_cases hF : ∀ x ∈ F, x ∈ W
    · obtain ⟨w, hw, a, h1, h2, h3⟩ := exists_next hW hnot F hF
      exact ⟨w, a, fun _ => ⟨hw, h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hF⟩
  choose nx na hn using hstep
  let S : ℕ → Finset R := fun k => Nat.rec ∅ (fun _ F => insert (nx F) F) k
  have hS : ∀ k, S (k + 1) = insert (nx (S k)) (S k) := fun _ => rfl
  have hSW : ∀ k, ∀ x ∈ S k, x ∈ W := by
    intro k
    induction k with
    | zero => intro x hx; simp [S] at hx
    | succ k ih =>
      intro x hx
      rw [hS, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact (hn _ ih).1
      · exact ih x hx
  have hmem : ∀ j k, j < k → nx (S j) ∈ S k := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hS, Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | rfl
      · exact Or.inr (ih h)
      · exact Or.inl rfl
  refine ⟨fun k => nx (S k), fun k => na (S k), fun k => (hn _ (hSW k)).1,
    fun k => (hn _ (hSW k)).2.2.2, fun k => (hn _ (hSW k)).2.2.1, fun j k hjk => ?_⟩
  exact (hn _ (hSW k)).2.1 _ (hmem j k hjk)

end NonIBNSocle

end DartLean
