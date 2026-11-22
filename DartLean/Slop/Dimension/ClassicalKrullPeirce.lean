module

public import DartLean.Slop.Dimension.ClassicalKrullCorner
public import DartLean.Slop.Endomorphism.EndFullyPrime

@[expose] public section

universe u

namespace DartLean

/-! # Classical Krull dimension and Peirce corners

* `CornerKrull.pull_push` — for a prime `P` of `R` with `e ∉ P`, the compression
  `ePe = {q ∈ eRe | q ∈ P}` is a prime of the corner (`isPrimeIdeal_push`) and `P` is recovered as
  its pull-back.  So the primes of `R` avoiding `e` embed into those of `eRe` (the other half of
  the standard bijection, complementing `ClassicalKrullCorner.lean`).
* `CornerKrull.ringClassicalKrullDim_le_max_corner` — **`dim R ≤ max (dim eRe) (dim (1-e)R(1-e))`**:
  every prime misses `e` or `1 - e`, and so does every prime below it.
* `ringClassicalKrullDim_moduleEnd` — `End_K(V)` for `dim V = ℵ₀` has classical Krull
  dimension `1` (ideals `0 ⊊ finite rank ⊊ End`).
-/

namespace CornerKrull

variable {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- The compression of a two-sided ideal `P` of `R` to the corner: `{q ∈ eRe | q ∈ P}`. -/
def push (P : TwoSidedIdeal R) : TwoSidedIdeal he.Corner :=
  TwoSidedIdeal.mk' {q : he.Corner | q.val ∈ P} P.zero_mem (fun hx hy => P.add_mem hx hy)
    (fun hx => P.neg_mem hx) (fun {x _} hy => P.mul_mem_left x.val _ hy)
    (fun {_ y} hx => P.mul_mem_right _ y.val hx)

theorem mem_push {P : TwoSidedIdeal R} {q : he.Corner} : q ∈ push he P ↔ q.val ∈ P :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem isPrimeIdeal_push {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) (heP : e ∉ P) :
    IsPrimeIdeal (push he P) := by
  refine ⟨fun h => heP ?_, fun a b hab => ?_⟩
  · have : (1 : he.Corner) ∈ push he P := h ▸ trivial
    exact (mem_push he).mp this
  · simp only [mem_push]
    refine hP.2 a.val b.val fun r => ?_
    have key := (mem_push he).mp (hab (cp he r))
    have : a.val * r * b.val = (a * cp he r * b).val := by
      change a.val * r * b.val = a.val * (e * r * e) * b.val
      conv_lhs => rw [← DartLean.Corner.val_mul he a, ← DartLean.Corner.mul_val he b]
      simp only [mul_assoc]
    rw [this]; exact key

/-- **A prime avoiding `e` is the pull-back of its compression.** -/
theorem pull_push {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) (heP : e ∉ P) :
    pull he (push he P) = P := by
  ext r
  rw [mem_pull]
  refine ⟨fun h => ?_, fun hr s t => (mem_push he).mpr ?_⟩
  · have hrx : ∀ x, r * x * e ∈ P := fun x =>
      (hP.2 e (r * x * e) fun y => by
        have := (mem_push he).mp (h y x)
        change e * (y * r * x) * e ∈ P at this
        simpa only [mul_assoc] using this).resolve_left heP
    exact (hP.2 r e hrx).resolve_right heP
  · change e * (s * r * t) * e ∈ P
    exact P.mul_mem_right _ _ (P.mul_mem_left _ _ (P.mul_mem_right _ _ (P.mul_mem_left _ _ hr)))

/-- Primes of `R` avoiding `e`, compressed into the corner: a series of such primes gives a series
of the same length in the corner. -/
theorem length_le_of_forall_not_mem (p : LTSeries {P : TwoSidedIdeal R // IsPrimeIdeal P})
    (hp : ∀ i, e ∉ (p i).val) : (p.length : WithBot ℕ∞) ≤ ringClassicalKrullDim he.Corner := by
  let q : LTSeries {Q : TwoSidedIdeal he.Corner // IsPrimeIdeal Q} :=
    LTSeries.mk p.length (fun i => ⟨push he (p i).val, isPrimeIdeal_push he (p i).property (hp i)⟩)
      fun i j hij => by
        have hlt : (p i).val < (p j).val := p.strictMono hij
        refine lt_of_le_of_ne (fun q hq => (mem_push he).mpr (hlt.le ((mem_push he).mp hq)))
          fun h => hlt.ne ?_
        have := congrArg (fun Q => pull he Q.val) h
        simpa only [pull_push he (p i).property (hp i), pull_push he (p j).property (hp j)] using this
  exact Order.LTSeries.length_le_krullDim q

/-- **`dim R ≤ max (dim eRe) (dim (1 - e) R (1 - e))`.** -/
theorem ringClassicalKrullDim_le_max_corner :
    ringClassicalKrullDim R ≤
      max (ringClassicalKrullDim he.Corner) (ringClassicalKrullDim he.one_sub.Corner) := by
  rw [ringClassicalKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  have hlast : ∀ i, (p i).val ≤ p.last.val := fun i => p.monotone (Fin.le_last i)
  by_cases he' : e ∈ p.last.val
  · have h1 : 1 - e ∉ p.last.val := fun h => p.last.property.1
      ((TwoSidedIdeal.one_mem_iff _).mp (by simpa using p.last.val.add_mem h he'))
    exact le_max_of_le_right (length_le_of_forall_not_mem he.one_sub p
      fun i hi => h1 (hlast i hi))
  · exact le_max_of_le_left (length_le_of_forall_not_mem he p fun i hi => he' (hlast i hi))

end CornerKrull

open EndFullyPrime in
/-- **`End_K(V)` for a countably-infinite-dimensional `V` has classical Krull dimension `1`**: its
two-sided ideals are `0 ⊊ finite rank ⊊ End_K(V)`, all proper ones prime. -/
theorem ringClassicalKrullDim_moduleEnd {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (hV : Module.rank K V = Cardinal.aleph0) : ringClassicalKrullDim (Module.End K V) = 1 := by
  have hninf : ¬ (⊤ : Submodule K V).FG := fun h => by
    have := Module.rank_lt_aleph0_iff.mpr (Module.finite_def.mpr h)
    rw [hV] at this
    exact lt_irrefl _ this
  have hVnt : Nontrivial V := rank_pos_iff_nontrivial.mp (by rw [hV]; exact Cardinal.aleph0_pos)
  let b := Module.Basis.ofVectorSpace K V
  obtain ⟨i⟩ : Nonempty (Module.Basis.ofVectorSpaceIndex K V) := b.index_nonempty
  set f : Module.End K V := LinearMap.smulRight (b.coord i) (b i) with hf
  have hf0 : f ≠ 0 := fun h => b.ne_zero i (by
    have := congrArg (fun g : Module.End K V => g (b i)) h
    simpa [hf] using this)
  have hfF : f ∈ finiteRankIdeal K V := by
    rw [mem_finiteRankIdeal]
    refine Submodule.FG.of_le (Submodule.fg_span_singleton (b i)) ?_
    rintro _ ⟨v, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hFt : finiteRankIdeal K V ≠ ⊤ := fun h => hninf (by
    have h1 : (1 : Module.End K V) ∈ finiteRankIdeal K V := h ▸ trivial
    rwa [mem_finiteRankIdeal, Module.End.one_eq_id, LinearMap.range_id] at h1)
  have : Nontrivial (Module.End K V) := ⟨⟨f, 0, hf0⟩⟩
  refine ringClassicalKrullDim_eq_one_of_P_17 (P_17_moduleEnd hV) (finiteRankIdeal K V)
    (fun h => hf0 ((TwoSidedIdeal.mem_bot _).mp (h ▸ hfF))) hFt fun I hI0 hIt => ?_
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    exact hI0 (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  refine le_antisymm (fun a ha => ?_) (fun a ha => ?_)
  · rw [mem_finiteRankIdeal]
    by_contra hfg
    obtain ⟨g, h, hgh⟩ := exists_mul_mul_eq_one_of_not_fg_range hV a hfg
    exact hIt (TwoSidedIdeal.eq_top I (hgh ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ ha)))
  · exact finiteRankIdeal_le_of_exists_ne_zero hzI hz0 (mem_finiteRankIdeal.mp ha)

end DartLean
