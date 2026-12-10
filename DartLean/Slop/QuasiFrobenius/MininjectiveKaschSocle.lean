module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semilocal mininjective Kasch rings: the socle is a finite sum of minimal ideals

Continuation of `DartLean/Slop/QuasiFrobenius/MininjectiveKasch.lean`.

* `MinInjKasch.exists_finset_rightAnn_jacobson` — **N-Y Proposition 5.50 / Theorem 5.52
  (mirrored)** for a semilocal, left mininjective, left Kasch ring: the right annihilator `r(J)`
  lies in a finite sum of minimal right ideals.
* `MinInjKasch.isEssential_rightAnn_jacobson` — **N-Y Proposition 6.14(5) (mirrored)**: in a left
  simple-injective, left Kasch ring, `r(J)` is essential as a right ideal.
* `MinInjKasch.exists_isUniformSum_isEssentialIn_iSup` — a finite sum of minimal submodules
  contains an essential finite direct sum of uniform ones.
-/

namespace MinInjKasch

open MulOpposite

/-- A minimal submodule is uniform. -/
theorem isUniformSubmodule_of_isAtom {S : Type*} [Ring S] {M : Type*} [AddCommGroup M]
    [Module S M] {A : Submodule S M} (hA : IsAtom A) : IsUniformSubmodule A := by
  refine ⟨hA.1, fun K L hK hL hK0 hL0 => ?_⟩
  rw [(hA.le_iff.1 hK).resolve_left hK0, (hA.le_iff.1 hL).resolve_left hL0, inf_idem]
  exact hA.1

/-- **A finite sum of minimal submodules has an essential finite uniform decomposition.** -/
theorem exists_isUniformSum_isEssentialIn_iSup {S : Type*} [Ring S] {M : Type*}
    [AddCommGroup M] [Module S M] {ι : Type*} (s : Finset ι)
    (A : ι → Submodule S M) (hA : ∀ i ∈ s, IsAtom (A i) ∨ A i = ⊥) :
    ∃ (m : ℕ) (E : Submodule S M), IsUniformSum m E ∧ IsEssentialIn E (⨆ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ⊥, rfl, ?_⟩
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    exact isEssentialIn_self ⊥
  | insert a s has ih =>
    obtain ⟨m, E, hE, hEss⟩ := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.iSup_insert]
    by_cases hle : A a ≤ ⨆ i ∈ s, A i
    · exact ⟨m, E, hE, by rwa [sup_eq_right.2 hle]⟩
    · have hat : IsAtom (A a) := (hA a (Finset.mem_insert_self a s)).resolve_right
        fun h => hle (h ▸ bot_le)
      have hdisj : Disjoint (A a) (⨆ i ∈ s, A i) := by
        rw [disjoint_iff]
        exact (hat.le_iff.1 inf_le_left).resolve_right fun h => hle (h ▸ inf_le_right)
      exact ⟨m + 1, A a ⊔ E, ⟨A a, E, isUniformSubmodule_of_isAtom hat, hE,
        hdisj.mono_right hEss.le, rfl⟩, (isEssentialIn_self (A a)).sup_disjoint hEss hdisj⟩

variable {R : Type u} [Ring R]

/-- **N-Y Proposition 5.50 / Theorem 5.52 (mirrored), with Kasch**: in a semilocal, left
mininjective, left Kasch ring, `r(J)` lies in a finite sum of minimal right ideals.

Write `1 = ε₁ + ⋯ + εₙ` in `R ⧸ J` with each `εᵢ` in a simple left ideal, and lift to `eᵢ`.
For `x ∈ r(J)`, `x = Σ eᵢ x`; each `eᵢ x` is killed on the left by the maximal left ideal
`Tᵢ = {t | t eᵢ ∈ J}`, whose Kasch element `kᵢ` has `l(kᵢ) = Tᵢ`, so `eᵢ x ∈ kᵢR`
(mininjectivity), and `kᵢR` is minimal (N-Y Theorem 2.21(a)). -/
theorem exists_finset_rightAnn_jacobson (hmi : P_179.left R) (h81 : P_81.left R)
    (h24 : P_24 R) :
    ∃ s : Finset (Ideal Rᵐᵒᵖ), (∀ A ∈ s, IsAtom A ∨ A = ⊥) ∧
      ∀ x : R, (∀ j ∈ Ring.jacobson R, j * x = 0) → op x ∈ ⨆ A ∈ s, A := by
  classical
  set J := Ring.jacobson R
  have : IsArtinianRing (R ⧸ J) := h24
  have : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  set π := Ideal.Quotient.mk J
  have h1 : (1 : R ⧸ J) ∈ sSup {L : Ideal (R ⧸ J) | IsSimpleModule (R ⧸ J) L} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; trivial
  obtain ⟨t, ht, h1t⟩ := Submodule.mem_sSup_iff_exists_finset.1 h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (fun L => L) 1).1 h1t
  -- lifts
  have hlift : ∀ L : Ideal (R ⧸ J), ∃ e : R, π e = (μ L : R ⧸ J) := fun L =>
    Ideal.Quotient.mk_surjective _
  choose e he using hlift
  -- Kasch elements for the nonzero pieces
  have hkas : ∀ L ∈ t, (μ L : R ⧸ J) ≠ 0 → ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧
      ∀ y : R, y * k = 0 ↔ y * e L ∈ J := by
    intro L hL hne
    have hLs : IsSimpleModule (R ⧸ J) L := ht hL
    have hatom : IsAtom (Ideal.span ({(μ L : R ⧸ J)} : Set (R ⧸ J))) := by
      have hle : Ideal.span ({(μ L : R ⧸ J)} : Set (R ⧸ J)) ≤ L :=
        span_singleton_le_iff.2 (μ L).property
      rw [((isSimpleModule_iff_isAtom.1 hLs).le_iff.1 hle).resolve_left
        (span_singleton_ne_bot hne)]
      exact isSimpleModule_iff_isAtom.1 hLs
    have hmax := isMaximal_leftAnnihilator_of_isAtom hatom
    have hmaxR : ((leftAnnihilator ({(μ L : R ⧸ J)} : Set (R ⧸ J))).comap π).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
    obtain ⟨k, hk, hkm⟩ := exists_kasch_elem h81 hmaxR
    refine ⟨k, hk, fun y => ?_⟩
    rw [hkm, Ideal.mem_comap, mem_leftAnnihilator]
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [← he, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  choose! k hk hkm using hkas
  let A : Ideal (R ⧸ J) → Ideal Rᵐᵒᵖ := fun L =>
    if (μ L : R ⧸ J) = 0 then ⊥ else Ideal.span {op (k L)}
  refine ⟨t.image A, fun B hB => ?_, fun x hx => ?_⟩
  · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hB
    by_cases h0 : (μ L : R ⧸ J) = 0
    · right; simp only [A, h0, ite_true]
    · left; simp only [A, h0, ite_false]; exact isAtom_op hmi (hk L hL h0)
  · have hsum : 1 - ∑ L ∈ t, e L ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, map_one]
      have : ∑ L ∈ t, π (e L) = 1 := by simp only [he]; exact hμ
      rw [this, sub_self]
    have hx1 : x = ∑ L ∈ t, e L * x := by
      rw [← Finset.sum_mul]
      have := hx _ hsum
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this
    have hmem : op x ∈ ⨆ L ∈ t, A L := by
      rw [hx1, Finset.op_sum]
      refine Submodule.sum_mem_biSup fun L hL => ?_
      by_cases h0 : (μ L : R ⧸ J) = 0
      · have heJ : e L ∈ J := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, he, h0]
        rw [hx _ heJ, op_zero]
        exact Submodule.zero_mem _
      · simp only [A, h0, ite_false]
        obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (k L) (e L * x) (hk L hL h0) fun y hy => by
          rw [← mul_assoc]; exact hx _ ((hkm L hL h0 y).1 hy)
        rw [hc, op_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    refine (iSup₂_le fun L hL => ?_ : ⨆ L ∈ t, A L ≤ ⨆ B ∈ t.image A, B) hmem
    exact le_biSup (fun B => B) (Finset.mem_image_of_mem A hL)

/-- **N-Y Proposition 6.14(5) (mirrored)**: in a left simple-injective, left Kasch ring the right
annihilator `r(J)` is essential as a right ideal — each nonzero `b` has `0 ≠ bc` with `Rbc`
minimal, hence killed by `J`. -/
theorem exists_mul_mem_rightAnn_jacobson (h107 : P_107.left R) (h81 : P_81.left R)
    {b : R} (hb : b ≠ 0) :
    ∃ c : R, b * c ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, j * (b * c) = 0 := by
  obtain ⟨c, hc⟩ := exists_isAtom_mul (fun _ _ hk hl => exists_eq_mul_of_P_107 h107 hk hl) h81 hb
  exact ⟨c, fun h => hc.1 (by rw [h]; simp), fun j hj => jacobson_mul_eq_zero_of_isAtom hj hc⟩

/-- **N-Y Theorem 6.15, `(semilocal ⟹ left finite dimensional)` (mirrored)**: a semilocal, left
simple-injective, left Kasch ring has finite right uniform dimension. -/
theorem P_85_right_of_P_107_left (h107 : P_107.left R) (h81 : P_81.left R)
    (h24 : P_24 R) : P_85.right R := by
  classical
  obtain ⟨s, hs, hmem⟩ := exists_finset_rightAnn_jacobson (P_179_left_of_P_107 h107) h81 h24
  obtain ⟨m, E, hE, hEss⟩ := exists_isUniformSum_isEssentialIn_iSup s (fun A => A) hs
  have hN : IsEssential (⨆ A ∈ s, A) := by
    intro K hK hbot
    obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).1 hK
    obtain ⟨c, hc0, hcJ⟩ := exists_mul_mem_rightAnn_jacobson h107 h81 (b := y.unop)
      (by simpa using hy0)
    have h1 : op (y.unop * c) ∈ (⨆ A ∈ s, A) ⊓ K := by
      refine ⟨hmem _ hcJ, ?_⟩
      rw [op_mul, op_unop]
      exact Ideal.mul_mem_left K _ hyK
    rw [hbot, Submodule.mem_bot] at h1
    exact hc0 (op_injective (h1.trans op_zero.symm))
  exact hasFiniteUniformDimension_of_isUniformSum hE
    (isEssentialIn_top_iff.1 (hEss.trans (isEssentialIn_top_iff.2 hN)))

end MinInjKasch

end DartLean
