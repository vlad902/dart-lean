module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle
public import DartLean.Slop.Injectivity.SimpleInjectiveGoldieQF
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Injectivity.FIInjective

@[expose] public section

universe u

namespace DartLean

/-! # Semilocal mininjective rings have finitely generated socle

**N-Y Proposition 5.50 / Theorem 5.52 / Corollary 5.53** (W. K. Nicholson and M. F. Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158, 2003).

* `MinInjKasch.exists_finset_rightAnn_jacobson_of_P_179` — mirrored, without the Kasch
  hypothesis of `exists_finset_rightAnn_jacobson`: in a semilocal, left mininjective ring `r(J)`
  lies in a finite sum of minimal right ideals.
* `MinInjKasch.P_99_right_of_P_179` — a semilocal, two-sided mininjective ring has a finitely
  generated right socle.
-/

namespace MinInjKasch

open MulOpposite

variable {R : Type u} [Ring R]

/-- **N-Y Proposition 5.50 / Theorem 5.52 (mirrored)**: in a semilocal, left mininjective ring,
`r(J)` lies in a finite sum of minimal right ideals.

As in `exists_finset_rightAnn_jacobson`, write `1 = ∑ eᵢ` modulo `J`.  Instead of a Kasch element,
for `x` with `Jx = 0` and `eᵢ x ≠ 0` the element `eᵢ x` itself generates a minimal left ideal
with `l(eᵢ x) = {y | y eᵢ ∈ J}`; any two such elements are right multiples of one another by
mininjectivity. -/
theorem exists_finset_rightAnn_jacobson_of_P_179 (hmi : P_179.left R) (h24 : P_24 R) :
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
  have hlift : ∀ L : Ideal (R ⧸ J), ∃ e : R, π e = (μ L : R ⧸ J) := fun L =>
    Ideal.Quotient.mk_surjective _
  choose e he using hlift
  -- the key fact: `eₗ x ≠ 0` generates a minimal left ideal with the expected annihilator
  have hkey : ∀ L ∈ t, ∀ x : R, (∀ j ∈ J, j * x = 0) → e L * x ≠ 0 →
      IsAtom (Ideal.span ({e L * x} : Set R)) ∧ ∀ y : R, y * (e L * x) = 0 ↔ y * e L ∈ J := by
    intro L hL x hx hne
    have hLs : IsSimpleModule (R ⧸ J) L := ht hL
    have hμ0 : (μ L : R ⧸ J) ≠ 0 := fun h => hne (by
      have heJ : e L ∈ J := by rw [← Ideal.Quotient.eq_zero_iff_mem, he, h]
      rw [hx _ heJ])
    have hatom : IsAtom (Ideal.span ({(μ L : R ⧸ J)} : Set (R ⧸ J))) := by
      have hle : Ideal.span ({(μ L : R ⧸ J)} : Set (R ⧸ J)) ≤ L :=
        span_singleton_le_iff.2 (μ L).property
      rw [((isSimpleModule_iff_isAtom.1 hLs).le_iff.1 hle).resolve_left
        (span_singleton_ne_bot hμ0)]
      exact isSimpleModule_iff_isAtom.1 hLs
    have hc : ∀ y : R, y * e L ∉ J → ∃ c : R, c * (y * (e L * x)) = e L * x := by
      intro y hy
      have hne' : π y * (μ L : R ⧸ J) ≠ 0 := by
        rw [← he, ← map_mul]; exact fun h => hy (Ideal.Quotient.eq_zero_iff_mem.1 h)
      obtain ⟨c', hc'⟩ := mem_span_singleton_iff.1
        (mem_span_of_isAtom hatom (mem_span_singleton_iff.2 ⟨π y, rfl⟩) hne')
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
      refine ⟨c, ?_⟩
      have hJ : c * (y * e L) - e L ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, he, hc', sub_self]
      have := hx _ hJ
      rw [sub_mul, sub_eq_zero] at this
      simpa only [mul_assoc] using this
    have hiff : ∀ y : R, y * (e L * x) = 0 ↔ y * e L ∈ J := by
      intro y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · by_contra hyJ
        obtain ⟨c, hc0⟩ := hc y hyJ
        exact hne (by rw [← hc0, hy, mul_zero])
      · rw [← mul_assoc]; exact hx _ hy
    refine ⟨isAtom_span_of_forall hne fun y hy => ?_, hiff⟩
    exact hc y fun h => hy ((hiff y).2 h)
  let A : Ideal (R ⧸ J) → Ideal Rᵐᵒᵖ := fun L =>
    if h : ∃ x : R, (∀ j ∈ J, j * x = 0) ∧ e L * x ≠ 0 then
      Ideal.span {op (e L * h.choose)} else ⊥
  refine ⟨t.image A, fun B hB => ?_, fun x hx => ?_⟩
  · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hB
    by_cases h : ∃ x : R, (∀ j ∈ J, j * x = 0) ∧ e L * x ≠ 0
    · left
      simp only [A, h, ↓reduceDIte]
      exact isAtom_op hmi (hkey L hL _ h.choose_spec.1 h.choose_spec.2).1
    · right; simp only [A, h, ↓reduceDIte]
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
      by_cases h0 : e L * x = 0
      · rw [h0, op_zero]; exact Submodule.zero_mem _
      · have h : ∃ x : R, (∀ j ∈ J, j * x = 0) ∧ e L * x ≠ 0 := ⟨x, hx, h0⟩
        have hAL : A L = Ideal.span {op (e L * h.choose)} := by simp only [A, h, ↓reduceDIte]
        obtain ⟨hat, hann⟩ := hkey L hL _ h.choose_spec.1 h.choose_spec.2
        obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (e L * h.choose) (e L * x) hat
          fun y hy => (hkey L hL x hx h0).2 y |>.2 ((hann y).1 hy)
        rw [hAL, hc, op_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    refine (iSup₂_le fun L hL => ?_ : ⨆ L ∈ t, A L ≤ ⨆ B ∈ t.image A, B) hmem
    exact le_biSup (fun B => B) (Finset.mem_image_of_mem A hL)

/-- **N-Y Theorem 5.52 / Corollary 5.53**: a semilocal ring that is mininjective on both sides has
a finitely generated right socle. -/
theorem P_99_right_of_P_179 (h24 : P_24 R) (hL : P_179.left R) (hR : P_179.right R) :
    P_99.right R := by
  obtain ⟨s, hs, hmem⟩ := exists_finset_rightAnn_jacobson_of_P_179 hL h24
  change (Ring.socle Rᵐᵒᵖ).FG
  have hle : ⨆ A ∈ s, A ≤ Ring.socle Rᵐᵒᵖ := iSup₂_le fun A hA => by
    rcases hs A hA with h | h
    · exact TauCeti.le_socle (isSimpleModule_iff_isAtom.2 h)
    · rw [h]; exact bot_le
  have hge : Ring.socle Rᵐᵒᵖ ≤ ⨆ A ∈ s, A := by
    intro x' hx'
    obtain ⟨x, rfl⟩ := op_surjective x'
    refine hmem x fun j hj => ?_
    have := SimpleInjectiveQF.socle_mul_eq_zero (R := Rᵐᵒᵖ) hR (j := op j)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj) hx'
    rw [← op_mul] at this
    exact op_injective (this.trans op_zero.symm)
  rw [le_antisymm hge hle]
  refine Submodule.fg_biSup _ _ fun A hA => ?_
  rcases hs A hA with h | h
  · exact FIInjective.fg_of_isSimpleModule (isSimpleModule_iff_isAtom.2 h)
  · rw [h]; exact Submodule.fg_bot

end MinInjKasch

end DartLean
