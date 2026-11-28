module

public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.RingTheorems.T_100721.CSSemiArtinianFUD
public import DartLean.Slop.RingTheorems.T_101421.StrictGrowth
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents

@[expose] public section

/-! # Infinite independent families in CS summands -/

namespace DartLean.HereditaryCS

variable {A : Type*} [Ring A]

/-- The ideal contains a countably infinite independent family of nonzero ideals. -/
abbrev InfiniteIn (N : Ideal A) : Prop := CSSemiArtinian.Bad N

private theorem split_infinite (hcs : IsCSRing A) {h : A} (hh : IsIdempotentElem h)
    (hinf : InfiniteIn (Ideal.span {h})) :
    ∃ e : A, IsIdempotentElem e ∧ h * e = e ∧ e * h = e ∧
      InfiniteIn (Ideal.span {e}) ∧ InfiniteIn (Ideal.span {h - e}) := by
  classical
  obtain ⟨N, hN0, hind, hNh⟩ := hinf
  let X : Ideal A := ⨆ i ∈ {n : ℕ | Even n}, N i
  let Y : Ideal A := ⨆ i ∈ {n : ℕ | ¬ Even n}, N i
  have hXY : Disjoint X Y :=
    hind.disjoint_biSup_biSup (Set.disjoint_left.mpr fun _ hx hy => hy hx)
  have hNX (n : ℕ) : N (2 * n) ≤ X :=
    le_biSup N (show Even (2 * n) from even_two_mul n)
  have hNY (n : ℕ) : N (2 * n + 1) ≤ Y :=
    le_biSup N (show ¬ Even (2 * n + 1) from Nat.not_even_two_mul_add_one n)
  have hYh : Y ≤ Ideal.span {h} := iSup₂_le fun i _ => hNh i
  obtain ⟨e, he, hhe, heh, hX⟩ :=
    exists_cs_in_summand hcs hh (show X ≤ Ideal.span {h} from iSup₂_le fun i _ => hNh i)
  have hEY : Disjoint (Ideal.span {e} : Ideal A) Y :=
    disjoint_of_isEssentialIn hX (isEssentialIn_self Y) hXY
  refine ⟨e, he, hhe, heh, ⟨fun n => N (2 * n), fun _ => hN0 _,
    hind.comp (f := fun n => 2 * n) (fun _ _ h => by dsimp at h; omega), fun n => (hNX n).trans hX.le⟩, ?_⟩
  let f := LinearMap.toSpanSingleton A A (h - e)
  have hfinj : ∀ y ∈ Y, f y = 0 → y = 0 := by
    intro y hy hz
    have hyh := (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mp (hYh hy)
    change y * (h - e) = 0 at hz
    rw [mul_sub, hyh, sub_eq_zero] at hz
    exact (Submodule.disjoint_def.mp hEY) y
      ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hz.symm) hy
  refine ⟨fun n => Submodule.map f (N (2 * n + 1)), fun n hbot => ?_, ?_, fun n => ?_⟩
  · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hN0 (2 * n + 1))
    apply hy0 (hfinj y (hNY n hy) ?_)
    have hfy := Submodule.mem_map_of_mem (f := f) hy
    change Submodule.map f (N (2 * n + 1)) = ⊥ at hbot
    rw [hbot, Submodule.mem_bot] at hfy
    exact hfy
  · refine CSSemiArtinian.iSupIndep_map (N := fun n => N (2 * n + 1))
      (hind.comp (f := fun n => 2 * n + 1) (fun _ _ h => by dsimp at h; omega)) f
      (fun y hy => hfinj y ((iSup_le hNY) hy))
  · rintro _ ⟨y, -, rfl⟩
    exact Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self _)

/-- Subtracting a supported idempotent from its ambient idempotent leaves a complementary idempotent. -/
theorem sub_idem {h e : A} (hh : IsIdempotentElem h) (he : IsIdempotentElem e)
    (hhe : h * e = e) (heh : e * h = e) : IsIdempotentElem (h - e) := by
  change (h - e) * (h - e) = h - e
  rw [sub_mul, mul_sub, mul_sub, hh.eq, hhe, heh, he.eq, sub_self, sub_zero]

private theorem exists_orthogonal_of_splitting {P Q : A → Prop} {h : A}
    (hh : IsIdempotentElem h) (hinv : P h)
    (split : ∀ {p : A}, IsIdempotentElem p → P p →
      ∃ e : A, IsIdempotentElem e ∧ p * e = e ∧ e * p = e ∧ Q e ∧ P (p - e)) :
    ∃ e : ℕ → A, OrthogonalIdempotents e ∧ (∀ n, h * e n = e n ∧ e n * h = e n) ∧
      ∀ n, Q (e n) := by
  classical
  let State := {p : A // IsIdempotentElem p ∧ P p}
  have step (p : State) := split p.property.1 p.property.2
  choose part hpart hleft hright hpartInf hrestInf using step
  let rest (p : State) : State :=
    ⟨p.val - part p, sub_idem p.property.1 (hpart p) (hleft p) (hright p), hrestInf p⟩
  let chain (n : ℕ) : State := Nat.rec ⟨h, hh, hinv⟩ (fun _ p => rest p) n
  let e (n : ℕ) : A := part (chain n)
  have hnext (n : ℕ) : (chain (n + 1)).val = (chain n).val - e n := rfl
  have hbelow : ∀ m n, m ≤ n →
      (chain m).val * (chain n).val = (chain n).val ∧
        (chain n).val * (chain m).val = (chain n).val := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨(chain m).property.1.eq, (chain m).property.1.eq⟩
    | @step n _ ih =>
      have hel : (chain m).val * e n = e n := by
        calc
          (chain m).val * e n = (chain m).val * ((chain n).val * e n) := by rw [hleft]
          _ = e n := by rw [← mul_assoc, ih.1, hleft]
      have her : e n * (chain m).val = e n := by
        calc
          e n * (chain m).val = (e n * (chain n).val) * (chain m).val := by rw [hright]
          _ = e n := by rw [mul_assoc, ih.2, hright]
      exact ⟨by rw [hnext, mul_sub, ih.1, hel], by rw [hnext, sub_mul, ih.2, her]⟩
  have hpartBelow (m n : ℕ) (hmn : m ≤ n) :
      (chain m).val * e n = e n ∧ e n * (chain m).val = e n := by
    obtain ⟨hl, hr⟩ := hbelow m n hmn
    constructor
    · calc
        (chain m).val * e n = (chain m).val * ((chain n).val * e n) := by rw [hleft]
        _ = e n := by rw [← mul_assoc, hl, hleft]
    · calc
        e n * (chain m).val = (e n * (chain n).val) * (chain m).val := by rw [hright]
        _ = e n := by rw [mul_assoc, hr, hright]
  have hdisj (m n : ℕ) (hmn : m < n) : e m * e n = 0 ∧ e n * e m = 0 := by
    obtain ⟨hl, hr⟩ := hpartBelow (m + 1) n hmn
    have h₁ : e m * (chain (m + 1)).val = 0 := by
      rw [hnext, mul_sub, hright, (hpart (chain m)).eq, sub_self]
    have h₂ : (chain (m + 1)).val * e m = 0 := by
      rw [hnext, sub_mul, hleft, (hpart (chain m)).eq, sub_self]
    exact ⟨by rw [← hl, ← mul_assoc, h₁, zero_mul],
      by rw [← hr, mul_assoc, h₂, mul_zero]⟩
  refine ⟨e, ⟨fun n => hpart (chain n), ?_⟩, fun n => hpartBelow 0 n (Nat.zero_le n),
    fun n => hpartInf (chain n)⟩
  intro m n hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hdisj m n hlt).1
  · exact (hdisj n m hlt).2

/-- An infinite-dimensional summand of a left CS ring contains countably many
orthogonal idempotent summands of infinite uniform dimension. -/
theorem exists_infinite_orthogonal_in_summand (hcs : IsCSRing A) {h : A}
    (hh : IsIdempotentElem h) (hinf : InfiniteIn (Ideal.span {h})) :
    ∃ e : ℕ → A, OrthogonalIdempotents e ∧ (∀ n, h * e n = e n ∧ e n * h = e n) ∧
      ∀ n, InfiniteIn (Ideal.span {e n}) :=
  exists_orthogonal_of_splitting hh hinf (split_infinite hcs)

open MulOpposite

/-- A principal summand on which a right singular element acts nontrivially has
infinite uniform dimension. -/
theorem infiniteIn_of_singular_mul_ne_zero (hR : IsLeftRickartRing A) {z h : A}
    (hz : op z ∈ singularIdeal Aᵐᵒᵖ) (hh : IsIdempotentElem h) (hzh : z * h ≠ 0) :
    InfiniteIn (Ideal.span {op h}) := by
  have split {p : A} (hp : IsIdempotentElem p) (hzp : z * p ≠ 0) :
      ∃ e : A, IsIdempotentElem e ∧ p * e = e ∧ e * p = e ∧ e ≠ 0 ∧
        z * (p - e) ≠ 0 := by
    have hpop : op p ≠ 0 := fun h => hzp (by rw [show p = 0 from congrArg unop h, mul_zero])
    have hmeet := (mem_singularIdeal.mp hz) (Ideal.span {op p})
      (fun h => hpop (Ideal.span_singleton_eq_bot.mp h))
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
    have hpx : p * x.unop = x.unop := congrArg unop
      ((TauCeti.mem_span_singleton_iff_mul_eq_self
        (show IsIdempotentElem (op p) from (congrArg op hp.eq : op (p * p) = op p))).mp hx.2)
    have hzx : z * x.unop = 0 := congrArg unop
      (mem_leftAnnihilator_singleton.mp (show x ∈ leftAnnihilator {op z} from hx.1))
    obtain ⟨e, he, hpe, hep, hex, hann⟩ := exists_left_support_le_of_isLeftRickartRing hR hp hpx
    refine ⟨e, he, hpe, hep, ?_, by rwa [mul_sub, (hann z).mp hzx, sub_zero]⟩
    intro he0
    exact hx0 (unop_injective (by simpa [he0] using hex.symm))
  obtain ⟨e, he, hsub, hne⟩ := exists_orthogonal_of_splitting hh hzh split
  have heop : OrthogonalIdempotents (fun n => op (e n)) :=
    ⟨fun n => (congrArg op (he.idem n).eq : op (e n * e n) = op (e n)),
      fun _ _ hne => congrArg op (he.ortho (Ne.symm hne))⟩
  refine ⟨fun n => Ideal.span {op (e n)},
    fun n hz => hne n (congrArg unop (Ideal.span_singleton_eq_bot.mp hz)),
    MaxRingIND.iSupIndep_span_of_orthogonalIdempotents heop, fun n => ?_⟩
  exact span_singleton_le_of_mul_eq
    (show IsIdempotentElem (op h) from (congrArg op hh.eq : op (h * h) = op h))
    (congrArg op (hsub n).1)

end DartLean.HereditaryCS
