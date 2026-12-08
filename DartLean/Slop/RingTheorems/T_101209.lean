module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_101209` — left Bezout ∧ stable range 1 ∧ DCC on left annihilators ⟹ finite left uniform dimension

No literature source is known; this project's own proof.
Write `l(x) = {a : a x = 0}`.

1. (`BezoutSR1.exists_step`.)  Let `S`, `F` be left ideals with `S ∩ F = 0`, `h ∈ S`, `0 ≠ c ∈ F`.
   Left Bezout gives `Rh + Rc = Rh'`; write `h' = ah + bc`.  From `h = p h'` and `S ∩ F = 0`:
   `p a h = h`, `p b c = 0`; from `c = q h'`: `q b c = c`, so `y := b c ≠ 0`.  With `x := a h` we have
   `(1 - a p) x = 0`, so stable range 1 applied to `a p + (1 - a p) = 1` gives a unit
   `u = p + w (1 - a p)` with `u x = h`.  Put `h₂ := u h' = h + u y ∈ S + F`.  Then
   `l(h₂) ⊆ l(h)` (directness), and `z := 1 - p u⁻¹` has `z h = 0`, `z h₂ = u y ≠ 0`.
2. Given an independent family `f : ℕ → left ideals` of nonzero members, pick `0 ≠ cₙ ∈ f n`,
   `h₀ = c₀`, and apply 1 with `S = ⨆_{i ≤ n} f i`, `F = f (n+1)`: the left annihilators
   `l(h₀) ⊋ l(h₁) ⊋ ⋯` descend strictly, contradicting DCC on left annihilators. -/

namespace BezoutSR1

variable {R : Type u} [Ring R]

private theorem eq_zero_of_disjoint {S F : Submodule R R} (hSF : Disjoint S F) {s : R}
    (hs : s ∈ S) (hf : s ∈ F) : s = 0 :=
  (Submodule.disjoint_def.mp hSF) s hs hf

/-- **Generator-extension step.** -/
theorem exists_step [IsBezout R] (h27 : P_27 R) {S F : Submodule R R} (hSF : Disjoint S F)
    {h c : R} (hh : h ∈ S) (hc : c ∈ F) (hc0 : c ≠ 0) :
    ∃ h₂ ∈ S ⊔ F, (∀ z : R, z * h₂ = 0 → z * h = 0) ∧ ∃ z : R, z * h = 0 ∧ z * h₂ ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {h, c})
    ⟨{h, c}, by simp⟩).principal
  have hgmem : g ∈ Ideal.span {h, c} := by rw [hg]; exact Submodule.mem_span_singleton_self g
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hgmem
  simp only [smul_eq_mul] at hab
  have hhmem : h ∈ Ideal.span {g} := by
    have : h ∈ Ideal.span {h, c} := Ideal.subset_span (by simp)
    rw [hg] at this; exact this
  have hcmem : c ∈ Ideal.span {g} := by
    have : c ∈ Ideal.span {h, c} := Ideal.subset_span (by simp)
    rw [hg] at this; exact this
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hhmem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hcmem
  -- `p * a * h = h`, `p * (b * c) = 0`
  have e1 : p * (a * h) + p * (b * c) = h := by rw [← mul_add, hab, hp]
  have hpb : p * (b * c) = 0 := by
    refine eq_zero_of_disjoint hSF ?_ (F.smul_mem _ (F.smul_mem _ hc))
    rw [eq_sub_of_add_eq' e1]
    exact S.sub_mem hh (S.smul_mem _ (S.smul_mem _ hh))
  have hpa : p * (a * h) = h := by rw [hpb, add_zero] at e1; exact e1
  -- `q * (b * c) = c`
  have hqb : q * (b * c) = c := by
    have h0 : c - q * (b * c) = 0 := by
      refine eq_zero_of_disjoint hSF ?_ (F.sub_mem hc (F.smul_mem _ (F.smul_mem _ hc)))
      have e2 : q * (a * h) + q * (b * c) = c := by rw [← mul_add, hab, hq]
      rw [← eq_sub_of_add_eq e2]
      exact S.smul_mem _ (S.smul_mem _ hh)
    exact (sub_eq_zero.mp h0).symm
  have hy0 : b * c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hqb; exact hc0 hqb.symm
  -- stable range 1: a unit `u` with `u * (a * h) = h`
  have hx : (1 - a * p) * (a * h) = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hpa, sub_self]
  obtain ⟨w, U, hU⟩ := h27 p (1 - a * p) a (by noncomm_ring)
  set u : R := p + w * (1 - a * p) with hu
  have hux : u * (a * h) = h := by
    rw [hu, add_mul, hpa, mul_assoc, hx, mul_zero, add_zero]
  have hUu : (U : R) = u := hU
  refine ⟨u * g, ?_, ?_, ?_⟩
  · have : u * g = h + u * (b * c) := by rw [← hab, mul_add, hux]
    rw [this]
    exact Submodule.add_mem_sup hh (F.smul_mem _ (F.smul_mem _ hc))
  · intro z hz
    have hsum : z * h + z * (u * (b * c)) = 0 := by
      rw [← hz, ← hab, mul_add, hux, mul_add]
    have hmem : z * h ∈ F := by
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact F.neg_mem (F.smul_mem _ (F.smul_mem _ (F.smul_mem _ hc)))
    exact eq_zero_of_disjoint hSF (S.smul_mem _ hh) hmem
  · -- `h = p * g = (p * u⁻¹) * (u * g)`
    set v : R := p * ↑U⁻¹ with hv
    have hvg : v * (u * g) = h := by
      rw [hv, ← hUu, mul_assoc, ← mul_assoc (↑U⁻¹ : R), Units.inv_mul, one_mul, hp]
    have hug : u * g = h + u * (b * c) := by rw [← hab, mul_add, hux]
    -- `v * (u * y) = 0` and `v * h = h`
    have hvy : v * (u * (b * c)) = 0 := by
      refine eq_zero_of_disjoint hSF ?_ (F.smul_mem _ (F.smul_mem _ (F.smul_mem _ hc)))
      have : v * (u * (b * c)) = h - v * h := by
        rw [eq_sub_iff_add_eq, add_comm, ← mul_add, ← hug, hvg]
      rw [this]
      exact S.sub_mem hh (S.smul_mem _ hh)
    have hvh : v * h = h := by
      have := hvg
      rw [hug, mul_add, hvy, add_zero] at this
      exact this
    refine ⟨1 - v, by rw [sub_mul, one_mul, hvh, sub_self], ?_⟩
    rw [hug, mul_add, sub_mul, one_mul, hvh, sub_self, zero_add, sub_mul, one_mul, hvy,
      sub_zero]
    intro h0
    apply hy0
    have := congrArg (fun t => (↑U⁻¹ : R) * t) h0
    simpa [← hUu, ← mul_assoc] using this

/-- **Left Bezout ∧ stable range 1 ∧ DCC on left annihilators ⟹ finite left uniform
dimension.** -/
theorem P_85_left (h67 : P_67.left R) (h90 : P_90.left R) (h27 : P_27 R) : P_85.left R := by
  have : IsBezout R := h67
  rintro ⟨f, hne, hind⟩
  have hc : ∀ n, ∃ c ∈ f n, c ≠ 0 := fun n => (Submodule.ne_bot_iff _).mp (hne n)
  choose c hcf hc0 using hc
  let S : ℕ → Submodule R R := fun n => ⨆ i ∈ Set.Iic n, f i
  have hdisj : ∀ n, Disjoint (S n) (f (n + 1)) := fun n =>
    (hind.disjoint_biSup (show n + 1 ∉ Set.Iic n by simp)).symm
  have hsup : ∀ n, S n ⊔ f (n + 1) ≤ S (n + 1) := fun n =>
    sup_le (biSup_mono fun i hi => le_trans (Set.mem_Iic.mp hi) (Nat.le_succ n))
      (le_biSup f (Set.mem_Iic.mpr le_rfl))
  have hstep : ∀ n (h : R), ∃ h₂ : R, h ∈ S n → h₂ ∈ S (n + 1) ∧
      (∀ z : R, z * h₂ = 0 → z * h = 0) ∧ ∃ z : R, z * h = 0 ∧ z * h₂ ≠ 0 := by
    intro n h
    by_cases hh : h ∈ S n
    · obtain ⟨h₂, hmem, hl, hs⟩ := exists_step h27 (hdisj n) hh (hcf (n + 1)) (hc0 (n + 1))
      exact ⟨h₂, fun _ => ⟨hsup n hmem, hl, hs⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose next hnext using hstep
  let seq : ℕ → R := fun n => Nat.rec (c 0) (fun k hk => next k hk) n
  have hseq : ∀ n, seq n ∈ S n := by
    intro n
    induction n with
    | zero => exact le_biSup f (Set.mem_Iic.mpr le_rfl) (hcf 0)
    | succ k ih => exact (hnext k (seq k) ih).1
  obtain ⟨n, hn⟩ := h90 (fun n => {a : R | a * seq n = 0}) (fun n => ⟨{seq n}, by simp⟩)
    (fun n a ha => (hnext n (seq n) (hseq n)).2.1 a ha)
  obtain ⟨z, hz, hz'⟩ := (hnext n (seq n) (hseq n)).2.2
  exact hz' (hn hz)

end BezoutSR1

variable {R : Type u} [Ring R]

/-- **T_101209**: left Bezout ∧ stable range 1 ∧ DCC on left annihilators ⟹ finite left uniform
dimension. -/
@[dart_ring_theorem]
theorem T_101209 : P_67.left R ∧ P_90.left R ∧ P_27 R → P_85.left R := fun ⟨h67, h90, h27⟩ =>
  BezoutSR1.P_85_left h67 h90 h27

/-- Mirror of `T_101209`: right Bezout ∧ stable range 1 ∧ DCC on right annihilators ⟹ finite
right uniform dimension. -/
theorem T_101209_right : P_67.right R ∧ P_90.right R ∧ P_27 R → P_85.right R :=
  fun ⟨h67, h90, h27⟩ => T_101209 (R := Rᵐᵒᵖ) ⟨h67, h90, P_27.symmetric h27⟩

end DartLean
