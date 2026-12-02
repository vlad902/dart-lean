module

public import DartLean.Slop.RingTheorems.T_101424.LocalSupports
public import DartLean.Slop.Regular.EquivalentIdempotents

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Trace in a local corner with finitely many orthogonal equivalent copies -/

universe u

variable {R : Type u} [Ring R]

theorem exists_saturated_complement (hF : P_79.left R)
    (W : Ideal R) [W.IsTwoSided] {V : Type u} [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] [IsSemisimpleModule R W] (hiso : IsIsotypicOfType R W V)
    {h : R} (hh : IsLocalIdempotent h) (hW : ∃ w ∈ W, w * h ≠ 0) :
    ∃ p : R, IsIdempotentElem p ∧ (∀ z : R, (∀ a : R, z * a * h = 0) → z * p = 0 → z = 0) ∧
      ∀ a b : R, h * a * p * b * h ∈ Ring.jacobson R := by
  classical
  let Q (g : R) := IsoIdemElem h g
  have hfinite : ∀ e : ℕ → R, (∀ i, Q (e i)) → (∀ i, IsIdempotentElem (e i)) →
      (∀ i j, i ≠ j → e i * e j = 0) → False := by
    intro e hQ he ho
    refine no_infinite_action hF W V hiso e he ho fun i => ?_
    obtain ⟨w, hw, hw0⟩ := hW
    obtain ⟨a, b, _, hag, _, _, hab, _⟩ := (hQ i).exists_corner hh.isIdempotentElem (he i)
    refine ⟨w * a, Ideal.mul_mem_right _ _ hw, fun he => hw0 ?_⟩
    rw [← hab, ← mul_assoc, ← hag, ← mul_assoc, he, zero_mul]
  obtain ⟨s, _, hs, horth, hmax⟩ := exists_orthogonal_maximal Q {h}
    (by rintro x rfl; exact ⟨IsoIdemElem.refl hh.isIdempotentElem, hh.isIdempotentElem, hh.ne_zero⟩)
    (by simp) hfinite
  let e := ∑ g ∈ s, g
  let p := 1 - e
  have he := sum_orthogonal_idempotent (fun g hg => (hs g hg).2.1) horth
  have hp : IsIdempotentElem p := he.1.one_sub
  refine ⟨p, hp, ?_, ?_⟩
  · intro z zh zp
    have hz : z * e = 0 := by
      rw [show e = ∑ g ∈ s, g from rfl, Finset.mul_sum]
      refine Finset.sum_eq_zero fun g hg => ?_
      obtain ⟨a, b, ha, _, _, hb, _, hba⟩ :=
        (hs g hg).1.exists_corner hh.isIdempotentElem (hs g hg).2.1
      rw [← hba, ← hb, ← mul_assoc, ← mul_assoc, zh b, zero_mul]
    change z * (1 - e) = 0 at zp
    rwa [mul_sub, mul_one, hz, sub_zero] at zp
  · intro a b
    by_contra hJ
    let c := h * a * p
    let d := p * b * h
    have hc : h * c = c := by dsimp [c]; simp only [← mul_assoc, hh.isIdempotentElem.eq]
    have hd : d * h = d := by dsimp [d]; simp only [mul_assoc, hh.isIdempotentElem.eq]
    have hcp : c * p = c := by dsimp [c]; rw [mul_assoc, hp.eq]
    have hpd : p * d = d := by dsimp [d]; simp only [← mul_assoc, hp.eq]
    have hcd : c * d = h * a * p * b * h := by dsimp [c, d]; rw [← mul_assoc, ← mul_assoc, mul_assoc (h * a) p p, hp.eq]
    obtain ⟨u, hu, _, _, hucd⟩ :=
      (hh.mem_jacobson_or_isUnit (c * d) (by rw [← mul_assoc, hc]) (by rw [mul_assoc, hd])).resolve_left
        (fun hy => hJ (hcd ▸ hy))
    let b' := u * c
    let g := d * b'
    have hb'd : b' * d = h := by rw [show b' = u * c from rfl, mul_assoc, hucd]
    have hbp : b' * p = b' := by rw [show b' = u * c from rfl, mul_assoc, hcp]
    have hpg : p * g = g := by rw [show g = d * b' from rfl, ← mul_assoc, hpd]
    have hgp : g * p = g := by rw [show g = d * b' from rfl, mul_assoc, hbp]
    have hg : IsIdempotentElem g := by
      change d * b' * (d * b') = d * b'
      rw [mul_assoc, ← mul_assoc b' d b', hb'd, ← mul_assoc, hd]
    have hg0 : g ≠ 0 := by
      intro hz
      have heq : h = b' * g * d := by
        rw [show g = d * b' from rfl, ← mul_assoc b' d b', hb'd, mul_assoc, hb'd,
          hh.isIdempotentElem.eq]
      exact hh.ne_zero (by simpa [hz] using heq)
    apply hmax g ⟨b', d, hb'd, rfl⟩ hg hg0
    intro k hk
    have hkp : k * p = 0 := by
      change k * (1 - e) = 0
      rw [mul_sub, mul_one, show k * e = k from (he.2 k hk).2, sub_self]
    have hpk : p * k = 0 := by
      change (1 - e) * k = 0
      rw [sub_mul, one_mul, show e * k = k from (he.2 k hk).1, sub_self]
    exact ⟨by rw [← hgp, mul_assoc, hpk, mul_zero],
      by rw [← hpg, ← mul_assoc, hkp, zero_mul]⟩

/-- A module containing a copy of the local principal ideal has a trace element invertible
in that corner, if the complementary summands contain no equivalent copy. -/
theorem exists_corner_trace (hF : P_79.left R) {h p : R} (hh : IsLocalIdempotent h)
    (hp : IsIdempotentElem p) (hsep : ∀ z : R, (∀ a : R, z * a * h = 0) → z * p = 0 → z = 0)
    (hsat : ∀ a b : R, h * a * p * b * h ∈ Ring.jacobson R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (j : (Ideal.span {h} : Ideal R) →ₗ[R] M) (hj : Function.Injective j) :
    ∃ φ : M →ₗ[R] R, ∃ x : M, h * φ x * h ∉ Ring.jacobson R := by
  classical
  let P : Ideal R := Ideal.span {p}
  let H : Ideal R := Ideal.span {h}
  let p' : P := ⟨p, Submodule.mem_span_singleton_self _⟩
  let h' : H := ⟨h, Submodule.mem_span_singleton_self _⟩
  have : Module.Finite R P := Module.Finite.of_fg (Submodule.fg_span_singleton _)
  have : FaithfulSMul R (M × P) := faithful_of_kills_zero _ fun z hz => by
    apply hsep z
    · intro a
      let y : H := a • h'
      have h₁ : z • j y = 0 := congrArg Prod.fst (hz (j y, 0))
      have h₂ : z • y = 0 := hj (by simpa only [map_smul, map_zero] using h₁)
      have h₃ : z * (a * h) = 0 := congrArg Subtype.val h₂
      simpa only [mul_assoc] using h₃
    · exact congrArg (fun q : M × P => (q.2 : R)) (hz (0, p'))
  obtain ⟨n, f, g, xs, ys, hsum⟩ := exists_finite_trace_prod hF M P
  by_contra! hc
  have hterm (i : Fin n) : h * g i (ys i) * h ∈ Ring.jacobson R := by
    have hp_y : ((ys i : P) : R) * p = ys i :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp (ys i).property
    have hp_z : p * (g i p') = g i p' := by
      change p • g i p' = g i p'
      rw [← map_smul, show p • p' = p' from Subtype.ext hp.eq]
    have h_y : g i (ys i) = ((ys i : P) : R) * g i p' := by
      change g i (ys i) = ((ys i : P) : R) • g i p'
      rw [← map_smul, show ((ys i : P) : R) • p' = ys i from Subtype.ext hp_y]
    rw [h_y, ← hp_z, ← mul_assoc, ← mul_assoc]
    exact hsat (ys i) (g i p')
  have hj' : (∑ i, (h * f i (xs i) * h + h * g i (ys i) * h)) ∈ Ring.jacobson R :=
    (Ring.jacobson R).sum_mem fun i _ => (Ring.jacobson R).add_mem (hc (f i) (xs i)) (hterm i)
  have heq : (∑ i, (h * f i (xs i) * h + h * g i (ys i) * h)) = h := by
    simpa only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_one, hh.isIdempotentElem.eq]
      using congrArg (fun x => h * x * h) hsum
  exact hh.not_mem_jacobson (heq ▸ hj')

end DartLean.ZornFPFSimpleInjective
