module

public import DartLean.Slop.Injectivity.VRingSummation
public import DartLean.Slop.Injectivity.VRingSameSideTail

@[expose] public section

/-! # The same-sided summation obstruction

A family of orthogonal blocks provides interpolation in a left self-injective regular ring.
When the decreasing source idempotents have zero common right fixed space, a simple left module
with a nonzero common fixed vector cannot be injective.
-/

namespace DartLean.VRingSameSideSummation

variable {B T : Type*} [Ring B] [AddCommGroup T] [Module B T]

/-- Same-sided dual multipliers obstruct injectivity when the source idempotents have zero
common fixed space in the right regular module. -/
theorem not_injective_of_dual_sequence [IsSimpleModule B T] (hB : IsVonNeumannRegular B)
    {g x y : ℕ → B} {t : T} (ht : t ≠ 0) (hgt : ∀ i, g i • t = t)
    (hgg : ∀ i, g i * g (i + 1) = g (i + 1))
    (hxy : ∀ i j, y i * x j = if i = j then g i else 0)
    (hyg : ∀ i, g i * y i = y i)
    (hinterp : ∀ b : ℕ → B, ∃ c : B,
      (∀ i, c * x i = x i * (1 - b (i + 1)) * g i) ∧
      (∀ i, y i * c = g i * (1 - b (i + 1)) * y i))
    (htail : ∀ z : B, (∀ i, g i * z = z) → z = 0) :
    ¬ Module.Injective B T := by
  intro hi
  obtain ⟨_, z, hz, _, hgz⟩ :=
    VRingSummation.exists_common_fixed_of_injective hB ht hgt hgg hxy hyg hinterp hi
  exact hz (htail z hgz)

/-- Orthogonal blocks give the interpolation needed for the same-sided summation argument. -/
theorem not_injective_of_orthogonal_copies [IsSimpleModule B T]
    (hB : IsVonNeumannRegular B) (hI : Module.Injective B B)
    {g p x y : ℕ → B} {t : T} (ht : t ≠ 0) (hgt : ∀ i, g i • t = t)
    (hgg : ∀ i, g i * g (i + 1) = g (i + 1))
    (hp : ∀ i, IsIdempotentElem (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (hpx : ∀ i, p i * x i = x i) (hyg : ∀ i, g i * y i = y i)
    (hyp : ∀ i, y i * p i = y i) (hyx : ∀ i, y i * x i = g i)
    (htail : ∀ z : B, (∀ i, g i * z = z) → z = 0) :
    ¬ Module.Injective B T := by
  classical
  let H : Ideal B := Ideal.span (Set.range p)
  obtain ⟨d, hd, he⟩ := exists_idem_isEssentialIn (isCSRing_of_injective hI) H
  let D : B := 1 - d
  let K : Ideal B := Ideal.span {D}
  have hHK : IsEssential (H ⊔ K) := by
    have hc := IsIdempotentElem.isCompl_span_singleton_one_sub hd
    exact isEssentialIn_top_iff.mp
      (hc.sup_eq_top ▸ he.sup_disjoint (isEssentialIn_self K) hc.disjoint)
  have hpd (i : ℕ) : p i * d = p i :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hd).mp (he.le (Ideal.subset_span ⟨i, rfl⟩))
  have hDd : D * d = 0 := by
    change (1 - d) * d = 0
    rw [sub_mul, one_mul, hd.eq, sub_self]
  let P i := d * p i
  let X i := d * x i
  have hdP (i : ℕ) : D * P i = 0 := by rw [show P i = d * p i from rfl, ← mul_assoc, hDd, zero_mul]
  have hPd (i : ℕ) : P i * d = P i := by
    change d * p i * d = d * p i
    rw [mul_assoc, hpd]
  have hPX (i : ℕ) : P i * X i = X i := by
    change (d * p i) * (d * x i) = d * x i
    rw [← mul_assoc, hPd i, mul_assoc, hpx]
  have hyd (i : ℕ) : y i * d = y i := by rw [← hyp i, mul_assoc, hpd, hyp]
  have hyP (i : ℕ) : y i * P i = y i := by
    change y i * (d * p i) = y i
    rw [← mul_assoc, hyd, hyp]
  have hyX (i : ℕ) : y i * X i = g i := by
    change y i * (d * x i) = g i
    rw [← mul_assoc, hyd, hyx]
  have ho (i j : ℕ) (hij : i ≠ j) : P i * P j = 0 := by
    change (d * p i) * (d * p j) = 0
    rw [← mul_assoc, hPd, mul_assoc, horth i j hij, mul_zero]
  have hBns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hB
  have hzero (a : B) (ha : ∀ i, P i * a = 0) (hDa : D * a = 0) : a = 0 := by
    refine hBns a (hHK.mono (sup_le ?_ ?_))
    · rw [show H = Ideal.span (Set.range p) from rfl, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      apply mem_leftAnnihilator_singleton.mpr
      have hh := congrArg (fun w : B => p i * w) (ha i)
      simpa only [← mul_assoc, P, hpd, (hp i).eq, mul_zero] using hh
    · rw [show K = Ideal.span {D} from rfl, Ideal.span_le, Set.singleton_subset_iff]
      exact mem_leftAnnihilator_singleton.mpr hDa
  have hdual (i j : ℕ) : y i * X j = if i = j then g i else 0 := by
    by_cases h : i = j
    · subst j
      simp only [hyX, ite_true]
    · rw [ite_eq_right h]
      calc y i * X j = y i * P i * (P j * X j) := by rw [hyP, hPX]
        _ = 0 := by rw [mul_assoc, ← mul_assoc (P i), ho i j h, zero_mul, mul_zero]
  refine not_injective_of_dual_sequence hB ht hgt hgg hdual hyg ?_ htail
  intro b
  let w (i : ℕ) := X i * (1 - b (i + 1)) * y i
  have hPw (i : ℕ) : P i * w i = w i := by
    dsimp only [w]
    rw [← mul_assoc, ← mul_assoc, hPX]
  have hwP (i : ℕ) : w i * P i = w i := by
    dsimp only [w]
    rw [mul_assoc, hyP]
  obtain ⟨a, ha⟩ := exists_mul_eq_of_orthogonal (Module.Baer.of_injective hI) ho hPw
  let c := d * a
  have hPc (i : ℕ) : P i * c = w i := by
    change P i * (d * a) = w i
    rw [← mul_assoc, hPd, ha]
  have hDc : D * c = 0 := by
    change D * (d * a) = 0
    rw [← mul_assoc, hDd, zero_mul]
  have hcP (i : ℕ) : c * P i = w i := by
    apply sub_eq_zero.mp
    apply hzero
    · intro j
      rw [mul_sub, ← mul_assoc, hPc]
      by_cases h : j = i
      · subst j
        rw [hwP, hPw, sub_self]
      · have h₁ : w j * P i = 0 := by
          calc
            w j * P i = w j * (P j * P i) := by rw [← mul_assoc (w j) (P j) (P i), hwP j]
            _ = 0 := by rw [ho j i h, mul_zero]
        have h₂ : P j * w i = 0 := by
          calc
            P j * w i = (P j * P i) * w i := by rw [mul_assoc (P j) (P i) (w i), hPw i]
            _ = 0 := by rw [ho j i h, zero_mul]
        rw [h₁, h₂, sub_self]
    · rw [mul_sub, ← mul_assoc, hDc, zero_mul]
      have h := calc
        D * w i = (D * P i) * w i := by rw [mul_assoc, hPw]
        _ = 0 := by rw [hdP, zero_mul]
      rw [h, sub_self]
  refine ⟨c, fun i => ?_, fun i => ?_⟩
  · calc
      c * X i = (c * P i) * X i := by rw [mul_assoc c (P i) (X i), hPX i]
      _ = X i * (1 - b (i + 1)) * g i := by rw [hcP, show w i = _ from rfl, mul_assoc, hyX]
  · calc
      y i * c = y i * (P i * c) := by rw [← mul_assoc (y i) (P i) c, hyP i]
      _ = g i * (1 - b (i + 1)) * y i := by
        rw [hPc, show w i = _ from rfl, ← mul_assoc, ← mul_assoc, hyX]

/-- A simple module with a nonzero vector fixed by every projection in a tail system cannot
be injective. -/
theorem not_injective_of_tailSystem [IsSimpleModule B T]
    (hB : IsVonNeumannRegular B) (hI : Module.Injective B B)
    (s : VRingSameSideTail.TailSystem B) {t : T} (ht : t ≠ 0)
    (hgt : ∀ i, s.g i • t = t) : ¬ Module.Injective B T :=
  not_injective_of_orthogonal_copies hB hI ht hgt (fun i => (s.hnest i (i + 1) (Nat.le_succ i)).1)
    s.hp s.horth s.hpy s.hgx s.hxp s.hxy s.hzero

end DartLean.VRingSameSideSummation
