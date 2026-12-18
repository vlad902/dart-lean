module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Maximal left ideals of a left quasi-duo ring

If every maximal left ideal `𝔪` is two-sided, then `R/𝔪` behaves as a division ring:
`z y ∈ 𝔪` with `y ∉ 𝔪` forces `z ∈ 𝔪`, and likewise `y z ∈ 𝔪` forces `z ∈ 𝔪`.
The hypothesis is stated elementwise, which is the unfolding of `P_96.left`.
-/

namespace DartLean.QuasiDuoMaximal

/-- In a left quasi-duo ring, `R/𝔪` is a division ring: `z y ∈ 𝔪`, `y ∉ 𝔪` ⟹ `z ∈ 𝔪`. -/
theorem mem_of_mul_mem_left {A : Type*} [Ring A] (h96 : ∀ I : Ideal A, I.IsMaximal → ∀ x ∈ I,
    ∀ r : A, x * r ∈ I) {I : Ideal A} (hI : I.IsMaximal) {z y : A} (hzy : z * y ∈ I)
    (hy : y ∉ I) : z ∈ I := by
  have hR : ∀ x ∈ I, ∀ r : A, x * r ∈ I := h96 I hI
  -- a left inverse modulo `I`
  have hinv : ∀ w : A, w ∉ I → ∃ b : A, 1 - b * w ∈ I := by
    intro w hw
    have htop : I ⊔ Ideal.span {w} = ⊤ :=
      hI.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
        hw (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self w)))
    obtain ⟨i, hi, w', hw', hsum⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hw'
    exact ⟨b, by rw [← hsum, add_sub_cancel_right]; exact hi⟩
  obtain ⟨b, hb⟩ := hinv y hy
  have hbI : b ∉ I := fun h => hI.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    simpa using I.add_mem hb (hR b h y)))
  obtain ⟨c, hc⟩ := hinv b hbI
  have hyc : y - c ∈ I := by
    have h1 : (1 - c * b) * y ∈ I := hR _ hc y
    have h2 : c * (1 - b * y) ∈ I := I.mul_mem_left c hb
    convert I.sub_mem h1 h2 using 1
    noncomm_ring
  have hyb : 1 - y * b ∈ I := by
    convert I.add_mem hc (hR _ (I.neg_mem hyc) b) using 1
    noncomm_ring
  convert I.add_mem (I.mul_mem_left z hyb) (hR _ hzy b) using 1
  noncomm_ring

/-- Mirror: `y z ∈ 𝔪`, `y ∉ 𝔪` ⟹ `z ∈ 𝔪` in a left quasi-duo ring. -/
theorem mem_of_mul_mem_right {A : Type*} [Ring A] (h96 : ∀ I : Ideal A, I.IsMaximal → ∀ x ∈ I,
    ∀ r : A, x * r ∈ I) {I : Ideal A} (hI : I.IsMaximal) {z y : A} (hyz : y * z ∈ I)
    (hy : y ∉ I) : z ∈ I := by
  have htop : I ⊔ Ideal.span {y} = ⊤ :=
    hI.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hy (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self y)))
  obtain ⟨i, hi, w', hw', hsum⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hw'
  convert I.add_mem (h96 I hI i hi z) (I.mul_mem_left b hyz) using 1
  rw [← mul_assoc, ← add_mul, hsum, one_mul]

end DartLean.QuasiDuoMaximal
