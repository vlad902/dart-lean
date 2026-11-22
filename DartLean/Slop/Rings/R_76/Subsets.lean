module

public import DartLean.Slop.Rings.R_76.Def

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_76_units_eq : units R_76 = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
  ext z
  change IsUnit (z : Zsqrtd (-1)) ↔ _
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  obtain ⟨a, b⟩ := z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [Zsqrtd.norm_def] at h
    have h1 : a * a + 1 * (b * b) = 1 := by
      rcases h with h | h <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have ha : a ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb : b ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have ha' : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
    have hb' : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    obtain ⟨ha1, ha2⟩ := ha'
    obtain ⟨hb1, hb2⟩ := hb'
    interval_cases a <;> interval_cases b <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [Zsqrtd.norm_def]

end DartLean
