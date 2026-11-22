module

public import DartLean.Slop.Rings.R_95.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Excellence.LocalizationExcellent
public import DartLean.Slop.Rings.R_95.PrimeCases
public import DartLean.Slop.Rings.R_96.P_70

@[expose] public section

/-! # `R_95`: ring-property facts

Proofs of `P_m` facts about `R_95` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_95 : P_1 R_95 := by
  dsimp [P_1]
  infer_instance

end

section

/-! ### `RING_000095` is an exchange ring (`PROP_000047`, recorded **true**)

`R_95 = R(ℚ, ℤ_(2))` and `ℤ_(2)` is a *local* ring, so for every `c ∈ ℤ_(2)` either `c` or `1 - c`
is invertible **in `ℤ_(2)`** — which is exactly the hypothesis of `P_47_EvConst_of_local`.  This
is Nicholson's Example 1.7 (*Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc.
**229** (1977)). -/

/-- `S_95 = ℤ_(2)` (as a subring of `ℚ`) is local: units of `R_69` map to units of `S_95`. -/
theorem S_95_local :
    ∀ c ∈ S_95, (∃ c' ∈ S_95, c * c' = 1) ∨ (∃ d ∈ S_95, (1 - c) * d = 1) := by
  rintro c ⟨x, rfl⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine Or.inl ⟨R_69toRat ((u⁻¹ : R_69ˣ) : R_69), ⟨_, rfl⟩, ?_⟩
    rw [← hu, ← map_mul]
    simp
  · refine Or.inr ⟨R_69toRat ((u⁻¹ : R_69ˣ) : R_69), ⟨_, rfl⟩, ?_⟩
    have h1 : (1 : ℚ) - R_69toRat x = R_69toRat (1 - x) := by simp
    rw [h1, ← hu, ← map_mul]
    simp

@[dart_ring_property]
theorem P_47_R_95 : P_47 R_95 := P_47_EvConst_of_local S_95 S_95_local

end

section

/-- `RING_000095 = R(ℚ, ℤ_(2))` **has** `PROP_000070` (hereditary), left cell: the generic
`R_96.projective_ideal` for a PID `S ⊆ ℚ`. -/
@[dart_ring_property]
theorem P_70_left_R_95 : P_70.left R_95 := R_96.projective_ideal S_95

end

section

namespace R_95

/-- `q` at the coordinate `k`, `0` elsewhere: an element of `V = ⊕ ℚ ⊆ R_95`. -/
def single (k : ℕ) (q : ℚ) : R_95 :=
  ⟨fun j => if j = k then q else 0, ⟨0, S_95.zero_mem, k + 1, fun j hj => by
    have : j ≠ k := by omega
    simp [this]⟩⟩

@[simp] theorem single_apply (k : ℕ) (q : ℚ) (j : ℕ) :
    (single k q).val j = if j = k then q else 0 := rfl

theorem single_mul (k : ℕ) (q : ℚ) (g : R_95) : single k q * g = single k (q * g.val k) := by
  refine Subtype.ext (funext fun j => ?_)
  change (single k q).val j * g.val j = (single k (q * g.val k)).val j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

theorem single_ne_zero {k : ℕ} {q : ℚ} (hq : q ≠ 0) : single k q ≠ 0 := by
  intro h
  have := congrFun (congrArg Subtype.val h) k
  simp only [single_apply, ite_true] at this
  exact hq this

theorem eq_single_of_mem_span {k : ℕ} {h : R_95} (hh : h ∈ Ideal.span {single k 1}) :
    h = single k (h.val k) := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hh
  rw [mul_comm, single_mul]
  simp

theorem isAtom_span_single (k : ℕ) : IsAtom (Ideal.span {single k 1}) := by
  refine ⟨?_, fun I hI => ?_⟩
  · intro h
    rw [Ideal.span_singleton_eq_bot] at h
    exact single_ne_zero one_ne_zero h
  · by_contra hne
    obtain ⟨h, hhI, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hs := eq_single_of_mem_span (hI.le hhI)
    have hk : h.val k ≠ 0 := by
      intro h0
      rw [h0] at hs
      apply hh0
      rw [hs]
      exact Subtype.ext (funext fun j => by simp)
    have : single k 1 ∈ I := by
      have e : single k (h.val k)⁻¹ * h = single k 1 := by
        rw [single_mul, inv_mul_cancel₀ hk]
      rw [← e]
      exact I.mul_mem_left _ hhI
    exact hI.not_ge ((Ideal.span_singleton_le_iff_mem _).mpr this)

end R_95

/-- `RING_000095` has essential socle (left): every `δ_k ℚ` is a minimal ideal, and a nonzero
element `f` with `f k ≠ 0` generates an ideal containing `δ_k`. -/
@[dart_ring_property]
theorem P_101_left_R_95 : P_101.left R_95 := by
  intro K hK
  obtain ⟨f, hfK, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨k, hk⟩ : ∃ k, f.val k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (Subtype.ext (funext hall))
  have hmem : R_95.single k 1 ∈ K := by
    have := K.smul_mem (R_95.single k (f.val k)⁻¹) hfK
    rw [smul_eq_mul, R_95.single_mul] at this
    rwa [inv_mul_cancel₀ hk] at this
  have hsoc : R_95.single k 1 ∈ Ring.socle R_95 := by
    have : Ideal.span {R_95.single k 1} ≤ Ring.socle R_95 := by
      rw [socle_eq_sSup_atoms]
      exact le_sSup (R_95.isAtom_span_single k)
    exact this (Ideal.mem_span_singleton_self _)
  intro hbot
  have : R_95.single k 1 ∈ Ring.socle R_95 ⊓ K := ⟨hsoc, hmem⟩
  rw [hbot] at this
  exact R_95.single_ne_zero one_ne_zero this

/-- `RING_000095` has essential socle (right): `R_95` is commutative. -/
@[dart_ring_property]
theorem P_101_right_R_95 : P_101.right R_95 :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_101_left_R_95

end

section

/-- **`RING_000095 = R(ℚ, ℤ_(2))` is universally Japanese** (`PROP_000139`), "UJmin": every
prime contains the kernel of a coordinate evaluation onto `ℚ` or of the tail map onto
`S_95 ≅ ℤ_(2)` (`R_96.ker_le_of_isPrime`), and `ℚ`, `ℤ_(2)` (a localization of the
excellent ring `ℤ`) are universally Japanese. -/
@[dart_ring_property]
theorem P_139_R_95 : P_139 R_95 := by
  refine P_139_of_forall_isPrime_exists_quotient fun P hP => ?_
  rcases R_96.ker_le_of_isPrime S_95 P with ⟨i, hi⟩ | h
  · exact ⟨_, hi, P_139_quotient_ker _ (EvConst.eval_surjective S_95 i) (P_139_of_field ℚ)⟩
  · exact ⟨_, h, P_139_quotient_ker _ (EvConst.tail_surjective S_95)
      (P_139_of_surjective R69toS95 R69toS95_surjective
        (P_139_of_isLocalization ℤ isGrothendieckRing_int isJ2_int m_69.primeCompl R_69))⟩

end

end DartLean
