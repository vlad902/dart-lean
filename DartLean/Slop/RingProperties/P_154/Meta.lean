module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_8.Meta
public import DartLean.Slop.RingProperties.P_154.Def
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.RingProperties.P_76.Meta
public import DartLean.Slop.NCAdicCompletion.Uniserial

@[expose] public section

universe u

namespace DartLean

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000154`).

`P_154` is `IsDomain R ∧ P_76.left R`, and a domain has no idempotents besides `0` and `1` (`x * (x - 1) = 0` and no zero
divisors).  A *full* idempotent cannot be `0` (that would force `1 ∈ ⊥`), so `e = 1` and the corner
`eRe` is `R` itself.  See `DartLean.MP_8_of_isDomain`.

Note the fullness hypothesis is genuinely doing work here: without it `e = 0` is legal and `0R0` is
the zero ring, which is not a domain — so the corresponding `MP_7` statement is **false** for this
property. -/
@[dart_metaproperty]
theorem MP_8_P_154 : MP_8 P_154 := MP_8_of_isDomain P_154 fun h ↦ h.1

theorem P_154_qWitness : P_154.left QWitness.{u} := by
  refine ⟨inferInstance, fun I J => ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top I with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000154`).

`P_154 = IsDomain ∧ P_76`, and both halves localize: the domain half exactly as in `MP_9_P_8`,
the chain-ring half by the extended-ideal bridge `ideal_le_total_localization`.  A localization
of a valuation domain is a valuation domain — Bourbaki, *Commutative Algebra* VI §1. -/
@[dart_metaproperty]
theorem MP_9_P_154 : MP_9 P_154 := by
  dsimp [MP_9, P_154, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hdom, hchain⟩ := h
  have := hdom
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _
      (le_nonZeroDivisors_of_nontrivial_localization S),
    ideal_le_total_localization S hchain⟩

/-! ### The centre (`MP_10`) -/

/-- **The cofactor between two central elements of a domain is itself central.**

If `a = r * b` in a domain with `a`, `b` central and `b ≠ 0`, then `r` is central: for every `x`,
`x * r * b = x * a = a * x = r * b * x = r * x * b`, and `b` can be cancelled.

This is the whole content of `MP_10_P_154`, and it is exactly the step that is *unavailable* for
`P_76` (uniserial) in general, where `b` may be a zero divisor — which is why `MP_10 P_76` is still
open while `MP_10 P_154` closes in ten lines. -/
theorem P154.mem_center_of_mul_eq {R : Type u} [Ring R] [IsDomain R] {r b : R}
    (hb : b ∈ Subring.center R) (hb0 : b ≠ 0) {a : R} (ha : a ∈ Subring.center R)
    (hab : a = r * b) : r ∈ Subring.center R := by
  rw [Subring.mem_center_iff]
  intro x
  have h1 : x * a = a * x := Subring.mem_center_iff.mp ha x
  have h2 : (x * r) * b = (r * x) * b := by
    calc (x * r) * b = x * (r * b) := by rw [mul_assoc]
      _ = x * a := by rw [hab]
      _ = a * x := h1
      _ = (r * b) * x := by rw [hab]
      _ = r * (b * x) := by rw [mul_assoc]
      _ = r * (x * b) := by rw [Subring.mem_center_iff.mp hb x]
      _ = (r * x) * b := by rw [mul_assoc]
  exact mul_right_cancel₀ hb0 h2

/-- **`MP_10` (centre) for `PROP_000154` (uniserial domain)** — DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000154`).

`P_154 = IsDomain ∧ P_76.left`.  The domain half is `MP_10_P_8`; the chain half is the
"central cofactor" observation `P154.mem_center_of_mul_eq` plus the standard reduction of
chain-ness of a *commutative* ring to its **principal** ideals:

* given ideals `I ⊄ J` of `Z(R)`, pick `a ∈ I ∖ J` (so `a ≠ 0`, since `0 ∈ J`) and let `b ∈ J`;
* `R` uniserial compares the left ideals `R a` and `R b`;
* if `R b ≤ R a` then `b = r * a` with `r` **central** (cancel the nonzero central `a`), so
  `b ∈ I`;
* if `R a ≤ R b` then `b ≠ 0` (else `a = 0`) and `a = r * b` with `r` central, so `a ∈ J`,
  contradicting the choice of `a`.

Hence `J ≤ I`.  This is precisely the "Case 1 (chain domains and total valuation rings)"
for `MP_10 P_76`, but with the Ore-localization detour (`Z(R) = R ∩ Z(Frac R)`) removed — the
quotient division ring is never needed, one cancellation in `R` suffices.
Bourbaki, *Commutative Algebra* VI §1; Brungs, *Rings with a distributive lattice of right
ideals*, J. Algebra **40** (1976) 392-400. -/
@[dart_metaproperty]
theorem MP_10_P_154 : MP_10 P_154 := by
  dsimp [MP_10, P_154, RingProperty.left]
  intro R _ h
  obtain ⟨hdom, hchain⟩ := h
  have hdom' := hdom
  have hdomC : IsDomain (Subring.center R) := MP_10_P_8 (R := R) hdom
  refine ⟨hdomC, fun I J => ?_⟩
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  refine Or.inr fun b hb => ?_
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hIJ
  have ha0 : (a : R) ≠ 0 := by
    intro h0
    have ha : a = 0 := Subtype.ext h0
    exact haJ (ha ▸ J.zero_mem)
  rcases hchain (Ideal.span {(a : R)}) (Ideal.span {(b : R)}) with hle | hle
  · -- `R a ≤ R b`: then `a ∈ J`, contradiction.
    exfalso
    have hmem : (a : R) ∈ Ideal.span {(b : R)} :=
      hle (Submodule.mem_span_singleton_self _)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hb0 : (b : R) ≠ 0 := by
      intro h0
      exact ha0 (by simpa [h0] using hr.symm)
    have hrc : r ∈ Subring.center R :=
      P154.mem_center_of_mul_eq b.property hb0 a.property (by simpa [smul_eq_mul] using hr.symm)
    exact haJ (by
      have : (⟨r, hrc⟩ : Subring.center R) * b = a := by
        apply Subtype.ext; simpa [smul_eq_mul] using hr
      simpa [this] using J.mul_mem_left ⟨r, hrc⟩ hb)
  · -- `R b ≤ R a`: then `b ∈ I`.
    have hmem : (b : R) ∈ Ideal.span {(a : R)} :=
      hle (Submodule.mem_span_singleton_self _)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hrc : r ∈ Subring.center R :=
      P154.mem_center_of_mul_eq a.property ha0 b.property (by simpa [smul_eq_mul] using hr.symm)
    have : (⟨r, hrc⟩ : Subring.center R) * a = b := by
      apply Subtype.ext; simpa [smul_eq_mul] using hr
    simpa [this] using I.mul_mem_left ⟨r, hrc⟩ haI

/-- **`I`-adic completions (`MP_13`) — TRUE.**  DaRT-unrecorded.  Left uniseriality passes to
`R̂` (`MP_13_P_76`), and the completion of a left uniserial domain at a proper two-sided ideal is a
domain (`NCAdicCompletion.Uniserial.isDomain_of_uniserial`: lifts `X ∉ Iᵃ`, `Y ∉ Iᵇ` of nonzero
levels satisfy `I^{b+a} = Iᵇ Iᵃ ⊆ Iᵇ X`, so `Y X ∈ I^{b+a}` would give `Y ∈ Iᵇ` after cancelling
`X`). -/
@[dart_metaproperty]
theorem MP_13_P_154 : MP_13 P_154 := by
  intro R _ I _ hI hR
  obtain ⟨_, h76⟩ := hR
  exact ⟨NCAdicCompletion.Uniserial.isDomain_of_uniserial I h76 hI, MP_13_P_76 I hI h76⟩


end DartLean
