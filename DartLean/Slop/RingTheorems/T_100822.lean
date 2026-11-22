module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.CSContinuous.Continuous


@[expose] public section

universe u

namespace DartLean

/-! # `T_100822` — quasi-continuous (L) ∧ π-regular ⟹ continuous (L)

**Citation** (`T_100822/CITE.yaml`, local `PUB.yaml`): S. H. Mohamed, B. J. Müller, *Continuous
and Discrete Modules*, LMS Lecture Note Series 147, CUP 1990, **Lemma 3.14**: a quasi-continuous
module `M` is continuous iff every monomorphism `M → M` with essential image is an isomorphism.

**Proof.**  Lemma 3.14 is `QCTypes.isSummand_of_equiv` (`DartLean/Slop/CSContinuous/QuasiContinuousTypes.lean`), run
on the square-free / quasi-injective decomposition of Mohamed–Müller §2.5 instead of their type
decomposition. At `M = _R R` the monomorphisms with essential image are `r ↦ r c` with `l(c) = 0`
and `R c` essential (`essMonoOnto_of`). π-regularity makes such a `c` a unit (`isUnit_of_P_46`):
`cⁿ x cⁿ = cⁿ` and `l(cⁿ) = 0` give `cⁿ x = 1`, so `c b = 1` with `b = cⁿ⁻¹ x`. Then `g = b c` is
idempotent with `R c = R g`, and `R c` essential forces `g = 1`. π-regular rings need not be
Dedekind-finite (the opposite of `End` of an infinite-dimensional vector space is left
self-injective and regular), so the general form of Lemma 3.14 is needed, not the
Dedekind-finite one of `QCC2`.

π-regularity is left-right symmetric
(`P_46` is a `SymmetricRingProperty`), so the mirror `T_100822_right` is the same statement at
`Rᵐᵒᵖ`.
-/

namespace T100822

variable {R : Type u} [Ring R]

/-- At `M = _R R` the monomorphisms with essential image are the right multiplications by
`c` with `l(c) = 0` and `R c` essential. -/
theorem essMonoOnto_of (hmono : ∀ c : R, (∀ y : R, y * c = 0 → y = 0) →
    IsEssential (Ideal.span {c} : Ideal R) → IsUnit c) : QCTypes.EssMonoOnto R R := by
  intro h hinj hess
  have hx : ∀ x : R, h x = x * h 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hrange : LinearMap.range h = Ideal.span {h 1} := by
    ext z
    rw [Ideal.mem_span_singleton', LinearMap.mem_range]
    exact ⟨fun ⟨x, hxz⟩ => ⟨x, (hx x).symm.trans hxz⟩, fun ⟨x, hxz⟩ => ⟨x, (hx x).trans hxz⟩⟩
  obtain ⟨u, hu⟩ := hmono (h 1) (fun y hy => hinj (by rw [hx, hy, map_zero])) (hrange ▸ hess)
  intro z
  refine ⟨z * (u⁻¹ : Rˣ), ?_⟩
  rw [hx, ← hu, mul_assoc, Units.inv_mul, mul_one]

/-- **Mohamed–Müller Lemma 3.14 for `_R R`**: a left quasi-continuous ring in which every `c` with
`l(c) = 0` and `R c` essential is a unit satisfies left C2 (`QCTypes.isSummand_of_equiv`). -/
theorem isC2Ring_of_P_109_of_essMono (h109 : P_109.left R)
    (hmono : ∀ c : R, (∀ y : R, y * c = 0 → y = 0) → IsEssential (Ideal.span {c} : Ideal R) →
      IsUnit c) : IsC2Ring R := fun _ _ hD ⟨φ⟩ =>
  QCTypes.isSummand_of_equiv (QuasiContIC.isQC_of_P_109 h109) (essMonoOnto_of hmono) hD φ

/-- In a π-regular ring, `l(c) = 0` and `R c` essential make `c` a unit. -/
theorem isUnit_of_P_46 (h46 : P_46 R) (c : R) (hc : ∀ y : R, y * c = 0 → y = 0)
    (hess : IsEssential (Ideal.span {c} : Ideal R)) : IsUnit c := by
  obtain ⟨x, n, hn, hx⟩ := h46 c
  have hpow : ∀ k : ℕ, ∀ y : R, y * c ^ k = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; exact ih y (hc _ (by rw [mul_assoc, ← pow_succ, hy]))
  have h1 : c ^ n * x = 1 := by
    have := hpow n (c ^ n * x - 1) (by rw [sub_mul, one_mul, hx, sub_self])
    exact sub_eq_zero.mp this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set b : R := c ^ m * x with hb
  have hcb : c * b = 1 := by rw [hb, ← mul_assoc, ← pow_succ', h1]
  have hbc : b * c = 1 := by
    by_contra hne
    have hK : (Ideal.span {1 - b * c} : Ideal R) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, sub_eq_zero]; exact fun h => hne h.symm
    apply hess _ hK
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hz2
    have hcg : c * (b * c) = c := by rw [← mul_assoc, hcb, one_mul]
    have : r * c * (b * c) = 0 := by
      rw [← hs]
      calc s * (1 - b * c) * (b * c) = s * (b * c - b * (c * b) * c) := by noncomm_ring
        _ = 0 := by rw [hcb, mul_one, sub_self, mul_zero]
    rw [mul_assoc, hcg] at this
    rw [this]; exact Submodule.zero_mem _
  exact ⟨⟨c, b, hcb, hbc⟩, rfl⟩

end T100822

variable {R : Type u} [Ring R]

/-- **T_100822** (matching `T_100822/LOG.yaml`, side codes `2:109 ∧ 0:46 ⟹ 2:92`):
*left quasi-continuous ∧ π-regular ⟹ left continuous.* -/
@[dart_ring_theorem]
theorem T_100822 : P_109.left R ∧ P_46 R → P_92.left R := fun ⟨h109, h46⟩ =>
  ⟨h109.1, T100822.isC2Ring_of_P_109_of_essMono h109 (T100822.isUnit_of_P_46 h46)⟩

/-- The mirror of **T_100822**: *right quasi-continuous ∧ π-regular ⟹ right continuous.* -/
theorem T_100822_right : P_109.right R ∧ P_46 R → P_92.right R := fun ⟨h109, h46⟩ =>
  T_100822 (R := Rᵐᵒᵖ) ⟨h109, P_46.symmetric h46⟩

end DartLean
