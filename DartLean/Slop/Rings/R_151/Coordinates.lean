module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Rings.R_151.Def
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

@[expose] public section

open NumberField IsDedekindDomain

namespace DartLean

/-! # Coordinate idempotents of the adele ring `𝔸_ℚ`

`R_151 = AdeleRing ℤ ℚ = InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ`, and both factors are built
out of **fields** — a plain product `∏_{v ∣ ∞} ℚ_v` on the left, a restricted product `∏'_v ℚ_v`
on the right.  Consequently every nonzero adele `x` can be multiplied into a *coordinate
idempotent*: the adele which is `1` at a single place where `x` is nonzero and `0` everywhere else
(`exists_mul_eq_coordIdem`).  Each such idempotent generates a **minimal** ideal
(`isAtom_span_finIdem` / `isAtom_span_infIdem`), because a nonzero element of `e·𝔸` has a single
nonzero coordinate, which can be inverted.

This one construction settles three of DART's cells for `RING_000151`: `PROP_000039`
(orthogonally finite, `false`), `PROP_000048` (`I₀`, `true` — using `J(𝔸_ℚ) = 0`), and
`PROP_000101` (essential socle, `true`; the socle is `ℝ ⊕ (⊕_p ℚ_p)`, exactly the ideal generated
by these idempotents). -/

namespace R_151

/-- `𝔸_ℚ` in its product form. -/
abbrev AB := InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ

/-- `R_151` *is* the product; the identity is a ring isomorphism. -/
noncomputable def equiv : R_151 ≃+* AB := RingEquiv.refl _

instance : Infinite (HeightOneSpectrum ℤ) :=
  Infinite.of_injective _ (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm.injective

open scoped Classical in
/-- The finite adele concentrated at `v`. -/
noncomputable def fsingle (v : HeightOneSpectrum ℤ) (c : v.adicCompletion ℚ) :
    FiniteAdeleRing ℤ ℚ :=
  RestrictedProduct.single (fun w : HeightOneSpectrum ℤ => w.adicCompletionIntegers ℚ) v c

open scoped Classical in
@[simp] theorem fsingle_same (v : HeightOneSpectrum ℤ) (c : v.adicCompletion ℚ) :
    fsingle v c v = c := RestrictedProduct.single_eq_same _ _ _

open scoped Classical in
theorem fsingle_of_ne {v w : HeightOneSpectrum ℤ} (h : w ≠ v) (c : v.adicCompletion ℚ) :
    fsingle v c w = 0 := RestrictedProduct.single_eq_of_ne _ _ h

open scoped Classical in
theorem mul_fsingle (x : FiniteAdeleRing ℤ ℚ) (v : HeightOneSpectrum ℤ)
    (c : v.adicCompletion ℚ) : x * fsingle v c = fsingle v (x v * c) :=
  (RestrictedProduct.mul_single _ v c x).symm

theorem fsingle_eq_zero_iff {v : HeightOneSpectrum ℤ} {c : v.adicCompletion ℚ} :
    fsingle v c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, fsingle, RestrictedProduct.single_zero]; rfl⟩
  have : fsingle v c v = (0 : FiniteAdeleRing ℤ ℚ) v := by rw [h]
  rwa [fsingle_same] at this

/-- The idempotent supported at the finite place `v`. -/
noncomputable def finIdem (v : HeightOneSpectrum ℤ) : AB := (0, fsingle v 1)

@[simp] theorem finIdem_fst (v : HeightOneSpectrum ℤ) : (finIdem v).1 = 0 := rfl
@[simp] theorem finIdem_snd (v : HeightOneSpectrum ℤ) : (finIdem v).2 = fsingle v 1 := rfl

/-- The idempotent supported at the infinite place `v`. -/
noncomputable def infIdem (v : InfinitePlace ℚ) : AB := (Pi.single v 1, 0)

@[simp] theorem infIdem_fst (v : InfinitePlace ℚ) :
    (infIdem v).1 = Pi.single v (1 : v.Completion) := rfl
@[simp] theorem infIdem_snd (v : InfinitePlace ℚ) : (infIdem v).2 = 0 := rfl

theorem prod_mul_fst (x y : AB) : (x * y).1 = x.1 * y.1 := rfl
theorem prod_mul_snd (x y : AB) : (x * y).2 = x.2 * y.2 := rfl

theorem inf_mul_apply (f g : InfiniteAdeleRing ℚ) (w : InfinitePlace ℚ) :
    (f * g) w = f w * g w := rfl

theorem finIdem_isIdempotentElem (v : HeightOneSpectrum ℤ) : IsIdempotentElem (finIdem v) := by
  refine Prod.ext (by simp []) ?_
  rw [prod_mul_snd, finIdem_snd, mul_fsingle, fsingle_same, one_mul]

theorem finIdem_ne_zero (v : HeightOneSpectrum ℤ) : finIdem v ≠ 0 := by
  intro h
  exact one_ne_zero (fsingle_eq_zero_iff.mp (congrArg Prod.snd h))

theorem infIdem_isIdempotentElem (v : InfinitePlace ℚ) : IsIdempotentElem (infIdem v) := by
  refine Prod.ext ?_ (by simp [])
  rw [prod_mul_fst, infIdem_fst]
  funext w
  rw [inf_mul_apply]
  rcases eq_or_ne w v with rfl | h
  · rw [Pi.single_eq_same, one_mul]
  · rw [Pi.single_eq_of_ne h, mul_zero]

theorem infIdem_ne_zero (v : InfinitePlace ℚ) : infIdem v ≠ 0 := by
  intro h
  have h2 : (infIdem v).1 v = (0 : AB).1 v := by rw [h]
  rw [infIdem_fst, Pi.single_eq_same] at h2
  exact one_ne_zero h2

/-- Orthogonality of the finite-place idempotents. -/
theorem finIdem_mul_of_ne {v w : HeightOneSpectrum ℤ} (h : v ≠ w) :
    finIdem v * finIdem w = 0 := by
  refine Prod.ext (by simp []) ?_
  rw [prod_mul_snd, finIdem_snd, finIdem_snd, mul_fsingle, fsingle_of_ne (Ne.symm h), zero_mul]
  exact fsingle_eq_zero_iff.mpr rfl

/-- **Every nonzero adele can be multiplied into a coordinate idempotent.** -/
theorem exists_mul_eq_coordIdem {x : AB} (hx : x ≠ 0) :
    (∃ (v : HeightOneSpectrum ℤ) (y : AB), x * y = finIdem v) ∨
      (∃ (v : InfinitePlace ℚ) (y : AB), x * y = infIdem v) := by
  rcases eq_or_ne x.1 0 with h1 | h1
  · refine Or.inl ?_
    have h2 : x.2 ≠ 0 := fun hc => hx (Prod.ext h1 hc)
    obtain ⟨v, hv⟩ : ∃ v, x.2 v ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h2 (DFunLike.coe_injective (funext fun w => hc w))
    refine ⟨v, (0, fsingle v (x.2 v)⁻¹), Prod.ext (by simp [h1]) ?_⟩
    rw [prod_mul_snd, mul_fsingle, mul_inv_cancel₀ hv, finIdem_snd]
  · refine Or.inr ?_
    obtain ⟨v, hv⟩ : ∃ v, x.1 v ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h1 (funext hc)
    refine ⟨v, (Pi.single v (x.1 v)⁻¹, 0), Prod.ext ?_ (by simp [])⟩
    funext w
    change x.1 w * Pi.single v (x.1 v)⁻¹ w = Pi.single v (1 : v.Completion) w
    rcases eq_or_ne w v with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_inv_cancel₀ hv]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

/-- A nonzero element of `e·𝔸` (`e` a finite coordinate idempotent) generates `e`. -/
theorem exists_mul_eq_finIdem_of_mem {v : HeightOneSpectrum ℤ} {z : AB}
    (hz : z ∈ Ideal.span {finIdem v}) (hz0 : z ≠ 0) : ∃ y : AB, z * y = finIdem v := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h1 : (r * finIdem v).1 = 0 := by rw [prod_mul_fst, finIdem_fst, mul_zero]
  have hsnd : (r * finIdem v).2 = fsingle v (r.2 v) := by
    rw [prod_mul_snd, finIdem_snd, mul_fsingle, mul_one]
  have hv : r.2 v ≠ 0 := by
    intro hc
    refine hz0 (Prod.ext h1 ?_)
    rw [hsnd, hc]
    exact fsingle_eq_zero_iff.mpr rfl
  refine ⟨(0, fsingle v (r.2 v)⁻¹), Prod.ext ?_ ?_⟩
  · rw [prod_mul_fst, h1, zero_mul, finIdem_fst]
  · rw [prod_mul_snd, hsnd, finIdem_snd, mul_fsingle, fsingle_same, mul_inv_cancel₀ hv]

/-- A nonzero element of `e·𝔸` (`e` an infinite coordinate idempotent) generates `e`. -/
theorem exists_mul_eq_infIdem_of_mem {v : InfinitePlace ℚ} {z : AB}
    (hz : z ∈ Ideal.span {infIdem v}) (hz0 : z ≠ 0) : ∃ y : AB, z * y = infIdem v := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h2 : (r * infIdem v).2 = 0 := by rw [prod_mul_snd, infIdem_snd, mul_zero]
  have hcoord : ∀ w, w ≠ v → (r * infIdem v).1 w = 0 := by
    intro w hw
    change r.1 w * Pi.single v (1 : v.Completion) w = 0
    rw [Pi.single_eq_of_ne hw, mul_zero]
  have hval : (r * infIdem v).1 v = r.1 v := by
    change r.1 v * Pi.single v (1 : v.Completion) v = r.1 v
    rw [Pi.single_eq_same, mul_one]
  have h1 : r.1 v ≠ 0 := by
    intro hc
    refine hz0 (Prod.ext (funext fun w => ?_) h2)
    rcases eq_or_ne w v with rfl | hw
    · rw [hval, hc]; rfl
    · rw [hcoord w hw]; rfl
  refine ⟨(Pi.single v (r.1 v)⁻¹, 0), Prod.ext ?_ ?_⟩
  · funext w
    change (r * infIdem v).1 w * Pi.single v (r.1 v)⁻¹ w = Pi.single v (1 : v.Completion) w
    rcases eq_or_ne w v with rfl | hw
    · rw [hval, Pi.single_eq_same, Pi.single_eq_same, mul_inv_cancel₀ h1]
    · simp [hcoord w hw, Pi.single_eq_of_ne hw]
  · rw [prod_mul_snd, h2, zero_mul, infIdem_snd]

private theorem isAtom_of (e : AB) (he : e ≠ 0)
    (hgen : ∀ z ∈ Ideal.span {e}, z ≠ 0 → ∃ y : AB, z * y = e) :
    IsAtom (Ideal.span {e} : Ideal AB) := by
  constructor
  · intro hc
    exact he ((Submodule.eq_bot_iff _).mp hc e (Ideal.subset_span rfl))
  · intro q hq
    by_contra hqb
    obtain ⟨z, hzq, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqb
    obtain ⟨y, hy⟩ := hgen z (le_of_lt hq hzq) hz0
    exact absurd
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hy ▸ Ideal.mul_mem_right y q hzq)))
      (not_le_of_gt hq)

theorem isAtom_span_finIdem (v : HeightOneSpectrum ℤ) :
    IsAtom (Ideal.span {finIdem v} : Ideal AB) :=
  isAtom_of _ (finIdem_ne_zero v) fun _ hz hz0 => exists_mul_eq_finIdem_of_mem hz hz0

theorem isAtom_span_infIdem (v : InfinitePlace ℚ) :
    IsAtom (Ideal.span {infIdem v} : Ideal AB) :=
  isAtom_of _ (infIdem_ne_zero v) fun _ hz hz0 => exists_mul_eq_infIdem_of_mem hz hz0

theorem finIdem_mem_socle (v : HeightOneSpectrum ℤ) : finIdem v ∈ Ring.socle AB := by
  have h : (Ideal.span {finIdem v} : Ideal AB) ≤ Ring.socle AB := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup (isAtom_span_finIdem v)
  exact h (Ideal.mem_span_singleton_self _)

theorem infIdem_mem_socle (v : InfinitePlace ℚ) : infIdem v ∈ Ring.socle AB := by
  have h : (Ideal.span {infIdem v} : Ideal AB) ≤ Ring.socle AB := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup (isAtom_span_infIdem v)
  exact h (Ideal.mem_span_singleton_self _)

end R_151

end DartLean
