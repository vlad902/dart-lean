module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.OsofskySmith

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Two-sided CS + Kasch + semilocal ⟹ mininjective

Nicholson–Yousif, *Mininjective rings*, J. Algebra 187 (1997), Theorem 4.18 and the Proposition
4.12 / Lemma 4.13 argument behind it, in an elementwise form that needs no local idempotents.

* `mul_jacobson_eq_zero` (**`S_l ⊆ S_r`**): if `R` is left CS and right Kasch, a minimal left ideal
  `Rk` satisfies `k J = 0`.  `Rk ⊆ess Re`; a maximal right ideal `T ⊇ (1 - e)R` has a nonzero
  `c` with `c T = 0`, so `c ∈ Re` and `c J = 0`; some `r c ≠ 0` lies in `Rk`, whence `Rk = R r c`
  and `k J = 0`.
* `P_179_right_of_core`: if `R ⧸ J` is semisimple, `R` is left CS and every minimal right ideal
  `kR` has `J k = 0` (`S_r ⊆ S_l` on atoms), then `R` is right mininjective: for `kR` minimal,
  `lr(k)` is a left ideal inside `soc(_R R)` containing `Rk ⊆ess Re`, hence `lr(k) = Rk`.
* `P_179_right_of_cs_kasch` / `P_179_left_of_cs_kasch`: the two combine. -/

namespace CSKaschMinInj

open ContKasch

variable {R : Type u} [Ring R]

/-- `kR` is a minimal right ideal, elementwise. -/
def IsMinEltR (k : R) : Prop := k ≠ 0 ∧ ∀ t : R, k * t ≠ 0 → ∃ u : R, k * t * u = k

theorem isMinEltR_iff {k : R} : IsMinEltR k ↔ IsMinElt (op k) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun h' => h0 (op_injective (by simpa using h')), fun t ht => ?_⟩
    obtain ⟨t0, rfl⟩ := op_surjective t
    have ht' : k * t0 ≠ 0 := fun h' => ht (by rw [← op_mul, h', op_zero])
    obtain ⟨u, hu⟩ := h t0 ht'
    exact ⟨op u, by rw [← op_mul, ← op_mul, hu]⟩
  · rintro ⟨h0, h⟩
    refine ⟨fun h' => h0 (by rw [h', op_zero]), fun t ht => ?_⟩
    have ht' : op t * op k ≠ 0 := fun h' => ht (op_injective (by rw [op_mul, h', op_zero]))
    obtain ⟨u, hu⟩ := h (op t) ht'
    obtain ⟨u0, rfl⟩ := op_surjective u
    refine ⟨u0, op_injective ?_⟩
    rw [op_mul, op_mul, ← op_mul] at *
    simpa [op_mul, mul_assoc] using hu

/-- A nonzero principal left ideal of a left CS ring is essential in a principal summand `Re`. -/
theorem exists_idem_isEssentialIn (hcs : P_110.left R) {k : R} (hk : k ≠ 0) :
    ∃ e : R, IsIdempotentElem e ∧ IsEssentialIn (Ideal.span {k}) (Ideal.span {e}) := by
  obtain ⟨D, ⟨D', hD⟩, hess⟩ :=
    hcs (Ideal.span {k}) (fun h => hk (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  exact ⟨e, he, hess⟩

/-- **`S_l ⊆ S_r`** (on minimal left ideals) for a left CS, right Kasch ring: `Rk` minimal gives
`k J = 0`. -/
theorem mul_jacobson_eq_zero (hcs : P_110.left R) (hK : P_81.right R) {k : R} (hk : IsMinElt k)
    {j : R} (hj : j ∈ Ring.jacobson R) : k * j = 0 := by
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs hk.1
  have hke : k * e = k :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      (hess.le (Ideal.mem_span_singleton_self k))
  have hk1e : k * (1 - e) = 0 := by rw [mul_sub, hke, mul_one, sub_self]
  set T0 : Ideal Rᵐᵒᵖ := Ideal.span {op (1 - e)} with hT0def
  have hT0 : T0 ≠ ⊤ := by
    intro h
    have h1 : (1 : Rᵐᵒᵖ) ∈ T0 := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    have h2 : (1 - e) * r.unop = 1 := by
      have := congrArg unop hr
      simpa using this
    apply hk.1
    calc k = k * ((1 - e) * r.unop) := by rw [h2, mul_one]
      _ = 0 := by rw [← mul_assoc, hk1e, zero_mul]
  obtain ⟨T, hT, hle⟩ := Ideal.exists_le_maximal T0 hT0
  obtain ⟨y, hy0, hy⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch hK hT
  have hc : ∀ t ∈ T, y.unop * t.unop = 0 := fun t ht => by
    have := congrArg unop (hy t ht)
    simpa using this
  have hc1 : y.unop * (1 - e) = 0 :=
    hc (op (1 - e)) (hle (Ideal.mem_span_singleton_self _))
  have hce : y.unop * e = y.unop := by
    rw [mul_sub, mul_one, sub_eq_zero] at hc1
    exact hc1.symm
  have hcJ : y.unop * j = 0 := by
    have hJle : Ring.jacobson Rᵐᵒᵖ ≤ T := Ring.jacobson_le_of_isMaximal T
    exact hc (op j) (hJle (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj))
  have hcmem : y.unop ∈ Ideal.span {e} := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hce
  have hc0 : y.unop ≠ 0 := fun h => hy0 (unop_injective (by simpa using h))
  obtain ⟨r, hr0, hrk⟩ := exists_smul_mem_of_isEssentialIn hess hcmem hc0
  have hle2 : Ideal.span {r * y.unop} ≤ Ideal.span {k} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hrk
  have heq := (hk.isAtom.le_iff.mp hle2).resolve_left (fun h =>
    hr0 (Ideal.span_singleton_eq_bot.mp h))
  have hkm : k ∈ Ideal.span {r * y.unop} := heq ▸ Ideal.mem_span_singleton_self k
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hkm
  rw [← hs, mul_assoc, mul_assoc, hcJ, mul_zero, mul_zero]

/-- **Right mininjective from `S_r ⊆ S_l` on atoms and left CS.** -/
theorem P_179_right_of_core (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R)) (hcs : P_110.left R)
    (hF3 : ∀ k : R, IsMinEltR k → ∀ j ∈ Ring.jacobson R, j * k = 0) : P_179.right R := by
  change P_179.left Rᵐᵒᵖ
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  obtain ⟨k, rfl⟩ := op_surjective a
  obtain ⟨b0, rfl⟩ := op_surjective b
  have hk0 : op k ≠ 0 := fun h => ha.1 (by rw [h]; exact Ideal.span_singleton_eq_bot.mpr rfl)
  have hk : IsMinEltR k :=
    isMinEltR_iff.mpr (isMinElt_of_isAtom ha (Ideal.mem_span_singleton_self _) hk0)
  have hk0' : k ≠ 0 := hk.1
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs hk0'
  have hke : k * e = k :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      (hess.le (Ideal.mem_span_singleton_self k))
  have hk1e : k * (1 - e) = 0 := by rw [mul_sub, hke, mul_one, sub_self]
  -- `L = l r (k)`
  let L : Ideal R :=
    { carrier := {a : R | ∀ x : R, k * x = 0 → a * x = 0}
      zero_mem' := fun x _ => zero_mul x
      add_mem' := fun {u v} hu hv x hx => by rw [add_mul, hu x hx, hv x hx, add_zero]
      smul_mem' := fun c u hu x hx => by
        rw [smul_eq_mul, mul_assoc, hu x hx, mul_zero] }
  have hmemL : ∀ a : R, a ∈ L ↔ ∀ x : R, k * x = 0 → a * x = 0 := fun a => Iff.rfl
  have hkL : Ideal.span {k} ≤ L := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact fun x hx => by simp [hx]
  have hLe : L ≤ Ideal.span {e} := fun a ha => by
    refine (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr ?_
    have := (hmemL a).mp ha (1 - e) hk1e
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hLsoc : L ≤ Ring.socle R := fun a ha => by
    by_cases ha0 : a = 0
    · rw [ha0]; exact zero_mem _
    have hmin : IsMinEltR a := by
      refine ⟨ha0, fun t ht => ?_⟩
      have hkt : k * t ≠ 0 := fun h => ht ((hmemL a).mp ha t h)
      obtain ⟨u, hu⟩ := hk.2 t hkt
      refine ⟨u, ?_⟩
      have h1 : k * (t * u - 1) = 0 := by rw [mul_sub, ← mul_assoc, hu, mul_one, sub_self]
      have h2 := (hmemL a).mp ha _ h1
      rw [mul_sub, mul_one, sub_eq_zero] at h2
      rw [mul_assoc]; exact h2
    have := hss
    refine rightAnnihilatorIdeal_jacobson_le_socle R ?_
    exact mem_rightAnnihilatorIdeal.mpr fun j hj => hF3 a hmin j hj
  have hessL : IsEssentialIn (Ideal.span {k}) L :=
    ⟨hkL, fun K hKL hK0 => hess.2 K (hKL.trans hLe) hK0⟩
  have heqL : Ideal.span {k} = L :=
    eq_of_isEssentialIn_of_le_isSemisimpleModule (inferInstance : IsSemisimpleModule R (Ring.socle R))
      hLsoc hessL
  have hb0 : b0 ∈ L := fun x hx => by
    have := hb (op x) (by rw [← op_mul, hx, op_zero])
    have h2 := congrArg unop this
    simpa using h2
  rw [← heqL] at hb0
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hb0
  exact ⟨op s, by rw [← op_mul, hs]⟩

/-- **Right mininjective** from semilocal, left and right CS, and left Kasch. -/
theorem P_179_right_of_cs_kasch (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hcsl : P_110.left R) (hcsr : P_110.right R) (hKl : P_81.left R) : P_179.right R := by
  have hKl' : P_81.right Rᵐᵒᵖ :=
    P_81.well_defined (RingEquiv.opOp R) hKl
  refine P_179_right_of_core hss hcsl fun k hk j hj => ?_
  have := mul_jacobson_eq_zero (R := Rᵐᵒᵖ) hcsr hKl' (isMinEltR_iff.mp hk)
    (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  exact op_injective (by simpa using this)

/-- **Left mininjective** from semilocal, left and right CS, and right Kasch. -/
theorem P_179_left_of_cs_kasch (hss : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ))
    (hcsl : P_110.left R) (hcsr : P_110.right R) (hKr : P_81.right R) : P_179.left R := by
  have hcsl' : P_110.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp hcsl
  have := P_179_right_of_cs_kasch (R := Rᵐᵒᵖ) hss hcsr hcsl' hKr
  exact (RingProperty.left_iff_right_op R).mpr this

end CSKaschMinInj

end DartLean
