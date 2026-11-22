module

public import DartLean.Slop.Regular.StablyFinite
public import DartLean.Slop.QuasiFrobenius.Kasch
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Camps–Dicks: a numerical criterion for semilocal rings

R. Camps and W. Dicks, *On semilocal rings*, Israel J. Math. **81** (1993) 203–211.

* `CampsDicks.isSemisimpleRing_quotient_jacobson_of_measure` — **Camps–Dicks Theorem 1
  (e)/(f) ⟹ (a)**: if there is a bounded `μ : R → ℕ` with `μ a < μ (a - a b a)` whenever
  `1 - a b` is not a unit, then `R ⧸ J(R)` is semisimple.  The proof is the paper's: starting from
  an idempotent `ā` of `R̄ = R ⧸ J`, pick `y = b a ∈ R a \ J` with `μ y` maximal; then `R̄ ȳ` is a
  minimal left ideal, and `ā = ā c̄ ȳ + ā'` with `ā' = (a - a c b a)‾` again idempotent and
  `μ a < μ (a - a c b a)`.  By induction on `n - μ a` every idempotent of `R̄` lies in the socle,
  so `1` does.  (Mirrored from the paper's right ideals to left ideals.)
* `CampsDicks.udimIn_lt_udimIn_sup` — `udimIn A < udimIn (A ⊔ B)` for disjoint `B ≠ ⊥`.
* `CampsDicks.isSemisimpleRing_quotient_jacobson_of_udim` — **Camps–Dicks Theorem 3 (first
  part)** with the "maximum condition on summands" hypothesis specialised to finite left uniform
  dimension: if `R` has finite left uniform dimension and every left-regular element
  (`x r = 0 ⟹ x = 0`) is a unit, then `R` is semilocal.  Measure `μ r = udim l(r)`, using
  `l(a) ⊕ l(1 - a b) ≤ l(a - a b a)`.
* `CampsDicks.exists_mul_eq_one_of_kasch_right` — right Kasch: a left-regular element is right
  invertible (a maximal right ideal containing `r R` has nonzero left annihilator).
* `CampsDicks.isSemisimpleRing_quotient_jacobson_of_kasch_right` — **N&Y Prop. 5.55**: finite left
  uniform dimension + right Kasch ⟹ semilocal (right Kasch + Dedekind finiteness from finite udim
  make every left-regular element a unit).
-/

namespace DartLean

namespace CampsDicks

open MulOpposite

section Measure

variable {R : Type*} [Ring R]

/-- **Camps–Dicks, Theorem 1 (e)/(f) ⟹ (a)**: a ring carrying a bounded `ℕ`-valued function `μ`
with `μ a < μ (a - a b a)` whenever `1 - a b` is not a unit is semilocal. -/
theorem isSemisimpleRing_quotient_jacobson_of_measure (μ : R → ℕ) (n : ℕ) (hμ : ∀ r, μ r ≤ n)
    (hK : ∀ a b : R, ¬ IsUnit (1 - a * b) → μ a < μ (a - a * b * a)) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  classical
  set q : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) with hqdef
  have hq : ∀ x, q x = 0 ↔ x ∈ Ring.jacobson R := fun x => Ideal.Quotient.eq_zero_iff_mem
  have hJ : ∀ a : R, a ∉ Ring.jacobson R → ∃ c, ¬ IsUnit (1 - c * a) := by
    intro a ha
    by_contra h
    push Not at h
    refine ha (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_)
    simpa [sub_eq_add_neg] using h (-y)
  let soc : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    sSup {m | IsSimpleModule (R ⧸ Ring.jacobson R) m}
  have key : ∀ k, ∀ a : R, n - μ a = k → IsIdempotentElem (q a) → q a ∈ soc := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro a hk hidem
    by_cases ha : a ∈ Ring.jacobson R
    · rw [(hq a).2 ha]; exact zero_mem _
    obtain ⟨y, ⟨⟨b, rfl⟩, hyJ⟩, hmax⟩ := (measure fun y => n - μ y).wf.has_min
      {y | (∃ b, y = b * a) ∧ y ∉ Ring.jacobson R} ⟨a, ⟨1, (one_mul a).symm⟩, ha⟩
    -- (1): maximality of `μ (b a)` in `R a \ J`.
    have h1 : ∀ x, ¬ IsUnit (1 - x * (b * a)) → q (b * a) * q x * q (b * a) = q (b * a) := by
      intro x hx
      have hlt := hK (b * a) x (by rwa [TauCeti.isUnit_one_sub_mul_comm])
      by_contra hne
      refine hmax (b * a - b * a * x * (b * a))
        ⟨⟨b - b * a * x * b, by noncomm_ring⟩, fun hm => hne ?_⟩ ?_
      · have := (hq _).2 hm
        simp only [map_sub, map_mul] at this
        exact (sub_eq_zero.mp this).symm
      · have := hμ (b * a - b * a * x * (b * a))
        change n - μ _ < n - μ (b * a)
        omega
    obtain ⟨c, hc⟩ := hJ (b * a) hyJ
    -- the simple left ideal `R̄ (b a)‾`
    have hsimple : IsSimpleModule (R ⧸ Ring.jacobson R)
        (Submodule.span (R ⧸ Ring.jacobson R) {q (b * a)}) := by
      rw [isSimpleModule_iff_isAtom]
      refine ⟨fun h => hyJ ((hq _).1 ?_), fun M hM => ?_⟩
      · rw [← Submodule.mem_bot (R := R ⧸ Ring.jacobson R), ← h]
        exact Submodule.mem_span_singleton_self _
      · by_contra hM0
        obtain ⟨z, hzM, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hM.le hzM)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
        have hx : x * (b * a) ∉ Ring.jacobson R := fun h => hz0 (by
          rw [smul_eq_mul, ← map_mul]; exact (hq _).2 h)
        obtain ⟨d, hd⟩ := hJ _ hx
        have h1d := h1 (d * x) (by rwa [← mul_assoc] at hd)
        refine hM.not_ge ?_
        rw [Submodule.span_singleton_le_iff_mem]
        have : (q (b * a) * q d) • (Ideal.Quotient.mk (Ring.jacobson R) x • q (b * a)) =
            q (b * a) := by
          rw [smul_eq_mul, smul_eq_mul]
          change q (b * a) * q d * (q x * q (b * a)) = _
          calc q (b * a) * q d * (q x * q (b * a)) = q (b * a) * q (d * x) * q (b * a) := by
                rw [map_mul q d x]; noncomm_ring
            _ = q (b * a) := h1d
        rw [← this]
        exact M.smul_mem _ hzM
    -- the next element `a' = a - a (c b) a`
    have hlt : μ a < μ (a - a * (c * b) * a) :=
      hK a (c * b) (by rwa [TauCeti.isUnit_one_sub_mul_comm, mul_assoc])
    set A := q a with hA
    have hAA : A * A = A := hidem
    have h1c := h1 c hc
    simp only [map_mul] at h1c
    set e := q c * q b * A with he
    have hee : e * e = e := by
      calc e * e = q c * (q b * A * q c * (q b * A)) := by rw [he]; noncomm_ring
        _ = e := by rw [h1c, he]; noncomm_ring
    have heA : e * A = e := by rw [he, mul_assoc, hAA]
    have hq' : q (a - a * (c * b) * a) = A - A * e := by
      simp only [map_sub, map_mul, he, hA]; noncomm_ring
    have hidem' : IsIdempotentElem (q (a - a * (c * b) * a)) := by
      rw [hq', IsIdempotentElem]
      calc (A - A * e) * (A - A * e) = A * A - A * A * e - A * (e * A) + A * (e * A) * e := by
            noncomm_ring
        _ = A - A * e := by rw [hAA, heA, mul_assoc A e e, hee]; abel
    have hmem' := ih (n - μ (a - a * (c * b) * a)) (by have := hμ (a - a * (c * b) * a); omega)
      _ rfl hidem'
    have hdecomp : A = (A * q c) • q (b * a) + q (a - a * (c * b) * a) := by
      rw [hq', smul_eq_mul, map_mul, he]; noncomm_ring
    rw [hdecomp]
    refine add_mem ?_ hmem'
    exact (le_sSup (s := {m : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) |
        IsSimpleModule (R ⧸ Ring.jacobson R) m}) hsimple)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h1soc : (1 : R ⧸ Ring.jacobson R) ∈ soc := by
    simpa using key _ 1 rfl (by simp [IsIdempotentElem])
  have htop : soc = ⊤ := Submodule.eq_top_iff'.2 fun x => by
    simpa using soc.smul_mem x h1soc
  exact sSup_simples_eq_top_iff_isSemisimpleModule.mp htop

end Measure

section Udim

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Adding a disjoint nonzero submodule strictly raises the uniform dimension. -/
theorem udimIn_lt_udimIn_sup (h : HasFiniteUniformDimension R M) {A B : Submodule R M}
    (hAB : Disjoint A B) (hB : B ≠ ⊥) : udimIn A < udimIn (A ⊔ B) := by
  obtain ⟨k, E, hE, hEA⟩ := exists_isUniformSum_isEssentialIn h A
  have hA : HasIndepChain k A := hE.hasIndepChain.mono hEA.le
  rw [udimIn_eq_of_isUniformSum hE hEA]
  exact (Nat.cast_lt.mpr k.lt_succ_self).trans_le
    (hasIndepChain_le_udimIn (hA.add hAB (hasIndepChain_one_iff.mpr hB)))

/-- `l(r)`, the left annihilator of `r`, as a left ideal. -/
abbrev lAnn (r : R) : Submodule R R := LinearMap.ker (LinearMap.toSpanSingleton R R r)

theorem mem_lAnn {r x : R} : x ∈ lAnn r ↔ x * r = 0 := by
  simp [lAnn, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]

/-- **Camps–Dicks, Theorem 3 (first part)**, with finite left uniform dimension in place of the
maximum condition on summands: if `R` has finite left uniform dimension and every left-regular
element (`x r = 0 ⟹ x = 0`) is a unit, then `R ⧸ J(R)` is semisimple. -/
theorem isSemisimpleRing_quotient_jacobson_of_udim (h : HasFiniteUniformDimension R R)
    (hreg : ∀ r : R, (∀ x : R, x * r = 0 → x = 0) → IsUnit r) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have hfin : ∀ X : Submodule R R, udimIn X ≠ ⊤ :=
    fun X => ne_top_of_le_ne_top (udim_ne_top h) (udimIn_le_udim X)
  refine isSemisimpleRing_quotient_jacobson_of_measure (fun r => (udimIn (lAnn r)).toNat)
    (udim R R).toNat (fun r => ENat.toNat_le_toNat (udimIn_le_udim _) (udim_ne_top h))
    fun a b hab => ?_
  have hne : lAnn (1 - a * b) ≠ ⊥ := by
    intro h0
    refine hab (hreg _ fun x hx => ?_)
    have : x ∈ lAnn (1 - a * b) := mem_lAnn.mpr hx
    rwa [h0, Submodule.mem_bot] at this
  have hdis : Disjoint (lAnn a) (lAnn (1 - a * b)) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [mem_lAnn] at hx hx'
    have : x = x * a * b := by rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at hx'; exact hx'
    rw [this, hx, zero_mul]
  have hle : lAnn a ⊔ lAnn (1 - a * b) ≤ lAnn (a - a * b * a) := by
    refine sup_le (fun x hx => ?_) fun x hx => ?_
    · rw [mem_lAnn] at hx ⊢
      rw [mul_sub, hx, ← mul_assoc, ← mul_assoc, hx, zero_mul, zero_mul, sub_zero]
    · rw [mem_lAnn] at hx ⊢
      have : a - a * b * a = (1 - a * b) * a := by noncomm_ring
      rw [this, ← mul_assoc, hx, zero_mul]
  have hlt := (udimIn_lt_udimIn_sup h hdis hne).trans_le (udimIn_mono hle)
  rw [← ENat.natCast_toNat (hfin (lAnn a)), ← ENat.natCast_toNat (hfin (lAnn (a - a * b * a)))]
    at hlt
  exact_mod_cast hlt

end Udim

section Kasch

universe u

variable {R : Type u} [Ring R]

/-- **Right Kasch: a left-regular element is right invertible.**  If `r R ≠ R`, a maximal right
ideal containing `r` has a nonzero left annihilator, which kills `r`. -/
theorem exists_mul_eq_one_of_kasch_right (hk : P_81.right R) {r : R}
    (hr : ∀ x : R, x * r = 0 → x = 0) : ∃ b : R, r * b = 1 := by
  have hk' : P_81.left Rᵐᵒᵖ := hk
  obtain ⟨b, hb⟩ := exists_mul_eq_of_kasch hk' (a := op r) (e := 1) (IsIdempotentElem.one)
    (mul_one _) fun x hx => by
      rw [one_mul]
      have := hr x.unop (by simpa using congrArg unop hx)
      simpa using congrArg op this
  exact ⟨b.unop, by simpa using congrArg unop hb⟩

/-- **Nicholson–Yousif, *Quasi-Frobenius Rings*, Prop. 5.55** (Camps–Dicks): a ring with finite
left uniform dimension that is right Kasch is semilocal. -/
theorem isSemisimpleRing_quotient_jacobson_of_kasch_right (h : HasFiniteUniformDimension R R)
    (hk : P_81.right R) : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have := StablyFinite.isStablyFiniteRing_of_hasFiniteUniformDimension h
  refine isSemisimpleRing_quotient_jacobson_of_udim h fun r hr => ?_
  obtain ⟨b, hb⟩ := exists_mul_eq_one_of_kasch_right hk hr
  exact ⟨⟨r, b, hb, mul_eq_one_symm hb⟩, rfl⟩

end Kasch

end CampsDicks

end DartLean
