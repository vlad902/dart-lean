module

public import DartLean.Slop.ChainConditions.CampsDicks
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

/-! # Camps–Dicks with a well-founded order

R. Camps and W. Dicks, *On semilocal rings*, Israel J. Math. **81** (1993) 203–211.

`DartLean/Slop/ChainConditions/CampsDicks.lean` proves Theorem 1 (e) ⟹ (a) with a *bounded `ℕ`-valued measure*.
This file proves the paper's more general **Theorem 1 (f) ⟹ (a)**, where the measure is replaced
by an arbitrary well-founded relation, and uses it to get **Theorem 3** with the ascending chain
condition on left annihilators in place of finite uniform dimension.

* `CampsDicks.isSemisimpleRing_quotient_jacobson_of_wf` — **Camps–Dicks Theorem 1 (f) ⟹ (a)**:
  a well-founded relation `≺` on `R` with `a - a b a ≺ a` whenever `1 - a b` is not a unit forces
  `R ⧸ J(R)` to be semisimple.
* `CampsDicks.lAnn_lt_lAnn_sub` — if every left-regular element is a unit and `1 - a b` is not a
  unit, then `l(a) < l(a - a b a)` (`l(a) ⊕ l(1 - a b) ≤ l(a - a b a)`, `l(1 - a b) ≠ 0`).
* `CampsDicks.isSemisimpleRing_quotient_jacobson_of_P89_P83` — **Camps–Dicks Theorem 3** (first
  part) with the maximum condition on summands supplied by ACC on left annihilators
  (`P_89.left`): `P_89.left R ∧ P_83.left R ⟹ R` semilocal.
-/

namespace DartLean

namespace CampsDicks

section WF

variable {R : Type*} [Ring R]

/-- **Camps–Dicks, Theorem 1 (f) ⟹ (a)**: if `≺` is a well-founded relation on `R` with
`a - a b a ≺ a` whenever `1 - a b` is not a unit, then `R ⧸ J(R)` is semisimple.  Same proof as
`isSemisimpleRing_quotient_jacobson_of_measure`, with well-founded induction in place of induction
on `n - μ a`. -/
theorem isSemisimpleRing_quotient_jacobson_of_wf (rel : R → R → Prop) (hwf : WellFounded rel)
    (hK : ∀ a b : R, ¬ IsUnit (1 - a * b) → rel (a - a * b * a) a) :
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
  have key : ∀ a : R, IsIdempotentElem (q a) → q a ∈ soc := by
    intro a
    induction a using hwf.induction with
    | _ a ih =>
    intro hidem
    by_cases ha : a ∈ Ring.jacobson R
    · rw [(hq a).2 ha]; exact zero_mem _
    obtain ⟨y, ⟨⟨b, rfl⟩, hyJ⟩, hmax⟩ := hwf.has_min
      {y | (∃ b, y = b * a) ∧ y ∉ Ring.jacobson R} ⟨a, ⟨1, (one_mul a).symm⟩, ha⟩
    -- (1): minimality of `b a` in `R a \ J`.
    have h1 : ∀ x, ¬ IsUnit (1 - x * (b * a)) → q (b * a) * q x * q (b * a) = q (b * a) := by
      intro x hx
      have hlt := hK (b * a) x (by rwa [TauCeti.isUnit_one_sub_mul_comm])
      by_contra hne
      refine hmax (b * a - b * a * x * (b * a))
        ⟨⟨b - b * a * x * b, by noncomm_ring⟩, fun hm => hne ?_⟩ hlt
      have := (hq _).2 hm
      simp only [map_sub, map_mul] at this
      exact (sub_eq_zero.mp this).symm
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
    have hlt : rel (a - a * (c * b) * a) a :=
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
    have hmem' := ih _ hlt hidem'
    have hdecomp : A = (A * q c) • q (b * a) + q (a - a * (c * b) * a) := by
      rw [hq', smul_eq_mul, map_mul, he]; noncomm_ring
    rw [hdecomp]
    refine add_mem ?_ hmem'
    exact (le_sSup (s := {m : Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) |
        IsSimpleModule (R ⧸ Ring.jacobson R) m}) hsimple)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h1soc : (1 : R ⧸ Ring.jacobson R) ∈ soc := by
    simpa using key 1 (by simp [IsIdempotentElem])
  have htop : soc = ⊤ := Submodule.eq_top_iff'.2 fun x => by
    simpa using soc.smul_mem x h1soc
  exact sSup_simples_eq_top_iff_isSemisimpleModule.mp htop

/-- **The left annihilator descent** (Camps–Dicks, proof of Theorem 1 (d) ⟹ (f)): if every
left-regular element is a unit and `1 - a b` is not a unit, then `l(a) < l(a - a b a)`, since
`l(a) ⊕ l(1 - a b) ≤ l(a - a b a)` and `l(1 - a b) ≠ 0`. -/
theorem lAnn_lt_lAnn_sub (hreg : P_83.toPred R) {a b : R} (hab : ¬ IsUnit (1 - a * b)) :
    lAnn a < lAnn (a - a * b * a) := by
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
  have h1 : lAnn a ≤ lAnn (a - a * b * a) := fun x hx => by
    rw [mem_lAnn] at hx ⊢
    rw [mul_sub, hx, ← mul_assoc, ← mul_assoc, hx, zero_mul, zero_mul, sub_zero]
  have h2 : lAnn (1 - a * b) ≤ lAnn (a - a * b * a) := fun x hx => by
    rw [mem_lAnn] at hx ⊢
    have : a - a * b * a = (1 - a * b) * a := by noncomm_ring
    rw [this, ← mul_assoc, hx, zero_mul]
  refine lt_of_le_of_ne h1 fun heq => hne ?_
  rw [← heq] at h2
  exact eq_bot_iff.mpr fun x hx => (Submodule.disjoint_def.mp hdis) x (h2 hx) hx

end WF

section ACC

universe u

variable {R : Type u} [Ring R]

/-- ACC on left annihilators (`P_89.left`) makes "strictly larger left annihilator of an element"
a well-founded relation on `R`. -/
theorem wellFounded_lAnn_gt (h : P_89.left R) :
    WellFounded (fun x y : R => lAnn y < lAnn x) := by
  have hwf := wellFoundedGT_leftAnnihilatorPoset h
  let f : R → LeftAnnihilatorPoset R := fun r => ⟨leftAnnihilator {r}, {r}, rfl⟩
  have hf : ∀ r : R, (f r : Ideal R) = lAnn r := fun r => by
    ext x; simp [f]
  refine (InvImage.wf f hwf).mono fun x y hxy => ?_
  change (f y : Ideal R) < f x
  rw [hf, hf]; exact hxy

/-- **Camps–Dicks, Theorem 3** (first part), with the maximum condition on summands for left
annihilators of elements supplied by ACC on left annihilators: if `R` has ACC on left annihilators
and every left-regular element (`x r = 0 ⟹ x = 0`) is a unit, then `R ⧸ J(R)` is semisimple. -/
theorem isSemisimpleRing_quotient_jacobson_of_P89_P83 (h89 : P_89.left R) (h83 : P_83.left R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  isSemisimpleRing_quotient_jacobson_of_wf _ (wellFounded_lAnn_gt h89) fun _ _ hab =>
    lAnn_lt_lAnn_sub h83 hab

end ACC

end CampsDicks

end DartLean
