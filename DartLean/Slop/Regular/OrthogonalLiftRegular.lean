module

public import DartLean.Slop.Annihilators.HereditaryBaerOrthFinite
public import DartLean.Slop.Annihilators.Rickart
public import DartLean.Slop.Regular.VonNeumannRegular
public import TauCeti.RingTheory.Idempotents.Primitive.Basic


@[expose] public section

universe u

namespace DartLean

/-! # Lifting orthogonal idempotents in a regular ring; Osofsky's lemma along a surjection

* `OrthLift.exists_lift_corner` — in a von Neumann regular ring `S`, an element `x ∈ uSu`
  (`u` idempotent) that is idempotent modulo the kernel of a ring map `ψ` lifts to an idempotent
  `e ∈ uSu` with `ψ e = ψ x`.  Explicitly `e = x + (x - x²) y'` with `x y' x = x`, `y' ∈ uSu`.
* `OrthLift.exists_orthogonal_lift` — along a surjection `ψ : S ↠ C` from a regular ring, every
  `ℕ`-indexed orthogonal family of idempotents of `C` lifts to an orthogonal family of
  idempotents of `S` (lift one at a time inside the corner `u S u`, `u = 1 - e₀ - ⋯ - eₙ₋₁`).
* `OrthLift.P_39_of_surjective` — **Osofsky's lemma along a surjection**: if `S` is regular and
  Baer and `ψ : S ↠ C` is surjective with `C` left hereditary, then `C` is orthogonally finite.
  (Lift an infinite orthogonal family of `C` to `S`, take `f_A` with `S f_A = l({eⱼ}_{j ∉ A})`
  from the Baer property of `S`, push everything to `C` and apply
  `OsofskyHered.false_of_injective_quotient` in `C`.)
* `OrthLift.isNoetherianRing_of_orthogonallyFinite` and
  `OrthLift.isSemisimpleRing_of_orthogonallyFinite` — a regular orthogonally finite ring is left
  Noetherian, hence semisimple (a maximal principal left ideal inside `L`, chosen by
  `exists_minimal_of_orthogonallyFinite`, is all of `L`).
-/

namespace OrthLift

section Lift

variable {S C : Type u} [Ring S] [Ring C]

/-- **Lifting an idempotent inside a corner** of a regular ring. -/
theorem exists_lift_corner (hreg : IsVonNeumannRegular S) (ψ : S →+* C) {u x : S}
    (hu : IsIdempotentElem u) (hux : u * x = x) (hxu : x * u = x) (hx : ψ (x * x) = ψ x) :
    ∃ e : S, IsIdempotentElem e ∧ u * e = e ∧ e * u = e ∧ ψ e = ψ x := by
  obtain ⟨y, hy⟩ := hreg x
  set y' := u * y * u with hy'
  have hxyx : x * y' * x = x := by
    rw [hy']
    calc x * (u * y * u) * x = (x * u) * y * (u * x) := by noncomm_ring
      _ = x := by rw [hxu, hux, ← hy]
  set f := x * y' with hf
  have hff : f * f = f := by
    rw [hf]
    calc x * y' * (x * y') = (x * y' * x) * y' := by noncomm_ring
      _ = x * y' := by rw [hxyx]
  set a := f * x * (1 - f) with ha
  have hfa : f * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hff]
  have haf : a * f = 0 := by
    rw [ha, mul_assoc, sub_mul, one_mul, hff, sub_self, mul_zero]
  have haa : a * a = 0 := by
    calc a * a = (a * f) * x * (1 - f) := by rw [ha]; noncomm_ring
      _ = 0 := by rw [haf, zero_mul, zero_mul]
  have hfx : f * x = x := by rw [hf, hxyx]
  have he : x + (x - x * x) * y' = f + a := by
    rw [ha, hfx, hf]; noncomm_ring
  refine ⟨x + (x - x * x) * y', ?_, ?_, ?_, ?_⟩
  · change (x + (x - x * x) * y') * (x + (x - x * x) * y') = x + (x - x * x) * y'
    rw [he]
    calc (f + a) * (f + a) = f * f + f * a + a * f + a * a := by noncomm_ring
      _ = f + a := by rw [hff, hfa, haf, haa]; abel
  · have h1 : u * y' = y' := by rw [hy', ← mul_assoc, ← mul_assoc, hu.eq]
    calc u * (x + (x - x * x) * y') = u * x + (u * x - u * x * x) * y' := by noncomm_ring
      _ = _ := by rw [hux]
  · have h1 : y' * u = y' := by rw [hy', mul_assoc, hu.eq]
    calc (x + (x - x * x) * y') * u = x * u + (x - x * x) * (y' * u) := by noncomm_ring
      _ = _ := by rw [hxu, h1]
  · rw [map_add, map_mul, map_sub, hx, sub_self, zero_mul, add_zero]

/-- **Countable orthogonal families of idempotents lift** along a surjection from a regular
ring. -/
theorem exists_orthogonal_lift (hreg : IsVonNeumannRegular S) (ψ : S →+* C)
    (hψ : Function.Surjective ψ) {c : ℕ → C} (hc : OrthogonalIdempotents c) :
    ∃ e : ℕ → S, OrthogonalIdempotents e ∧ ∀ n, ψ (e n) = c n := by
  classical
  choose a ha using fun n => hψ (c n)
  -- the next idempotent, given the running sum `E`
  have hstep : ∀ (n : ℕ) (E : S), ∃ e : S, (IsIdempotentElem E →
      (∀ i < n, True) → ψ E = ∑ i ∈ Finset.range n, c i →
      IsIdempotentElem e ∧ (1 - E) * e = e ∧ e * (1 - E) = e ∧ ψ e = c n) := by
    intro n E
    by_cases hE : IsIdempotentElem E ∧ ψ E = ∑ i ∈ Finset.range n, c i
    · obtain ⟨hEi, hEψ⟩ := hE
      have hu : IsIdempotentElem (1 - E) := hEi.one_sub
      set x := (1 - E) * a n * (1 - E)
      have hψu : ψ (1 - E) = 1 - ∑ i ∈ Finset.range n, c i := by rw [map_sub, map_one, hEψ]
      have hsum_c : (∑ i ∈ Finset.range n, c i) * c n = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun i hi => hc.ortho (by simp at hi; omega)
      have hc_sum : c n * (∑ i ∈ Finset.range n, c i) = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun i hi => hc.ortho (by simp at hi; omega)
      have hψx : ψ x = c n := by
        simp only [x, map_mul, hψu, ha]
        rw [sub_mul, one_mul, hsum_c, sub_zero, mul_sub, mul_one, hc_sum, sub_zero]
      have hux : (1 - E) * x = x := by simp only [x, ← mul_assoc, hu.eq]
      have hxu : x * (1 - E) = x := by simp only [x, mul_assoc, hu.eq]
      obtain ⟨e, he, h1, h2, h3⟩ := exists_lift_corner hreg ψ hu hux hxu
        (by rw [map_mul, hψx]; exact (hc.idem n).eq)
      exact ⟨e, fun _ _ _ => ⟨he, h1, h2, h3.trans hψx⟩⟩
    · exact ⟨0, fun h1 _ h2 => absurd ⟨h1, h2⟩ hE⟩
  choose F hF using hstep
  -- running sums
  let E : ℕ → S := fun n => Nat.rec 0 (fun k Ek => Ek + F k Ek) n
  have hE0 : E 0 = 0 := rfl
  have hEs : ∀ n, E (n + 1) = E n + F n (E n) := fun n => rfl
  set e : ℕ → S := fun n => F n (E n) with he_def
  -- invariants
  have key : ∀ n, IsIdempotentElem (E n) ∧ ψ (E n) = ∑ i ∈ Finset.range n, c i ∧
      (∀ i < n, e i * E n = e i ∧ E n * e i = e i) ∧
      (∀ i < n, IsIdempotentElem (e i) ∧ ψ (e i) = c i) ∧
      (∀ i < n, ∀ j < n, i ≠ j → e i * e j = 0) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hE0]; exact IsIdempotentElem.zero, by simp [hE0], by simp, by simp,
        by simp⟩
    | succ n ih =>
      obtain ⟨hEi, hEψ, hEe, hidem, hortho⟩ := ih
      obtain ⟨hen, hu1, hu2, hψn⟩ := hF n (E n) hEi (fun _ _ => trivial) hEψ
      change IsIdempotentElem (e n) at hen
      change (1 - E n) * e n = e n at hu1
      change e n * (1 - E n) = e n at hu2
      change ψ (e n) = c n at hψn
      have hEen : E n * e n = 0 := by
        rw [← hu1, ← mul_assoc, mul_sub, mul_one, hEi.eq, sub_self, zero_mul]
      have heEn : e n * E n = 0 := by
        rw [← hu2, mul_assoc, sub_mul, one_mul, hEi.eq, sub_self, mul_zero]
      -- `e i ⊥ e n` for `i < n`
      have hin : ∀ i < n, e i * e n = 0 := by
        intro i hi
        rw [← hu1, ← mul_assoc, mul_sub, mul_one, (hEe i hi).1, sub_self, zero_mul]
      have hni : ∀ i < n, e n * e i = 0 := by
        intro i hi
        rw [← hu2, mul_assoc, sub_mul, one_mul, (hEe i hi).2, sub_self, mul_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (E (n + 1)) * E (n + 1) = E (n + 1)
        rw [hEs]
        change (E n + e n) * (E n + e n) = E n + e n
        rw [add_mul, mul_add, mul_add, hEi.eq, hEen, heEn, hen.eq, add_zero, zero_add]
      · rw [hEs, map_add, hEψ, Finset.sum_range_succ]
        exact congrArg _ hψn
      · intro i hi
        rw [hEs]
        change e i * (E n + e n) = e i ∧ (E n + e n) * e i = e i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [mul_add, add_mul, (hEe i hi).1, (hEe i hi).2, hin i hi, hni i hi, add_zero]
          exact ⟨rfl, rfl⟩
        · rw [mul_add, add_mul, heEn, hEen, hen.eq, zero_add]
          exact ⟨rfl, rfl⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hidem i hi
        · exact ⟨hen, hψn⟩
      · intro i hi j hj hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hortho i hi j hj hij
          · exact hin i hi
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hni j hj
          · exact absurd rfl hij
  refine ⟨e, ⟨fun n => ((key (n + 1)).2.2.2.1 n (Nat.lt_succ_self n)).1, fun i j hij => ?_⟩,
    fun n => ((key (n + 1)).2.2.2.1 n (Nat.lt_succ_self n)).2⟩
  exact (key (max i j + 1)).2.2.2.2 i (by omega) j (by omega) hij

/-- **Osofsky's lemma along a surjection from a regular Baer ring.** -/
theorem P_39_of_surjective (hreg : IsVonNeumannRegular S) (h7 : P_7 S) (ψ : S →+* C)
    (hψ : Function.Surjective ψ) (hher : ∀ I : Ideal C, Module.Projective C I) : P_39 C := by
  rintro ⟨c, hc, hne⟩
  obtain ⟨e, he, hec⟩ := exists_orthogonal_lift hreg ψ hψ hc
  have key : ∀ A : Set ℕ, ∃ f : S, (∀ i, i ∈ A → e i * f = e i) ∧ ∀ j, j ∉ A → f * e j = 0 := by
    intro A
    obtain ⟨f, hf, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h7 (e '' Aᶜ))
    have hfL : f ∈ leftAnnihilator (e '' Aᶜ) := by rw [hL]; exact Ideal.mem_span_singleton_self f
    refine ⟨f, fun i hi => ?_, fun j hj => hfL _ ⟨j, hj, rfl⟩⟩
    have hiL : e i ∈ leftAnnihilator (e '' Aᶜ) := by
      rintro _ ⟨j, hj, rfl⟩
      exact he.ortho fun hij => hj (hij ▸ hi)
    rw [hL, Ideal.mem_span_singleton'] at hiL
    obtain ⟨a, ha⟩ := hiL
    rw [← ha, mul_assoc, hf.eq]
  choose f hf₁ hf₂ using key
  obtain ⟨M, _, _, ι, hι, hM⟩ := exists_injective_embedding (R := C) C
  refine OsofskyHered.false_of_injective_quotient c hc hne (fun A => ψ (f A))
    (fun A i hi => ?_) (fun A j hj => ?_) ι hι
    (injective_quotient_of_forall_projective_ideal hher hM _)
  · rw [← hec, ← map_mul, hf₁ A i hi]
  · rw [← hec, ← map_mul, hf₂ A j hj, map_zero]

end Lift

section Noetherian

variable {R : Type u} [Ring R]

/-- **A regular orthogonally finite ring is left Noetherian.** -/
theorem isNoetherianRing_of_orthogonallyFinite (hreg : IsVonNeumannRegular R)
    (horth : OrthogonallyFinite R) : IsNoetherianRing R := by
  refine ⟨fun L => ?_⟩
  set 𝒮 : Set R := {e | IsIdempotentElem e ∧ (Ideal.span {e} : Ideal R) ≤ L}
  obtain ⟨e, ⟨he, heL⟩, hmin⟩ := exists_minimal_of_orthogonallyFinite horth
    (𝒮 := 𝒮) (fun e he => he.1) ⟨0, IsIdempotentElem.zero, by simp⟩
  refine ⟨{e}, ?_⟩
  rw [Finset.coe_singleton]
  refine le_antisymm heL fun x hx => ?_
  obtain ⟨f, hf, hfeq⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (Ideal.span {e, x})
    (Submodule.fg_span (Set.toFinite _))
  have hfS : f ∈ 𝒮 := ⟨hf, by
    rw [← hfeq, Ideal.span_le]
    rintro y (rfl | rfl)
    · exact heL (Ideal.mem_span_singleton_self _)
    · exact hx⟩
  have hef : e * f = e := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp
    (hfeq ▸ Ideal.subset_span (by simp))
  have hxf : x * f = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp
    (hfeq ▸ Ideal.subset_span (by simp))
  have h1 := hmin f hfS (fun y hy => by rw [← hef, mul_assoc, hy, mul_zero]) (1 - e)
    (by rw [mul_sub, mul_one, he.eq, sub_self])
  have hfe : f = f * e := by rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1
  refine (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr ?_
  rw [← hxf, mul_assoc, ← hfe]

/-- **A regular orthogonally finite ring is semisimple.** -/
theorem isSemisimpleRing_of_orthogonallyFinite (hreg : IsVonNeumannRegular R)
    (horth : OrthogonallyFinite R) : IsSemisimpleRing R :=
  haveI := isNoetherianRing_of_orthogonallyFinite hreg horth
  isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular hreg

end Noetherian

end OrthLift

end DartLean
