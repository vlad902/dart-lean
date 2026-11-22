module

public import DartLean.Slop.NCAdicCompletion.Chain

/-! # A countability obstruction to Noetherianity of `R̂`

Let `R` be a countable ring, `I` a two-sided ideal and `e` an idempotent with `(1 - e) R e = 0`
("`e` is upper triangular") and `e I e = 0`. Then in `R̂ = NCAdicCompletion I R`, with `ê` the image
of `e`:

* `ê R̂ (1 - ê)` is a **left ideal** `L` (because `(1 - ê) R̂ ê = 0`, checked level by level);
* the corner `ê R̂ ê` is **countable**: an element of it is determined by its level-`1` value
  (`val_one_injOn_corner`), since `e (R ⧸ Iⁿ) e` does not see `Iⁿ ⊆ I`;
* a finitely generated left ideal `L = Σ R̂ lᵢ` with `lᵢ = ê lᵢ` equals `Σ (ê R̂ ê) lᵢ`, hence is
  countable.

So if `L` is uncountable, `R̂` is not left Noetherian (`not_isNoetherianRing_of_corner`). For
`R = T₂(ℚ[X])`, `I = [[0, ℚ[X]], [0, (X)]]` this is `L ≅ ℚ⟦X⟧` over `ê R̂ ê ≅ ℚ[X]`. -/

@[expose] public section

universe u

namespace NCAdicCompletion

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

theorem Chain.ofCauchy_val (C : ℕ → R) (hC : ∀ m n, m ≤ n → C n - C m ∈ I ^ m) (n : ℕ) :
    (Chain.ofCauchy I C hC).val n = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) (C n) :=
  rfl

theorem Chain.ofRingHom_mul_ofCauchy_mul (a b : R) (C : ℕ → R)
    (hC : ∀ m n, m ≤ n → C n - C m ∈ I ^ m) (h : ∀ n, a * C n * b = C n) :
    ofRingHom I a * Chain.ofCauchy I C hC * ofRingHom I b = Chain.ofCauchy I C hC := by
  ext n
  change Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (C n) * Ideal.Quotient.mk _ b =
    Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) (C n)
  rw [← map_mul, ← map_mul, h]

omit [I.IsTwoSided] in
theorem val_eq_of_val_succ_eq {x y : NCAdicCompletion I R} {n : ℕ}
    (h : x.val (n + 1) = y.val (n + 1)) : x.val n = y.val n := by
  rw [← x.property (Nat.le_succ n), ← y.property (Nat.le_succ n), h]

/-- An element of the corner `ê R̂ ê` is determined by its level-`1` value, when `e I e = 0`. -/
theorem val_one_injOn_corner {e : R} (he : IsIdempotentElem e) (h2 : ∀ r ∈ I, e * r * e = 0)
    {w w' : NCAdicCompletion I R} (hw : ofRingHom I e * w * ofRingHom I e = w)
    (hw' : ofRingHom I e * w' * ofRingHom I e = w') (h : w.val 1 = w'.val 1) : w = w' := by
  have key : ∀ {v : NCAdicCompletion I R}, ofRingHom I e * v * ofRingHom I e = v → ∀ n,
      ∃ r : R, v.val (n + 1) = Ideal.Quotient.mk _ (e * r * e) ∧
        v.val 1 = Ideal.Quotient.mk _ (e * r * e) := fun {v} hv n ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v.val (n + 1))
    have hv1 : v.val (n + 1) = Ideal.Quotient.mk _ (e * r * e) := by
      rw [← hv, val_mul, val_mul, ← hr, map_mul, map_mul]
      rfl
    refine ⟨r, hv1, ?_⟩
    rw [← v.property (show 1 ≤ n + 1 by omega), hv1]
    rfl
  have hee : ∀ x : R, e * (e * x * e) * e = e * x * e := fun x ↦ by
    calc e * (e * x * e) * e = (e * e) * x * (e * e) := by noncomm_ring
      _ = e * x * e := by rw [he.eq]
  ext n
  refine val_eq_of_val_succ_eq I ?_
  obtain ⟨r, hr, hr1⟩ := key hw n
  obtain ⟨r', hr', hr1'⟩ := key hw' n
  have hmem : e * r * e - e * r' * e ∈ I := by
    have := (Chain.mk_eq_mk_iff I).mp (hr1.symm.trans (h.trans hr1'))
    rwa [Submodule.pow_one] at this
  have h0 := h2 _ hmem
  rw [mul_sub, sub_mul, hee, hee, sub_eq_zero] at h0
  rw [hr, hr', h0]

/-- **Countability obstruction.** If `R` is countable, `e` is an idempotent with `(1 - e) R e = 0`
and `e I e = 0`, and `ê R̂ (1 - ê)` is uncountable, then `R̂` is not left Noetherian. -/
theorem not_isNoetherianRing_of_corner [Countable R] {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ r : R, (1 - e) * r * e = 0) (h2 : ∀ r ∈ I, e * r * e = 0)
    (hunc : ¬ Countable
      {z : NCAdicCompletion I R // ofRingHom I e * z * (1 - ofRingHom I e) = z}) :
    ¬ IsNoetherianRing (NCAdicCompletion I R) := by
  intro hN
  set E := ofRingHom I e with hE
  have hEi : IsIdempotentElem E := by
    change E * E = E
    rw [hE, ← map_mul, he.eq]
  have hFi : IsIdempotentElem (1 - E) := hEi.one_sub
  have H1 : ∀ z, (1 - E) * z * E = 0 := fun z ↦ by
    ext n
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z.val n)
    have : ((1 - E) * z * E).val n = Ideal.Quotient.mk _ ((1 - e) * r * e) := by
      rw [map_mul, map_mul, map_sub, map_one, hr]
      rfl
    rw [this, h1, map_zero]
    rfl
  let L : Ideal (NCAdicCompletion I R) :=
    { carrier := {z | E * z * (1 - E) = z}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at *
        rw [mul_add, add_mul, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r z hz ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
        have hl : E * z = z := by rw [← hz, ← mul_assoc, ← mul_assoc, hEi.eq]
        have hrE : r * E = E * r * E := by
          have := H1 r
          rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at this
        calc E * (r * z) * (1 - E) = E * (r * E * z) * (1 - E) := by rw [mul_assoc r E z, hl]
          _ = E * (E * r * E * z) * (1 - E) := by rw [hrE]
          _ = (E * E) * r * E * z * (1 - E) := by noncomm_ring
          _ = r * E * z * (1 - E) := by rw [hEi.eq, ← hrE]
          _ = r * (E * z * (1 - E)) := by noncomm_ring
          _ = r * z := by rw [hz] }
  have hL : ∀ z, z ∈ L ↔ E * z * (1 - E) = z := fun _ ↦ Iff.rfl
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (R := NCAdicCompletion I R) L
  have hSL : ∀ a ∈ S, E * a = a := fun a ha ↦ by
    have : E * a * (1 - E) = a := (hL a).mp (hS ▸ Submodule.subset_span ha)
    rw [← this, ← mul_assoc, ← mul_assoc, hEi.eq]
  let C := {w : NCAdicCompletion I R // E * w * E = w}
  have hC : Countable C := by
    have : Countable (R ⧸ (I ^ 1 • ⊤ : Ideal R)) :=
      (Ideal.Quotient.mk_surjective (I := (I ^ 1 • ⊤ : Ideal R))).countable
    refine Function.Injective.countable (f := fun w : C ↦ w.val.val 1) fun w w' h ↦ ?_
    exact Subtype.ext (val_one_injOn_corner I he h2 w.property w'.property h)
  let Φ : (S → C) → NCAdicCompletion I R := fun c ↦ ∑ a : S, (c a).val * a.val
  have hrange : ∀ z ∈ L, ∃ c, Φ c = z := fun z hz ↦ by
    rw [← hS] at hz
    obtain ⟨f, hf⟩ := Submodule.mem_span_finset'.mp hz
    refine ⟨fun a ↦ ⟨E * f a * E, ?_⟩, ?_⟩
    · calc E * (E * f a * E) * E = (E * E) * f a * (E * E) := by noncomm_ring
        _ = E * f a * E := by rw [hEi.eq]
    · have hz' : E * z = z := by
        have : E * z * (1 - E) = z := (hL z).mp (hS ▸ hz)
        rw [← this, ← mul_assoc, ← mul_assoc, hEi.eq]
      rw [← hz', ← hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul, mul_assoc (E * f a) E, hSL a.val a.property, mul_assoc]
  choose g hg using fun z : {z : NCAdicCompletion I R // E * z * (1 - E) = z} ↦ hrange z.val z.property
  exact hunc (Function.Injective.countable (f := g) fun z z' h ↦
    Subtype.ext ((hg z).symm.trans ((congrArg Φ h).trans (hg z'))))

end NCAdicCompletion
