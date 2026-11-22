module

public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-! # Idempotent lifting in Abelian semipotent rings

In an Abelian (`P_40`: all idempotents central) semipotent (`P_48`, `I₀`) ring, idempotents lift
modulo `J(R)` as soon as every set `T` of orthogonal idempotents has a *supremum* `e` in the
Boolean algebra of idempotents, in the weak sense that `t e = t` for `t ∈ T`, and the only
idempotent `g ≤ e` orthogonal to all of `T` is `0`
(`isLiftRad_of_abelian_of_semipotent_of_sup`).  Left CS (`P_110.left`) and Baer (`P_7`) both
supply such suprema.

Proof.  Let `x² - x ∈ J`.  Call an idempotent `f` *under `x`* if `f (1 - x) ∈ J`.  Zorn gives a
maximal set `T` of pairwise orthogonal idempotents under `x`; let `e` be its supremum.
1. `e (1 - x) ∈ J`: otherwise `I₀` puts a nonzero idempotent `g = r e (1 - x)` in `R e (1 - x)`;
   `g e = g`, and `t g = g t = r e t (1 - x) ∈ J` is an idempotent in `J`, hence `0`; so `g = 0`.
2. `x (1 - e) ∈ J`: otherwise `I₀` gives a nonzero idempotent `h = r x (1 - e)`;
   `h (1 - x) = r (x - x²)(1 - e) ∈ J`, and `h t = h e t = 0`, so `T ∪ {h}` contradicts maximality
   (`h ∉ T`, since `h e = 0 ≠ h`).
Hence `x - e = x (1 - e) - (1 - x) e ∈ J`.
-/

/-- The general lifting statement: Abelian + `I₀` + suprema of orthogonal idempotent sets. -/
theorem isLiftRad_of_abelian_of_semipotent_of_sup (h40 : P_40 R) (h48 : P_48 R)
    (hsup : ∀ T : Set R, (∀ t ∈ T, IsIdempotentElem t) → T.Pairwise (fun a b => a * b = 0) →
      ∃ e : R, IsIdempotentElem e ∧ (∀ t ∈ T, t * e = t) ∧
        ∀ g : R, IsIdempotentElem g → g * e = g → (∀ t ∈ T, t * g = 0) → g = 0) :
    P_26 R := by
  intro e' he'
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
  set J := Ring.jacobson R
  have hx : x * x - x ∈ J := by
    rw [← Ideal.Quotient.eq, map_mul]; exact he'
  have hcomm : ∀ f : R, IsIdempotentElem f → ∀ y : R, f * y = y * f := h40
  have hJr : ∀ a b : R, a ∈ J → a * b ∈ J := fun a b ha => Ideal.mul_mem_right b J ha
  have hJl : ∀ a b : R, b ∈ J → a * b ∈ J := fun a b hb => Ideal.mul_mem_left J a hb
  -- the Zorn family
  let S : Set (Set R) := {T | (∀ t ∈ T, IsIdempotentElem t ∧ t * (1 - x) ∈ J) ∧
    T.Pairwise (fun a b => a * b = 0)}
  obtain ⟨T, -, hTmax⟩ := zorn_subset_nonempty S (fun c hcS hc _ => by
    refine ⟨⋃₀ c, ⟨fun t ht => ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hts⟩ := Set.mem_sUnion.mp ht
      exact (hcS hs).1 t hts
    · exact (Set.pairwise_sUnion hc.directedOn).mpr fun s hs => (hcS hs).2) ∅
    ⟨fun _ h => h.elim, Set.pairwise_empty _⟩
  obtain ⟨hTS, hTmax⟩ := hTmax
  obtain ⟨e, he, hTe, hgz⟩ := hsup T (fun t ht => (hTS.1 t ht).1) hTS.2
  have he_c := hcomm e he
  -- Step 1: `e * (1 - x) ∈ J`.
  have h1 : e * (1 - x) ∈ J := by
    by_contra hJ
    obtain ⟨g, hgI, hg, hg0⟩ := h48 (Ideal.span {e * (1 - x)})
      (fun hle => hJ (hle (Ideal.mem_span_singleton_self _)))
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hgI
    refine hg0 (hgz _ hg ?_ fun t ht => ?_)
    · have h := he_c (1 - x)
      calc r * (e * (1 - x)) * e = r * (e * ((1 - x) * e)) := by noncomm_ring
        _ = r * (e * (1 - x)) := by rw [← h, ← mul_assoc e e, he.eq]
    · obtain ⟨ht, htJ⟩ := hTS.1 t ht
      have hidem : IsIdempotentElem (t * (r * (e * (1 - x)))) :=
        ht.mul_of_commute (hcomm t ht _) hg
      refine eq_zero_of_isIdempotentElem_of_mem_jacobson hidem ?_
      have hc := hcomm t ht (1 - x)
      have : t * (r * (e * (1 - x))) = r * (e * (t * (1 - x))) := by
        rw [hcomm t ht, mul_assoc, mul_assoc, ← hc, ← mul_assoc e t, ← hcomm t ht e, mul_assoc]
      rw [this]
      exact hJl _ _ (hJl _ _ htJ)
  -- Step 2: `x * (1 - e) ∈ J`.
  have h2 : x * (1 - e) ∈ J := by
    by_contra hJ
    obtain ⟨h, hhI, hh, hh0⟩ := h48 (Ideal.span {x * (1 - e)})
      (fun hle => hJ (hle (Ideal.mem_span_singleton_self _)))
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hhI
    have hhe : r * (x * (1 - e)) * e = 0 := by
      have : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      rw [mul_assoc, mul_assoc, this, mul_zero, mul_zero]
    have hmem : r * (x * (1 - e)) ∈ insert (r * (x * (1 - e))) T := Set.mem_insert _ _
    have hins : insert (r * (x * (1 - e))) T ∈ S := by
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases Set.mem_insert_iff.mp ht with rfl | ht
        · refine ⟨hh, ?_⟩
          have hc1 := he_c x
          have : r * (x * (1 - e)) * (1 - x) = r * (-(x * x - x) * (1 - e)) := by
            calc r * (x * (1 - e)) * (1 - x) = r * (x - x * x - x * e + x * (e * x)) := by
                  noncomm_ring
              _ = r * (-(x * x - x) * (1 - e)) := by rw [hc1]; noncomm_ring
          rw [this]
          exact hJl _ _ (hJr _ _ (J.neg_mem hx))
        · exact hTS.1 t ht
      · refine hTS.2.insert fun t ht _ => ?_
        have hht : r * (x * (1 - e)) * t = 0 := by
          calc r * (x * (1 - e)) * t = r * (x * (1 - e)) * (e * t) := by
                rw [he_c t, hTe t ht]
            _ = 0 := by rw [← mul_assoc, hhe, zero_mul]
        exact ⟨hht, by rw [hcomm t (hTS.1 t ht).1]; exact hht⟩
    have hmemT := hTmax hins (Set.subset_insert _ _) hmem
    exact hh0 (by rw [← hTe _ hmemT]; exact hhe)
  -- Conclusion: `x - e ∈ J`.
  refine ⟨e, he, (Ideal.Quotient.eq.mpr ?_)⟩
  have : e - x = -(x * (1 - e)) + e * (1 - x) := by
    have := he_c x
    calc e - x = -(x - x * e) + (e - e * x) := by rw [this]; noncomm_ring
      _ = _ := by noncomm_ring
  rw [this]
  exact J.add_mem (J.neg_mem h2) h1

/-- In a left CS ring, every subset `T` has a "supremum" idempotent `e`: `T ⊆ R e`, and no nonzero
idempotent `g` with `R g ⊆ R e` is killed on the left by all of `T` (`R e` is the summand in which
`Σ R t` is essential). -/
theorem sup_of_leftCS (h110 : P_110.left R) (T : Set R) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ t ∈ T, t * e = t) ∧
      ∀ g : R, IsIdempotentElem g → g * e = g → (∀ t ∈ T, t * g = 0) → g = 0 := by
  by_cases hA : Ideal.span T = ⊥
  · refine ⟨0, IsIdempotentElem.zero, fun t ht => ?_, fun g _ hg _ => by simpa using hg.symm⟩
    have : t ∈ Ideal.span T := Ideal.subset_span ht
    rw [hA, Ideal.mem_bot] at this
    simp [this]
  obtain ⟨D, hD, hess⟩ := h110 _ hA
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span D).mp hD
  refine ⟨e, he, fun t ht => ?_, fun g hg hge hTg => ?_⟩
  · exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      (hess.le (Ideal.subset_span ht))
  · by_contra hg0
    have hgle : Ideal.span {g} ≤ Ideal.span {e} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hge
    refine hess.2 _ hgle (fun h => hg0 ?_) ?_
    · have : g ∈ Ideal.span {g} := Ideal.mem_span_singleton_self g
      rwa [h, Ideal.mem_bot] at this
    · rw [eq_bot_iff]
      rintro y ⟨hyA, hyg⟩
      have hyg' : y * g = y := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hyg
      have hann : Ideal.span T ≤ leftAnnihilator {g} := by
        rw [Ideal.span_le]
        intro t ht
        simpa using hTg t ht
      have : y * g = 0 := by simpa using hann hyA
      rw [Ideal.mem_bot, ← hyg', this]

/-- In an Abelian Baer ring every set of idempotents has a supremum. -/
theorem sup_of_abelian_of_baer (h40 : P_40 R) (h7 : P_7 R) (T : Set R) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ t ∈ T, t * e = t) ∧
      ∀ g : R, IsIdempotentElem g → g * e = g → (∀ t ∈ T, t * g = 0) → g = 0 := by
  let X : Set R := {y | ∀ t ∈ T, t * y = 0}
  obtain ⟨N, hN⟩ := h7 X
  obtain ⟨e, he, hspan⟩ := (P7.isCompl_iff_eq_span _).mp ⟨N, hN⟩
  have hmem : ∀ z, z ∈ leftAnnihilator X ↔ z * e = z := fun z => by
    rw [hspan]; exact TauCeti.mem_span_singleton_iff_mul_eq_self he
  refine ⟨e, he, fun t ht => (hmem t).mp fun y hy => hy t ht, fun g hg hge hTg => ?_⟩
  have heX : e * g = 0 := ((hmem e).mpr he.eq) g hTg
  rw [← hge, h40 g hg e, heX]

end DartLean
