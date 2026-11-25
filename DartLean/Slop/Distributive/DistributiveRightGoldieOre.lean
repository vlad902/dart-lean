module

public import DartLean.Slop.Distributive.DistributiveRightGoldie
public import DartLean.Slop.Distributive.DistributiveNilpotents

@[expose] public section

universe u

namespace DartLean

/-! # Left Ore condition modulo a completely prime family (right distributive, left Goldie)

Input F3 of `T_101327`.  Let `R` be right distributive with finite left uniform dimension and ACC
on left annihilators, and let `F` be a finite family of pairwise incomparable completely prime
ideals whose intersection `N` is nilpotent.  For `Q ∈ F`:

* `exists_add_eq_one_of_isCP` / `exists_add_eq_one_sep`: `Q` is comaximal with every other member
  (Tuganbaev, *Flat modules and distributive rings* (1999), 1.5(7)), hence with their intersection:
  `u + v = 1`, `u ∈ Q`, `v ∈ Q'` for `Q' ≠ Q`.
* `exists_isIdempotentElem`: since `v (1 - v) = v u ∈ N` is nilpotent, `v` lifts to an idempotent
  `e ∈ v R` with `1 - e ∈ (1 - v) R` (Bézout identity `a Xⁿ + b (1 - X)ⁿ = 1` in `ℤ[X]`).  It is
  central (`isCentral_of_isIdempotentElem_right`).
* `exists_mem_rann`: a maximal nonzero `l₁ ⋯ lⱼ e` with `lᵢ ∈ N` is a `w ≠ 0` with `Q w = 0` and
  `l(w) = Q` (left cancellation by the good element `a e + (1 - e)`).
* `left_ore`: `R / Q ≅ R w` is a domain of finite left uniform dimension, hence left Ore: if
  `R u ∩ R x ⊆ Q` the left ideals `R x uⁱ w` are independent.
-/

namespace DistributiveRightGoldieOre

open DistributiveUniformDim (IsCP)
open DistributiveRightGoldie (NN Good)

variable {R : Type u} [Ring R]

/-- **Idempotent lifting** modulo a nilpotent `x (1 - x)`. -/
theorem exists_isIdempotentElem (x : R) {n : ℕ} (hn : (x * (1 - x)) ^ (n + 1) = 0) :
    ∃ e : R, IsIdempotentElem e ∧ (∃ p, e = x * p) ∧ ∃ q, 1 - e = (1 - x) * q := by
  open Polynomial in
  have hcop : IsCoprime ((X : ℤ[X]) ^ (n + 1)) ((1 - X) ^ (n + 1)) :=
    (show IsCoprime (X : ℤ[X]) (1 - X) from ⟨1, 1, by ring⟩).pow
  obtain ⟨a, b, hab⟩ := hcop
  have hab' := congrArg (Polynomial.aeval (R := ℤ) x) hab
  have h0 := congrArg (Polynomial.aeval (R := ℤ) x)
    (show a * Polynomial.X ^ (n + 1) * (b * (1 - Polynomial.X) ^ (n + 1)) =
      a * b * (Polynomial.X * (1 - Polynomial.X)) ^ (n + 1) by rw [mul_pow]; ring)
  simp only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at hab' h0
  rw [hn, mul_zero] at h0
  set e := Polynomial.aeval x a * x ^ (n + 1) with he
  set f := Polynomial.aeval x b * (1 - x) ^ (n + 1) with hf
  have hx1 : Commute (Polynomial.aeval x a) x := by
    simpa using ((Polynomial.commute_X a).map (Polynomial.aeval (R := ℤ) x)).symm
  refine ⟨e, ?_, ⟨x ^ n * Polynomial.aeval x a, ?_⟩, ⟨(1 - x) ^ n * Polynomial.aeval x b, ?_⟩⟩
  · change e * e = e
    calc e * e = e * (e + f) := by rw [mul_add, h0, add_zero]
      _ = e := by rw [hab', mul_one]
  · rw [he, (hx1.pow_right (n + 1)).eq, pow_succ', mul_assoc]
  · have h1e : 1 - e = f := by rw [← hab', add_sub_cancel_left]
    rw [h1e, hf]
    have hx2 : Commute (Polynomial.aeval x b) (1 - x) := by
      have h' : Commute (Polynomial.aeval x b) x := by
        simpa using ((Polynomial.commute_X b).map (Polynomial.aeval (R := ℤ) x)).symm
      exact (Commute.one_right _).sub_right h'
    rw [(hx2.pow_right (n + 1)).eq, pow_succ', mul_assoc]

/-- Idempotents of a right distributive ring are central. -/
theorem isCentral_of_isIdempotentElem_right (hd : P_104.right R) {e : R}
    (he : IsIdempotentElem e) (z : R) : e * z = z * e := by
  have he' : IsIdempotentElem (MulOpposite.op e) := by
    change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
    rw [← MulOpposite.op_mul, he.eq]
  have := DistributiveHelpers.idem_comm (R := Rᵐᵒᵖ) hd he' (MulOpposite.op z)
  simpa using (congrArg MulOpposite.unop this).symm

/-- **Incomparable completely prime sets of a right distributive ring are comaximal.** -/
theorem exists_add_eq_one_of_isCP (hd : P_104.right R) {H K : Set R} (hH : IsCP H)
    (hK : IsCP K) {x y : R} (hxH : x ∈ H) (hxK : x ∉ K) (hyK : y ∈ K) (hyH : y ∉ H) :
    ∃ u ∈ K, ∃ v ∈ H, u + v = 1 := by
  obtain ⟨α, c, d, h1, h2⟩ := PIRDistributive.exists_stephenson_right hd x y
  have hα : α ∈ K := ((hK.mem_or_mem (h1 ▸ hK.mul_right c hyK)).resolve_left hxK)
  have hβ : 1 - α ∈ H := ((hH.mem_or_mem (h2 ▸ hH.mul_right d hxH)).resolve_left hyH)
  exact ⟨α, hα, 1 - α, hβ, by abel⟩

variable {F : Finset (Set R)} (hF : ∀ Q ∈ F, IsCP Q)
  (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q)
include hF hinc

/-- `Q ∈ F` is comaximal with the intersection of the other members. -/
theorem exists_add_eq_one_sep (hd : P_104.right R) {Q : Set R} (hQ : Q ∈ F) :
    ∃ u ∈ Q, ∃ v : R, (∀ Q' ∈ F, Q' ≠ Q → v ∈ Q') ∧ u + v = 1 := by
  classical
  have key : ∀ s : Finset (Set R), s ⊆ F.erase Q →
      ∃ u ∈ Q, ∃ v : R, (∀ Q' ∈ s, v ∈ Q') ∧ u + v = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, (hF Q hQ).zero_mem, 1, by simp, by simp⟩
    | insert Q' s hQ's ih =>
      intro hs
      obtain ⟨u, hu, v, hv, huv⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have hQ'F := Finset.mem_of_mem_erase (hs (Finset.mem_insert_self _ _))
      have hne : Q' ≠ Q := Finset.ne_of_mem_erase (hs (Finset.mem_insert_self _ _))
      have hn1 : ¬ Q' ⊆ Q := fun h => hne (hinc Q hQ Q' hQ'F h)
      have hn2 : ¬ Q ⊆ Q' := fun h => hne (hinc Q' hQ'F Q hQ h).symm
      obtain ⟨x, hxQ, hxQ'⟩ := Set.not_subset.mp hn2
      obtain ⟨y, hyQ', hyQ⟩ := Set.not_subset.mp hn1
      obtain ⟨u', hu', v', hv', huv'⟩ :=
        exists_add_eq_one_of_isCP hd (hF Q hQ) (hF Q' hQ'F) hxQ hxQ' hyQ' hyQ
      refine ⟨u * v' + u * u' + v * v', ?_, v * u', fun Q'' hQ'' => ?_, ?_⟩
      · have hQcp := hF Q hQ
        exact hQcp.add_mem (hQcp.add_mem (hQcp.mul_right _ hu) (hQcp.mul_right _ hu))
          (hQcp.mul_left _ hv')
      · rcases Finset.mem_insert.mp hQ'' with rfl | hQ''
        · exact (hF Q'' hQ'F).mul_left _ hu'
        · have hQ''F := Finset.mem_of_mem_erase (hs (Finset.mem_insert_of_mem hQ''))
          exact (hF Q'' hQ''F).mul_right _ (hv Q'' hQ'')
      · calc u * v' + u * u' + v * v' + v * u' = (u + v) * (u' + v') := by noncomm_ring
          _ = 1 := by rw [huv, huv', one_mul]
  obtain ⟨u, hu, v, hv, huv⟩ := key (F.erase Q) subset_rfl
  exact ⟨u, hu, v, fun Q' hQ' hne => hv Q' (Finset.mem_erase.mpr ⟨hne, hQ'⟩), huv⟩

variable {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
include hK

/-- A central idempotent `e ∉ Q` lying in every other member, with `1 - e ∈ Q`. -/
theorem exists_central_sep (hd : P_104.right R) {Q : Set R} (hQ : Q ∈ F) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ z, e * z = z * e) ∧ e ∉ Q ∧ 1 - e ∈ Q ∧
      ∀ Q' ∈ F, Q' ≠ Q → e ∈ Q' := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_add_eq_one_sep hF hinc hd hQ
  have hvu : v * (1 - v) ∈ NN F := by
    have h1v : 1 - v = u := by rw [← huv, add_sub_cancel_right]
    rw [h1v]
    intro Q' hQ'
    by_cases hne : Q' = Q
    · subst hne; exact (hF Q' hQ').mul_left _ hu
    · exact (hF Q' hQ').mul_right _ (hv Q' hQ' hne)
  obtain ⟨n, hn⟩ := DistributiveRightGoldie.isNilpotent_of_mem_NN hK hvu
  obtain ⟨e, he, ⟨p, hp⟩, ⟨q, hq⟩⟩ := exists_isIdempotentElem v (n := n)
    (pow_eq_zero_of_le (Nat.le_succ n) hn)
  have h1v : 1 - v = u := by rw [← huv, add_sub_cancel_right]
  have h1e : 1 - e ∈ Q := by rw [hq, h1v]; exact (hF Q hQ).mul_right _ hu
  refine ⟨e, he, isCentral_of_isIdempotentElem_right hd he, fun heQ => ?_, h1e,
    fun Q' hQ' hne => by rw [hp]; exact (hF Q' hQ').mul_right _ (hv Q' hQ' hne)⟩
  have := (hF Q hQ).add_mem heQ h1e
  rw [add_sub_cancel] at this
  exact (hF Q hQ).one_not_mem this

/-- **An element with left annihilator exactly `Q`**: `w ≠ 0`, `Q w = 0`, and `a w = 0` forces
`a ∈ Q`. -/
theorem exists_mem_rann (hd : P_104.right R) (h89 : P_89.left R) {Q : Set R} (hQ : Q ∈ F) :
    ∃ w : R, w ≠ 0 ∧ (∀ a ∈ Q, a * w = 0) ∧ ∀ a, a * w = 0 → a ∈ Q := by
  classical
  obtain ⟨e, he, hcen, heQ, h1e, heQ'⟩ := exists_central_sep hF hinc hK hd hQ
  let P : ℕ → Prop := fun k =>
    ∃ l : List R, l.length = k ∧ (∀ x ∈ l, x ∈ NN F) ∧ l.prod * e ≠ 0
  have hP0 : P 0 := ⟨[], rfl, by simp, by
    rw [List.prod_nil, one_mul]; rintro rfl; exact heQ (hF Q hQ).zero_mem⟩
  have hex : ∃ j, ¬ P (j + 1) := ⟨K, fun ⟨l, hl, hlN, hne⟩ => by
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    apply hne
    have hl' : l'.length = K := by simpa using hl
    rw [List.prod_cons, hK l' hl' (fun x hx => hlN x (List.mem_cons_of_mem _ hx)), mul_zero,
      zero_mul]⟩
  let j := Nat.find hex
  have hPj : P j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; exact hP0
    · have := Nat.find_min hex (show j - 1 < j by omega)
      push Not at this
      rwa [show j - 1 + 1 = j by omega] at this
  have hPj1 : ¬ P (j + 1) := Nat.find_spec hex
  obtain ⟨l, hl, hlN, hw0⟩ := hPj
  have hQw : ∀ a ∈ Q, a * (l.prod * e) = 0 := by
    intro a ha
    by_contra hne
    apply hPj1
    have hae : a * e ∈ NN F := by
      intro Q' hQ'
      by_cases h : Q' = Q
      · subst h; exact (hF Q' hQ').mul_right _ ha
      · exact (hF Q' hQ').mul_left _ (heQ' Q' hQ' h)
    refine ⟨(a * e) :: l, by simp [hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hae
      · exact hlN x hx
    · rw [List.prod_cons, show a * e * l.prod * e = a * (l.prod * e) by
        rw [mul_assoc a e, hcen l.prod, mul_assoc, mul_assoc, he.eq]]
      exact hne
  refine ⟨l.prod * e, hw0, hQw, fun a ha => ?_⟩
  by_contra haQ
  have hc : a * e + (1 - e) ∈ Good F := by
    intro Q' hQ' hcQ'
    by_cases h : Q' = Q
    · subst h
      have hae : a * e ∈ Q' := by
        have := (hF Q' hQ').add_mem hcQ' ((hF Q' hQ').mul_left (-1) h1e)
        rwa [show a * e + (1 - e) + -1 * (1 - e) = a * e by noncomm_ring] at this
      rcases (hF Q' hQ').mem_or_mem hae with h | h
      · exact haQ h
      · exact heQ h
    · have hae : a * e ∈ Q' := (hF Q' hQ').mul_left _ (heQ' Q' hQ' h)
      have h1 : 1 - e ∈ Q' := by
        have := (hF Q' hQ').add_mem hcQ' ((hF Q' hQ').mul_left (-1) hae)
        rwa [show a * e + (1 - e) + -1 * (a * e) = 1 - e by noncomm_ring] at this
      have := (hF Q' hQ').add_mem h1 (heQ' Q' hQ' h)
      rw [sub_add_cancel] at this
      exact (hF Q' hQ').one_not_mem this
  have hcw : (a * e + (1 - e)) * (l.prod * e) = 0 := by
    have hew : e * (l.prod * e) = l.prod * e := by
      rw [← mul_assoc, hcen l.prod, mul_assoc, he.eq]
    calc (a * e + (1 - e)) * (l.prod * e) =
          a * (e * (l.prod * e)) + (l.prod * e - e * (l.prod * e)) := by noncomm_ring
      _ = 0 := by rw [hew, ha, sub_self, add_zero]
  exact hw0 (DistributiveRightGoldie.eq_zero_of_mul_eq_zero hF hK hd h89 hc hcw)

/-- **Left Ore condition in `R / Q`.** -/
theorem left_ore (hd : P_104.right R) (h85 : P_85.left R) (h89 : P_89.left R) {Q : Set R}
    (hQ : Q ∈ F) {x : R} (hx : x ∉ Q) (u : R) : ∃ c, c ∉ Q ∧ ∃ d, c * u - d * x ∈ Q := by
  classical
  by_contra hno
  push Not at hno
  have hQcp := hF Q hQ
  have huQ : u ∉ Q := fun hu => hno 1 hQcp.one_not_mem 0 (by simpa using hu)
  obtain ⟨w, hw0, hQw, hlw⟩ := exists_mem_rann hF hinc hK hd h89 hQ
  -- `∑_{i<n} rᵢ x uⁱ w = 0` forces every `rᵢ x uⁱ ∈ Q`
  have key : ∀ n (r : ℕ → R), ∑ i ∈ Finset.range n, r i * (x * u ^ i * w) = 0 →
      ∀ i < n, r i * x * u ^ i ∈ Q := by
    intro n
    induction n with
    | zero => intro r _ i hi; omega
    | succ n ih =>
      intro r hr
      set c := ∑ i ∈ Finset.range n, r (i + 1) * x * u ^ i with hcdef
      have hsplit : (r 0 * x + c * u) * w = 0 := by
        rw [← hr, Finset.sum_range_succ', add_mul, add_comm, hcdef]
        simp only [Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ]; simp only [mul_assoc]
        · simp [mul_assoc]
      have hmem := hlw _ hsplit
      have hcQ : c ∈ Q := by
        by_contra hc
        exact hno c hc (-r 0) (by simpa [add_comm] using hmem)
      have hr0 : r 0 * x ∈ Q := by
        have := hQcp.add_mem hmem (hQcp.mul_left (-1) (hQcp.mul_right u hcQ))
        simpa using this
      have hc0 : ∑ i ∈ Finset.range n, r (i + 1) * (x * u ^ i * w) = 0 := by
        have := hQw c hcQ
        rw [hcdef, Finset.sum_mul] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc]
      intro i hi
      rcases i with _ | i
      · simpa using hr0
      · have := ih (fun i => r (i + 1)) hc0 i (by omega)
        rw [pow_succ, ← mul_assoc]
        exact hQcp.mul_right u this
  refine h85 ⟨fun i => Submodule.span R {x * u ^ i * w}, fun i hi => ?_, ?_⟩
  · have h0 : x * u ^ i * w = 0 := by
      have := Submodule.mem_span_singleton_self (R := R) (x * u ^ i * w)
      rwa [show Submodule.span R {x * u ^ i * w} = ⊥ from hi, Submodule.mem_bot] at this
    have hxu : x * u ^ i ∈ Q := hlw _ h0
    exact hQcp.prod_not_mem (x :: List.replicate i u) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · rw [(List.mem_replicate.mp hy).2]; exact huQ) (by simpa [List.prod_replicate] using hxu)
  · refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
    rw [Submodule.disjoint_def]
    intro y hy hys
    rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hys
    obtain ⟨μ, hμ⟩ := hys
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hy
    choose r hr using fun i => Submodule.mem_span_singleton.mp (μ i).property
    let r' : ℕ → R := fun i => if i = n then -c₀ else r i
    have hr'n : r' n = -c₀ := by simp [r']
    have hr'i : ∀ i ∈ Finset.range n, r' i = r i := fun i hi => by
      simp [r', (Finset.mem_range.mp hi).ne]
    have hsum : ∑ i ∈ Finset.range (n + 1), r' i * (x * u ^ i * w) = 0 := by
      rw [Finset.sum_range_succ, hr'n, Finset.sum_congr rfl fun i hi => by rw [hr'i i hi]]
      have : ∑ i ∈ Finset.range n, r i * (x * u ^ i * w) = c₀ • (x * u ^ n * w) := by
        rw [← hμ]; exact Finset.sum_congr rfl fun i _ => by rw [← hr i, smul_eq_mul]
      rw [this, smul_eq_mul, neg_mul, add_neg_cancel]
    have := key (n + 1) r' hsum n (by omega)
    rw [hr'n] at this
    have h := hQw _ (hQcp.mul_left (-1) this)
    rw [smul_eq_mul]
    simpa [mul_assoc] using h

end DistributiveRightGoldieOre

end DartLean
