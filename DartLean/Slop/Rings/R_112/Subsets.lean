module

public import DartLean.Slop.Rings.R_112.Def
public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.Rings.R_112.Properties
public import DartLean.Ring
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

open Finsupp

namespace DartLean

/-- DART's recorded subset `Idempotents = {0,1}` (equivalently `PROP_000037`, strongly connected).
The word-length grading is connected with degree-`0` part `ℚ`, so
`Coaction.isIdempotentElem_eq_zero_or_one` applies. -/
@[dart_ring_fact]
theorem R_112_idempotents_eq : idempotents R_112 = {0, 1} := by
  ext e
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsIdempotentElem e ↔ _
  refine ⟨fun he => G_112.isIdempotentElem_eq_zero_or_one he, ?_⟩
  rintro (rfl | rfl)
  · exact IsIdempotentElem.zero
  · exact IsIdempotentElem.one

open R_112 in
/-- DART's recorded subset `Jacobson radical = {0}` for `RING_000112` (equivalently `PROP_000006`,
semiprimitive).

The proof is the elementary degree argument made possible by the monomial normal form above: for
`x ∈ J` nonzero, `u := x·b` is again in `J` and *all* of its words end in `b`, so left
multiplication by `u` concatenates words without ever creating an `aa`.  Inverting `1 - u` then
forces the inverse to have a word strictly longer than its longest word. -/
@[dart_ring_fact]
theorem R_112_jacobson_eq : Ring.jacobson R_112 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  -- `1 - x·b` is a unit.
  have hunit : IsUnit (1 - x * R_112.b) := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hx (-R_112.b)
    rwa [mul_neg, ← sub_eq_add_neg] at h
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  set u : R_112 := x * R_112.b with hu_def
  -- `v = 1 + u·v`.
  have hv' : v = 1 + u * v := by
    rw [sub_mul, one_mul] at hv
    exact (sub_eq_iff_eq_add.mp hv)
  -- Every word of `u` ends in `b`, and there is at least one.
  have hev_u : ev u = Finsupp.mapDomain (· ++ [1]) (ev x) := ev_mul_b x
  have hsupp_u : (ev u).support = (ev x).support.image (· ++ [1]) := by
    rw [hev_u]
    exact Finsupp.mapDomain_support_of_injective (fun p q h => by simpa using h) _
  have hx_ne : ev x ≠ 0 := fun h => hx0 (ev_eq_zero_iff.mp h)
  have hu_ne : (ev u).support.Nonempty := by
    rw [hsupp_u]
    exact (Finsupp.support_nonempty_iff.mpr hx_ne).image _
  have hlast : ∀ p ∈ (ev u).support, p.getLast? = some 1 ∧ 1 ≤ p.length := by
    intro p hp
    rw [hsupp_u, Finset.mem_image] at hp
    obtain ⟨q, -, rfl⟩ := hp
    refine ⟨by simp, by simp⟩
  -- `v ≠ 0`.
  have hv_ne : (ev v).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    have : ev v = Finsupp.single ([] : Word) 1 + ev (u * v) := by
      conv_lhs => rw [hv']
      rw [ev_add, ev_one]
    rw [h, ev_mul_apply, h, map_zero, add_zero] at this
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) this.symm
  -- Longest words of `u` and of `v`.
  obtain ⟨w₀, hw₀, hw₀max⟩ := Finset.exists_max_image (ev u).support List.length hu_ne
  obtain ⟨w₁, hw₁, hw₁max⟩ := Finset.exists_max_image (ev v).support List.length hv_ne
  set W : Word := w₀ ++ w₁ with hW
  -- The coefficient of `W` in `ev (u·v)` is the product of the two leading coefficients.
  have hconv : ev (u * v) W = (ev u) w₀ * (ev v) w₁ := by
    rw [ev_mul]
    -- expand the outer sum
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ (ev u).support,
        ((ev u) p • repV (mon p) (ev v)) W
          = ∑ q ∈ (ev v).support, (if p ++ q = W then (ev u) p * (ev v) q else 0) := by
      intro p hp
      have hpr : Reduced p := reduced_of_mem_support_ev hp
      have hexp : repV (mon p) (ev v) =
          (ev v).sum fun q d => Finsupp.single (p ++ q) d := by
        conv_lhs => rw [← Finsupp.sum_single (ev v)]
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun q hq => ?_
        exact repV_mon_single p q _
          (reduced_append hpr (reduced_of_mem_support_ev hq) (hlast p hp).1)
      rw [hexp, Finsupp.smul_apply, Finsupp.sum, Finsupp.finsetSum_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finsupp.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    -- only `(w₀, w₁)` contributes
    rw [Finset.sum_eq_single_of_mem w₀ hw₀]
    · rw [Finset.sum_eq_single_of_mem w₁ hw₁]
      · rw [ite_eq_left rfl]
      · intro q _ hqne
        exact ite_eq_right fun hc => hqne (List.append_inj hc rfl).2
    · intro p hp hpne
      refine Finset.sum_eq_zero fun q hq => ite_eq_right fun hc => hpne ?_
      have hlen : p.length = w₀.length := by
        have := congrArg List.length hc
        simp only [List.length_append, hW] at this
        have h0 := hw₀max p hp
        have h1 := hw₁max q hq
        omega
      exact (List.append_inj hc hlen).1
  -- Now `W` is a word of `v` that is too long.
  have hvW : (ev v) W ≠ 0 := by
    have hsplit : ev v = Finsupp.single ([] : Word) 1 + ev (u * v) := by
      conv_lhs => rw [hv']
      rw [ev_add, ev_one]
    rw [hsplit, Finsupp.add_apply, hconv, Finsupp.single_apply]
    have hWne : W ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [hW, List.length_append, List.length_nil] at this
      have := (hlast w₀ hw₀).2
      omega
    rw [ite_eq_right (fun h => hWne h.symm), zero_add]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hw₀) (Finsupp.mem_support_iff.mp hw₁)
  have : W ∈ (ev v).support := Finsupp.mem_support_iff.mpr hvW
  have h1 := hw₁max W this
  have h2 := (hlast w₀ hw₀).2
  simp only [hW, List.length_append] at h1
  omega

/-- **Zero socle from Brauer's lemma.**  In a semiprime ring whose only idempotents are `0` and
`1`, a minimal left ideal is `R ∙ e = R ∙ 1 = R` (`exists_isIdempotentElem_of_isAtom`), so `R`
itself would be a minimal left ideal and every nonzero element would have a left inverse.  A
nonzero `x` with `x² = 0` rules that out (`c x = 1` gives `x = c x x = 0`). -/
theorem socle_eq_bot_of_semiprime_of_sq_eq_zero {R : Type*} [Ring R]
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {x : R} (hx0 : x ≠ 0)
    (hxx : x * x = 0) : Ring.socle R = ⊥ := by
  rw [socle_eq_sSup_atoms]
  refine sSup_eq_bot.mpr fun p hp => ?_
  obtain ⟨e, he, he0, rfl⟩ := exists_isIdempotentElem_of_isAtom hsemi hp
  rcases hid e he with rfl | rfl
  · exact absurd rfl he0
  · have hx : Ideal.span ({x} : Set R) = Ideal.span {1} := by
      rcases (hp.le_iff).mp (le_top.trans_eq (Ideal.span_singleton_one).symm) with h | h
      · exact absurd h (span_singleton_ne_bot hx0)
      · exact h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hx ▸ Ideal.mem_span_singleton_self (1 : R))
    exact absurd (by rw [← one_mul x, ← hc, mul_assoc, hxx, mul_zero]) hx0

/-- DART's `SUBSET_000008` (left socle) for `RING_000112` (`ℚ⟨a, b⟩/(a²)`): `{0}` (DART's reason:
"not nonzero socle", `PROP_000100`).  `R_112` is prime (`P_9_R_112`), its only idempotents are
`0, 1` (`R_112_idempotents_eq`), and `a ≠ 0` squares to `0`. -/
@[dart_ring_fact]
theorem R_112_socle_eq : Ring.socle R_112 = ⊥ :=
  socle_eq_bot_of_semiprime_of_sq_eq_zero (fun a ha => (P_9_R_112 a a ha).elim id id)
    (fun e he => by
      have : e ∈ idempotents R_112 := he
      simpa [R_112_idempotents_eq] using this)
    R_112.a_ne_zero R_112.a_mul_a

/-- DART's `SUBSET_000007` (right socle) for `RING_000112`: `{0}`; the same argument in
`R_112ᵐᵒᵖ` (primeness is left/right symmetric, idempotents and `a² = 0` transport along `op`). -/
@[dart_ring_fact]
theorem R_112_socle_op_eq : Ring.socle R_112ᵐᵒᵖ = ⊥ := by
  refine socle_eq_bot_of_semiprime_of_sq_eq_zero
    (fun a ha => (P_9.symmetric P_9_R_112 a a ha).elim id id) (fun e he => ?_)
    (x := MulOpposite.op R_112.a) (MulOpposite.op_ne_zero_iff _ |>.mpr R_112.a_ne_zero)
    (by rw [← MulOpposite.op_mul, R_112.a_mul_a, MulOpposite.op_zero])
  have he' : e.unop ∈ idempotents R_112 := by
    change e.unop * e.unop = e.unop
    rw [← MulOpposite.unop_mul, he]
  rw [R_112_idempotents_eq] at he'
  rcases he' with h | h
  · exact Or.inl (MulOpposite.unop_injective (by simpa using h))
  · exact Or.inr (MulOpposite.unop_injective (by simpa using h))

end DartLean
