module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_74.Def


@[expose] public section

universe u

namespace DartLean

/-! # `T_100923` — countable ∧ prime ∧ semiprimitive ∧ I₀ ⟹ primitive (left and right)

**Source.** J. W. Fisher, R. L. Snider, *Prime von Neumann regular rings and primitive group
algebras*, Proc. Amer. Math. Soc. **44** (1974), 244–250, Theorem 1.1: a prime ring in which every
nonzero right ideal contains a nonzero idempotent and which has a countable cofinal set of nonzero
two-sided ideals is primitive.  DaRT's `LOG_000577` (countable ∧ prime ∧ regular) is its
Corollary 1.3; this rule generalizes it from regular rings to `I₀` rings.

**Proof.**  `J(R) = 0` turns `I₀` into "every nonzero left ideal `R u` contains a nonzero
idempotent `f = t u`" (`P_48` is stated with left ideals; it is left/right symmetric).  The
Fisher–Snider recursion of `PrimitiveRing.isPrimitive_of_countable_of_prime_of_vonNeumannRegular`
used regularity only in its step: given an idempotent `e ≠ 1` and `a ≠ 0`, produce a nonzero
idempotent `x a y` killed by `e` on the left.  Primeness gives `u = (1 - e) r a s (1 - e) ≠ 0`;
with `f = t u` a nonzero idempotent, `g = u f t = u t u t` is idempotent (`g² = u f³ t`), nonzero
(`g u = u f`, and `f = t (u f)`), lies in `R a R`, and `e g = 0`.  The rest of the recursion
(a chain of idempotents, the union of `R eₙ`, a maximal left ideal containing it with zero core) is
unchanged.  The hypotheses are left/right symmetric, so the right half is the left half for `Rᵐᵒᵖ`.

**Extra hypothesis `[Nontrivial R]`**, as in `T_577`: the zero ring satisfies the elementwise
`P_9` and all other hypotheses vacuously but has no simple module.  DaRT assumes nontrivial rings.
-/

namespace FisherSniderIZero

variable {R : Type u} [Ring R]

/-- **The recursion step under `I₀`-type hypotheses.**  If every nonzero `u` has a left multiple
`t u` that is a nonzero idempotent, then in a prime ring, for an idempotent `e ≠ 1` and `a ≠ 0`
there are `x y` with `x a y` a nonzero idempotent and `e (x a y) = 0`. -/
theorem exists_idempotent_mul_mul
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hidem : ∀ u : R, u ≠ 0 → ∃ t : R, IsIdempotentElem (t * u) ∧ t * u ≠ 0)
    {e : R} (he : IsIdempotentElem e) (hne : e ≠ 1) {a : R} (ha : a ≠ 0) :
    ∃ x y : R, IsIdempotentElem (x * a * y) ∧ x * a * y ≠ 0 ∧ e * (x * a * y) = 0 := by
  have h1e : (1 : R) - e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hemul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  obtain ⟨r, hr⟩ : ∃ r : R, (1 - e) * r * a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime (1 - e) a hcon with h | h
    · exact h1e h
    · exact ha h
  obtain ⟨s, hs⟩ : ∃ s : R, ((1 - e) * r * a) * s * (1 - e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rcases hprime ((1 - e) * r * a) (1 - e) hcon with h | h
    · exact hr h
    · exact h1e h
  set u : R := ((1 - e) * r * a) * s * (1 - e) with hu
  obtain ⟨t, hf, hf0⟩ := hidem u hs
  have hgu : (1 - e) * r * a * (s * (1 - e) * t * u * t) = u * (t * u) * t := by
    rw [hu]; noncomm_ring
  refine ⟨(1 - e) * r, s * (1 - e) * t * u * t, ?_, ?_, ?_⟩
  · rw [hgu]
    change u * (t * u) * t * (u * (t * u) * t) = u * (t * u) * t
    have : u * (t * u) * t * (u * (t * u) * t) = u * ((t * u) * (t * u) * (t * u)) * t := by
      noncomm_ring
    rw [this, hf.eq, hf.eq]
  · rw [hgu]
    intro h0
    apply hf0
    have huf : u * (t * u) = 0 := by
      have : u * (t * u) * t * u = u * ((t * u) * (t * u)) := by noncomm_ring
      rw [h0, zero_mul, hf.eq] at this
      exact this.symm
    calc t * u = t * u * (t * u) := hf.eq.symm
      _ = t * (u * (t * u)) := by noncomm_ring
      _ = 0 := by rw [huf, mul_zero]
  · rw [hgu, hu]
    calc e * ((1 - e) * r * a * s * (1 - e) * (t * ((1 - e) * r * a * s * (1 - e))) * t)
        = (e * (1 - e)) * (r * a * s * (1 - e) * (t * ((1 - e) * r * a * s * (1 - e))) * t) := by
          noncomm_ring
      _ = 0 := by rw [hemul, zero_mul]

/-- **Fisher–Snider (countable case) under `I₀`-type hypotheses**: a countable prime ring in which
every nonzero principal left ideal contains a nonzero idempotent is left primitive. -/
theorem isPrimitive [Nontrivial R] [Countable R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hidem : ∀ u : R, u ≠ 0 → ∃ t : R, IsIdempotentElem (t * u) ∧ t * u ≠ 0) :
    P_74.left R := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat R
  have hstep : ∀ b c : R, ∃ f : R, IsIdempotentElem b → b ≠ 1 →
      IsIdempotentElem f ∧ f ≠ 1 ∧ b * f = b ∧ (c ≠ 0 → ∃ x y : R, f = 1 - x * c * y) := by
    intro b c
    by_cases hb : IsIdempotentElem b ∧ b ≠ 1
    · by_cases hc : c = 0
      · exact ⟨b, fun h1 h2 => ⟨h1, h2, h1, fun hc' => absurd hc hc'⟩⟩
      · obtain ⟨x, y, hidm, hne0, hkill⟩ :=
          exists_idempotent_mul_mul hprime hidem hb.1 hb.2 hc
        refine ⟨1 - x * c * y, fun _ _ => ⟨?_, ?_, ?_, fun _ => ⟨x, y, rfl⟩⟩⟩
        · change (1 - x * c * y) * (1 - x * c * y) = 1 - x * c * y
          have : (1 - x * c * y) * (1 - x * c * y)
              = 1 - x * c * y - (x * c * y - (x * c * y) * (x * c * y)) := by noncomm_ring
          rw [this, hidm, sub_self, sub_zero]
        · intro hcon
          exact hne0 (sub_eq_self.mp hcon)
        · rw [mul_sub, mul_one, hkill, sub_zero]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose F hF using hstep
  obtain ⟨e, he0, hesucc⟩ : ∃ e : ℕ → R, e 0 = 0 ∧ ∀ n, e (n + 1) = F (e n) (enum n) :=
    ⟨fun n => Nat.rec 0 (fun n b => F b (enum n)) n, rfl, fun _ => rfl⟩
  have hinv : ∀ n, IsIdempotentElem (e n) ∧ e n ≠ 1 := by
    intro n
    induction n with
    | zero => exact ⟨by rw [he0]; exact IsIdempotentElem.zero, by rw [he0]; exact zero_ne_one⟩
    | succ n ih =>
        obtain ⟨h1, h2, _, _⟩ := hF (e n) (enum n) ih.1 ih.2
        exact ⟨by rw [hesucc n]; exact h1, by rw [hesucc n]; exact h2⟩
  have hchain : ∀ n, e n * e (n + 1) = e n := by
    intro n
    obtain ⟨_, _, h3, _⟩ := hF (e n) (enum n) (hinv n).1 (hinv n).2
    rw [hesucc n]; exact h3
  set L : Ideal R := ⨆ n, Ideal.span {e n} with hL
  have hmono : Monotone fun n => (Ideal.span {e n} : Ideal R) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.mpr ⟨e n, by simpa [smul_eq_mul] using hchain n⟩
  have hone : ∀ n : ℕ, (1 : R) ∉ (Ideal.span {e n} : Ideal R) := by
    intro n hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hc
    exact (hinv n).2 (by rw [← one_mul (e n), ← hc, mul_assoc, (hinv n).1])
  have hLtop : L ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, hL,
      Submodule.mem_iSup_of_directed _ (hmono.directed_le)]
    rintro ⟨n, hn⟩
    exact hone n hn
  obtain ⟨m, hm, hLm⟩ := L.exists_le_maximal hLtop
  have hmem : ∀ n, e n ∈ m := by
    intro n
    refine hLm ?_
    rw [hL, Submodule.mem_iSup_of_directed _ hmono.directed_le]
    exact ⟨n, Ideal.mem_span_singleton_self _⟩
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hm fun r hr => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨n, rfl⟩ := henum r
  obtain ⟨_, _, _, h4⟩ := hF (e n) (enum n) (hinv n).1 (hinv n).2
  obtain ⟨x, y, hxy⟩ := h4 hr
  have hxym : x * enum n * y ∈ m := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hcon y)
  have : (1 : R) ∈ m := by
    have := m.add_mem (hmem (n + 1)) hxym
    rwa [hesucc n, hxy, sub_add_cancel] at this
  exact hm.ne_top (Ideal.eq_top_iff_one m |>.mpr this)

/-- `J(R) = 0` and `I₀`: every nonzero `u` has a left multiple `t u` that is a nonzero
idempotent. -/
theorem exists_idempotent_of_P_6_of_P_48 (h6 : P_6 R) (h48 : P_48 R) (u : R) (hu : u ≠ 0) :
    ∃ t : R, IsIdempotentElem (t * u) ∧ t * u ≠ 0 := by
  have h6' : Ring.jacobson R = ⊥ := h6
  have hnot : ¬ Ideal.span {u} ≤ Ring.jacobson R := by
    rw [h6', le_bot_iff, Ideal.span_singleton_eq_bot]
    exact hu
  obtain ⟨f, hf, hfi, hf0⟩ := h48 (Ideal.span {u}) hnot
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  exact ⟨t, hfi, hf0⟩

end FisherSniderIZero

variable {R : Type u} [Ring R]

/-- Left half of **T_100923**. -/
theorem T_100923_left [Nontrivial R] (h : P_149 R ∧ P_9 R ∧ P_6 R ∧ P_48 R) : P_74.left R := by
  obtain ⟨h149, h9, h6, h48⟩ := h
  have : Countable R := h149
  exact FisherSniderIZero.isPrimitive h9
    (FisherSniderIZero.exists_idempotent_of_P_6_of_P_48 h6 h48)

/-- **T_100923** (matching `T_100923/LOG.yaml`, `0:149 ∧ 0:9 ∧ 0:6 ∧ 0:48 ⟹ 2:74 ∧ 3:74`):
*a countable prime semiprimitive `I₀` ring is primitive on both sides* (Fisher–Snider 1974,
Thm 1.1). -/
@[dart_ring_theorem]
theorem T_100923 [Nontrivial R] :
    P_149 R ∧ P_9 R ∧ P_6 R ∧ P_48 R → P_74.left R ∧ P_74.right R := by
  rintro ⟨h149, h9, h6, h48⟩
  refine ⟨T_100923_left ⟨h149, h9, h6, h48⟩, ?_⟩
  exact T_100923_left (R := Rᵐᵒᵖ)
    ⟨(P_149.symmetric_iff R).mp h149, (P_9.symmetric_iff R).mp h9, (P_6.symmetric_iff R).mp h6,
      (P_48.symmetric_iff R).mp h48⟩

end DartLean
