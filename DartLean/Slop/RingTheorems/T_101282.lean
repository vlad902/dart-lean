module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Injectivity.IkedaNakayama

@[expose] public section

universe u

namespace DartLean

/-! # `T_101282` — left duo ∧ right Ikeda–Nakayama ⟹ right simple-injective

**Citation.**  No published source is known (nor for the commutative case `T_100427`).  The one external input,
Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000) 1001–1010, Corollary 4,
is proved here (`IkedaNakayama.exists_idem_of_disjoint`) from N&Y Theorem 6.31 as already
formalized in `DartLean/Slop/CSContinuous/Continuous.lean`.

**Proof** (left-handed core, in a ring `S` with `S t ⊆ t S` for all `t` and left IN; apply it to
`S = Rᵐᵒᵖ`).  Let `f : T → S` be left linear with simple image `K` and `s = f t₀ ≠ 0`.

1. Idempotents are central: `S e ⊆ e S` and `S (1 - e) ⊆ (1 - e) S` give `e r e = r e` and
   `(1 - e) r (1 - e) = r (1 - e)`, so `e r = e r e = r e`.
2. `K ∩ S t₀ ≠ 0`: otherwise CNY Corollary 4 gives `e = e²` with `K ⊆ S e`, `S t₀ ⊆ S (1 - e)`,
   so `s = s e = e s = f (e t₀) = f (t₀ e) = 0`.
3. `K` is simple, so `s ∈ S t₀ ⊆ t₀ S`: `s = t₀ d`.
4. `d` right-annihilates `ker f ∩ S t₀` (`f (r t₀) = r s = 0` gives `r t₀ d = 0`), so IN splits
   `d = b + c` with `(ker f) b = 0` and `t₀ c = 0`; hence `t₀ b = s`.
5. For `x ∈ T` with `f x = r s`, `x - r t₀ ∈ ker f`, so `x b = r t₀ b = r s = f x`. -/

namespace IkedaNakayama

variable {R : Type u} [Ring R]

/-- **Camillo–Nicholson–Yousif, Corollary 4** (left-handed): in a ring where disjoint left ideals
have right annihilators summing to `R` (e.g. a left IN ring), disjoint left ideals `P`, `Q` lie in
`R e` and `R (1 - e)` for some idempotent `e`.

Take `D ⊇ Q` maximal disjoint from `P`, then `C ⊇ P` maximal disjoint from `D`; `D` is then also
maximal disjoint from `C`, and N&Y Theorem 6.31 makes `C = R e`, `D = R (1 - e)`. -/
theorem exists_idem_of_disjoint (h : IsAnnSplitRing R) {P Q : Ideal R} (hPQ : Disjoint P Q) :
    ∃ e : R, IsIdempotentElem e ∧ P ≤ Ideal.span {e} ∧ Q ≤ Ideal.span {(1 : R) - e} := by
  obtain ⟨D, hQD, hDmax⟩ := exists_maximal_disjoint_of_le (a := Q) (b := P) hPQ
  obtain ⟨C, hPC, hCmax⟩ := exists_maximal_disjoint_of_le (a := P) (b := D) hDmax.1.symm
  have hDmax' : Maximal (fun X : Ideal R => Disjoint C X) D :=
    ⟨hCmax.1.symm, fun X hX hDX => hDmax.2 (hX.mono_left hPC) hDX⟩
  obtain ⟨e, he, hCe, hDe⟩ := exists_isIdempotentElem_of_maximal_disjoint h hDmax' hCmax
  exact ⟨e, he, hCe ▸ hPC, hDe ▸ hQD⟩

end IkedaNakayama

namespace SimpleInjectiveRules

variable {R : Type u} [Ring R]

/-- In a ring with `R e ⊆ e R` for all `e` ("right duo"), every idempotent is central. -/
theorem mul_comm_of_isIdempotentElem_of_rightDuo (hduo : ∀ r t : R, ∃ c : R, r * t = t * c)
    {e : R} (he : IsIdempotentElem e) (r : R) : e * r = r * e := by
  obtain ⟨c, hc⟩ := hduo r e
  obtain ⟨c', hc'⟩ := hduo r (1 - e)
  have h1 : e * r * e = r * e := by rw [mul_assoc, hc, ← mul_assoc, he.eq]
  have h2 : (1 - e) * r * (1 - e) = r * (1 - e) := by
    rw [mul_assoc, hc', ← mul_assoc, he.one_sub.eq]
  have h3 : e * r * e - e * r = 0 := by
    rw [← sub_eq_zero] at h2
    rw [← h2]
    noncomm_ring
  rw [← h1, sub_eq_zero.mp h3]

/-- **Right duo ∧ left Ikeda–Nakayama ⟹ left simple-injective** (left-handed core of
`T_101282`). -/
theorem P_107_left_of_rightDuo_of_P_106_left (hduo : ∀ r t : R, ∃ c : R, r * t = t * c)
    (hIN : P_106.left R) : P_107.left R := by
  rw [P_107_left_iff]
  intro T f hs
  have hK := isAtom_range hs
  obtain ⟨_, ⟨⟨t, htT⟩, rfl⟩, hk0⟩ := (Submodule.ne_bot_iff _).mp hK.1
  have hs0 : f ⟨t, htT⟩ ≠ 0 := by simpa using hk0
  set s := f ⟨t, htT⟩ with hsdef
  have hfmul : ∀ (a x : R) (hx : x ∈ T), f ⟨a * x, T.mul_mem_left a hx⟩ = a * f ⟨x, hx⟩ :=
    fun a x hx => by
      have := f.map_smul a ⟨x, hx⟩
      simpa using this
  have hKs : LinearMap.range f = Ideal.span {s} := eq_span_of_isAtom hK ⟨_, rfl⟩ hs0
  -- Step 1: `s ∈ R t`.
  have hst : s ∈ Ideal.span {t} := by
    by_contra hns
    have hdisj : LinearMap.range f ⊓ Ideal.span {t} = ⊥ := by
      rcases hK.le_iff.mp (inf_le_left : LinearMap.range f ⊓ Ideal.span {t} ≤ _) with h | h
      · exact h
      · exact absurd ((inf_eq_left.mp h) ⟨_, rfl⟩) hns
    obtain ⟨e, he, hKe, hte⟩ := IkedaNakayama.exists_idem_of_disjoint
      (IkedaNakayama.isAnnSplitRing_of_p106_left hIN) (disjoint_iff.mpr hdisj)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hKe ⟨_, rfl⟩)
    have hse : s * e = s := by
      change f ⟨t, htT⟩ * e = f ⟨t, htT⟩
      rw [← ha, mul_assoc, he.eq]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hte (Ideal.mem_span_singleton_self t))
    have hte0 : t * e = 0 := by
      rw [← hb, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
    apply hs0
    rw [← hse, ← mul_comm_of_isIdempotentElem_of_rightDuo hduo he, hsdef, ← hfmul e t htT]
    have : (⟨e * t, T.mul_mem_left e htT⟩ : T) = 0 :=
      Subtype.ext (by
        change e * t = 0
        rw [mul_comm_of_isIdempotentElem_of_rightDuo hduo he, hte0])
    rw [this, map_zero]
  obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton'.mp hst
  obtain ⟨d, hd⟩ := hduo d' t
  have hd : t * d = s := by rw [← hd, hd']
  -- Step 2: split `d`.
  set T' : Ideal R := (LinearMap.ker f).map T.subtype with hT'
  have hmemT' : ∀ (x : R) (hx : x ∈ T), f ⟨x, hx⟩ = 0 → x ∈ T' := fun x hx h0 =>
    ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  obtain ⟨b, c, hb, hcc, hdbc⟩ := (hIN T' (Ideal.span {t}) d).mp (by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨⟨y, hyT⟩, hy0, rfl⟩ := hx1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx2
    have hr : r * t = y := hr
    have hy0 : f ⟨y, hyT⟩ = 0 := hy0
    have hrs : r * s = 0 := by
      rw [← hfmul r t htT, ← hy0]
      congr 1
      exact Subtype.ext hr
    change y * d = 0
    rw [← hr, mul_assoc, hd, hrs])
  have htb : t * b = s := by
    have htc : t * c = 0 := hcc t (Ideal.mem_span_singleton_self t)
    rw [← hd, hdbc, mul_add, htc, add_zero]
  refine ⟨b, fun x hx => ?_⟩
  have hfx : f ⟨x, hx⟩ ∈ Ideal.span {s} := hKs ▸ ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hfx
  have huT : x - r * t ∈ T := T.sub_mem hx (T.mul_mem_left r htT)
  have hfu : f ⟨x - r * t, huT⟩ = 0 := by
    have : (⟨x - r * t, huT⟩ : T) = ⟨x, hx⟩ - ⟨r * t, T.mul_mem_left r htT⟩ := rfl
    rw [this, map_sub, hfmul r t htT, ← hr, sub_self]
  have hub : (x - r * t) * b = 0 := hb _ (hmemT' _ huT hfu)
  rw [sub_mul, sub_eq_zero, mul_assoc, htb] at hub
  rw [hub, hr]

end SimpleInjectiveRules

variable {R : Type u} [Ring R]

/-- **T_101282** (side codes `2:84 ∧ 3:106 ⟹ 3:107`): *left duo ∧ right Ikeda–Nakayama ⟹ right
simple-injective.* -/
@[dart_ring_theorem]
theorem T_101282 : P_84.left R ∧ P_106.right R → P_107.right R := by
  rintro ⟨hduo, hIN⟩
  refine SimpleInjectiveRules.P_107_left_of_rightDuo_of_P_106_left (R := Rᵐᵒᵖ) ?_ hIN
  intro r t
  have hI := hduo (Ideal.span {t.unop})
  have hmem : t.unop * r.unop ∈ Ideal.span {t.unop} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨MulOpposite.op x, MulOpposite.unop_injective ?_⟩
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
  exact hx.symm

/-- **T_101282, mirror** (`3:84 ∧ 2:106 ⟹ 2:107`): right duo ∧ left IN ⟹ left simple-injective. -/
theorem T_101282_mirror : P_84.right R ∧ P_106.left R → P_107.left R := by
  rintro ⟨hduo, hIN⟩
  exact SimpleInjectiveRules.P_107_left_of_rightDuo_of_P_106_left
    (SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo) hIN

end DartLean
