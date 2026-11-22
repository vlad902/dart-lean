module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Injectivity.NYTheorem422

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100894` — essential left socle ∧ left nonsingular ∧ right Kasch ⟹ semiprimitive

This strengthens the rule "semiprimary ∧ left nonsingular ∧ right Kasch ⟹ semisimple":
semiprimary is replaced by "essential left socle" and the conclusion is `J(R) = 0`.  The original
rule is recovered as `T_100894_of_P_20` (a semiprimary ring has essential left socle and
`R ⧸ J(R)` semisimple).

**Proof.**  Write `J = J(R)`.

1. *Key lemma* (`NonsingularKasch.mul_eq_zero`): if `R` is left nonsingular and right Kasch, then
   `L J = 0` for every minimal left ideal `L`.  Let `0 ≠ x ∈ L`.
   * `l(x)` is not essential, so some left ideal `K ≠ 0` has `K ∩ l(x) = 0`.  For `0 ≠ k ∈ K`,
     `kx ≠ 0` generates `L`, so `x = s k x`; `e := s k ∈ K` has `e x = x`, and `e² - e ∈ K ∩ l(x)`
     makes `e` a nonzero idempotent.
   * `(1 - e) R` is a proper right ideal (`1 = (1 - e) a` gives `e = (e - e²) a = 0`); let `M ⊇ it`
     be a maximal right ideal.  By right Kasch, `R / M` embeds in `R_R`; the image `y ≠ 0` of `1̄`
     satisfies `y M = 0`, so `y = y e` and `y J = 0` (`J ⊆ M`).
   * `y = y e ∈ K`, so `y x ≠ 0` generates `L`: `x = r y x`, and `r y - e ∈ K ∩ l(x)` gives
     `r y = e`.  For `j ∈ J`, `x j ∈ J`, hence `x j = e x j = r y (x j) = 0`.
2. So the left socle lies in `l(j)` for each `j ∈ J`; the left socle being essential, `l(j)` is
   essential, and left nonsingularity gives `j = 0`.

Elementary; a search of the held literature (Lam's *Lectures*, Nicholson–Yousif) found no
statement of this mixed-side rule, so it carries no citation.
-/

namespace NonsingularKasch

variable {R : Type u} [Ring R]

/-- **Left nonsingular ∧ right Kasch ⟹ `Soc(_R R) · J(R) = 0`**, elementwise: every element of a
minimal left ideal annihilates `J(R)` from the left. -/
theorem mul_eq_zero (hns : IsLeftNonsingular R) (hK : P_81.toPred Rᵐᵒᵖ) {L : Ideal R}
    (hL : IsSimpleModule R L) {x : R} (hx : x ∈ L) {j : R} (hj : j ∈ Ring.jacobson R) :
    x * j = 0 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  have hatom : IsAtom L := isSimpleModule_iff_isAtom.mp hL
  -- every nonzero element of `L` generates `L`
  have hgen : ∀ z ∈ L, z ≠ 0 → ∃ a : R, a * z = x := by
    intro z hz hz0
    have hle : Ideal.span {z} ≤ L := (Ideal.span_singleton_le_iff_mem _).mpr hz
    have hne : Ideal.span {z} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hz0
    have heq : Ideal.span {z} = L := (hatom.le_iff.mp hle).resolve_left hne
    have : x ∈ Ideal.span {z} := heq ▸ hx
    exact Ideal.mem_span_singleton'.mp this
  -- `l(x)` is not essential
  have hness : ¬ IsEssential (leftAnnihilator ({x} : Set R)) := fun h => hx0 (hns x h)
  unfold IsEssential at hness
  push Not at hness
  obtain ⟨K, hK0, hKinf⟩ := hness
  have hKz : ∀ k ∈ K, k * x = 0 → k = 0 := by
    intro k hk hkx
    have : k ∈ leftAnnihilator ({x} : Set R) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hkx, hk⟩
    rw [hKinf] at this
    exact (Submodule.mem_bot R).mp this
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hkx : k * x ≠ 0 := fun h => hk0 (hKz k hkK h)
  obtain ⟨s, hs⟩ := hgen (k * x) (Ideal.mul_mem_left L k hx) hkx
  set e := s * k with he_def
  have heK : e ∈ K := Ideal.mul_mem_left K s hkK
  have hex : e * x = x := by rw [he_def, mul_assoc]; exact hs
  have he0 : e ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hex
    exact hx0 hex.symm
  have hee : e * e = e := by
    have hmem : e * e - e ∈ K := K.sub_mem (Ideal.mul_mem_left K e heK) heK
    have := hKz _ hmem (by rw [sub_mul, mul_assoc, hex, hex, sub_self])
    exact sub_eq_zero.mp this
  -- the right ideal `(1 - e) R`, as a left ideal of `Rᵐᵒᵖ`, is proper
  set P : Ideal Rᵐᵒᵖ := Ideal.span {op (1 - e)} with hP_def
  have hPtop : P ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rᵐᵒᵖ) ∈ P := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
    have ha' : (1 - e) * unop a = 1 := by
      have := congrArg unop ha
      simpa using this
    apply he0
    calc e = e * ((1 - e) * unop a) := by rw [ha', mul_one]
      _ = (e - e * e) * unop a := by noncomm_ring
      _ = 0 := by rw [hee, sub_self, zero_mul]
  obtain ⟨M, hMmax, hPM⟩ := Ideal.exists_le_maximal P hPtop
  have hsimple : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ M) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hMmax)
  obtain ⟨I, -, ⟨g⟩⟩ := hK (Rᵐᵒᵖ ⧸ M) hsimple
  set Y : Rᵐᵒᵖ := (g (Submodule.Quotient.mk 1) : Rᵐᵒᵖ) with hY_def
  have hYM : ∀ m ∈ M, m * Y = 0 := by
    intro m hm
    have h1 : g (Submodule.Quotient.mk m) = m • g (Submodule.Quotient.mk 1) := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    have h2 : (Submodule.Quotient.mk m : Rᵐᵒᵖ ⧸ M) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr hm
    rw [h2, map_zero] at h1
    have := congrArg (fun z : I => (z : Rᵐᵒᵖ)) h1
    simpa [hY_def] using this.symm
  have hY0 : Y ≠ 0 := by
    intro h
    have hg : g (Submodule.Quotient.mk 1) = 0 := Subtype.ext (by simpa [hY_def] using h)
    have : (Submodule.Quotient.mk 1 : Rᵐᵒᵖ ⧸ M) = 0 := g.injective (by rw [hg, map_zero])
    exact hMmax.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp this))
  set y := unop Y with hy_def
  have hyM : ∀ m ∈ M, y * unop m = 0 := by
    intro m hm
    have := congrArg unop (hYM m hm)
    simpa [hy_def] using this
  have hye : y * e = y := by
    have := hyM (op (1 - e)) (hPM (Ideal.mem_span_singleton_self _))
    rw [unop_op, mul_sub, mul_one] at this
    exact (sub_eq_zero.mp this).symm
  have hyJ : ∀ j' ∈ Ring.jacobson R, y * j' = 0 := by
    intro j' hj'
    have hmem : op j' ∈ M :=
      Ring.jacobson_le_of_isMaximal M (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj')
    simpa using hyM (op j') hmem
  have hy0 : y ≠ 0 := by
    intro h
    apply hY0
    rw [← op_unop Y, ← hy_def, h, op_zero]
  have hyK : y ∈ K := hye ▸ Ideal.mul_mem_left K y heK
  have hyx : y * x ≠ 0 := fun h => hy0 (hKz y hyK h)
  obtain ⟨r, hr⟩ := hgen (y * x) (Ideal.mul_mem_left L y hx) hyx
  have hry : r * y = e := by
    have hmem : r * y - e ∈ K := K.sub_mem (Ideal.mul_mem_left K r hyK) heK
    have := hKz _ hmem (by rw [sub_mul, mul_assoc, hr, hex, sub_self])
    exact sub_eq_zero.mp this
  have hxj : x * j ∈ Ring.jacobson R := Ideal.mul_mem_left _ x hj
  calc x * j = e * x * j := by rw [hex]
    _ = r * (y * (x * j)) := by rw [← hry]; noncomm_ring
    _ = 0 := by rw [hyJ _ hxj, mul_zero]

/-- The left socle lies in the left annihilator of every element of `J(R)`. -/
theorem socle_le_leftAnnihilator (hns : IsLeftNonsingular R) (hK : P_81.toPred Rᵐᵒᵖ) {j : R}
    (hj : j ∈ Ring.jacobson R) : Ring.socle R ≤ leftAnnihilator ({j} : Set R) := by
  rw [Ring.socle_def]
  refine sSup_le fun L hL x hx => ?_
  exact mem_leftAnnihilator_singleton.mpr (mul_eq_zero hns hK hL hx hj)

/-- Left nonsingular ∧ right Kasch ∧ essential left socle ⟹ `J(R) = 0`. -/
theorem jacobson_eq_bot (hns : IsLeftNonsingular R) (hK : P_81.toPred Rᵐᵒᵖ)
    (hsoc : IsEssential (Ring.socle R)) : Ring.jacobson R = ⊥ := by
  refine eq_bot_iff.mpr fun j hj => (Submodule.mem_bot R).mpr ?_
  exact hns j (hsoc.mono (socle_le_leftAnnihilator hns hK hj))

end NonsingularKasch

/-- **`T_100894`**: essential left socle ∧ left nonsingular ∧ right Kasch ⟹ semiprimitive. -/
@[dart_ring_theorem]
theorem T_100894 {R : Type u} [Ring R] : P_101.left R ∧ P_73.left R ∧ P_81.right R → P_6 R :=
  fun ⟨h101, h73, h81⟩ => NonsingularKasch.jacobson_eq_bot h73 h81 h101

/-- The mirror of `T_100894`: essential right socle ∧ right nonsingular ∧ left Kasch ⟹
semiprimitive. -/
theorem T_100894_right (R : Type u) [Ring R] (h101 : P_101.right R) (h73 : P_73.right R)
    (h81 : P_81.left R) : P_6 R :=
  (SymmetricRingProperty.symmetric_iff' R P_6).mpr
    (T_100894 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_iff_left_op R).mp h101,
      (RingProperty.right_iff_left_op R).mp h73, (RingProperty.left_iff_right_op R).mp h81⟩)

/-- The version with hypothesis semiprimary ∧ left nonsingular ∧ right Kasch ⟹ semisimple.
A semiprimary ring has essential left socle (`NY422.isEssential_socle`) and semisimple `R ⧸ J`. -/
theorem T_100894_of_P_20 (R : Type u) [Ring R] (h20 : P_20 R) (h73 : P_73.left R)
    (h81 : P_81.right R) : P_5 R := by
  have : IsSemiprimaryRing R := h20
  have hJ : Ring.jacobson R = ⊥ := T_100894 ⟨NY422.isEssential_socle, h73, h81⟩
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  exact ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)).isSemisimpleRing

end DartLean
