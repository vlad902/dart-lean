module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.RingProperties.P_179.Meta
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.Radicals.SimpleRing
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.FPF.StronglyRegularFPF
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.QuasiFrobenius.NakayamaKasch
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle

@[expose] public section

/-! # Right mininjectivity of a local left chain ring with nilpotent radical

Local step of the argument that a left principal ideal ring is right mininjective.

Let `A` be a local ring whose principal left ideals form a chain (`hchain`) and whose radical
`J = J(A)` is nilpotent.  For `x ≠ 0` let `s` be the *depth* of `x` (`x ∈ Jˢ ∖ Jˢ⁺¹`).  Then
`Jˢ = A x`: for `y ∈ Jˢ` the chain gives `y ∈ A x`, or `x = r y` with `r` a unit (a non-unit `r`
would put `x` in `Jˢ⁺¹`).  If moreover `x J = 0`, then `Jˢ⁺¹ = Jˢ J = A x J = 0`, so the depth of
`x` is the largest `s` with `Jˢ ≠ 0`.  Two nonzero elements `k, b` of the right socle
`l(J) = {x | x J = 0}` therefore have the same depth and `A k = Jˢ = A b`, which is right
mininjectivity: a minimal right ideal `kA` has `r(k) = J`, so `b ∈ l(r(k))` means `b J = 0`.
-/

universe u

namespace DartLean

open MulOpposite

namespace PIRMininjective

variable {A : Type u} [Ring A] [IsLocalRing A]

omit [IsLocalRing A] in
/-- Every nonzero element of a ring with `J^m = 0` has a depth. -/
theorem exists_depth {m : ℕ} (hnil : Ring.jacobson A ^ m = ⊥) {x : A} (hx : x ≠ 0) :
    ∃ s, x ∈ Ring.jacobson A ^ s ∧ x ∉ Ring.jacobson A ^ (s + 1) := by
  classical
  have hex : ∃ n, x ∉ Ring.jacobson A ^ n := ⟨m, by rw [hnil]; simpa using hx⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hspec := Nat.find_spec hex
  rw [hs] at hspec
  refine ⟨s, ?_, hspec⟩
  have := Nat.find_min hex (show s < Nat.find hex by omega)
  simpa using this

omit [IsLocalRing A] in
theorem mul_mem_pow_succ {r y : A} (hr : r ∈ Ring.jacobson A) {s : ℕ}
    (hy : y ∈ Ring.jacobson A ^ s) : r * y ∈ Ring.jacobson A ^ (s + 1) := by
  cases s with
  | zero => rw [zero_add, Submodule.pow_one]; exact (Ring.jacobson A).mul_mem_right y hr
  | succ n =>
    rw [(Ring.jacobson A).pow_succ' (Nat.succ_ne_zero n)]
    exact Submodule.mul_mem_mul hr hy

/-- If `x ∈ Jˢ ∖ Jˢ⁺¹` in a local left chain ring, then `Jˢ ⊆ A x`. -/
theorem exists_mul_eq_of_depth
    (hchain : ∀ a b : A, (∃ r, a = r * b) ∨ ∃ r, b = r * a)
    {s : ℕ} {x : A} (hx' : x ∉ Ring.jacobson A ^ (s + 1))
    {y : A} (hy : y ∈ Ring.jacobson A ^ s) : ∃ r, y = r * x := by
  rcases hchain y x with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, hr⟩
  · rcases IsLocalRing.isUnit_or_mem_jacobson r with hu | hrJ
    · obtain ⟨u, rfl⟩ := hu
      refine ⟨↑u⁻¹, ?_⟩
      rw [hr, ← mul_assoc]
      simp
    · exfalso
      apply hx'
      rw [hr]
      exact mul_mem_pow_succ hrJ hy

/-- The key comparison: nonzero `k, b` killed by `J` on the right lie in the same `A k`. -/
theorem exists_mul_eq_of_mul_jacobson_eq_zero
    (hchain : ∀ a b : A, (∃ r, a = r * b) ∨ ∃ r, b = r * a)
    {m : ℕ} (hnil : Ring.jacobson A ^ m = ⊥)
    {k b : A} (hkJ : ∀ j ∈ Ring.jacobson A, k * j = 0)
    (hbJ : ∀ j ∈ Ring.jacobson A, b * j = 0) (hk0 : k ≠ 0) : ∃ c, b = c * k := by
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  obtain ⟨s, hks, hks'⟩ := exists_depth hnil hk0
  obtain ⟨t, hbt, hbt'⟩ := exists_depth hnil hb0
  have hbot : ∀ {x : A} {n : ℕ}, x ∉ Ring.jacobson A ^ (n + 1) →
      (∀ j ∈ Ring.jacobson A, x * j = 0) → Ring.jacobson A ^ n ≤ Ideal.span {x} →
      Ring.jacobson A ^ (n + 1) = ⊥ := by
    intro x n _ hxJ hle
    rw [Submodule.pow_succ, eq_bot_iff]
    refine Submodule.mul_le.mpr fun y hy j hj => ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle hy)
    rw [Submodule.mem_bot, ← hr, mul_assoc, hxJ j hj, mul_zero]
  have hkle : Ring.jacobson A ^ s ≤ Ideal.span {k} := fun y hy => by
    obtain ⟨r, hr⟩ := exists_mul_eq_of_depth hchain hks' hy
    exact Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩
  have hble : Ring.jacobson A ^ t ≤ Ideal.span {b} := fun y hy => by
    obtain ⟨r, hr⟩ := exists_mul_eq_of_depth hchain hbt' hy
    exact Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩
  have hk1 := hbot hks' hkJ hkle
  have hb1 := hbot hbt' hbJ hble
  have hst : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · exfalso
      have : b ∈ Ring.jacobson A ^ (s + 1) := Ideal.pow_le_pow_right h hbt
      rw [hk1] at this
      exact hb0 (by simpa using this)
    · exact h
    · exfalso
      have : k ∈ Ring.jacobson A ^ (t + 1) := Ideal.pow_le_pow_right h hks
      rw [hb1] at this
      exact hk0 (by simpa using this)
  subst hst
  obtain ⟨r, hr⟩ := exists_mul_eq_of_depth hchain hks' hbt
  exact ⟨r, hr⟩

omit [IsLocalRing A] in
/-- **A minimal right ideal `k R` is killed by the radical**: `k J = 0`. -/
theorem mul_eq_zero_of_isAtom {k : A} (ha : IsAtom (Ideal.span {op k} : Ideal Aᵐᵒᵖ)) {j : A}
    (hj : j ∈ Ring.jacobson A) : k * j = 0 := by
  have hk0 : k ≠ 0 := by
    intro h
    apply ha.1
    simp [h]
  by_contra hne
  have hz : (op j * op k : Aᵐᵒᵖ) = op (k * j) := by simp
  have hle : (Ideal.span {op j * op k} : Ideal Aᵐᵒᵖ) ≤ Ideal.span {op k} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op j, rfl⟩
  have hne' : (Ideal.span {op j * op k} : Ideal Aᵐᵒᵖ) ≠ ⊥ := by
    intro h
    apply hne
    have := Ideal.span_singleton_eq_bot.mp h
    rw [hz] at this
    exact op_injective this
  have heq := (ha.le_iff.mp hle).resolve_left hne'
  have hk : op k ∈ (Ideal.span {op j * op k} : Ideal Aᵐᵒᵖ) := by
    rw [heq]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
  have hkc : k = k * (j * c.unop) := by
    have := congrArg unop hc
    simp only [unop_mul, unop_op] at this
    rw [← mul_assoc]
    exact this.symm
  have hjc : j * c.unop ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_right _ hj
  have hu' := (mem_jacobson_iff_isUnit.mp hjc (-1) 1)
  simp only [neg_mul, one_mul, mul_one, ← sub_eq_add_neg] at hu'
  apply hk0
  obtain ⟨v, hv⟩ := hu'
  have : k * (1 - j * c.unop) = 0 := by rw [mul_sub, mul_one, ← hkc, sub_self]
  calc k = k * (1 - j * c.unop) * ↑v⁻¹ := by
        rw [← hv]; simp
    _ = 0 := by rw [this, zero_mul]

/-- **A local left chain ring with nilpotent radical is right mininjective.** -/
theorem P_179_right_of_local_chain
    (hchain : ∀ a b : A, (∃ r, a = r * b) ∨ ∃ r, b = r * a)
    {m : ℕ} (hnil : Ring.jacobson A ^ m = ⊥) : P_179.right A := by
  change P_179.left Aᵐᵒᵖ
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  obtain ⟨k, rfl⟩ : ∃ k, a = op k := ⟨a.unop, rfl⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = op b' := ⟨b.unop, rfl⟩
  have hk0 : k ≠ 0 := by
    intro h
    apply ha.1
    simp [h]
  have hkJ : ∀ j ∈ Ring.jacobson A, k * j = 0 := fun j hj => mul_eq_zero_of_isAtom ha hj
  have hbJ : ∀ j ∈ Ring.jacobson A, b' * j = 0 := by
    intro j hj
    have h1 : op j * op k = 0 := by
      rw [← op_mul, hkJ j hj, op_zero]
    have := hb (op j) h1
    have := congrArg unop this
    simpa using this
  obtain ⟨c, hc⟩ := exists_mul_eq_of_mul_jacobson_eq_zero hchain hnil hkJ hbJ hk0
  exact ⟨op c, by rw [← op_mul, ← hc]⟩

/-! ### The corner at a local idempotent -/

section Corner

variable {R : Type u} [Ring R]

/-- The principal left ideals of a corner `eRe` below a left chain `Re` form a chain. -/
theorem corner_chain {e : R} (hei : IsIdempotentElem e)
    (hchainR : ∀ N N' : Ideal R, N ≤ Ideal.span {e} → N' ≤ Ideal.span {e} → N ≤ N' ∨ N' ≤ N) :
    ∀ a b : hei.Corner, (∃ r, a = r * b) ∨ ∃ r, b = r * a := by
  have hmemC : ∀ a : R, e * (e * a * e) = e * a * e ∧ e * a * e * e = e * a * e := fun a =>
    ⟨by rw [← mul_assoc, ← mul_assoc, hei.eq], by rw [mul_assoc, hei.eq]⟩
  let toC : R → hei.Corner := fun a => ⟨e * a * e, (Subsemigroup.mem_corner_iff hei).mpr (hmemC a)⟩
  have hval : ∀ s : hei.Corner, e * s.val = s.val ∧ s.val * e = s.val := fun s =>
    (Subsemigroup.mem_corner_iff hei).mp s.property
  have hspan : ∀ s : hei.Corner, Ideal.span {s.val} ≤ Ideal.span {e} := fun s => by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mpr (hval s).2
  intro a b
  rcases hchainR _ _ (hspan a) (hspan b) with h | h
  · left
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    exact ⟨toC r, Subtype.ext (by
      change a.val = e * r * e * b.val
      rw [mul_assoc (e * r), (hval b).1, mul_assoc, hr, (hval a).1])⟩
  · right
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    exact ⟨toC r, Subtype.ext (by
      change b.val = e * r * e * a.val
      rw [mul_assoc (e * r), (hval a).1, mul_assoc, hr, (hval b).1])⟩

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **The corner of a left Artinian left PIR at a local idempotent is right mininjective.** -/
theorem P_179_right_corner [IsArtinianRing R] [IsPrincipalIdealRing R] {e : R}
    (he : IsLocalIdempotent e) : P_179.right he.isIdempotentElem.Corner := by
  have hei := he.isIdempotentElem
  obtain ⟨n, e', hcomp, hmax'⟩ := DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  have hfin := PIRSerial.length_ne_top_of_completeOrthogonalIdempotents hcomp hmax'
  have hchainR := PIRSerial.chain_of_le_span hfin hei (isMaximal_topKernel_of_isLocalIdempotent he)
  obtain ⟨hei', hloc⟩ := isLocalIdempotent_iff.mp he
  have : IsLocalRing hei.Corner := hloc
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  refine P_179_right_of_local_chain (m := m) (corner_chain hei hchainR) ?_
  rw [eq_bot_iff]
  intro q hq
  have := val_mem_jacobson_pow_of_mem_jacobson_pow hei m hq
  rw [hm] at this
  have h0 : q.val = 0 := by simpa using this
  exact Subtype.ext h0


/-! ### Morita reduction to the corner -/

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **A left Artinian left PIR with a full local idempotent is right mininjective**: it is Morita
equivalent to the local corner `eRe` (`Corner.corner_isMoritaEquivalent`), which is right
mininjective by `P_179_right_corner`; right mininjectivity is Morita invariant (`MP_1_P_179`). -/
theorem P_179_right_of_full_local [IsArtinianRing R] [IsPrincipalIdealRing R] {e : R}
    (he : IsLocalIdempotent e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    P_179.right R := by
  have hG := he.isIdempotentElem
  have hG' : IsIdempotentElem (op e) := by
    change op e * op e = op e
    rw [← op_mul, hG.eq]
  have hfull' := RingRelationMeta.span_op_eq_top hfull
  have hM : IsMoritaEquivalent ℤ hG'.Corner Rᵐᵒᵖ :=
    IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent hG' hfull')
  have hCop : P_179.left (hG.Corner)ᵐᵒᵖ := P_179_right_corner he
  exact MP_1_P_179 hM (P_179.well_defined (opCornerEquiv' hG hG') hCop)

end Corner

/-! ### Primary factors -/

section Primary

variable {B : Type u} [Ring B]

/-- A nonzero idempotent is not in a nilpotent ideal. -/
theorem idem_not_mem_of_pow_eq_bot {W : Ideal B} {s : ℕ} (hs : W ^ s = ⊥) {e : B}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) : e ∉ W := by
  intro hW
  have : ∀ n, e ∈ W ^ (n + 1) := by
    intro n
    induction n with
    | zero => rwa [zero_add, Submodule.pow_one]
    | succ n ih =>
      have := Submodule.mul_mem_mul ih hW
      rw [← Submodule.pow_succ, he.eq] at this
      exact this
  have h2 : e ∈ W ^ (s + 1) := this s
  have h3 : W ^ (s + 1) ≤ W ^ s := Ideal.pow_le_pow_right (Nat.le_succ s)
  rw [hs] at h3
  exact he0 (by simpa using h3 h2)

/-- **A primary left Artinian ring with a local idempotent `e ∉ W` has `B e B = B`.**
`B ⧸ W` is prime Artinian, hence semisimple (`T_214Aux.jacobson_eq_bot`), hence simple
(`T_214Aux.isSimpleRing_of_prime`), so `1 ≡ ∑ aᵢ e bᵢ` modulo `W`; as `W` is nilpotent,
`1 ∈ B e B`. -/
theorem exists_local_full [Nontrivial B] [IsArtinianRing B] (W : Ideal B) [W.IsTwoSided] {s : ℕ}
    (hs : W ^ s = ⊥) (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) :
    ∃ e : B, IsLocalIdempotent e ∧ TwoSidedIdeal.span ({e} : Set B) = ⊤ := by
  have hsemi : IsSemiperfectRing B := IsSemiprimaryRing.isSemiperfectRing
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  obtain ⟨e, he, -, -⟩ := ContKasch.exists_local_of_isMaximal hsemi hm
  refine ⟨e, he, ?_⟩
  have heW : e ∉ W := idem_not_mem_of_pow_eq_bot hs he.isIdempotentElem he.ne_zero
  have hWtop : W ≠ ⊤ := by
    intro h
    rw [h, Ideal.top_pow] at hs
    exact (top_ne_bot : (⊤ : Ideal B) ≠ ⊥) hs
  have : Nontrivial (B ⧸ W) := Ideal.Quotient.nontrivial_iff.mpr hWtop
  have hp : ∀ a b : B ⧸ W, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have := hprime x y fun r => by
      have := hab (Ideal.Quotient.mk W r)
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    rcases this with h | h
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have : IsSemisimpleRing (B ⧸ W) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (T_214Aux.jacobson_eq_bot hp)
  have : IsSimpleRing (B ⧸ W) := T_214Aux.isSimpleRing_of_prime hp
  have hē : Ideal.Quotient.mk W e ≠ 0 := fun h => heW (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨n, a, b, hab⟩ := SimpleRing.exists_sum_mul_mul_eq_one hē
  choose a' ha' using fun i => Ideal.Quotient.mk_surjective (a i)
  choose b' hb' using fun i => Ideal.Quotient.mk_surjective (b i)
  set P : TwoSidedIdeal B := TwoSidedIdeal.span ({e} : Set B) with hP
  set p : B := ∑ i, a' i * e * b' i with hpdef
  have hpP : p ∈ P := sum_mem fun i _ =>
    TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span rfl))
  have hw : 1 - p ∈ W := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hpdef, map_sum, map_one]
    simp only [map_mul, ha', hb']
    rw [hab, sub_self]
  set w := 1 - p with hwdef
  have h1 : ∀ k : ℕ, 1 - w ^ k ∈ P := by
    intro k
    induction k with
    | zero => simp [P.zero_mem]
    | succ k ih =>
      have : 1 - w ^ (k + 1) = p + w * (1 - w ^ k) := by
        rw [pow_succ', hwdef]; noncomm_ring
      rw [this]
      exact P.add_mem hpP (TwoSidedIdeal.mul_mem_left _ _ _ ih)
  have hws : w ^ s = 0 := by
    have : w ^ s ∈ W ^ s := Ideal.pow_mem_pow hw s
    rw [hs] at this
    simpa using this
  have := h1 s
  rw [hws, sub_zero] at this
  exact (TwoSidedIdeal.one_mem_iff P).mp this

/-- A left Artinian primary left PIR is right mininjective. -/
theorem P_179_right_of_primary [Nontrivial B] [IsArtinianRing B] [IsPrincipalIdealRing B]
    (W : Ideal B) [W.IsTwoSided] {s : ℕ} (hs : W ^ s = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) : P_179.right B := by
  obtain ⟨e, he, hfull⟩ := exists_local_full W hs hprime
  exact P_179_right_of_full_local he hfull

end Primary

section Reduction

variable {R : Type u} [Ring R]

/-- A ring with zero socle is (vacuously) left mininjective. -/
theorem P_179_left_of_socle_eq_bot (h : Ring.socle R = ⊥) : P_179.left R := by
  intro T hT f
  exfalso
  have hle : T ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hT)
  rw [h, le_bot_iff] at hle
  exact hT.1 hle

/-- **A left principal ideal ring is right mininjective.**  Johnson's decomposition
(`PIRSocleFactor.exists_primary_decomposition`) writes `R` as a finite product of primary left
PIRs; right mininjectivity passes to finite products (`MP_6_P_179`), is vacuous for factors with
zero right socle, and a factor with nonzero right socle is left Artinian
(`PIRSocleFactor.isArtinianRing_of_primary`), where `P_179_right_of_primary` applies. -/
theorem P_179_right_of_isPrincipalIdealRing [IsPrincipalIdealRing R] : P_179.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · apply P_179_left_of_socle_eq_bot (R := Rᵐᵒᵖ)
    have : Subsingleton Rᵐᵒᵖ := MulOpposite.op_injective.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨ι, hι, T, hT2, ⟨φ⟩, hprim⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  have hne : Nonempty ι := by
    by_contra hι'
    rw [not_nonempty_iff] at hι'
    have : Subsingleton (∀ i, R ⧸ T i) := inferInstance
    exact not_subsingleton R (φ.injective.subsingleton)
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  refine P_179.well_defined ψ.symm (MP_6_P_179 _ fun i => ?_)
  obtain ⟨W, hW2, ⟨s, hs⟩, hWp⟩ := hprim i
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  by_cases h100 : P_100.right (R ⧸ T i)
  · have hart := PIRSocleFactor.isArtinianRing_of_primary W hs hWp h100
    rcases subsingleton_or_nontrivial (R ⧸ T i) with hs' | hnt
    · apply P_179_left_of_socle_eq_bot (R := (R ⧸ T i)ᵐᵒᵖ)
      have : Subsingleton (R ⧸ T i)ᵐᵒᵖ := MulOpposite.op_injective.subsingleton
      exact Subsingleton.elim _ _
    · exact P_179_right_of_primary W hs hWp
  · exact P_179_left_of_socle_eq_bot (R := (R ⧸ T i)ᵐᵒᵖ) (not_not.mp h100)

end Reduction

end PIRMininjective

end DartLean
