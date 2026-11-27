module

public import DartLean.Slop.QuasiFrobenius.DualKaschSocleHelpers
public import DartLean.Slop.Socle.SocleAtom
public import DartLean.Slop.ChainConditions.JonahACCP
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101375` — left perfect, left simple-injective, f.g. right socle, right Kasch ⟹ left Kasch

**Statement** (`T_101375/LOG.yaml`): *left perfect ∧ left simple-injective ∧ finitely generated
right socle ∧ right Kasch ⟹ left Kasch.*

**Proof.**  Write `J = J(R)` and `L = l(J) = {x | xJ = 0}`, which is the right socle of the
semilocal ring `R`.

1. *`JᴺL = 0` for some `N`* (`exists_mulIter_eq_bot`).  The two-sided ideals `JⁿL` are right
   submodules of the finitely generated semisimple, hence Artinian, right module `L`, so they
   stabilise: `JᴺL = J·JᴺL`.  Nakayama for the left T-nilpotent ideal `J` gives `JᴺL = 0`.
2. *Every `0 ≠ x ∈ L` has `0 ≠ y ∈ Rx` with `Jy = 0`* (`exists_mem_span_jacobson_mul_eq_zero`):
   take the last nonzero `JᵐRx`.  Then `Ry` lies in the left socle `r(J)`, so `Rx` contains a
   minimal left ideal `Rk`.
3. *Every maximal right ideal `T` is `r(k)` for a minimal left ideal `Rk`.*  Right Kasch gives
   `x ≠ 0` with `r(x) = T`; then `x ∈ L` (as `J ⊆ T`), and step 2 gives a minimal `Rk ⊆ Rx`.
   Since `k = cx ≠ 0`, `T = r(x) ⊆ r(k) ≠ R`, so `r(k) = T`.
4. Left simple-injectivity makes `R` left mininjective, and the counting argument
   `DualKaschSocle.P_81_left_of_P_24_of_rightAnn` (simple left modules are classified by the
   finitely many maximal two-sided ideals; N-Y Theorem 2.21 makes the type map injective) turns
   step 3 into left Kasch.

The simple-injectivity hypothesis is only used through left mininjectivity, so the same proof
gives the left P-injective variant `T_101382`.  No basic set
of idempotents is needed.

Literature search: Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Thm 3.12 and Lemma 5.49
are the nearest results but assume essential socle or Kasch on the same side; no published
source for this implication was found.
-/

namespace PerfectSIKasch

open MulOpposite MinInjKasch

variable {R : Type u} [Ring R]

/-- `l(J)` is closed under right multiplication. -/
theorem mul_mem_leftAnn {x : R} (hx : x ∈ leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R))
    (r : R) : x * r ∈ leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R) := by
  rw [mem_leftAnnihilator] at hx ⊢
  intro j hj
  rw [mul_assoc]
  exact hx _ ((Ring.jacobson R).mul_mem_left r hj)

/-- `J * (J * ⋯ * (J * K))` (`n` factors of `J`), avoiding `Submodule.pow`. -/
def mulIter (J K : Ideal R) (n : ℕ) : Ideal R := (fun I => J * I)^[n] K

theorem mulIter_zero (J K : Ideal R) : mulIter J K 0 = K := rfl

theorem mulIter_succ (J K : Ideal R) (n : ℕ) : mulIter J K (n + 1) = J * mulIter J K n :=
  Function.iterate_succ_apply' _ _ _

theorem mulIter_le (J K : Ideal R) (n : ℕ) : mulIter J K n ≤ K := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [mulIter_succ]; exact Ideal.mul_le_right.trans ih

theorem mulIter_mono (J : Ideal R) {K K' : Ideal R} (h : K ≤ K') (n : ℕ) :
    mulIter J K n ≤ mulIter J K' n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [mulIter_succ, mulIter_succ]; exact Ideal.mul_mono_right ih

/-- `JⁿL` is closed under right multiplication. -/
theorem mul_mem_mulIter (n : ℕ) {x : R}
    (hx : x ∈ mulIter (Ring.jacobson R) (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) n)
    (r : R) :
    x * r ∈ mulIter (Ring.jacobson R) (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) n := by
  induction n generalizing x with
  | zero => exact mul_mem_leftAnn hx r
  | succ n ih =>
    rw [mulIter_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (ih hb)
    · rw [add_mul]
      exact add_mem hx hy

/-- **Step 1.**  Over a semilocal ring with left T-nilpotent radical and finitely generated
right socle, `Jᴺ l(J) = 0` for some `N`. -/
theorem exists_mulIter_eq_bot (h24 : P_24 R) (hT : IsLeftTNilpotent (Ring.jacobson R))
    (h99 : (Ring.socle Rᵐᵒᵖ).FG) :
    ∃ N : ℕ, mulIter (Ring.jacobson R) (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) N = ⊥ := by
  set J := Ring.jacobson R
  set L := leftAnnihilator ((J : Ideal R) : Set R)
  set D : ℕ → Ideal R := mulIter J L with hD
  have hsucc : ∀ n, D (n + 1) = J * D n := mulIter_succ J L
  -- the `D n`, read as left ideals of `Rᵐᵒᵖ`
  let I : ℕ → Ideal Rᵐᵒᵖ := fun n =>
    { carrier := {y | y.unop ∈ D n}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, unop_add] at ha hb ⊢; exact add_mem ha hb
      smul_mem' := fun c y hy => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at hy ⊢
        exact mul_mem_mulIter n hy _ }
  have hIanti : ∀ n, I (n + 1) ≤ I n := fun n y hy => by
    change y.unop ∈ D (n + 1) at hy
    rw [hsucc] at hy
    exact (Ideal.mul_le_right : J * D n ≤ D n) hy
  -- `l(J)` lies in the right socle
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_of_P_24 (P_24.symmetric h24)
  have hLS : ∀ z ∈ L, op z ∈ Ring.socle Rᵐᵒᵖ := by
    intro z hz
    rw [socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal]
    intro j hj
    rw [← op_unop j, ← op_mul, op_eq_zero_iff]
    exact (mem_leftAnnihilator.1 hz) _
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.1 (by simpa using hj))
  set S : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ
  have : Module.Finite Rᵐᵒᵖ S := Module.Finite.iff_fg.2 h99
  have : IsArtinian Rᵐᵒᵖ S := inferInstance
  obtain ⟨K, ⟨N, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (R := Rᵐᵒᵖ) (M := S)
    {K | ∃ n, K = Submodule.comap (Submodule.subtype S) (I n)} ⟨_, 0, rfl⟩
  have heq : Submodule.comap (Submodule.subtype S) (I (N + 1)) =
      Submodule.comap (Submodule.subtype S) (I N) := by
    refine le_antisymm (Submodule.comap_mono (hIanti N)) ?_
    by_contra hne
    exact hmin _ ⟨N + 1, rfl⟩ (lt_of_le_of_ne (Submodule.comap_mono (hIanti N)) fun h => hne h.ge)
  refine ⟨N, ?_⟩
  have hle : D N ≤ J * D N := by
    intro z hz
    have hzS : op z ∈ S := hLS z (mulIter_le J L N hz)
    have h1 : (⟨op z, hzS⟩ : S) ∈ Submodule.comap (Submodule.subtype S) (I N) := hz
    rw [← heq] at h1
    have h2 : z ∈ D (N + 1) := h1
    rwa [hsucc] at h2
  exact eq_of_le_sup_smul hT bot_le (by rw [bot_sup_eq, Ideal.smul_eq_mul]; exact hle)

/-- **Step 2.**  If `Jᴺ l(J) = 0`, every `0 ≠ x ∈ l(J)` has `0 ≠ y ∈ Rx` with `Jy = 0`. -/
theorem exists_mem_span_jacobson_mul_eq_zero {N : ℕ}
    (hN : mulIter (Ring.jacobson R) (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) N = ⊥)
    {x : R} (hx : x ∈ leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) (hx0 : x ≠ 0) :
    ∃ y ∈ Ideal.span ({x} : Set R), y ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, j * y = 0 := by
  classical
  set J := Ring.jacobson R
  set Q : ℕ → Ideal R := mulIter J (Ideal.span ({x} : Set R)) with hQ
  have hex : ∃ n, Q n = ⊥ := ⟨N, by
    rw [eq_bot_iff, ← hN]
    exact mulIter_mono J ((Ideal.span_singleton_le_iff_mem _).2 hx) N⟩
  set n₀ := Nat.find hex
  have hQ0 : Q 0 ≠ ⊥ := by
    simpa [hQ, mulIter_zero, Submodule.span_singleton_eq_bot] using hx0
  have hn₀ : n₀ ≠ 0 := fun h => hQ0 (h ▸ Nat.find_spec hex)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hQm : Q m ≠ ⊥ := Nat.find_min hex (by omega)
  have hQm1 : Q (m + 1) = ⊥ := by
    have := Nat.find_spec hex
    rwa [show Nat.find hex = m + 1 from hm] at this
  obtain ⟨y, hyQ, hy0⟩ := (Submodule.ne_bot_iff _).1 hQm
  refine ⟨y, mulIter_le J _ m hyQ, hy0, fun j hj => ?_⟩
  have : j * y ∈ Q (m + 1) := by
    rw [hQ, mulIter_succ]
    exact Submodule.mul_mem_mul hj hyQ
  rw [hQm1] at this
  exact (Submodule.mem_bot R).1 this

/-- **Step 3.**  Every maximal right ideal is `r(k)` for a minimal left ideal `Rk`. -/
theorem exists_isAtom_rightAnn_eq (h24 : P_24 R) {N : ℕ}
    (hN : mulIter (Ring.jacobson R) (leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) N = ⊥)
    (h81 : P_81.right R) {T : Ideal Rᵐᵒᵖ} (hT : T.IsMaximal) :
    ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ y : R, k * y = 0 ↔ op y ∈ T := by
  obtain ⟨k', -, hk'⟩ := exists_kasch_elem (R := Rᵐᵒᵖ) h81 hT
  set x := k'.unop
  have hx : ∀ y : R, x * y = 0 ↔ op y ∈ T := fun y => by
    rw [← hk', ← op_unop k', ← op_mul, op_eq_zero_iff]
  have hx0 : x ≠ 0 := fun h => hT.ne_top ((Ideal.eq_top_iff_one T).2 (by
    simpa using (hx 1).1 (by rw [h, zero_mul])))
  have hxL : x ∈ leftAnnihilator ((Ring.jacobson R : Ideal R) : Set R) := by
    rw [mem_leftAnnihilator]
    intro j hj
    exact (hx j).2 (Ring.jacobson_le_of_isMaximal T
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj))
  obtain ⟨y, hyx, hy0, hJy⟩ := exists_mem_span_jacobson_mul_eq_zero hN hxL hx0
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := isSemisimpleRing_quotient_jacobson_of_P_24 h24
  have hyS : Ideal.span ({y} : Set R) ≤ Ring.socle R := by
    rw [Ideal.span_singleton_le_iff_mem, socle_eq_rightAnnihilatorIdeal_jacobson,
      mem_rightAnnihilatorIdeal]
    exact hJy
  obtain ⟨A, hA, hAy⟩ := SocleAtom.exists_isAtom_le_of_le_socle hyS
    (by simpa [Submodule.span_singleton_eq_bot] using hy0)
  obtain ⟨k, hkA, hk0⟩ := (Submodule.ne_bot_iff A).1 hA.1
  have hspan : Ideal.span ({k} : Set R) = A :=
    (hA.le_iff.1 ((Ideal.span_singleton_le_iff_mem _).2 hkA)).resolve_left
      (by simpa [Submodule.span_singleton_eq_bot] using hk0)
  refine ⟨k, hspan ▸ hA, fun z => ⟨fun hkz => ?_, fun hz => ?_⟩⟩
  · -- `T ⊆ r(k) ≠ R`, so `r(k) = T`
    have hle : T ≤ leftAnnihilator ({op k} : Set Rᵐᵒᵖ) := by
      intro w hw
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.span_singleton_le_iff_mem _ |>.1
        (le_trans ((Ideal.span_singleton_le_iff_mem _).2 hkA) (le_trans hAy
          ((Ideal.span_singleton_le_iff_mem _).2 hyx))))
      rw [mem_leftAnnihilator]
      rintro _ rfl
      rw [← op_unop w, ← op_mul, op_eq_zero_iff, mul_assoc, (hx w.unop).2 (by simpa using hw),
        mul_zero]
    have hne : leftAnnihilator ({op k} : Set Rᵐᵒᵖ) ≠ ⊤ := fun htop => hk0 (by
      have : (1 : Rᵐᵒᵖ) ∈ leftAnnihilator ({op k} : Set Rᵐᵒᵖ) := htop ▸ trivial
      simpa using this)
    rw [hT.eq_of_le hne hle, mem_leftAnnihilator]
    rintro _ rfl
    rw [← op_mul, hkz, op_zero]
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.span_singleton_le_iff_mem _ |>.1
      (le_trans ((Ideal.span_singleton_le_iff_mem _).2 hkA) (le_trans hAy
        ((Ideal.span_singleton_le_iff_mem _).2 hyx))))
    rw [mul_assoc, (hx z).2 hz, mul_zero]

end PerfectSIKasch

variable {R : Type u} [Ring R]

/-- **T_101375** (matching `T_101375/LOG.yaml`, side codes `2:82 ∧ 2:107 ∧ 3:99 ∧ 3:81 ⟹ 2:81`):
*left perfect ∧ left simple-injective ∧ finitely generated right socle ∧ right Kasch ⟹ left
Kasch.* -/
@[dart_ring_theorem]
theorem T_101375 : P_82.left R ∧ P_107.left R ∧ P_99.right R ∧ P_81.right R → P_81.left R := by
  rintro ⟨⟨h24, hT⟩, h107, h99, h81⟩
  obtain ⟨N, hN⟩ := PerfectSIKasch.exists_mulIter_eq_bot h24 hT h99
  exact DualKaschSocle.P_81_left_of_P_24_of_rightAnn h24 (MinInjKasch.minInjective_of_P_107 h107)
    fun T hT => PerfectSIKasch.exists_isAtom_rightAnn_eq h24 hN h81 hT

end DartLean
