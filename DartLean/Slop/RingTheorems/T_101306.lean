module

public import DartLean.Slop.RingTheorems.T_101306.Radical
public import DartLean.Slop.RingTheorems.T_100245
public import DartLean.Slop.RingTheorems.T_100746
public import DartLean.Slop.RingTheorems.T_114

@[expose] public section

/-! # FI-injectivity and semi-Noetherianity with finite opposite uniform dimension

An independent sequence of nonzero principal left ideals can be replaced by one
whose generators have nonessential right annihilators. FI projections then
transfer independence to the opposite side. Finite uniform dimension on the
FI-injective side gives continuity, and orthogonal finiteness gives semiperfectness.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

namespace FISemiNoetherian

private theorem exists_nonsingular_independent (hfi : P_108.left R) (hsn : P_176.left R)
    (f : ℕ → Ideal R) (hne : ∀ n, f n ≠ ⊥) (hind : iSupIndep f) :
    ∃ v : ℕ → R, (∀ n, v n ≠ 0) ∧ iSupIndep (fun n => Ideal.span {v n}) ∧
      ∀ n, ¬ IsEssential (leftAnnihilator {op (v n)}) := by
  classical
  choose c hcf hc using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  let C : ℕ → Ideal R := fun n => Ideal.span {c n}
  have hC : iSupIndep C := hind.mono fun n => (Ideal.span_singleton_le_iff_mem _).mpr (hcf n)
  let L : ℕ → Ideal R := fun n => ⨆ i ∈ Set.Ici n, C i
  have hL (n : ℕ) : L n = C n ⊔ L (n + 1) := by
    refine le_antisymm (iSup₂_le fun i hi => ?_) ?_
    · rcases eq_or_lt_of_le (Set.mem_Ici.mp hi) with rfl | hlt
      · exact le_sup_left
      · exact (le_biSup C (Set.mem_Ici.mpr (Nat.succ_le_of_lt hlt))).trans le_sup_right
    · exact sup_le (le_biSup C (Set.mem_Ici.mpr le_rfl)) (biSup_mono fun _ hi => Set.mem_Ici.mpr (Nat.le_of_succ_le (Set.mem_Ici.mp hi)))
  let State (n : ℕ) := {F : Ideal R // Disjoint F (L n)}
  have step (n : ℕ) (F : State n) :
      ∃ v : R, v ≠ 0 ∧ ¬ IsEssential (leftAnnihilator {op v}) ∧
        Disjoint (Ideal.span {v}) (F.val ⊔ L (n + 1)) ∧
        Disjoint (F.val ⊔ Ideal.span {v}) (L (n + 1)) := by
    have hCL : Disjoint (C n) (L (n + 1)) :=
      hC.disjoint_biSup (show n ∉ Set.Ici (n + 1) from Nat.not_succ_le_self n)
    have hF : Disjoint F.val (C n ⊔ L (n + 1)) := hL n ▸ F.property
    have hdisj : Disjoint (C n) (F.val ⊔ L (n + 1)) := by
      rw [sup_comm]
      exact hCL.disjoint_sup_right_of_disjoint_sup_left hF.symm
    obtain ⟨K, hFK, hK⟩ := exists_maximal_disjoint_of_le hdisj
    obtain ⟨v, hvK, hvC⟩ :=
      FIInjective.exists_mul_of_disjoint hfi hK.1.symm (Submodule.fg_span_singleton (c n))
    have hvfix := hvC (c n) (Ideal.mem_span_singleton_self (c n))
    have hv0 : v ≠ 0 := fun hh => hc n (by simpa [hh] using hvfix.symm)
    have hvD : Disjoint (Ideal.span {v}) (F.val ⊔ L (n + 1)) := by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have hK2 := leftAnnihilator_sq_le_of_projection hK hvK hvC
      exact hvK a (hK2 (mem_leftAnnihilator_singleton.mpr
        (by rw [pow_two, ← mul_assoc, hvK _ (hFK hx')])))
    refine ⟨v, hv0, not_isEssential_ann_op hfi hsn (hc n) hK hvK hvfix, hvD, ?_⟩
    rw [sup_comm]
    exact (hF.mono_right le_sup_right).disjoint_sup_left_of_disjoint_sup_right hvD
  let advance (n : ℕ) (F : State n) : State (n + 1) :=
    ⟨F.val ⊔ Ideal.span {(step n F).choose}, (step n F).choose_spec.2.2.2⟩
  let F : ∀ n, State n := Nat.rec ⟨⊥, disjoint_bot_left⟩ advance
  let v (n : ℕ) := (step n (F n)).choose
  have hnext (n : ℕ) : (F (n + 1)).val = (F n).val ⊔ Ideal.span {v n} := rfl
  have hmono : Monotone (fun n => (F n).val) :=
    monotone_nat_of_le_succ fun n => by rw [hnext]; exact le_sup_left
  refine ⟨v, fun n => (step n (F n)).choose_spec.1, ?_,
    fun n => (step n (F n)).choose_spec.2.1⟩
  apply iSupIndep_nat_of_disjoint_sup_range
  intro n
  refine ((step n (F n)).choose_spec.2.2.1.mono_right le_sup_left).mono_right ?_
  refine Finset.sup_le fun i hi => ?_
  exact (show Ideal.span {v i} ≤ (F (i + 1)).val by rw [hnext]; exact le_sup_right).trans
    (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))

/-- Finite uniform dimension on the opposite side is also finite on the
FI-injective and semi-Noetherian side. -/
theorem finite_uniform_dimension (hfi : P_108.left R) (hsn : P_176.left R) (hdim : P_85.right R) :
    P_85.left R := by
  rintro ⟨f, hfne, hfind⟩
  obtain ⟨v, _, hv, hvns⟩ := exists_nonsingular_independent hfi hsn f hfne hfind
  have hproj (n : ℕ) : ∃ p : R, v n * p = v n ∧ ∀ i ≠ n, v i * p = 0 := by
    obtain ⟨p, hkill, hfix⟩ :=
      FIInjective.exists_mul_of_disjoint hfi (hv n).symm (Submodule.fg_span_singleton (v n))
    refine ⟨p, hfix _ (Ideal.mem_span_singleton_self _), fun i hi => hkill _ ?_⟩
    have hle : Ideal.span {v i} ≤ ⨆ (j) (_ : j ≠ n), Ideal.span {v j} :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    exact hle (Ideal.mem_span_singleton_self _)
  choose p hp hpk using hproj
  have hw (n : ℕ) : ∃ W : Ideal Rᵐᵒᵖ, W ≠ ⊥ ∧
      Disjoint (leftAnnihilator {op (v n)}) W := by
    by_contra! h
    apply hvns n
    exact fun W hne he => h W hne (disjoint_iff.mpr he)
  choose W hWne hW using hw
  choose s hs hsne using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hWne n)
  let A (n : ℕ) : Ideal Rᵐᵒᵖ := Ideal.span {s n * op (p n)}
  have htest (n : ℕ) {x : Rᵐᵒᵖ} (hx : x ∈ A n) (hzero : x * op (v n) = 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [← mul_assoc, mul_assoc (a * s n), ← op_mul, hp n] at hzero
    have hz := Submodule.disjoint_def.mp (hW n) _ (mem_leftAnnihilator_singleton.mpr hzero)
      ((W n).mul_mem_left a (hs n))
    rw [← mul_assoc, hz, zero_mul]
  apply hdim
  refine ⟨A, fun n hn => ?_, fun n => ?_⟩
  · have hm : s n * op (p n) ∈ A n := Ideal.mem_span_singleton_self _
    have hz : s n * op (p n) = 0 := by simpa [hn] using hm
    apply hsne n
    exact Submodule.disjoint_def.mp (hW n) _ (mem_leftAnnihilator_singleton.mpr (by
      rw [← hp n, op_mul, ← mul_assoc, hz, zero_mul])) (hs n)
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    apply htest n hx
    have hle : (⨆ (i) (_ : i ≠ n), A i) ≤ leftAnnihilator {op (v n)} := by
      refine iSup₂_le fun i hi => Ideal.span_le.mpr ?_
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      apply mem_leftAnnihilator_singleton.mpr
      rw [mul_assoc, ← op_mul, hpk i n (Ne.symm hi), op_zero, mul_zero]
    exact mem_leftAnnihilator_singleton.mp (hle hx')

end FISemiNoetherian

/-- The left-handed mirror of T_101306. -/
theorem T_101306_mirror : P_108.left R ∧ P_176.left R ∧ P_85.right R → P_25 R := by
  rintro ⟨hfi, hsn, hdim⟩
  have hleft := FISemiNoetherian.finite_uniform_dimension hfi hsn hdim
  exact (T_100245_left ⟨T_114 (Or.inl hleft), T_100746_left ⟨hfi, hleft⟩⟩).1

/-- Right FI-injective, right semi-Noetherian rings of finite left uniform dimension
are semiperfect. -/
@[dart_ring_theorem]
theorem T_101306 : P_108.right R ∧ P_176.right R ∧ P_85.left R → P_25 R := by
  rintro ⟨hfi, hsn, hdim⟩
  exact (SymmetricRingProperty.symmetric_iff R P_25).mpr
    (T_101306_mirror (R := Rᵐᵒᵖ) ⟨hfi, hsn, RingProperty.right_op_of_left R hdim⟩)

end DartLean
