module

public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.RingTheorems.T_101309
public import DartLean.Slop.RingTheorems.T_101310
public import DartLean.Slop.RingTheorems.T_114

@[expose] public section

namespace DartLean

open MulOpposite AnnihilatorTransfer

/-! # Annihilator chain conditions in right Goldie right CS rings

ACC on right annihilators makes the right singular ideal nilpotent and gives
finite defining tests for left annihilators. Induct on the nilpotent filtration
of the source. At the final stage, finite evaluation gives an essential tail
in the images of the kernels. The uniform right summands supplied by CS
make this tail constant.
-/

namespace GoldieAnnihilatorTransfer

variable {R : Type*} [Ring R]

/-- The right singular ideal regarded as a left ideal of the original ring. -/
abbrev rightSingularIdeal (R : Type*) [Ring R] : Ideal R :=
  (singularIdeal Rᵐᵒᵖ).unop.asIdeal

/-- Mewborn–Winton on the opposite ring. -/
theorem rightSingularIdeal_nilpotent (h : P_89.right R) :
    IsNilpotent (rightSingularIdeal R) := by
  let Z := (singularIdeal Rᵐᵒᵖ).asIdeal
  obtain ⟨d, hd⟩ := isNilpotent_of_wellFoundedGT_leftAnnihilator
    (wellFoundedGT_leftAnnihilatorPoset h) (I := Z)
    (fun _ ha r => Z.mul_mem_right r ha) (fun _ ha => mem_singularIdeal.mp ha)
  have hp (n : ℕ) : ∀ a ∈ rightSingularIdeal R ^ n, op a ∈ Z ^ n := by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      intro a ha
      rw [Ideal.IsTwoSided.pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun j hj b hb => ?_) (fun _ _ => add_mem)
      change op b * op j ∈ Z ^ (n + 1)
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul (ih b hb) (TwoSidedIdeal.mem_unop_iff.mp hj)
  refine ⟨d, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro a ha
  have haz := hp d a ha
  rw [hd, Submodule.zero_eq_bot, Ideal.mem_bot] at haz
  exact Ideal.mem_bot.mpr ((op_eq_zero_iff _).mp haz)

/-- If `su` is right nonsingular and `u` belongs to a uniform right ideal, left
multiplication by `s` cannot kill a nonzero element of that right ideal. -/
theorem mul_ne_zero_of_notMem_singular {U : Ideal Rᵐᵒᵖ}
    (hU : IsUniformSubmodule U) {s : R} {u w : Rᵐᵒᵖ}
    (hu : u ∈ U) (hw : w ∈ U) (hw0 : w ≠ 0)
    (hsu : s * u.unop ∉ rightSingularIdeal R) : s * w.unop ≠ 0 := by
  intro hsw
  let L : Ideal Rᵐᵒᵖ := U ⊓ leftAnnihilator {op s}
  have hwL : w ∈ L := ⟨hw, mem_leftAnnihilator_singleton.mpr ((unop_eq_zero_iff _).mp hsw)⟩
  have hess : IsEssentialIn L U := hU.isEssentialIn inf_le_left
    ((Submodule.ne_bot_iff _).mpr ⟨w, hwL, hw0⟩)
  have he := isEssential_comap_of_isEssentialIn (LinearMap.mulRight Rᵐᵒᵖ u)
    hess (fun b => U.mul_mem_left b hu)
  apply hsu
  apply TwoSidedIdeal.mem_unop_iff.mpr
  apply mem_singularIdeal.mpr
  refine he.mono fun b hb => mem_leftAnnihilator_singleton.mpr ?_
  have h := mem_leftAnnihilator_singleton.mp hb.2
  simpa [mul_assoc] using h

/-- A right CS ring of finite left uniform dimension has a finite decomposition
of the unit into elements of uniform right ideals. -/
private theorem exists_uniform_right_decomposition (hdim : P_85.left R) (hcs : P_110.right R) :
    ∃ l : List Rᵐᵒᵖ, l.sum = 1 ∧
      ∀ u ∈ l, ∃ U : Ideal Rᵐᵒᵖ, IsUniformSubmodule U ∧ u ∈ U := by
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one
    (R := Rᵐᵒᵖ) ((P_39.symmetric_iff' R).mp (T_114 (Or.inl hdim)))
  exact ⟨l, hsum, fun u hu =>
    ⟨Ideal.span {u}, CSOrthFinite.isUniformSubmodule_span (isCSRing_of_P_110 hcs) (hprim u hu),
      Ideal.mem_span_singleton_self _⟩⟩

variable {Y : Type*}

/-- Ascending common kernels stabilize over a ring with nilpotent right singular ideal
when there are finite defining tests, finite left uniform dimension and a finite
decomposition of the unit into uniform right ideals. -/
theorem stabilizes_commonKernel_of_uniform_right (hdim : HasFiniteUniformDimension R R)
    (hcover : ∃ l : List Rᵐᵒᵖ, l.sum = 1 ∧
      ∀ u ∈ l, ∃ U : Ideal Rᵐᵒᵖ, IsUniformSubmodule U ∧ u ∈ U)
    (f : Y → R →ₗ[R] R)
    (hfinite : ∀ V : Set Y, ∃ F : Finset Y, (F : Set Y) ⊆ V ∧
      commonKernel f F = commonKernel f V)
    (V : ℕ → Set Y) (hV : Antitone V) (d : ℕ) (D : Submodule R R)
    (hD : D ≤ killedBy (rightSingularIdeal R ^ d)) :
    ∃ N, ∀ n, N ≤ n → D ⊓ commonKernel f (V N) = D ⊓ commonKernel f (V n) := by
  classical
  let Z := rightSingularIdeal R
  let A (D : Submodule R R) (n : ℕ) := D ⊓ commonKernel f (V n)
  have hA (D : Submodule R R) : Monotone (A D) := fun _ _ hij _ hx =>
    ⟨hx.1, (mem_commonKernel ..).2 fun y hy => (mem_commonKernel ..).1 hx.2 y (hV hij hy)⟩
  change ∃ N, ∀ n, N ≤ n → A D N = A D n
  induction d generalizing D with
  | zero =>
    have hd : D = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      have h := hD hx (1 : R) (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      simpa using h
    exact ⟨0, fun n _ => by simp [A, hd]⟩
  | succ d ih =>
    let L : Submodule R R := D ⊓ killedBy (Z ^ d)
    obtain ⟨N, hN⟩ := ih L inf_le_right
    obtain ⟨F, hF, hker⟩ := hfinite (V N)
    let g : R →ₗ[R] (Fin F.card → R) :=
      LinearMap.pi fun i => f (F.equivFin.symm i)
    have hg (x : R) : g x = 0 ↔ x ∈ commonKernel f (V N) := by
      rw [← hker, mem_commonKernel]
      refine ⟨fun hx y hy => ?_, fun hx => funext fun i => hx _ (F.equivFin.symm i).property⟩
      simpa [g] using congrFun hx (F.equivFin ⟨y, hy⟩)
    have hz (n : ℕ) (hn : N ≤ n) {x : R} (hx : x ∈ A D n) {j : R} (hj : j ∈ Z) :
        g (j * x) = 0 := by
      have hjx : j * x ∈ A L n := by
        refine ⟨⟨D.smul_mem j hx.1, ?_⟩, (commonKernel f (V n)).smul_mem j hx.2⟩
        intro a ha
        change a * (j * x) = 0
        rw [← mul_assoc]
        apply hD hx.1
        rw [show Z ^ (d + 1) = Z ^ d * Z by rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]]
        exact Ideal.mul_mem_mul ha hj
      rw [← hN n hn] at hjx
      exact (hg _).2 hjx.2
    let C (k : ℕ) := (A D (N + k)).map g
    obtain ⟨K, hK⟩ := T_101309Aux.exists_isEssentialIn_of_monotone
      (hasFiniteUniformDimension_pi_fin hdim F.card) C
      (fun _ _ hij => Submodule.map_mono (hA D (Nat.add_le_add_left hij N)))
    obtain ⟨l, hsum, hU⟩ := hcover
    refine ⟨N + K, fun n hn => le_antisymm (hA D hn) ?_⟩
    intro x hx
    have hnN : N ≤ n := (Nat.le_add_right N K).trans hn
    refine ⟨hx.1, (mem_commonKernel ..).2 fun y hy => ?_⟩
    have hyN := hV (Nat.le_add_right N K) hy
    by_contra hxy
    have hrow : ∃ u ∈ l, u.unop * f y x ≠ 0 := by
      by_contra h
      push Not at h
      apply hxy
      have hs : ∀ t : List Rᵐᵒᵖ, (∀ u ∈ t, u.unop * f y x = 0) →
          t.sum.unop * f y x = 0 := by
        intro t ht
        induction t with
        | nil => simp
        | cons a t ih =>
          rw [List.sum_cons, unop_add, add_mul, ht _ (by simp),
            ih (fun u hu => ht _ (List.mem_cons_of_mem _ hu)), add_zero]
      simpa [hsum] using hs l h
    obtain ⟨u, hu, huy⟩ := hrow
    obtain ⟨U, hU', huU⟩ := hU u hu
    have hux : u.unop * x ∈ A D n := (A D n).smul_mem u.unop hx
    have h0 : g (u.unop * x) ≠ 0 := fun he =>
      huy (by simpa [← smul_eq_mul, map_smul] using
        (mem_commonKernel ..).1 ((hg _).1 he) y hyN)
    have hn' : N + (n - N) = n := Nat.add_sub_of_le hnN
    have hmem : g (u.unop * x) ∈ C (n - N) := by
      change _ ∈ (A D (N + (n - N))).map g
      rw [hn']
      exact Submodule.mem_map_of_mem hux
    obtain ⟨s, hsne, hsK⟩ := exists_smul_mem_of_isEssentialIn
      (hK (n - N) (by omega)) hmem h0
    have hsu : s * u.unop ∉ Z := fun hj => hsne (by
      rw [← map_smul]
      change g (s * (u.unop * x)) = 0
      rw [← mul_assoc]
      exact hz n hnN hx hj)
    rw [← map_smul] at hsK
    obtain ⟨z, hzK, hzEq⟩ := Submodule.mem_map.mp hsK
    have he : g (s * (u.unop * x) - z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hzEq.symm
    have hkill := (mem_commonKernel ..).1 ((hg _).1 he) y hyN
    rw [map_sub, (mem_commonKernel ..).1 hzK.2 y hy, sub_zero] at hkill
    have hwu : op (u.unop * f y x) ∈ U := U.mul_mem_left _ huU
    exact mul_ne_zero_of_notMem_singular hU' huU hwu ((op_ne_zero_iff _).mpr huy) hsu
      (by simpa only [← smul_eq_mul, map_smul, unop_op] using hkill)

end GoldieAnnihilatorTransfer

open GoldieAnnihilatorTransfer

/-- In a right CS ring of finite left uniform dimension, ACC on right annihilators
implies ACC on left annihilators. Finite left uniform dimension gives orthogonal
finiteness, which provides the uniform right summands together with right CS.
No exact published statement was identified. -/
@[dart_ring_theorem]
theorem T_101311 {R : Type*} [Ring R] :
    P_85.left R ∧ P_89.right R ∧ P_110.right R → P_89.left R := by
  rintro ⟨hdim, hacc, hcs⟩
  obtain ⟨d, hd⟩ := rightSingularIdeal_nilpotent hacc
  let f : R → R →ₗ[R] R := LinearMap.mulRight R
  have hK (V : Set R) : commonKernel f V = leftAnnihilator V := by
    ext x
    simp [f]
  have hF (V : Set R) : ∃ F : Finset R, (F : Set R) ⊆ V ∧
      commonKernel f F = commonKernel f V := by
    simpa only [hK] using exists_finset_leftAnnihilator_eq hacc V
  have htop : (⊤ : Submodule R R) ≤ killedBy (rightSingularIdeal R ^ d) := by
    intro x _ j hj
    have hz : j = 0 := by simpa [hd, Submodule.zero_eq_bot] using hj
    simp [hz]
  intro A hann hstep
  choose S hS using hann
  let V (n : ℕ) := (rightAnnihilator (A n) : Set R)
  have hV : Antitone V := fun _ _ hij =>
    rightAnnihilator_antitone (monotone_nat_of_le_succ hstep hij)
  obtain ⟨N, hN⟩ := stabilizes_commonKernel_of_uniform_right hdim
    (exists_uniform_right_decomposition hdim hcs) f hF V hV d ⊤ htop
  have hAV (n : ℕ) : (leftAnnihilator (V n) : Set R) = A n := by
    change (leftAnnihilator (rightAnnihilator (A n) : Set R) : Set R) = A n
    rw [hS n]
    change (leftAnnihilator (rightAnnihilator (leftAnnihilator (S n) : Set R) : Set R) : Set R) =
      (leftAnnihilator (S n) : Set R)
    rw [leftAnnihilator_rightAnnihilator_leftAnnihilator]
  have he := hN (N + 1) (Nat.le_succ N)
  simp only [top_inf_eq, hK] at he
  exact ⟨N, by rw [← hAV N, ← hAV (N + 1), he]⟩

/-- The left Goldie form, obtained by passage to the opposite ring. -/
theorem T_101311_mirror {R : Type*} [Ring R] :
    P_85.right R ∧ P_89.left R ∧ P_110.left R → P_89.right R := by
  simpa only [← RingProperty.right_iff_left_op R, ← RingProperty.left_iff_right_op R]
    using (T_101311 (R := Rᵐᵒᵖ))

end DartLean
