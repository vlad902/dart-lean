module

public import DartLean.Slop.RingTheorems.T_102288.FiniteDepth
public import DartLean.Slop.RingTheorems.T_102288.Normalize

@[expose] public section

/-! # Left distributivity and T-nilpotence of the radical

Normalize a sequence of nonzero reverse radical products in a quotient. At a suitable
maximal left ideal of finite depth, a multiplier takes the last radical factor into
the square of the radical while preserving a nonzero product. Expanding that square
and repeating constructs nonzero forward radical products, a contradiction.

The selector and Ore ingredients are from Brungs, *Rings with a distributive lattice of right
ideals*, proof of Theorem 1(i)–(ii). No published source for the exact implication is known;
the proof is this project's own.
-/

namespace DartLean.DistributiveTNilpotent

variable {R : Type*} [Ring R]

private theorem product_eq_zero_of_insert (hT : P_97.left R)
    (insert : ∀ {w a : R}, w ∈ Ring.jacobson R → a ∈ Ring.jacobson R → w * a ≠ 0 →
      ∃ b ∈ Ring.jacobson R, ∃ c ∈ Ring.jacobson R, w * b * c ≠ 0)
    {w a : R} (hw : w ∈ Ring.jacobson R) (ha : a ∈ Ring.jacobson R) : w * a = 0 := by
  classical
  by_contra hwa
  let J := Ring.jacobson R
  let State := {p : R × R // p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 * p.2 ≠ 0}
  choose b hb c hc hbc using fun q : State => insert q.property.1 q.property.2.1 q.property.2.2
  let next (q : State) : State := ⟨(q.val.1 * b q, c q), J.mul_mem_left _ (hb q), hc q, hbc q⟩
  let start : State := ⟨(w, a), hw, ha, hwa⟩
  let q (n : ℕ) : State := next^[n] start
  let f : ℕ → R
    | 0 => w
    | n + 1 => b (q n)
  have hf : ∀ n, f n ∈ J := by
    intro n
    cases n with
    | zero => exact hw
    | succ n => exact hb (q n)
  have hprefix (n : ℕ) : (q n).val.1 = (List.ofFn (fun i : Fin (n + 1) => f i)).prod := by
    induction n with
    | zero => simp [q, start, f]
    | succ n ih =>
      change (next^[n + 1] start).val.1 = _
      rw [Function.iterate_succ_apply']
      change (q n).val.1 * b (q n) = _
      conv_rhs => rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      rw [ih]
      rfl
  obtain ⟨n, hn⟩ := hT f hf
  exact (q n).property.2.2 (by rw [hprefix, hn, zero_mul])

private theorem insert_radical_factors (hd : P_104.left R) (hT : P_97.left R)
    (B : NormalizedBadSequence R hd) {w a : R} (hw : w ∈ Ring.jacobson R)
    (ha : a ∈ Ring.jacobson R) (hwa : w * a ≠ 0) :
    ∃ b ∈ Ring.jacobson R, ∃ c ∈ Ring.jacobson R, w * b * c ≠ 0 := by
  have hout : ¬ ∃ N : MaxLeft R, squareColon a ≤ N.val ∧
      radicalSat hd B.detectingMax = radicalSat hd N := by
    rintro ⟨N, hN, hfiber⟩
    exact no_finiteDepth_in_detecting_fiber hd hT B N hfiber.symm
      (finiteDepth_of_squareColon_le hd hT ha N hN)
  obtain ⟨N, hN, hsurvive, hNout⟩ :=
    exists_finiteDepth_outside_fiber hd hT B hout ((Ring.jacobson R).mul_mem_left w ha) hwa
  have hcomax : squareColon a ⊔ radicalSat hd N = ⊤ := by
    by_contra hproper
    obtain ⟨K, hK, hle⟩ := Ideal.exists_le_maximal _ hproper
    exact hNout ⟨⟨K, hK⟩, le_sup_left.trans hle,
      (radicalSat_eq_of_le_maxLeft hd hT (M := ⟨K, hK⟩) (N := N)
        (le_sup_right.trans hle)).symm⟩
  obtain ⟨s, hs, hsa⟩ := exists_insert_square_of_finiteDepth hd N hN hw hsurvive hcomax
  have hsquare : s * a ∈ Ring.jacobson R • Ring.jacobson R := by
    change s * a ∈ Ring.jacobson R ^ 2 at hs
    rw [Submodule.pow_succ, Submodule.pow_one] at hs
    exact hs
  by_contra! hnone
  have hzero : w * (s * a) = 0 := by
    refine Submodule.smul_induction_on hsquare (p := fun v => w * v = 0) ?_ ?_
    · intro b hb c hc
      change w * (b * c) = 0
      rw [← mul_assoc]
      exact hnone b hb c hc
    · intro x y hx hy
      rw [mul_add, hx, hy, add_zero]
  exact hsa (hzero ▸ (zeroSat hd N).zero_mem)

private theorem rightTNilpotent_of_left_distributive (hd : P_104.left R) (hT : P_97.left R) :
    IsRightTNilpotent (Ring.jacobson R) := by
  intro a ha
  by_contra! hbad
  obtain ⟨L, hd', hT', ⟨B⟩⟩ := normalize_badSequence hd hT a ha hbad
  exact B.prefix_ne_zero 1 (by
    rw [reversePrefix_succ, reversePrefix_zero]
    exact product_eq_zero_of_insert hT' (fun hw ha hwa => insert_radical_factors hd' hT' B hw ha hwa)
      (B.mem_radical 1) (B.mem_radical 0))

end DartLean.DistributiveTNilpotent

namespace DartLean

open DistributiveTNilpotent

/-- In a left distributive ring, forward T-nilpotence implies reverse T-nilpotence. -/
@[dart_ring_theorem]
theorem T_102288 {R : Type*} [Ring R] : P_97.left R ∧ P_104.left R → P_97.right R := by
  rintro ⟨hT, hd⟩ f hf
  obtain ⟨n, hn⟩ := rightTNilpotent_of_left_distributive hd hT
    (fun i => (f i).unop) (fun i => TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp (hf i))
  refine ⟨n, ?_⟩
  rw [← MulOpposite.unop_eq_zero_iff, MulOpposite.unop_list_prod, List.map_ofFn]
  exact hn

/-- The opposite-ring form of the implication. -/
theorem T_102288_mirror {R : Type*} [Ring R] : P_97.right R ∧ P_104.right R → P_97.left R := by
  rintro ⟨hT, hd⟩
  exact P_97.well_defined (RingEquiv.opOp R).symm (T_102288 (R := Rᵐᵒᵖ) ⟨hT, hd⟩)

/-- The two T-nilpotence conditions coincide under left distributivity. -/
theorem P_97_left_iff_right_of_P_104_left {R : Type*} [Ring R] (hd : P_104.left R) :
    P_97.left R ↔ P_97.right R :=
  ⟨fun h => T_102288 ⟨h, hd⟩, fun h => T_102287_mirror ⟨h, hd⟩⟩

end DartLean
