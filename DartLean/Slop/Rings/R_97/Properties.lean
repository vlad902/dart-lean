module

public import DartLean.Slop.Triangular.TriangularRefutations
public import DartLean.Slop.Rings.R_97.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_97.Dimension
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_97.PuninskiSocle
import DartLean.Slop.Rings.R_46.Top

@[expose] public section

/-! # `R_97`: ring-property facts

Proofs of `P_m` facts about `R_97` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000097` is **2-primal** (`PROP_000034`): a triangular ring with commutative corners
(`ℤ_(2)` and `ℤ_2`) is 2-primal (`Triangular.P_34`). -/
@[dart_ring_property]
theorem P_34_R_97 : P_34 R_97 :=
  Triangular.P_34 (A := R_69) (B := ℤ_[2]) (N := Zpinf) mul_comm mul_comm

end

section

/-- DART records `PROP_000051` (polynomial identity) as **true** for `RING_000097`, with the
witness `(xy - yx)²`: both corners `ℤ_(2)` and `ℤ₂` are commutative. -/
@[dart_ring_property]
theorem P_51_R_97 : P_51 R_97 :=
  Triangular.P_51 (A := R_69) (B := ℤ_[2]) (N := Zpinf) mul_comm mul_comm

end

section

open Triangular

/-! ## `RING_000097` is serial on both sides (`PROP_000077`, recorded `true`/`true`)

`R = [[ℤ_(2), ℤ_{2^∞}], [0, ℤ₂]]`.  The Peirce decomposition of `1 = e₁₁ + e₂₂` splits `_R R` as
`colOne ⊕ colTwo` and `R_R` as `rowOne ⊕ rowTwo` (`DartLean/Slop/Triangular/TriangularSerial.lean`), and each
of the four summands is uniserial:

* `colOne ≅ ℤ_(2)` and `rowTwo ≅ ℤ₂` — both discrete valuation rings, so chains of ideals.
* `colTwo = [[0, ℤ_{2^∞}], [0, ℤ₂]]`: a left ideal inside it with zero `ℤ₂`-part is an
  `ℤ_(2)`-submodule of `ℤ_{2^∞}` (a chain, `Zpinf.submodule_r69_le_total`), and one with nonzero
  `ℤ₂`-part swallows all of `[[0, ℤ_{2^∞}], [0, 0]]` because `ℤ_{2^∞}` is divisible
  (`Zpinf.exists_smul_eq`), hence is determined by its `ℤ₂`-part.
* `rowOne = [[ℤ_(2), ℤ_{2^∞}], [0, 0]]`: the mirror statement, with the roles of `ℤ_(2)` and `ℤ₂`
  exchanged.

The only non-formal ingredient is that the `ℤ_(2)`-submodules of `ℤ_{2^∞}` form a chain, which
holds because `ℤ` is `2`-adically dense in `ℤ₂` (`Zpinf.exists_intCast_smul_eq`), so a
`ℤ_(2)`-submodule is automatically a `ℤ₂`-submodule. -/

theorem R_69_ideal_le_total (I J : Ideal R_69) : I ≤ J ∨ J ≤ I :=
  ((PreValuationRing.iff_ideal_total (R := R_69)).mp inferInstance).total I J

theorem padic_ideal_le_total (I J : Ideal ℤ_[2]) : I ≤ J ∨ J ≤ I :=
  ((PreValuationRing.iff_ideal_total (R := ℤ_[2])).mp inferInstance).total I J

theorem R_69_op_ideal_le_total (I J : Ideal R_69ᵐᵒᵖ) : I ≤ J ∨ J ≤ I :=
  ideal_le_total_op R_69_ideal_le_total I J

theorem padic_op_ideal_le_total (I J : Ideal ℤ_[2]ᵐᵒᵖ) : I ≤ J ∨ J ≤ I :=
  ideal_le_total_op padic_ideal_le_total I J

/-- `ℤ_{2^∞}` is divisible for the *right* `ℤ₂`-action. -/
theorem R_97_divB (b : ℤ_[2]) (hb : b ≠ 0) (n : Zpinf) :
    ∃ n' : Zpinf, (MulOpposite.op b : ℤ_[2]ᵐᵒᵖ) • n' = n := by
  obtain ⟨y, hy⟩ := Zpinf.exists_smul_eq hb n
  exact ⟨y, by rw [Zpinf.op_smul_eq]; exact hy⟩

/-- **`R_97` is left serial**: `_R R = R e₁₁ ⊕ R e₂₂` with both summands uniserial. -/
@[dart_ring_property]
theorem P_77_left_R_97 : P_77.left R_97 := by
  refine ⟨Bool, fun i => cond i (colTwo : Ideal (Triangular R_69 ℤ_[2] Zpinf)) colOne, ?_, ?_, ?_⟩
  · rw [iSupIndep_pair (i := true) (j := false) (by decide) (by decide)]
    exact disjoint_iff.mpr (by rw [inf_comm]; exact colOne_inf_colTwo)
  · rw [iSup_bool_eq]
    rw [sup_comm]
    exact colOne_sup_colTwo
  · rintro (_ | _) J K hJ hK
    · exact le_total_of_le_colOne R_69_ideal_le_total hJ hK
    · exact le_total_of_le_colTwo R_97_divB padic_ideal_le_total
        Zpinf.submodule_r69_le_total hJ hK

/-- **`R_97` is right serial**: `R_R = e₁₁ R ⊕ e₂₂ R` with both summands uniserial. -/
@[dart_ring_property]
theorem P_77_right_R_97 : P_77.right R_97 := by
  refine ⟨Bool, fun i => cond i (rowTwo : Ideal (Triangular R_69 ℤ_[2] Zpinf)ᵐᵒᵖ) rowOne,
    ?_, ?_, ?_⟩
  · rw [iSupIndep_pair (i := true) (j := false) (by decide) (by decide)]
    exact disjoint_iff.mpr (by rw [inf_comm]; exact rowOne_inf_rowTwo)
  · rw [iSup_bool_eq]
    rw [sup_comm]
    exact rowOne_sup_rowTwo
  · rintro (_ | _) J K hJ hK
    · exact le_total_of_le_rowOne (fun _ ha => DartLean.Zpinf.exists_r69_smul_eq ha) R_69_op_ideal_le_total
        Zpinf.submodule_padicOp_le_total hJ hK
    · exact le_total_of_le_rowTwo padic_op_ideal_le_total hJ hK

end

section

/-- **`R_97` is not left co-Hopfian.**  `x = [[2, 0], [0, 1]]` has zero left annihilator but is
not a unit, since `2` is not a unit of `ℤ_(2)`. -/
@[dart_ring_property]
theorem not_P_83_left_R_97 : ¬ P_83.left R_97 := by
  intro h
  have hu := h (Triangular.mk (2 : R_69) (1 : ℤ_[2]) (0 : Zpinf)) (fun x hx => ?_)
  · obtain ⟨v, h1, h2⟩ := isUnit_iff_exists.mp hu
    rw [show (1 : R_97) = Triangular.mk (1 : R_69) (1 : ℤ_[2]) (0 : Zpinf) from
      Triangular.mk_one_one_zero.symm] at h1 h2
    have e1 := congrArg Triangular.entA h1
    have e2 := congrArg Triangular.entA h2
    rw [Triangular.entA_mul] at e1 e2
    simp only [Triangular.entA_mk] at e1 e2
    exact R_69_two_not_isUnit ⟨⟨2, Triangular.entA v, e1, e2⟩, rfl⟩
  · rw [Triangular.eq_zero_iff] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    rw [Triangular.entA_mul] at h1
    rw [Triangular.entB_mul] at h2
    rw [Triangular.entN_mul] at h3
    simp only [Triangular.entA_mk, Triangular.entB_mk, Triangular.entN_mk, mul_one,
      smul_zero, zero_add, MulOpposite.op_one, one_smul] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h R_69_two_ne_zero

/-- **`R_97` is not right co-Hopfian.**  `x = [[1, 0], [0, 2]]` has zero right annihilator but is
not a unit, since `2` is not a unit of `ℤ_[2]`. -/
@[dart_ring_property]
theorem not_P_83_right_R_97 : ¬ P_83.right R_97 := by
  intro h
  have hu := h (MulOpposite.op (Triangular.mk (1 : R_69) (2 : ℤ_[2]) (0 : Zpinf))) (fun y hy => ?_)
  · obtain ⟨v, h1, h2⟩ := isUnit_iff_exists.mp (isUnit_op.mp hu)
    rw [show (1 : R_97) = Triangular.mk (1 : R_69) (1 : ℤ_[2]) (0 : Zpinf) from
      Triangular.mk_one_one_zero.symm] at h1 h2
    have e1 := congrArg Triangular.entB h1
    have e2 := congrArg Triangular.entB h2
    rw [Triangular.entB_mul] at e1 e2
    simp only [Triangular.entB_mk] at e1 e2
    exact padic_two_not_isUnit ⟨⟨2, Triangular.entB v, e1, e2⟩, rfl⟩
  · have hy' := congrArg MulOpposite.unop hy
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at hy'
    have : y.unop = 0 := by
      rw [Triangular.eq_zero_iff] at hy' ⊢
      obtain ⟨h1, h2, h3⟩ := hy'
      rw [Triangular.entA_mul] at h1
      rw [Triangular.entB_mul] at h2
      rw [Triangular.entN_mul] at h3
      simp only [Triangular.entA_mk, Triangular.entB_mk, Triangular.entN_mk, one_mul,
        smul_zero, add_zero, one_smul] at h1 h2 h3
      refine ⟨h1, ?_, h3⟩
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h padic_two_ne_zero
      · exact h
    rw [← MulOpposite.op_unop y, this, MulOpposite.op_zero]

end

section

open Triangular MulOpposite R_97

/-- **`R_97` fails ACC on left annihilators.**  `l([[0, 0], [0, 2^k]]) = [[ℤ_(2), N_k], [0, 0]]`
(`N_k = 2^{-k}ℤ/ℤ`) is strictly increasing in `k`: `[[0, 1/2^{k+1}], [0, 0]]` lies in the
`(k+1)`-st but not the `k`-th. -/
@[dart_ring_property]
theorem not_P_89_left_R_97 : ¬ P_89.left R_97 := by
  intro h
  let y : ℕ → R_97 := fun k => M 0 ((2 : ℤ_[2]) ^ k) 0
  have hy : ∀ k, y (k + 1) = y k * M 0 2 0 := fun k => by
    simp only [y, M_mul_M, pow_succ]
    simp
  obtain ⟨n, hn⟩ := h (fun k => {a : R_97 | ∀ x ∈ ({y k} : Set R_97), a * x = 0})
    (fun k => ⟨_, rfl⟩) (fun k a ha x hx => by
      rw [Set.mem_singleton_iff.mp hx, hy, ← mul_assoc, ha (y k) rfl, zero_mul])
  have key : ∀ k m, M 0 0 m * y k = 0 ↔ ((2 : ℤ_[2]) ^ k) • m = 0 := fun k m => by
    simp only [y, M_mul_M, M_eq_zero_iff]
    simp
  have hmem := hn (a := M 0 0 (Zpinf.gen (n + 1))) (fun x hx => by
    rw [Set.mem_singleton_iff.mp hx, key]; exact DartLean.Zpinf.two_pow_smul_gen (n + 1))
  exact two_pow_smul_gen_succ_ne_zero n ((key n _).mp (hmem (y n) rfl))

/-- **`R_97` fails ACC on right annihilators.**  `r([[2^k, 0], [0, 0]]) = [[0, N_k], [0, ℤ₂]]`
is strictly increasing in `k`. -/
@[dart_ring_property]
theorem not_P_89_right_R_97 : ¬ P_89.right R_97 := by
  intro h
  let y : ℕ → R_97 := fun k => M ((2 : R_69) ^ k) 0 0
  have hy : ∀ k, y (k + 1) = M 2 0 0 * y k := fun k => by
    simp only [y, M_mul_M, pow_succ']
    simp
  obtain ⟨n, hn⟩ := h (fun k => {a : R_97ᵐᵒᵖ | ∀ x ∈ ({op (y k)} : Set R_97ᵐᵒᵖ), a * x = 0})
    (fun k => ⟨_, rfl⟩) (fun k a ha x hx => by
      rw [Set.mem_singleton_iff.mp hx]
      have h0 := ha (op (y k)) rfl
      apply unop_injective
      have h1 := congrArg unop h0
      rw [unop_mul, unop_op, unop_zero] at h1 ⊢
      rw [hy, mul_assoc, h1, mul_zero])
  have key : ∀ k m, op (M 0 0 m) * op (y k) = 0 ↔ ((2 : ℤ_[2]) ^ k) • m = 0 := fun k m => by
    rw [← op_mul, op_eq_zero_iff]
    simp only [y, M_mul_M, M_eq_zero_iff, r69_two_pow_smul]
    simp
  have hmem := hn (a := op (M 0 0 (Zpinf.gen (n + 1)))) (fun x hx => by
    rw [Set.mem_singleton_iff.mp hx, key]; exact DartLean.Zpinf.two_pow_smul_gen (n + 1))
  exact two_pow_smul_gen_succ_ne_zero n ((key n _).mp (hmem _ rfl))

end

section

open R_97

/-- **`R_97` has a simple left socle** (`PROP_000098`, left).  The left ideal
`R·[[0, 1/2], [0, 0]] = [[0, N₁], [0, 0]]` is minimal and contained in every minimal left ideal
(`R_97.t_mem_of_isAtom_left`), so it is the whole socle. -/
@[dart_ring_property]
theorem P_98_left_R_97 : P_98.left R_97 := by
  change IsSimpleModule R_97 (Ring.socle R_97)
  rw [isSimpleModule_iff_isAtom]
  exact isAtom_socle_of_forall_atom_mem isAtom_span_t_left fun _ hL => t_mem_of_isAtom_left hL

/-- **`R_97` has a simple right socle** (`PROP_000098`, right).  Mirror of the left case: the
right ideal `[[0, 1/2], [0, 0]]·R = [[0, N₁], [0, 0]]` is minimal and contained in every minimal
right ideal (`R_97.t_mem_of_isAtom_right`). -/
@[dart_ring_property]
theorem P_98_right_R_97 : P_98.right R_97 := by
  change IsSimpleModule R_97ᵐᵒᵖ (Ring.socle R_97ᵐᵒᵖ)
  rw [isSimpleModule_iff_isAtom]
  exact isAtom_socle_of_forall_atom_mem isAtom_span_t_right fun _ hL => t_mem_of_isAtom_right hL

end

section

/-- `ℤ_2` acts faithfully on `ℤ_{2^∞} = ℚ₂/ℤ₂`: `c ≠ 0` moves the class of `(2c)⁻¹` to the
class of `1/2 ≠ 0`. -/
theorem Zpinf.eq_of_forall_smul_eq {c d : ℤ_[2]} (h : ∀ n : Zpinf, c • n = d • n) : c = d := by
  rw [← sub_eq_zero]
  by_contra hc
  have hcQ : ((c - d : ℤ_[2]) : ℚ_[2]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
  have h1 := h (Zpinf.mk ((((c - d : ℤ_[2]) : ℚ_[2]))⁻¹ * 2⁻¹))
  rw [← sub_eq_zero, ← sub_smul, Zpinf.mk, ← Submodule.Quotient.mk_smul, ← Zpinf.mk,
    Zpinf.mk_eq_zero_iff, Algebra.smul_def] at h1
  change ‖((c - d : ℤ_[2]) : ℚ_[2]) * (((c - d : ℤ_[2]) : ℚ_[2])⁻¹ * 2⁻¹)‖ ≤ 1 at h1
  rw [← mul_assoc, mul_inv_cancel₀ hcQ, one_mul, norm_inv, Zpinf.norm_two, inv_inv] at h1
  norm_num at h1

/-- The central elements of `RING_000097` have `(2,2)` entry in the image of `ℤ_(2) → ℤ_2`. -/
theorem R_97_center_snd {z : R_97} (hz : z ∈ Set.center R_97) :
    z.fst.2 = R_69ToPadic z.fst.1 := by
  have h := Triangular.fst_smul_eq_op_snd_smul_of_mem_center (A := R_69) (B := ℤ_[2])
    (N := Zpinf) hz
  exact (Zpinf.eq_of_forall_smul_eq (c := R_69ToPadic z.fst.1) (d := z.fst.2) fun n => h n).symm

/-- `ℤ_(2) → ℤ_2` is not surjective: `ℤ_(2)` is countable and `ℤ_2` has cardinality `𝔠`. -/
theorem R_69ToPadic_not_surjective : ¬ Function.Surjective R_69ToPadic := by
  intro hs
  have hle := Cardinal.mk_le_of_surjective hs
  have h84 : Cardinal.mk ℤ_[2] = Cardinal.continuum := R_84_card_eq
  rw [h84, R_69_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- `RING_000097` is **not compressible** (`PROP_000144`): for `e = [[0,0],[0,1]]` the corner
`eRe ≅ ℤ_2` is commutative, but `e Z(R) e` consists only of the `(2,2)` entries of central
elements, which lie in the countable image of `ℤ_(2)` (`R_97_center_snd`). -/
@[dart_ring_property]
theorem not_P_144_R_97 : ¬ P_144 R_97 := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ_[2], ∀ a : R_69, R_69ToPadic a ≠ s := by
    by_contra h
    push Not at h
    exact R_69ToPadic_not_surjective h
  exact Triangular.not_P_144_of_notMem_center_snd (A := R_69) (B := ℤ_[2]) (N := Zpinf)
    mul_comm s fun z hz h => hs z.fst.1 (by rw [← h]; exact (R_97_center_snd hz).symm)

end

section

/-- `RING_000097` is **not countable** (`PROP_000149`, recorded `false`): its `ℤ_2` corner already
has cardinality `𝔠`. -/
@[dart_ring_property]
theorem not_P_149_R_97 : ¬ P_149 R_97 := by
  dsimp [P_149]
  intro h
  have hle : Cardinal.mk R_97 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_97_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

end

section

open Triangular MulOpposite R_97

namespace R_97

theorem eq_zero_or_one_of_mul_self {D : Type*} [Ring D] [NoZeroDivisors D] {x : D}
    (h : x * x = x) : x = 0 ∨ x = 1 := by
  have h' : x * (x - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end R_97

open R_97

/-- **`R_97` has no anti-automorphism** (`PROP_000162` fails).  An anti-automorphism `χ` sends
`e₁₁` to an idempotent `f` with `χ(e₁₁ R e₁₁) = f R f`.  If the `(2,2)` entry of `f` is `1`, then
`b ↦ f · [[0,0],[0,b]] · f` injects the uncountable `ℤ₂` into `f R f ≅ ℤ_(2)`, which is
countable.  Otherwise `f = [[1, n₀], [0, 0]]` and `χ(e₂₂) = 1 - f`, and `(1 - f) R f = 0` forces
`χ(e₁₁ R e₂₂) = χ(e₂₂) χ(R) χ(e₁₁) = 0`, although `e₁₁ R e₂₂ = [[0, ℤ(2^∞)], [0, 0]] ≠ 0`. -/
@[dart_ring_property]
theorem not_P_162_R_97 : ¬ P_162 R_97 := by
  rintro ⟨ψ⟩
  let χ : R_97 → R_97 := fun x => unop (ψ x)
  have hχmul : ∀ x y, χ (x * y) = χ y * χ x := fun x y => by
    simp only [χ, map_mul, unop_mul]
  have hχinj : Function.Injective χ := fun x y h => ψ.injective (unop_injective h)
  have hχone : χ 1 = 1 := by simp [χ]
  have hχsub : ∀ x y, χ (x - y) = χ x - χ y := fun x y => by simp [χ]
  let e₁ : R_97 := M 1 0 0
  let f := χ e₁
  have hf : f * f = f := by
    change χ e₁ * χ e₁ = χ e₁
    rw [← hχmul]
    congr 1
    simp only [e₁, M_mul_M]
    simp
  have hfA : entA f * entA f = entA f := by rw [← entA_mul, hf]
  have hfB : entB f * entB f = entB f := by rw [← entB_mul, hf]
  rcases eq_zero_or_one_of_mul_self hfB with hB | hB
  · -- `f = [[1, n₀], [0, 0]]`
    rcases eq_zero_or_one_of_mul_self hfA with hA | hA
    · -- `f` would be square-zero, hence `0`
      have hf0 : f = 0 := by
        rw [← hf, eq_M f, hA, hB, M_mul_M]
        simp
      have : e₁ = 0 := hχinj (by rw [show χ e₁ = f from rfl, hf0]; simp [χ])
      exact one_ne_zero (M_eq_zero_iff.mp this).1
    · have hkill : ∀ s : R_97, (1 - f) * s * f = 0 := fun s => by
        rw [eq_zero_iff97]
        refine ⟨?_, ?_, ?_⟩
        · simp [hA]
        · simp [hB]
        · rw [entN_mul97, hB, zero_smul, add_zero, entA_mul97, entA_sub97, entA_one97, hA,
            sub_self, zero_mul, zero_smul]
      let t : R_97 := M 0 0 (Zpinf.gen 1)
      have ht : e₁ * t * (1 - e₁) = t := by
        simp only [e₁, t, ← M_one, M_mul_M]
        rw [show M (1 : R_69) 1 0 - M 1 0 0 = M 0 1 0 by
          rw [sub_eq_iff_eq_add, M_add_M]; simp, M_mul_M]
        simp
      have hχt : χ t = 0 := by
        rw [← ht, hχmul, hχmul, hχsub, hχone, ← mul_assoc]
        exact hkill _
      have : t = 0 := hχinj (by rw [hχt]; simp [χ])
      exact Zpinf.gen_one_ne_zero (M_eq_zero_iff.mp this).2.2
  · -- `b ↦ f [[0,0],[0,b]] f` injects `ℤ₂` into `χ(e₁ R e₁) ≅ ℤ_(2)`
    apply not_countable_padicInt
    have hcorner : ∀ x : R_97, e₁ * x * e₁ = M (entA x) 0 0 := fun x => by
      rw [eq_M x]
      simp only [e₁, M_mul_M]
      simp
    have hsurj : ∀ y : R_97, ∃ x, χ x = y := fun y => ⟨ψ.symm (op y), by simp [χ]⟩
    let g : ℤ_[2] → R_69 := fun b => entA (Classical.choose (hsurj (M 0 b 0)))
    refine Function.Injective.countable (f := g) fun b b' hbb' => ?_
    have key : ∀ b, χ (M (g b) 0 0) = f * M 0 b 0 * f := fun b => by
      have hx := Classical.choose_spec (hsurj (M 0 b 0))
      rw [← hcorner, hχmul, hχmul, hx, mul_assoc]
    have hB' : ∀ b, entB (f * M 0 b 0 * f) = b := fun b => by
      simp [hB]
    rw [← hB' b, ← hB' b', ← key, ← key, hbb']

end

section

open Triangular

/-- **`R_97` is subdirectly irreducible** (`PROP_000178`).  The monolith is the two-sided ideal
generated by `[[0, 1/2], [0, 0]]`: a nonzero element `[[a, n], [0, b]]` reaches it by
`[[a,0],[0,0]] · [[0,m],[0,0]]` (`a ≠ 0`, `a m = 1/2`), by `[[0,m],[0,0]] · [[0,0],[0,b]]`
(`b ≠ 0`, `m b = 1/2`) or by `[[0,n],[0,0]] · [[0,0],[0,β]]` (`a = b = 0`, `n β = 1/2`), using
divisibility of `ℤ(2^∞)` and the fact that every nonzero element generates `1/2`. -/
@[dart_ring_property]
theorem P_178_R_97 : P_178 R_97 := by
  refine ⟨TwoSidedIdeal.span {(mk (0 : R_69) (0 : ℤ_[2]) (Zpinf.gen 1) : R_97)}, ?_,
    fun J hJ => ?_⟩
  · rw [Ne, ← le_bot_iff, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    intro hm
    exact Zpinf.gen_one_ne_zero (mk_eq_zero_iff.mp ((TwoSidedIdeal.mem_bot _).mp hm)).2.2
  rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ J, x ≠ (0 : R_97) := by
    by_contra hc
    push Not at hc
    exact hJ (TwoSidedIdeal.ext fun x => ⟨fun h => by
      rw [hc x h]; exact (⊥ : TwoSidedIdeal R_97).zero_mem,
      fun h => by rw [(TwoSidedIdeal.mem_bot _).mp h]; exact J.zero_mem⟩)
  rw [eq_mk x] at hx hx0
  set a := entA x
  set b := entB x
  set n := entN x
  change mk (0 : R_69) (0 : ℤ_[2]) (Zpinf.gen 1) ∈ J
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hn : n ≠ 0 := fun h => hx0 (by rw [ha, hb, h, mk_zero_zero_zero])
      obtain ⟨β, hβ⟩ := Zpinf.exists_smul_eq_gen_one hn
      have := J.mul_mem_right _ (mk (0 : R_69) β (0 : Zpinf) : R_97) hx
      convert this using 1
      change _ = (mk a b n : Triangular R_69 ℤ_[2] Zpinf) * mk 0 β 0
      rw [R_97.mk_mul_mk, ha, hb, hβ]
      simp
    · obtain ⟨m, hm⟩ := Zpinf.exists_smul_eq hb (Zpinf.gen 1)
      have := J.mul_mem_left (mk (0 : R_69) (0 : ℤ_[2]) m : R_97) _ hx
      convert this using 1
      change _ = (mk 0 0 m : Triangular R_69 ℤ_[2] Zpinf) * mk a b n
      rw [R_97.mk_mul_mk, hm]
      simp
  · obtain ⟨m, hm⟩ := Zpinf.exists_r69_smul_eq ha (Zpinf.gen 1)
    have h1 := J.mul_mem_right _ (mk (0 : R_69) (0 : ℤ_[2]) m : R_97)
      (J.mul_mem_left (mk (1 : R_69) (0 : ℤ_[2]) 0 : R_97) _ hx)
    convert h1 using 1
    change _ = (mk 1 0 0 : Triangular R_69 ℤ_[2] Zpinf) * mk a b n * mk 0 0 m
    rw [R_97.mk_mul_mk, R_97.mk_mul_mk]
    simp [hm]

end

end DartLean
