module

public import DartLean.Slop.Rings.R_29.Properties
public import DartLean.Slop.Rings.R_46.Def
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

/-! # `RING_000046` is compressible (`PROP_000144`, recorded **true**)

DART's reason: *"brute force"*.  `R_46 = [[F₂, F₂], [0, ℤ_(2)]]` has exactly six idempotents:
`0`, `1`, `[[1,n],[0,0]]` and `[[0,n],[0,1]]` for `n ∈ F₂` (the `(2,2)` entry is an idempotent of
the *domain* `ℤ_(2)`, hence `0` or `1`).  Its centre is the diagonal
`Z(R_46) = { [[b̄, 0], [0, b]] : b ∈ ℤ_(2) }`.

For `e = 0` and `e = 1` both sides of `Z(eRe) = e Z(R) e` are `{0}` and `Z(R)`
(the general lemmas `DartLean.cornerCenter_zero` / `cornerCenter_one_eq_centerCorner`
from `DartLean/Slop/Rings/R_29/Properties.lean`).  For the other four the corner is *commutative* —
`{[[a, a n],[0,0]]}` resp. `{[[0, n b̄],[0,b]]}` — so `Z(eRe) = eRe`, and each such element is
already `e z e` for the central `z = [[b̄,0],[0,b]]`. -/

namespace R_46

theorem exists_mk (x : R_46) : ∃ (a : ZMod 2) (b : R_69) (n : ZMod 2), mk a b n = x :=
  ⟨(TrivSqZeroExt.fst x).1, (TrivSqZeroExt.fst x).2, R_46N.val (TrivSqZeroExt.snd x), by
    rw [mk, R_46N.of_val]
    exact Triangular.mk_fst_snd x⟩

theorem mk_zero : mk 0 0 0 = (0 : R_46) := by
  change Triangular.mk (0 : ZMod 2) (0 : R_69) (R_46N.of 0) = 0
  unfold Triangular.mk
  rw [show ((0 : ZMod 2), (0 : R_69)) = (0 : ZMod 2 × R_69) from rfl,
    show TriBimod.of (R_46N.of 0) = (0 : TriBimod (ZMod 2) R_69 R_46N) from rfl,
    TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]

theorem mk_one : mk 1 1 0 = (1 : R_46) := by
  change Triangular.mk (1 : ZMod 2) (1 : R_69) (R_46N.of 0) = 1
  unfold Triangular.mk
  rw [show ((1 : ZMod 2), (1 : R_69)) = (1 : ZMod 2 × R_69) from rfl,
    show TriBimod.of (R_46N.of 0) = (0 : TriBimod (ZMod 2) R_69 R_46N) from rfl,
    TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]

theorem residue_surjective (q : ZMod 2) : ∃ b : R_69, R_46residue b = q := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases q with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩

/-- The diagonal `[[b̄, 0], [0, b]]` is central. -/
theorem mem_center_diag (b : R_69) : mk (R_46residue b) b 0 ∈ Set.center R_46 := by
  rw [Semigroup.mem_center_iff]
  intro g
  obtain ⟨a', b', n', rfl⟩ := exists_mk g
  rw [mk_mul_mk, mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  rw [zero_mul, add_zero, mul_zero, zero_add]
  exact mul_comm _ _

theorem isIdempotentElem_cases {a : ZMod 2} {b : R_69} {n : ZMod 2}
    (h : IsIdempotentElem (mk a b n)) :
    (a = 0 ∧ b = 0 ∧ n = 0) ∨ (a = 1 ∧ b = 1 ∧ n = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  have h' : mk (a * a) (b * b) (a * n + n * R_46residue b) = mk a b n := by
    rw [← mk_mul_mk]; exact h
  obtain ⟨-, hb, hn⟩ := mk_eq_mk_iff.mp h'
  have hb01 : b = 0 ∨ b = 1 := by
    rcases mul_eq_zero.mp (show b * (b - 1) = 0 by rw [mul_sub, mul_one, hb, sub_self]) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases DartLean.SemiArtinianCompletion.zmod2_cases a with rfl | rfl
  · rcases hb01 with rfl | rfl
    · refine Or.inl ⟨rfl, rfl, ?_⟩
      rw [map_zero, zero_mul, mul_zero, add_zero] at hn
      exact hn.symm
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rcases hb01 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      rw [map_one, mul_one, one_mul] at hn
      have hz : ∀ m : ZMod 2, m + m = m → m = 0 := by decide
      exact hz n hn

end R_46

/-- **`RING_000046` is compressible.** -/
@[dart_ring_property]
theorem P_144_R_46 : P_144 R_46 := by
  intro e he
  obtain ⟨a, b, n, rfl⟩ := R_46.exists_mk e
  rcases R_46.isIdempotentElem_cases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · rw [R_46.mk_zero]; exact DartLean.cornerCenter_zero
  · rw [R_46.mk_one]; exact cornerCenter_one_eq_centerCorner
  · -- `e = [[1, n], [0, 0]]`
    have hcorner : ∀ (a' : ZMod 2) (b' : R_69) (n' : ZMod 2),
        R_46.mk 1 0 n * R_46.mk a' b' n' * R_46.mk 1 0 n = R_46.mk a' 0 (a' * n) := by
      intro a' b' n'
      rw [R_46.mk_mul_mk, R_46.mk_mul_mk]
      refine R_46.mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
      rw [map_zero, mul_zero, add_zero]
      ring
    have hmem : ∀ x : R_46, (x ∈ Set.range fun r : R_46 => R_46.mk 1 0 n * r * R_46.mk 1 0 n)
        ↔ ∃ c : ZMod 2, x = R_46.mk c 0 (c * n) := by
      intro x
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨a', b', n', rfl⟩ := R_46.exists_mk r
        have hr' : R_46.mk 1 0 n * R_46.mk a' b' n' * R_46.mk 1 0 n = x := hr
        exact ⟨a', by rw [← hr', hcorner]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨R_46.mk c 0 0, hcorner c 0 0⟩
    have hcomm : ∀ c c' : ZMod 2,
        R_46.mk c 0 (c * n) * R_46.mk c' 0 (c' * n) = R_46.mk c' 0 (c' * n) * R_46.mk c 0 (c * n) := by
      intro c c'
      rw [R_46.mk_mul_mk, R_46.mk_mul_mk]
      refine R_46.mk_eq_mk_iff.mpr ⟨mul_comm _ _, by ring, ?_⟩
      rw [map_zero, mul_zero, add_zero, mul_zero, add_zero]
      ring
    ext x
    rw [cornerCenter, centerCorner, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxr, -⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      obtain ⟨bc, hbc⟩ := R_46.residue_surjective c
      refine ⟨R_46.mk (R_46residue bc) bc 0, R_46.mem_center_diag bc, ?_⟩
      change R_46.mk 1 0 n * R_46.mk (R_46residue bc) bc 0 * R_46.mk 1 0 n = R_46.mk c 0 (c * n)
      rw [hcorner, hbc]
    · rintro ⟨z, -, hzx⟩
      have hxr : x ∈ Set.range fun r : R_46 => R_46.mk 1 0 n * r * R_46.mk 1 0 n := ⟨z, hzx⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      refine ⟨hxr, fun y hy => ?_⟩
      obtain ⟨c', rfl⟩ := (hmem y).mp hy
      exact hcomm c c'
  · -- `e = [[0, n], [0, 1]]`
    have hcorner : ∀ (a' : ZMod 2) (b' : R_69) (n' : ZMod 2),
        R_46.mk 0 1 n * R_46.mk a' b' n' * R_46.mk 0 1 n
          = R_46.mk 0 b' (n * R_46residue b') := by
      intro a' b' n'
      rw [R_46.mk_mul_mk, R_46.mk_mul_mk]
      refine R_46.mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
      rw [map_one, mul_one]
      ring
    have hmem : ∀ x : R_46, (x ∈ Set.range fun r : R_46 => R_46.mk 0 1 n * r * R_46.mk 0 1 n)
        ↔ ∃ c : R_69, x = R_46.mk 0 c (n * R_46residue c) := by
      intro x
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨a', b', n', rfl⟩ := R_46.exists_mk r
        have hr' : R_46.mk 0 1 n * R_46.mk a' b' n' * R_46.mk 0 1 n = x := hr
        exact ⟨b', by rw [← hr', hcorner]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨R_46.mk 0 c 0, hcorner 0 c 0⟩
    have hcomm : ∀ c c' : R_69,
        R_46.mk 0 c (n * R_46residue c) * R_46.mk 0 c' (n * R_46residue c')
          = R_46.mk 0 c' (n * R_46residue c') * R_46.mk 0 c (n * R_46residue c) := by
      intro c c'
      rw [R_46.mk_mul_mk, R_46.mk_mul_mk]
      refine R_46.mk_eq_mk_iff.mpr ⟨by ring, mul_comm _ _, ?_⟩
      rw [zero_mul, zero_add, zero_mul, zero_add, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
        mul_comm c c']
    ext x
    rw [cornerCenter, centerCorner, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxr, -⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      refine ⟨R_46.mk (R_46residue c) c 0, R_46.mem_center_diag c, ?_⟩
      change R_46.mk 0 1 n * R_46.mk (R_46residue c) c 0 * R_46.mk 0 1 n
        = R_46.mk 0 c (n * R_46residue c)
      exact hcorner (R_46residue c) c 0
    · rintro ⟨z, -, hzx⟩
      have hxr : x ∈ Set.range fun r : R_46 => R_46.mk 0 1 n * r * R_46.mk 0 1 n := ⟨z, hzx⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      refine ⟨hxr, fun y hy => ?_⟩
      obtain ⟨c', rfl⟩ := (hmem y).mp hy
      exact hcomm c c'

end DartLean
