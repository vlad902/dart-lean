module

public import DartLean.Slop.Rings.R_100919.AlmostAllProduct.Basic
public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! # `M₂(ring T)` is not CS when two elements of `T` have independent multiples

Let `S` be a division ring, `T ⊆ S` a subring and `R = ring T` the sequences in `∏_ℕ S` lying
in `T` at almost all coordinates. Suppose `a, b ∈ T`, `a ≠ 0`, and `p a + q b = 0` with
`p, q ∈ T` forces `p = q = 0` (so `T a ∩ T b = 0`). Then `Λ = M₂(R)` is **not left CS**
(`not_P_110_left_matrix`):

1. `C = [[a, 0], [b, 0]]` (constant sequences) has left annihilator `L = {Y : Y C = 0}`, whose
   rows `(p, q)` satisfy `p a + q b = 0` coordinatewise. `L ≠ 0`: at one coordinate `N` it
   contains the row `(-b a⁻¹, 1)`.
2. If `L` is essential in a summand `D`, then `D ≤ L`: if `y ∈ D` had `(y C)_{i0}` nonzero at a
   coordinate `n`, the row `i` of `y` cut down to `n` spans a nonzero left ideal `K ≤ D` with
   `K ∩ L = 0`, since `S` is a division ring.
3. So `L` is a summand: `1 = l + d` with `l ∈ L`, `d` in a complement, and `w = w l` for
   `w ∈ L`. At a coordinate `N` where all entries of `l` lie in `T`, the rows of `l(N)` vanish
   by the hypothesis on `a, b`, so `w(N) = 0` for every `w ∈ L`, contradicting step 1.

The mirror `not_P_110_right_matrix` (hypothesis `a p + b q = 0 ⟹ p = q = 0`) follows through
`M₂(R)ᵐᵒᵖ ≅ M₂(Rᵐᵒᵖ) ≅ M₂(ring T.op)`. -/

namespace DartLean

namespace R_100919

universe u

variable {S : Type u} [DivisionRing S] {T : Subring S}

/-- The constant sequence with value `t ∈ T`. -/
def const (t : S) (ht : t ∈ T) : ring T := ⟨fun _ => t, mem_ring_of_forall fun _ => ht⟩

/-- Coordinates of a product of `2 × 2` matrices over `ring T`. -/
theorem matrix_mul_apply_coord (X Y : Matrix (Fin 2) (Fin 2) (ring T)) (i j : Fin 2) (n : ℕ) :
    (((X * Y) i j : ring T) : ℕ → S) n =
      ((X i 0 : ring T) : ℕ → S) n * ((Y 0 j : ring T) : ℕ → S) n +
        ((X i 1 : ring T) : ℕ → S) n * ((Y 1 j : ring T) : ℕ → S) n := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

/-- **`M₂(ring T)` is not left CS** when `a, b ∈ T`, `a ≠ 0`, and `p a + q b = 0` with
`p, q ∈ T` forces `p = q = 0`. -/
theorem not_P_110_left_matrix {a b : S} (ha : a ∈ T) (hb : b ∈ T) (ha0 : a ≠ 0)
    (hsep : ∀ p q : S, p ∈ T → q ∈ T → p * a + q * b = 0 → p = 0 ∧ q = 0) :
    ¬ P_110.left (Matrix (Fin 2) (Fin 2) (ring T)) := by
  intro hCS
  have hCS : ∀ I : Ideal (Matrix (Fin 2) (Fin 2) (ring T)), I ≠ ⊥ →
      ∃ D : Ideal _, (∃ D' : Ideal _, IsCompl D D') ∧ IsEssentialIn I D := hCS
  let C : Matrix (Fin 2) (Fin 2) (ring T) := !![const a ha, 0; const b hb, 0]
  -- The row functional `f Y i n = Y_{i0}(n) a + Y_{i1}(n) b`.
  let f : Matrix (Fin 2) (Fin 2) (ring T) → Fin 2 → ℕ → S := fun Y i n =>
    ((Y i 0 : ring T) : ℕ → S) n * a + ((Y i 1 : ring T) : ℕ → S) n * b
  have hYC : ∀ Y : Matrix (Fin 2) (Fin 2) (ring T), Y * C = 0 ↔ ∀ i n, f Y i n = 0 := by
    intro Y
    constructor
    · intro h i n
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ring T) => ((M i 0 : ring T) : ℕ → S) n) h
      simpa [matrix_mul_apply_coord, C, const, f] using this
    · intro h
      ext i j n
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · simpa [matrix_mul_apply_coord, C, const, f] using h i n
      · simp [matrix_mul_apply_coord, C]
  let L : Ideal (Matrix (Fin 2) (Fin 2) (ring T)) :=
    { carrier := {Y | Y * C = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [add_mul, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r Y hY => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at hY ⊢
        rw [mul_assoc, hY, mul_zero] }
  have hmemL : ∀ Y, Y ∈ L ↔ ∀ i n, f Y i n = 0 := fun Y => hYC Y
  -- The witness `w N ∈ L`, with row `(-b a⁻¹, 1)` at coordinate `N`.
  let w : ℕ → Matrix (Fin 2) (Fin 2) (ring T) := fun N =>
    !![single T N (-(b * a⁻¹)), single T N 1; 0, 0]
  have hwL : ∀ N, w N ∈ L := by
    intro N
    rw [hmemL, Fin.forall_fin_two]
    refine ⟨fun n => ?_, fun n => by simp [f, w]⟩
    by_cases hn : n = N
    · simp [f, w, hn, mul_assoc, inv_mul_cancel₀ ha0]
    · simp [f, w, single_apply, hn]
  have hw01 : ∀ N, ((w N 0 1 : ring T) : ℕ → S) N = 1 := fun N => by simp [w]
  have hL : L ≠ ⊥ := by
    intro h
    have h0 : w 0 = 0 := by
      have := hwL 0
      rwa [h, Submodule.mem_bot] at this
    have := hw01 0
    rw [h0] at this
    simp at this
  obtain ⟨D, ⟨D', hcompl⟩, hLD, hess⟩ := hCS L hL
  -- Step 2: `D ≤ L`.
  have hDL : D ≤ L := by
    intro y hy
    rw [hmemL]
    by_contra hne
    push Not at hne
    obtain ⟨i, n, hs⟩ := hne
    let z : Matrix (Fin 2) (Fin 2) (ring T) := Matrix.single 0 i (e T n) * y
    have hzD : z ∈ D := by
      have := D.smul_mem (Matrix.single 0 i (e T n)) hy
      rwa [smul_eq_mul] at this
    have hz1 : ∀ j, z 1 j = 0 := fun j =>
      Matrix.single_mul_apply_of_ne (e T n) 0 i 1 j (by decide) y
    have hz0 : ∀ j m, ((z 0 j : ring T) : ℕ → S) m =
        if m = n then ((y i j : ring T) : ℕ → S) n else 0 := by
      intro j m
      change (((Matrix.single 0 i (e T n) * y) 0 j : ring T) : ℕ → S) m = _
      rw [Matrix.single_mul_apply_same, e_mul, single_apply]
    have hfz : f z 0 n = f y i n := by simp only [f, hz0, ite_true]
    have hz0' : z ≠ 0 := by
      rintro hz
      apply hs
      rw [← hfz, hz]
      simp [f]
    let K : Ideal (Matrix (Fin 2) (Fin 2) (ring T)) := Submodule.span _ {z}
    have hKD : K ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr hzD
    have hK : K ≠ ⊥ := by
      intro h
      apply hz0'
      have : z ∈ K := Submodule.mem_span_singleton_self z
      rwa [h, Submodule.mem_bot] at this
    apply hess K hKD hK
    rw [eq_bot_iff]
    rintro x ⟨hxL, hxK⟩
    rw [Submodule.mem_bot]
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxK
    rw [smul_eq_mul] at hxL ⊢
    have hx : ∀ k j m, (((r * z) k j : ring T) : ℕ → S) m =
        ((r k 0 : ring T) : ℕ → S) m * ((z 0 j : ring T) : ℕ → S) m := by
      intro k j m
      rw [matrix_mul_apply_coord, hz1]
      simp
    have hr : ∀ k, ((r k 0 : ring T) : ℕ → S) n = 0 := by
      intro k
      have h := (hmemL _).mp hxL k n
      simp only [f, hx] at h
      rw [mul_assoc, mul_assoc, ← mul_add] at h
      have hfz' : ((z 0 0 : ring T) : ℕ → S) n * a + ((z 0 1 : ring T) : ℕ → S) n * b ≠ 0 := by
        change f z 0 n ≠ 0
        rw [hfz]
        exact hs
      exact (mul_eq_zero.mp h).resolve_right hfz'
    ext k j m
    rw [hx, hz0]
    split_ifs with hm
    · subst hm; rw [hr, zero_mul]; rfl
    · rw [mul_zero]; rfl
  have hDeq : D = L := le_antisymm hDL hLD
  rw [hDeq] at hcompl
  -- Step 3: `L` is a summand, `1 = l + d`.
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ring T)) ∈ L ⊔ D' :=
    hcompl.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨l, hl, d, hd, hld⟩ := Submodule.mem_sup.mp h1
  have hwl : ∀ v ∈ L, v = v * l := by
    intro v hv
    have hvd : v * d ∈ L ⊓ D' := by
      refine ⟨?_, ?_⟩
      · have e1 : v * d = v - v * l := by rw [eq_sub_iff_add_eq, ← mul_add, add_comm d l, hld, mul_one]
        rw [e1]
        refine L.sub_mem hv ?_
        have := L.smul_mem v hl
        rwa [smul_eq_mul] at this
      · have := D'.smul_mem v hd
        rwa [smul_eq_mul] at this
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hvd
    calc v = v * (l + d) := by rw [hld, mul_one]
      _ = v * l := by rw [mul_add, hvd, add_zero]
  -- A coordinate `N` where all entries of `l` lie in `T`.
  have hfin : (⋃ i : Fin 2, ⋃ j : Fin 2, {n | ((l i j : ring T) : ℕ → S) n ∉ T}).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j => mem_ring.mp (l i j).property
  obtain ⟨N, hN⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hN
  have hl0 : ∀ i j, ((l i j : ring T) : ℕ → S) N = 0 := by
    intro i j
    have h := hsep _ _ (hN i 0) (hN i 1) ((hmemL l).mp hl i N)
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    exacts [h.1, h.2]
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ring T) => ((M 0 1 : ring T) : ℕ → S) N)
    (hwl (w N) (hwL N))
  simp only [matrix_mul_apply_coord, hl0, mul_zero, add_zero, hw01] at h
  exact one_ne_zero h

/-- **`M₂(ring T)` is not right CS** when `a, b ∈ T`, `a ≠ 0`, and `a p + b q = 0` with
`p, q ∈ T` forces `p = q = 0`: the left form over `T.op`, transported along
`M₂(ring T)ᵐᵒᵖ ≅ M₂((ring T)ᵐᵒᵖ) ≅ M₂(ring T.op)`. -/
theorem not_P_110_right_matrix {a b : S} (ha : a ∈ T) (hb : b ∈ T) (ha0 : a ≠ 0)
    (hsep : ∀ p q : S, p ∈ T → q ∈ T → a * p + b * q = 0 → p = 0 ∧ q = 0) :
    ¬ P_110.right (Matrix (Fin 2) (Fin 2) (ring T)) := by
  intro h
  have e : (Matrix (Fin 2) (Fin 2) (ring T))ᵐᵒᵖ ≃+* Matrix (Fin 2) (Fin 2) (ring T.op) :=
    RingEquiv.mopMatrix.symm.trans (opEquiv (T := T)).mapMatrix
  refine not_P_110_left_matrix (T := T.op) (a := MulOpposite.op a) (b := MulOpposite.op b)
    (Subring.mem_op.mpr ha) (Subring.mem_op.mpr hb) (by simpa using ha0) ?_
    (P_110.well_defined e h)
  intro p q hp hq hpq
  have h' := hsep p.unop q.unop hp hq (by
    apply MulOpposite.op_injective
    simpa [MulOpposite.op_add, MulOpposite.op_mul] using hpq)
  exact ⟨MulOpposite.unop_injective h'.1, MulOpposite.unop_injective h'.2⟩

end R_100919

end DartLean
