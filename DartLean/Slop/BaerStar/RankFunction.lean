module

public import DartLean.Slop.BaerStar.DimensionInterface
public import DartLean.Slop.BaerStar.LPRP
public import DartLean.Slop.Regular.RankFunction

@[expose] public section

/-! # The rank function `N x = D (LP x)` of a finite Baer \*-factor

Setting (`BaerDimData A`): a Baer \*-ring `A` (`IsBaerStarRing`) satisfying the (weak) EP-axiom,
in which `LP(x) ~* RP(x)` for every `x` (Berberian 21.44 / 14.31; for `R_162`'s `S` this is
`R_162.Param.sequiv_lp_rp`), together with a (scalar-valued) dimension function
`D : DimensionFunction A` (Berberian §19, factor case).

`BaerDimData.rank : PseudoRankFunction A` is `N x := D (LP x)` (cf. Goodearl, *Von Neumann
Regular Rings*, ch. 16, and Berberian, *The maximal ring of quotients of a finite von Neumann
algebra*, Rocky Mountain J. Math. **12** (1982) 149–164, §3).  Goodearl's axioms:

* `N (x y) ≤ N x`: `LP (x y) ≤ LP x`;
* `N (x y) ≤ N y`: `D (LP (x y)) = D (RP (x y)) ≤ D (RP y) = D (LP y)` (uses `LP ~* RP`);
* `N (x + y) ≤ N x + N y`: `LP (x + y) ≤ LP x ∨ LP y` and `D (e ∨ f) ≤ D e + D f`;
* orthogonal idempotents `e, f`: with `p = LP e`, `q = LP f`, `u = p ∨ q = LP (e + f)`,
  `x = (1 - q) p`: `q + LP x ≤ u` and `p ≤ RP x` (because `pA ∩ qA = eA ∩ fA = 0`), so
  `D p + D q ≤ D (RP x) + D q = D (LP x) + D q ≤ D u ≤ D p + D q`.

`BaerDimData.isRankFunction_rank` (D7), `rank_star` (`N x* = N x`), `rank_eq_D_rp`,
`rank_proj` (`N p = D p` on projections) and `rank_mul_lp` (`N (y s) = N (y · LP s)`, for E′6).
-/

namespace DartLean

namespace BaerStar

/-- The data of the rank-completion route: a Baer \*-ring with the weak EP-axiom, `LP ~* RP`, and a
dimension function. -/
structure BaerDimData (A : Type*) [Ring A] [StarRing A] where
  baer : IsBaerStarRing A
  weakEP : WeakEPAxiom A
  lpRp : ∀ {x p q : A}, IsLP x p → IsRP x q → SEquiv p q
  dim : DimensionFunction A

namespace BaerDimData

variable {A : Type*} [Ring A] [StarRing A] (H : BaerDimData A)

/-- The left projection `LP x`. -/
noncomputable def lp (x : A) : A := (H.baer.exists_isLP x).choose

/-- The right projection `RP x`. -/
noncomputable def rp (x : A) : A := (H.baer.exists_isRP x).choose

theorem isLP_lp (x : A) : IsLP x (H.lp x) := (H.baer.exists_isLP x).choose_spec

theorem isRP_rp (x : A) : IsRP x (H.rp x) := (H.baer.exists_isRP x).choose_spec

theorem isStarProjection_lp (x : A) : IsStarProjection (H.lp x) := (H.isLP_lp x).1

theorem isStarProjection_rp (x : A) : IsStarProjection (H.rp x) := (H.isRP_rp x).1

theorem lp_mul (x : A) : H.lp x * x = x := (H.isLP_lp x).mul_eq

theorem mul_rp (x : A) : x * H.rp x = x := (H.isRP_rp x).2.1

theorem lp_eq_of_isLP {x p : A} (h : IsLP x p) : H.lp x = p := (H.isLP_lp x).unique h

theorem rp_eq_of_isRP {x p : A} (h : IsRP x p) : H.rp x = p := (H.isRP_rp x).unique h

theorem lp_star (x : A) : H.lp (star x) = H.rp x :=
  H.lp_eq_of_isLP (show IsRP (star (star x)) (H.rp x) by rw [star_star]; exact H.isRP_rp x)

theorem isLP_self {p : A} (hp : IsStarProjection p) : IsLP p p := by
  refine ⟨hp, ?_, fun y hy => ?_⟩
  · rw [proj_star hp, proj_mul_self hp]
  · rwa [proj_star hp] at hy

theorem lp_proj {p : A} (hp : IsStarProjection p) : H.lp p = p := H.lp_eq_of_isLP (isLP_self hp)

theorem lp_one : H.lp 1 = 1 := H.lp_proj (IsStarProjection.one A)

/-- `D (LP x) = D (RP x)` (Berberian 21.44). -/
theorem D_lp_eq_D_rp (x : A) : H.dim.D (H.lp x) = H.dim.D (H.rp x) :=
  H.dim.sequiv _ _ (H.isStarProjection_lp x) (H.lpRp (H.isLP_lp x) (H.isRP_rp x))

theorem lp_mul_ple (x y : A) : H.lp (x * y) ≤ₚ H.lp x :=
  (H.isLP_lp _).le_of_mul_eq (H.isStarProjection_lp x) (by rw [← mul_assoc, H.lp_mul])

theorem rp_mul_ple (x y : A) : H.rp (x * y) ≤ₚ H.rp y :=
  (H.isRP_rp _).le_of_mul_eq (H.isStarProjection_rp y) (by rw [mul_assoc, H.mul_rp])

/-- `x = 0` iff `LP x = 0`. -/
theorem eq_zero_of_lp_eq_zero {x : A} (h : H.lp x = 0) : x = 0 := by
  rw [← H.lp_mul x, h, zero_mul]

theorem eq_zero_of_rp_eq_zero {x : A} (h : H.rp x = 0) : x = 0 := by
  rw [← H.mul_rp x, h, mul_zero]

/-- For an idempotent `e`, `LP e = e · LP e` (so `LP(e) A = e A`). -/
theorem mul_lp_of_idem {e : A} (he : IsIdempotentElem e) : e * H.lp e = H.lp e := by
  have h := (H.isLP_lp e).mul_eq_zero (y := 1 - e) (by rw [sub_mul, one_mul, he.eq, sub_self])
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

/-- **Additivity on orthogonal idempotents**: `D (LP (e + f)) = D (LP e) + D (LP f)`. -/
theorem D_lp_add_of_orthogonal {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) :
    H.dim.D (H.lp (e + f)) = H.dim.D (H.lp e) + H.dim.D (H.lp f) := by
  set p := H.lp e with hp_def
  set q := H.lp f with hq_def
  have hp := H.isStarProjection_lp e
  have hq := H.isStarProjection_lp f
  have hpe : e * p = p := H.mul_lp_of_idem he
  have hqf : f * q = q := H.mul_lp_of_idem hf
  obtain ⟨u, hu⟩ := H.baer.exists_isPSup {p, q} (by rintro r (rfl | rfl) <;> assumption)
  have hpu : u * p = p := hu.2.1 p (Set.mem_insert _ _)
  have hqu : u * q = q := hu.2.1 q (Set.mem_insert_of_mem _ rfl)
  set g := H.lp (e + f) with hg_def
  have hg := H.isStarProjection_lp (e + f)
  have hge : g * e = e := by
    have h1 : g * (e + f) * e = (e + f) * e := by rw [H.lp_mul]
    rwa [mul_assoc, add_mul, he.eq, hfe, add_zero] at h1
  have hgf : g * f = f := by
    have h1 : g * (e + f) * f = (e + f) * f := by rw [H.lp_mul]
    rwa [mul_assoc, add_mul, hf.eq, hef, zero_add] at h1
  -- `g = u`
  have hgu : g ≤ₚ u := (H.isLP_lp _).le_of_mul_eq hu.1 (by
    rw [mul_add, ← H.lp_mul e, ← H.lp_mul f, ← mul_assoc, ← mul_assoc, hpu, hqu])
  have hug : u ≤ₚ g := hu.2.2 g hg (by
    rintro r (rfl | rfl)
    · exact (H.isLP_lp e).le_of_mul_eq hg hge
    · exact (H.isLP_lp f).le_of_mul_eq hg hgf)
  have hgu' : g = u := ple_antisymm hg hu.1 hgu hug
  rw [hgu']
  refine le_antisymm (H.dim.sup_le_add p q u hp hq hu) ?_
  -- the lower bound
  set x := (1 - q) * p with hx_def
  have hLx := H.isStarProjection_lp x
  have hRx := H.isStarProjection_rp x
  -- `p ≤ RP x`
  have hpR : p ≤ₚ H.rp x := by
    rw [ple_iff_mul_one_sub_eq_zero hp hRx]
    set z := p * (1 - H.rp x) with hz_def
    have hxz : x * (1 - H.rp x) = 0 := by rw [mul_sub, mul_one, H.mul_rp, sub_self]
    have hqz : q * z = z := by
      have : (1 - q) * z = 0 := by rw [hz_def, ← mul_assoc, ← hx_def, hxz]
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this.symm
    have hez : e * z = z := by rw [hz_def, ← mul_assoc, hpe]
    calc z = e * z := hez.symm
      _ = e * (f * (q * z)) := by rw [← mul_assoc f, hqf, hqz]
      _ = 0 := by rw [← mul_assoc, hef, zero_mul]
  -- `q + LP x ≤ u`, orthogonal
  have hLq : H.lp x ≤ₚ 1 - q := (H.isLP_lp x).le_of_mul_eq hq.one_sub (by
    rw [hx_def, ← mul_assoc, proj_mul_self hq.one_sub])
  have hLq0 : H.lp x * q = 0 := by
    have := (ple_iff_mul_left hLx hq.one_sub).1 hLq
    rw [mul_sub, mul_one, sub_eq_self] at this
    exact this
  have hqL0 : q * H.lp x = 0 := (mul_eq_zero_comm hLx hq).1 hLq0
  have hLu : H.lp x ≤ₚ u := (H.isLP_lp x).le_of_mul_eq hu.1 (by
    rw [hx_def, ← mul_assoc, mul_sub, mul_one, hqu, sub_mul, hpu, sub_mul, one_mul])
  have hsum : IsStarProjection (q + H.lp x) := hq.add hLx hqL0
  have h1 := H.dim.mono hsum hu.1 (add_ple hqu hLu)
  rw [H.dim.add q _ hq hLx hqL0, H.D_lp_eq_D_rp x] at h1
  have h2 := H.dim.mono hp hRx hpR
  linarith

/-- The rank `N x := D (LP x)`. -/
noncomputable def N (x : A) : ℝ := H.dim.D (H.lp x)

theorem N_nonneg (x : A) : 0 ≤ H.N x := H.dim.nonneg _ (H.isStarProjection_lp x)

theorem N_eq_D_rp (x : A) : H.N x = H.dim.D (H.rp x) := H.D_lp_eq_D_rp x

theorem N_mul_le_left (x y : A) : H.N (x * y) ≤ H.N x :=
  H.dim.mono (H.isStarProjection_lp _) (H.isStarProjection_lp _) (H.lp_mul_ple x y)

theorem N_mul_le_right (x y : A) : H.N (x * y) ≤ H.N y := by
  rw [N_eq_D_rp, N_eq_D_rp]
  exact H.dim.mono (H.isStarProjection_rp _) (H.isStarProjection_rp _) (H.rp_mul_ple x y)

theorem N_add_le (x y : A) : H.N (x + y) ≤ H.N x + H.N y := by
  obtain ⟨u, hu⟩ := H.baer.exists_isPSup {H.lp x, H.lp y}
    (by rintro r (rfl | rfl) <;> exact H.isStarProjection_lp _)
  have hxu : u * H.lp x = H.lp x := hu.2.1 _ (Set.mem_insert _ _)
  have hyu : u * H.lp y = H.lp y := hu.2.1 _ (Set.mem_insert_of_mem _ rfl)
  have hle : H.lp (x + y) ≤ₚ u := (H.isLP_lp _).le_of_mul_eq hu.1 (by
    rw [mul_add, ← H.lp_mul x, ← H.lp_mul y, ← mul_assoc, ← mul_assoc, hxu, hyu])
  exact (H.dim.mono (H.isStarProjection_lp _) hu.1 hle).trans
    (H.dim.sup_le_add _ _ u (H.isStarProjection_lp _) (H.isStarProjection_lp _) hu)

/-- **The rank function**: `N x = D (LP x)` is a pseudo-rank function on `A`. -/
noncomputable def rank : PseudoRankFunction A where
  toFun := H.N
  nonneg' := H.N_nonneg
  map_one' := by rw [N, H.lp_one, H.dim.map_one]
  mul_le_left' := H.N_mul_le_left
  mul_le_right' := H.N_mul_le_right
  add_of_orthogonal' he hf hef hfe := H.D_lp_add_of_orthogonal he hf hef hfe
  add_le' := H.N_add_le

theorem rank_apply (x : A) : H.rank x = H.dim.D (H.lp x) := rfl

theorem rank_eq_D_rp (x : A) : H.rank x = H.dim.D (H.rp x) := H.N_eq_D_rp x

/-- (D7) makes `N` a **rank function**. -/
theorem isRankFunction_rank : H.rank.IsRankFunction := fun x hx =>
  H.eq_zero_of_lp_eq_zero (H.dim.eq_zero _ (H.isStarProjection_lp x) hx)

/-- `N x* = N x`. -/
theorem rank_star (x : A) : H.rank (star x) = H.rank x := by
  rw [rank_apply, lp_star, rank_eq_D_rp]

/-- On projections `N p = D p`. -/
theorem rank_proj {p : A} (hp : IsStarProjection p) : H.rank p = H.dim.D p := by
  rw [rank_apply, H.lp_proj hp]

/-- `N (y s) = N (y · LP s)`. -/
theorem rank_mul_lp (y s : A) : H.rank (y * s) = H.rank (y * H.lp s) := by
  refine le_antisymm ?_ ?_
  · calc H.rank (y * s) = H.rank (y * H.lp s * s) := by rw [mul_assoc, H.lp_mul]
      _ ≤ H.rank (y * H.lp s) := H.rank.mul_le_left _ _
  · -- `LP (y · LP s) ≤ LP (y s)`
    have hle : H.lp (y * H.lp s) ≤ₚ H.lp (y * s) := by
      have hP := H.isStarProjection_lp (y * s)
      refine (H.isLP_lp _).le_of_mul_eq hP ?_
      have h0 : (1 - H.lp (y * s)) * y * s = 0 := by
        rw [mul_assoc, sub_mul, one_mul, H.lp_mul, sub_self]
      have h1 := (H.isLP_lp s).mul_eq_zero h0
      rw [sub_mul, one_mul, sub_mul, sub_eq_zero, mul_assoc] at h1
      exact h1.symm
    exact H.dim.mono (H.isStarProjection_lp _) (H.isStarProjection_lp _) hle

end BaerDimData

end BaerStar

end DartLean
