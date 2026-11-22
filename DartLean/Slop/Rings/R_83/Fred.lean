module

public import DartLean.Slop.EventuallyToeplitz.SterSShiftUnit
public import DartLean.Slop.EventuallyToeplitz.SterSShift
public import DartLean.Slop.Rings.R_83.Row0
public import DartLean.Slop.EventuallyToeplitz.CornerRingClean

@[expose] public section

namespace DartLean

universe u v

attribute [-instance] Subring.toCommRing

/-! # FRED: elements of `S(A, F)` with nonzero symbol are von Neumann regular

Šter's ring `S(A, F)` (`DartLean/Slop/EventuallyToeplitz/SterS.lean`) carries the symbol `ψ : S(A, F) ↠ F((X))`
(`DartLean/Slop/EventuallyToeplitz/SterSSymbol.lean`), whose kernel is the ideal of matrices with finitely many nonzero rows.

**FRED** (`SterS.exists_quasiInverse_of_symbol_ne_zero`). *If `A` is von Neumann regular and
`ψ(a) ≠ 0`, then `a` is von Neumann regular in `S(A, F)`.*

Informal proof.

1. *Normalise the symbol.*  `F((X))` is a field, `φ = ψ(a) ≠ 0` has an order `k ∈ ℤ`, and
   `ν = φ X^{-k}` is a power series with nonzero constant term, as is `ν⁻¹`.  Upper-triangular
   Toeplitz matrices multiply exactly (`toepS_mul_of_isPS`), so `u = toepS ν⁻¹` is a unit of
   `S(A, F)` with inverse `toepS ν`, and `ψ(u a) = X^k`.
2. *Compare with a shift.*  `X^k` is the symbol of `s = σ^m` (`k = -m ≤ 0`, `σ = shiftUp`,
   `eⱼ ↦ e_{j+1}`) or of `s = τ^m` (`k = m > 0`, `τ = shiftDown`, `e_{j+1} ↦ eⱼ`, `e₀ ↦ e₀`).
   So `b = u a` agrees with `s` from some row `N` on (`symbol_eq_zero_iff`).
3. *Cut.*  Let `P = P_N`, `P' = P_{N'}` be the projections onto the first `N`, `N'` coordinates
   (`N' = N - m` for `σ^m`, `N' = N + m` for `τ^m`), `Q = 1 - P`, `Q' = 1 - P'`, and `t` the
   one-sided inverse shift (`τ^m`, resp. `σ^m`).  Then `Q b = Q s` and
   * `Q b P' = 0` (the shift moves the first `N'` columns into the first `N` rows), and
   * `t Q b = Q'` (on the remaining columns the shift is a bijection onto the rows `≥ N`).
   The corner `Y = P b P'` has finitely many nonzero entries, so it has a quasi-inverse because
   `A` (hence every `Mₙ(A)`) is regular (`exists_quasiInverse_finEntries`).
4. *Abstract ring lemma* (`exists_quasiInverse_of_cut`).  In any ring, from idempotents `P`,
   `P'` and `b, t, h` with `Q b P' = 0`, `t Q b = Q'`, `Y h Y = Y` (`Y = P b P'`): the element
   `K = P b t Q` has `K² = 0`, `(1 - K) b = Y + Z` with `Z = Q b Q'`, and
   `g₀ = P' h P + Q' t Q` is a quasi-inverse of `Y + Z` (the two pieces live in orthogonal
   corners, and `t Q Z = Q'`).  Hence `g₀ (1 - K)` is a quasi-inverse of `b`.
5. `a = u⁻¹ b` is then regular.

For `RING_000083` the coefficient ring is Šter's corner `C = f₁ T f₁` of `T = S' + I ⊆ End_F(V)`,
which is regular (`R_83.isVonNeumannRegular_C`): `S' = End_{F'}(V)` is regular, the
finite-rank maps form a regular ideal, so `T` is regular by Goodearl's correction formula
(*Von Neumann Regular Rings*, Lemma 1.3), and a corner of a regular ring is regular.
-/

/-! ### The abstract ring lemmas -/

namespace R_83

section RingLemmas

variable {R : Type*} [Ring R]

/-- **Goodearl's correction formula** (*Von Neumann Regular Rings*, Lemma 1.3): if `w` is a
quasi-inverse of `z = x - x y x`, then `y + (1 - y x) w (1 - x y)` is a quasi-inverse of `x`. -/
theorem mul_correction_mul {x y w : R}
    (hw : (x - x * y * x) * w * (x - x * y * x) = x - x * y * x) :
    x * (y + (1 - y * x) * w * (1 - x * y)) * x = x := by
  linear_combination (norm := noncomm_ring) hw

/-- **The cut lemma.**  Let `P`, `P'` be idempotents, `Q = 1 - P`, `Q' = 1 - P'`.  If
`Q b P' = 0`, `t Q b = Q'` and `h` is a quasi-inverse of the corner `Y = P b P'`, then `b` is
von Neumann regular. -/
theorem exists_quasiInverse_of_cut {P P' b t h : R}
    (hP : P * P = P) (hP' : P' * P' = P')
    (h1 : (1 - P) * b * P' = 0) (h2 : t * (1 - P) * b = 1 - P')
    (h3 : (P * b * P') * h * (P * b * P') = P * b * P') : ∃ g, b * g * b = b := by
  set Y := P * b * P' with hY
  set Z := (1 - P) * b * (1 - P') with hZ
  set K := P * b * t * (1 - P) with hK
  have ha : Y * P' = Y := by rw [hY]; linear_combination (norm := noncomm_ring) (P * b) * hP'
  have hb : P * Y = Y := by rw [hY]; linear_combination (norm := noncomm_ring) hP * (b * P')
  have hc : P * Z = 0 := by
    rw [hZ]; linear_combination (norm := noncomm_ring) -hP * (b * (1 - P'))
  have hd : Y * (1 - P') = 0 := by
    rw [hY]; linear_combination (norm := noncomm_ring) -(P * b) * hP'
  have he : Z * P' = 0 := by
    rw [hZ]; linear_combination (norm := noncomm_ring) -((1 - P) * b) * hP'
  have hf : (1 - P) * Y = 0 := by
    rw [hY]; linear_combination (norm := noncomm_ring) -hP * (b * P')
  have hZ1 : Z * (1 - P') = Z := by linear_combination (norm := noncomm_ring) -he
  have hg : t * (1 - P) * Z = 1 - P' := by
    rw [hZ]
    linear_combination (norm := noncomm_ring) t * hP * (b * (1 - P')) + h2 * (1 - P') + hP'
  have hUb : (1 - K) * b = Y + Z := by
    rw [hK, hY, hZ]; linear_combination (norm := noncomm_ring) (-(P * b)) * h2 + h1
  have hKK : (1 + K) * (1 - K) = 1 := by
    rw [hK]; linear_combination (norm := noncomm_ring) (P * b * t) * hP * (b * t * (1 - P))
  set g0 := P' * h * P + (1 - P') * t * (1 - P) with hg0
  have hYg : Y * g0 = Y * h * P := by
    rw [hg0]; linear_combination (norm := noncomm_ring) ha * (h * P) + hd * (t * (1 - P))
  have hZg : Z * g0 = Z * t * (1 - P) := by
    rw [hg0]; linear_combination (norm := noncomm_ring) he * (h * P) + hZ1 * (t * (1 - P))
  have hmain : (Y + Z) * g0 * (Y + Z) = Y + Z := by
    have e1 : (Y + Z) * g0 * (Y + Z) = Y * g0 * (Y + Z) + Z * g0 * (Y + Z) := by noncomm_ring
    rw [e1, hYg, hZg]
    linear_combination (norm := noncomm_ring)
      (Y * h) * hb + (Y * h) * hc + h3 + Z * t * hf + Z * hg + hZ1
  refine ⟨g0 * (1 - K), ?_⟩
  have hb' : b = (1 + K) * (Y + Z) := by
    rw [← hUb, ← mul_assoc, hKK, one_mul]
  calc b * (g0 * (1 - K)) * b = (1 + K) * (Y + Z) * g0 * ((1 - K) * b) := by
        nth_rewrite 1 [hb']; noncomm_ring
    _ = (1 + K) * ((Y + Z) * g0 * (Y + Z)) := by rw [hUb]; noncomm_ring
    _ = b := by rw [hmain, ← hb']

/-- Left multiplication by a unit preserves regularity. -/
theorem exists_quasiInverse_of_unit_mul {u a : R} (hu : IsUnit u)
    (h : ∃ g, (u * a) * g * (u * a) = u * a) : ∃ g, a * g * a = a := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨w, rfl⟩ := hu
  refine ⟨g * (w : R), ?_⟩
  have := congrArg (fun z => ((w⁻¹ : Rˣ) : R) * z) hg
  simp only [← mul_assoc, Units.inv_mul, one_mul] at this
  simpa only [mul_assoc] using this

/-- `(G + i) - (G + i) Y (G + i)` when `G Y G = G`. -/
theorem add_sub_add_mul_add {G i Y : R} (h : G * Y * G = G) :
    (G + i) - (G + i) * Y * (G + i) = i - G * Y * i - i * Y * G - i * Y * i := by
  linear_combination (norm := noncomm_ring) -h

theorem mul_mul_mul_mul_of {z w : R} (h : z * w * z = z) : z * (w * z * w) * z = z := by
  linear_combination (norm := noncomm_ring) h * (w * z) + h

end RingLemmas

end R_83

/-! ### Regularity of `T = S' + I` and of `C = f₁ T f₁` -/

namespace R_83

open R_83

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

omit [FiniteDimensional F F'] in
/-- **`T = S' + I` is von Neumann regular**, with a quasi-inverse inside `T`. -/
theorem exists_T_quasiInverse {x : S F F'} (hx : x ∈ T F F') :
    ∃ c ∈ T F F', x * c * x = x := by
  obtain ⟨g, i, hi, rfl⟩ := hx
  obtain ⟨g', hg'⟩ := EndVNR.isVonNeumannRegular_moduleEnd (K := F') (V := V F') g
  have hGYG : incl (F := F) g * incl g' * incl g = incl g := by
    rw [← incl_mul, ← incl_mul, ← hg']
  set G := incl (F := F) g with hG
  set Y := incl (F := F) g' with hYdef
  set z := (G + i) - (G + i) * Y * (G + i) with hz
  have hz' : z = i - G * Y * i - i * Y * G - i * Y * i := by
    rw [hz]; exact add_sub_add_mul_add (R := S F F') hGYG
  have hzf : IsFinRank z := by
    rw [hz']
    exact R_83.isFinRank_sub
      (R_83.isFinRank_sub (R_83.isFinRank_sub hi (hi.mul_left (G * Y)))
      ((hi.mul_right Y).mul_right G)) ((hi.mul_right Y).mul_right i)
  obtain ⟨w, hw0⟩ := EndVNR.exists_comp_comp_eq (K := F) z
  have hw : z * w * z = z := LinearMap.ext fun v => LinearMap.congr_fun hw0 v
  have hw' : z * (w * z * w) * z = z := mul_mul_mul_mul_of (R := S F F') hw
  refine ⟨Y + (1 - Y * (G + i)) * (w * z * w) * (1 - (G + i) * Y), ?_, ?_⟩
  · have hxT : G + i ∈ T F F' := ⟨g, i, hi, rfl⟩
    have hYT : Y ∈ T F F' := incl_mem_T g'
    have hwT : w * z * w ∈ T F F' := mem_T_of_isFinRank ((hzf.mul_left w).mul_right w)
    exact (T F F').add_mem hYT ((T F F').mul_mem ((T F F').mul_mem
      ((T F F').sub_mem (T F F').one_mem ((T F F').mul_mem hYT hxT)) hwT)
      ((T F F').sub_mem (T F F').one_mem ((T F F').mul_mem hxT hYT)))
  · rw [hz] at hw'
    exact mul_correction_mul (R := S F F') hw'

/-- **Šter's corner ring `C = f₁ T f₁` is von Neumann regular.** -/
theorem isVonNeumannRegular_C : IsVonNeumannRegular (C F F') := by
  intro c
  obtain ⟨d, hdT, hd⟩ := exists_T_quasiInverse (F := F) (F' := F') (x := cEnd c) c.val.property
  refine ⟨cornerOf ⟨d, hdT⟩, cEnd_injective ?_⟩
  rw [cEnd_mul, cEnd_mul]
  change cEnd c = cEnd c * (Ster2014.CornerRingClean.fS * d * Ster2014.CornerRingClean.fS) * cEnd c
  rw [show cEnd c * (Ster2014.CornerRingClean.fS * d * Ster2014.CornerRingClean.fS) * cEnd c =
      (cEnd c * Ster2014.CornerRingClean.fS) * d * (Ster2014.CornerRingClean.fS * cEnd c) by
      noncomm_ring,
    cEnd_mul_f1S, f1S_mul_cEnd, hd]

end R_83

/-! ### Cut projections and shifts in `M_ℕ(A)` -/

namespace R_83

open SterS

section Shifts

variable {A : Type u} [Ring A]

theorem block_one_single (N j : ℕ) (c : A) :
    (block N (1 : Matrix (Fin N) (Fin N) A)) (Finsupp.single j c) =
      if j < N then Finsupp.single j c else 0 := by
  ext i
  rw [apply_single, entry_block_one]
  by_cases hj : j < N
  · rw [ite_eq_left hj, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij; simp [hj]
    · rw [ite_eq_right (fun h : i < N ∧ j = i => hij h.2), ite_eq_right hij, zero_mul]
  · rw [ite_eq_right hj, ite_eq_right (fun h : i < N ∧ j = i => hj (by rw [h.2]; exact h.1)),
      zero_mul, Finsupp.zero_apply]

theorem shiftUp_pow_single (m j : ℕ) (c : A) :
    ((shiftUp : E A) ^ m) (Finsupp.single j c) = Finsupp.single (j + m) c := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, shiftUp_single, ih]
      congr 1
      omega

theorem shiftDown_pow_single (m j : ℕ) (c : A) :
    ((shiftDown : E A) ^ m) (Finsupp.single j c) = Finsupp.single (j - m) c := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, shiftDown_single, ih, Nat.pred_eq_sub_one]
      congr 1
      omega

theorem one_sub_block_one_single (N j : ℕ) (c : A) :
    (1 - block N (1 : Matrix (Fin N) (Fin N) A)) (Finsupp.single j c) =
      if j < N then 0 else Finsupp.single j c := by
  rw [LinearMap.sub_apply, one_apply_eq_self, block_one_single]
  split_ifs <;> simp

theorem cut_shiftUp_low {N m : ℕ} (h : m ≤ N) :
    (1 - block N 1) * (shiftUp : E A) ^ m * block (N - m) 1 = 0 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, block_one_single, LinearMap.zero_apply]
  by_cases hj : j < N - m
  · rw [ite_eq_left hj, shiftUp_pow_single, one_sub_block_one_single, ite_eq_left (by omega)]
  · rw [ite_eq_right hj, map_zero, map_zero]

theorem cut_shiftUp_inv {N m : ℕ} (h : m ≤ N) :
    (shiftDown : E A) ^ m * (1 - block N 1) * (shiftUp : E A) ^ m = 1 - block (N - m) 1 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, shiftUp_pow_single, one_sub_block_one_single,
    one_sub_block_one_single]
  by_cases hj : j + m < N
  · rw [ite_eq_left hj, ite_eq_left (by omega), map_zero]
  · rw [ite_eq_right hj, ite_eq_right (by omega), shiftDown_pow_single, Nat.add_sub_cancel]

theorem cut_shiftDown_low {N m : ℕ} (h : 1 ≤ N) :
    (1 - block N 1) * (shiftDown : E A) ^ m * block (N + m) 1 = 0 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, block_one_single, LinearMap.zero_apply]
  by_cases hj : j < N + m
  · rw [ite_eq_left hj, shiftDown_pow_single, one_sub_block_one_single, ite_eq_left (by omega)]
  · rw [ite_eq_right hj, map_zero, map_zero]

theorem cut_shiftDown_inv {N m : ℕ} (h : 1 ≤ N) :
    (shiftUp : E A) ^ m * (1 - block N 1) * (shiftDown : E A) ^ m = 1 - block (N + m) 1 := by
  refine ext_of_single fun j c => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, shiftDown_pow_single, one_sub_block_one_single,
    one_sub_block_one_single]
  by_cases hj : j - m < N
  · rw [ite_eq_left hj, ite_eq_left (by omega), map_zero]
  · rw [ite_eq_right hj, ite_eq_right (by omega), shiftUp_pow_single]
    congr 1
    omega

theorem one_sub_mul_eq {R : Type*} [Ring R] (P x : R) : (1 - P) * x = x - P * x := by
  noncomm_ring

theorem mul_sub_eq {R : Type*} [Ring R] (P x y : R) : P * (x - y) = P * x - P * y :=
  mul_sub P x y

theorem one_sub_block_mul_of_rowsVanish {N : ℕ} {x : E A} (hx : RowsVanish N x) :
    (1 - block N 1) * x = 0 :=
  ext_entry fun i j => by
    rw [one_sub_mul_eq (R := E A), entry_sub, entry_block_one_mul, entry_zero]
    split_ifs with hi
    · exact sub_self _
    · rw [sub_zero]; exact hx.entry (by omega) j

theorem finEntries_cut (N N' : ℕ) (b : E A) :
    FinEntries (block N 1 * b * block N' 1) := by
  refine ⟨Finset.range (max N N'), fun j hj => ?_, fun j i hi => ?_⟩
  · ext i
    change entry _ i j = 0
    rw [entry_mul_block_one, ite_eq_right (by simp at hj; omega)]
  · change entry _ i j = 0
    rw [entry_mul_block_one, entry_block_one_mul]
    simp only [Finset.mem_range, not_lt] at hi
    split_ifs <;> first | rfl | omega

theorem mem_sub_of_finEntries (F : Type v) [CommRing F] [Algebra F A] {x : E A}
    (hx : FinEntries x) : x ∈ sub A F := by
  obtain ⟨n, m, -, rfl⟩ := exists_block_of_finEntries hx
  refine ⟨isToeplitzTail_of_rowsVanish (rowsVanish_block n m), ⟨n, fun i j hi => ?_⟩⟩
  rw [(rowsVanish_block n m).entry hi j]
  exact Subring.zero_mem _

/-- **The cut step of FRED**: if `b` agrees with `s` from row `N` on, `Q s P' = 0` and
`t Q s = Q'`, then `b` is regular (over a regular `A`). -/
theorem exists_quasiInverse_of_rowsVanish_sub {F : Type v} [CommRing F] [Algebra F A]
    (hA : IsVonNeumannRegular A) {b s t : ↥(sub A F)} {N N' : ℕ}
    (hb : RowsVanish N ((b : E A) - (s : E A)))
    (h1 : (1 - (block N 1 : E A)) * (s : E A) * block N' 1 = 0)
    (h2 : (t : E A) * (1 - (block N 1 : E A)) * (s : E A) = 1 - (block N' 1 : E A)) : ∃ g, b * g * b = b := by
  let P : ↥(sub A F) := ⟨block N 1, mem_sub_of_finEntries F (finEntries_block 1)⟩
  let P' : ↥(sub A F) := ⟨block N' 1, mem_sub_of_finEntries F (finEntries_block 1)⟩
  have hQ : (1 - (block N 1 : E A)) * (b : E A) = (1 - (block N 1 : E A)) * (s : E A) := by
    have := one_sub_block_mul_of_rowsVanish hb
    rw [mul_sub_eq (R := E A)] at this
    exact sub_eq_zero.mp this
  obtain ⟨y, hyfin, hy⟩ := exists_quasiInverse_finEntries hA (finEntries_cut N N' (b : E A))
  refine exists_quasiInverse_of_cut (P := P) (P' := P') (t := t)
    (h := ⟨y, mem_sub_of_finEntries F hyfin⟩) (Subtype.ext (block_one_mul_block_one N))
    (Subtype.ext (block_one_mul_block_one N')) (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)
  · change (1 - (block N 1 : E A)) * (b : E A) * block N' 1 = 0
    rw [hQ]; exact h1
  · change (t : E A) * (1 - (block N 1 : E A)) * (b : E A) = 1 - (block N' 1 : E A)
    rw [mul_assoc, hQ, ← mul_assoc]; exact h2
  · exact hy

end Shifts

/-! ### FRED -/

section Fred

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

theorem isPS_of_order_eq_zero {χ : LaurentSeries F} (h : χ.order = 0) : IsPS χ :=
  fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h]; exact hn)

theorem order_mul_eq {x y : LaurentSeries F} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order :=
  HahnSeries.order_mul_of_ne_zero (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx)
    (HahnSeries.leadingCoeff_ne_zero.mpr hy))

theorem symbol_uShift [Nontrivial A] :
    symbol A F (uShift F) = HahnSeries.single (-1 : ℤ) (1 : F) := by
  have : (uShift F : ↥(sub A F)) = toepS (xInvL F) := Subtype.ext (toepL_xInvL (A := A)).symm
  rw [this, symbol_toepS]
  rfl

theorem symbol_vShift [Nontrivial A] :
    symbol A F (vShift F) = HahnSeries.single (1 : ℤ) (1 : F) := by
  have h := congrArg (symbol A F) (vShift_mul_uShift (A := A) F)
  rw [map_mul, map_one, symbol_uShift] at h
  calc symbol A F (vShift F)
      = symbol A F (vShift F) * HahnSeries.single (-1 : ℤ) (1 : F) *
          HahnSeries.single (1 : ℤ) (1 : F) := by
        rw [mul_assoc, HahnSeries.single_mul_single]; simp
    _ = _ := by rw [h, one_mul]

/-- **FRED**: over a von Neumann regular `A`, every element of `S(A, F)` with nonzero symbol is
von Neumann regular. -/
theorem exists_quasiInverse_of_symbol_ne_zero [Nontrivial A] (hA : IsVonNeumannRegular A)
    (a : ↥(sub A F)) (ha : symbol A F a ≠ 0) : ∃ g, a * g * a = a := by
  set φ := symbol A F a with hφ
  set k := φ.order with hk
  have hs0 : (HahnSeries.single (-k) (1 : F) : LaurentSeries F) ≠ 0 := by simp
  set ν : LaurentSeries F := φ * HahnSeries.single (-k) 1 with hν
  have hν0 : ν ≠ 0 := mul_ne_zero ha hs0
  have hνo : ν.order = 0 := by
    rw [hν, order_mul_eq ha hs0, HahnSeries.order_single one_ne_zero, ← hk, add_neg_cancel]
  have hνinv : ν⁻¹.order = 0 := by
    have := order_mul_eq hν0 (inv_ne_zero hν0)
    rw [mul_inv_cancel₀ hν0, HahnSeries.order_one, hνo, zero_add] at this
    exact this.symm
  set u : ↥(sub A F) := toepS ν⁻¹ with hu
  have huu : IsUnit u := ⟨⟨u, toepS ν,
    by rw [hu, ← toepS_mul_of_isPS (isPS_of_order_eq_zero hνinv), inv_mul_cancel₀ hν0, toepS_one],
    by rw [hu, ← toepS_mul_of_isPS (isPS_of_order_eq_zero hνo), mul_inv_cancel₀ hν0,
      toepS_one]⟩, rfl⟩
  have hsym : symbol A F (u * a) = HahnSeries.single k 1 := by
    rw [map_mul, hu, symbol_toepS, ← hφ]
    have : φ = ν * HahnSeries.single k 1 := by
      rw [hν, mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
        HahnSeries.single_zero_one, mul_one]
    rw [this, ← mul_assoc, inv_mul_cancel₀ hν0, one_mul]
  apply exists_quasiInverse_of_unit_mul huu
  rcases le_or_gt k 0 with hk0 | hk0
  · -- the symbol is `X^{-m}`: compare with `σ^m`
    set m := (-k).toNat with hm
    have hss : symbol A F (uShift (A := A) F ^ m) = HahnSeries.single k 1 := by
      rw [map_pow, symbol_uShift, HahnSeries.single_pow, one_pow,
        show (m • (-1 : ℤ)) = k by simp only [nsmul_eq_mul]; omega]
    have h0 : symbol A F (u * a - uShift (A := A) F ^ m) = 0 := by rw [map_sub, hsym, hss, sub_self]
    obtain ⟨N0, hN0⟩ := (symbol_eq_zero_iff _).1 h0
    have hcoe : ((uShift (A := A) F ^ m : ↥(sub A F)) : E A) = (shiftUp : E A) ^ m := by
      rw [SubmonoidClass.coe_pow]; rfl
    have hcoe' : ((vShift (A := A) F ^ m : ↥(sub A F)) : E A) = (shiftDown : E A) ^ m := by
      rw [SubmonoidClass.coe_pow]; rfl
    refine exists_quasiInverse_of_rowsVanish_sub hA (s := uShift (A := A) F ^ m)
      (t := vShift (A := A) F ^ m) (N := max N0 m) (N' := max N0 m - m)
      (hN0.mono (le_max_left _ _)) ?_ ?_
    · rw [hcoe]; exact cut_shiftUp_low (le_max_right _ _)
    · rw [hcoe, hcoe']; exact cut_shiftUp_inv (le_max_right _ _)
  · -- the symbol is `X^m`: compare with `τ^m`
    set m := k.toNat with hm
    have hss : symbol A F (vShift (A := A) F ^ m) = HahnSeries.single k 1 := by
      rw [map_pow, symbol_vShift, HahnSeries.single_pow, one_pow,
        show (m • (1 : ℤ)) = k by simp only [nsmul_eq_mul]; omega]
    have h0 : symbol A F (u * a - vShift (A := A) F ^ m) = 0 := by rw [map_sub, hsym, hss, sub_self]
    obtain ⟨N0, hN0⟩ := (symbol_eq_zero_iff _).1 h0
    have hcoe : ((uShift (A := A) F ^ m : ↥(sub A F)) : E A) = (shiftUp : E A) ^ m := by
      rw [SubmonoidClass.coe_pow]; rfl
    have hcoe' : ((vShift (A := A) F ^ m : ↥(sub A F)) : E A) = (shiftDown : E A) ^ m := by
      rw [SubmonoidClass.coe_pow]; rfl
    refine exists_quasiInverse_of_rowsVanish_sub hA (s := vShift (A := A) F ^ m)
      (t := uShift (A := A) F ^ m) (N := max N0 1) (N' := max N0 1 + m)
      (hN0.mono (le_max_left _ _)) ?_ ?_
    · rw [hcoe']; exact cut_shiftDown_low (le_max_right _ _)
    · rw [hcoe, hcoe']; exact cut_shiftDown_inv (le_max_right _ _)

end Fred

end R_83

/-- **FRED for `RING_000083`**: an element of `S(C, F)` whose symbol is nonzero is von Neumann
regular. -/
theorem R_83.exists_quasiInverse (prm : R_83.Param.{u}) (a : R_83 prm)
    (ha : SterS.symbol (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm) a ≠ 0) :
    ∃ g, a * g * a = a :=
  R_83.exists_quasiInverse_of_symbol_ne_zero R_83.isVonNeumannRegular_C a ha

end DartLean
