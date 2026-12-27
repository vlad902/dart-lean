module

public import DartLean.Slop.Rings.R_83.FreeRank
public import DartLean.Slop.Rings.R_83.Corner
public import DartLean.Slop.EventuallyToeplitz.SterSZeroDivisors

@[expose] public section

namespace DartLean

universe u

/-! # Row-0 matrices in `RING_000083 = S(C, F)`, and some explicit elements of `C`

Shared infrastructure for the refutations `¬ Rickart (right)`, `¬ π-regular` and
`¬ P-injective (left/right)` of `R_83`.

* **Row-0 matrices** (`DartLean.SterS.rowMat'`, from `TopRow.lean`): `(f · row0 g)ᵢⱼ = fᵢ₀ gⱼ`, and row `0`
  of `row0 g · f` is `j ↦ ∑ᵢ gᵢ fᵢⱼ`.  If `π gᵢ = 0` for `i ≠ k`, then left multiplication by
  `π` isolates the `k`-th term (`mul_entry_topRow'_mul`).
* **Elements of `C`** (`ofT`): an element `x ∈ T` that lives on the coordinates `≥ 1` of `V`
  (`x v 0 = 0`, `x (single 0 c) = 0`) is fixed by `f₁ = eₙ + 1 − e` on both sides, so it is an
  element of the corner `C = f₁Tf₁`.  The explicit ones used: coordinate projections `πC m`
  (onto coordinate `m + 1`), rank-one maps `αC m` (coordinate `1` to coordinate `m + 1`), `tC`
  (coordinate `2` to coordinate `1`), the shift `shC` along the second index of
  `m + 1 = Nat.pair i j + 1`, and the non-`F'`-linear finite-rank maps `mC σ m`.
-/

namespace R_83

open SterS

section Generic

variable {A : Type u} [Ring A]

theorem topRow'_apply_e (g : ℕ → A) (j : ℕ) :
    DartLean.SterS.rowMat' g (e j) = Finsupp.single 0 (g j) :=
  ofCols_e _ j

/-- `(f · row0 g)ᵢⱼ = fᵢ₀ gⱼ`. -/
theorem entry_mul_topRow' (f : E A) (g : ℕ → A) (i j : ℕ) :
    entry (f * DartLean.SterS.rowMat' g) i j = entry f i 0 * g j := by
  rw [entry_def, mul_apply_eq_comp, topRow'_apply_e, apply_single]

theorem entry_topRow'_mul_zero (g : ℕ → A) (f : E A) (j : ℕ) :
    entry (DartLean.SterS.rowMat' g * f) 0 j = ∑ k ∈ (f (e j)).support, g k * entry f k j := by
  rw [entry_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DartLean.SterS.entry_rowMat', ite_eq_left rfl]

theorem entry_topRow'_mul_ne (g : ℕ → A) (f : E A) {i : ℕ} (hi : i ≠ 0) (j : ℕ) :
    entry (DartLean.SterS.rowMat' g * f) i j = 0 := by
  rw [entry_mul]
  exact Finset.sum_eq_zero fun k _ => by rw [DartLean.SterS.entry_rowMat', ite_eq_right hi, zero_mul]

/-- Left multiplication by `π` with `π gᵢ = 0` for `i ≠ k` isolates the `k`-th term of row `0`
of `row0 g · f`. -/
theorem mul_entry_topRow'_mul (π : A) (g : ℕ → A) (k : ℕ) (hπ : ∀ i, i ≠ k → π * g i = 0)
    (f : E A) (j : ℕ) :
    π * entry (DartLean.SterS.rowMat' g * f) 0 j = π * g k * entry f k j := by
  classical
  rw [entry_topRow'_mul_zero, Finset.mul_sum]
  by_cases hk : k ∈ (f (e j)).support
  · rw [Finset.sum_eq_single_of_mem k hk fun i _ hi => by rw [← mul_assoc, hπ i hi, zero_mul],
      mul_assoc]
  · have h0 : entry f k j = 0 := Finsupp.notMem_support_iff.1 hk
    rw [h0, mul_zero]
    exact Finset.sum_eq_zero fun i hi => by
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [← mul_assoc, hπ i hik, zero_mul]

theorem topRow'_mul_topRow' (g h : ℕ → A) :
    DartLean.SterS.rowMat' g * DartLean.SterS.rowMat' h = DartLean.SterS.rowMat' (fun j => g 0 * h j) :=
  ext_entry fun i j => by
    rw [entry_mul_topRow', DartLean.SterS.entry_rowMat', DartLean.SterS.entry_rowMat']
    split_ifs <;> simp

theorem topRow'_pow (g : ℕ → A) (n : ℕ) :
    DartLean.SterS.rowMat' g ^ (n + 1) = DartLean.SterS.rowMat' (fun j => g 0 ^ n * g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, topRow'_mul_topRow']
      congr 1
      funext j
      rw [pow_succ, mul_assoc]

/-- `(f · a E_{ij})_{pq} = f_{pi} a` if `q = j`, else `0`. -/
theorem entry_mul_muAt (f : E A) (a : A) (i j p q : ℕ) :
    entry (f * muAt a i j) p q = if q = j then entry f p i * a else 0 := by
  rw [entry_def, mul_apply_eq_comp, muAt_apply, e, Finsupp.single_apply]
  by_cases hq : q = j
  · subst hq
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, apply_single]
  · rw [ite_eq_right hq, ite_eq_right (Ne.symm hq), mul_zero, Finsupp.single_zero, map_zero,
      zero_apply]

theorem muAt_mem_sub (F : Type*) [Field F] [Algebra F A] (a : A) (i j : ℕ) :
    muAt a i j ∈ sub A F := by
  have hrow : ∀ p q, i + 1 ≤ p → entry (muAt a i j) p q = 0 := fun p q hp => by
    rw [entry_muAt, ite_eq_right (by omega)]
  refine ⟨isToeplitzTail_of_rowsVanish (rowsVanish_of_entry hrow), ⟨i + 1, fun p q hp => ?_⟩⟩
  rw [hrow p q hp]
  exact Subring.zero_mem _

end Generic

section CElements

open R_83

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

omit [FiniteDimensional F F'] in
theorem eS_apply_of {w : V F'} (hw : w 0 = 0) : eS F F' w = 0 := by
  rw [eS_apply, hw, Finsupp.single_zero]

theorem eLast_apply_of {w : V F'} (hw : w 0 = 0) : eLast F F' w = 0 := by
  have : eLast F F' w = eLast F F' (eS F F' w) := by
    rw [← mul_apply_eq_comp, eLast_mul_eS]
  rw [this, eS_apply_of hw, map_zero]

omit [FiniteDimensional F F'] in
/-- A map whose values on single vectors vanish at coordinate `0` vanishes there everywhere. -/
theorem apply_zero_of_single (x : S F F') (h : ∀ m (c : F'), x (Finsupp.single m c) 0 = 0)
    (v : V F') : x v 0 = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero]; rfl
  | add v w hv hw => rw [map_add, add_apply, hv, hw, add_zero]
  | single m c => exact h m c

variable (F) in
/-- An element of `T` living on the coordinates `≥ 1` of `V`, as an element of `C = f₁Tf₁`. -/
noncomputable def ofT (x : S F F') (hT : x ∈ T F F') (h0 : ∀ v, x v 0 = 0)
    (h1 : ∀ c : F', x (Finsupp.single 0 c) = 0) : C F F' :=
  ⟨⟨x, hT⟩, (Subsemigroup.mem_corner_iff f1_idem).mpr
    ⟨Subtype.ext (by
      change DartLean.Ster2014.CornerRingClean.fS * x = x
      refine LinearMap.ext fun v => ?_
      rw [DartLean.Ster2014.CornerRingClean.fS_eq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply,
        one_apply_eq_self, eS_apply_of (h0 v), eLast_apply_of (h0 v), zero_add, sub_zero]),
     Subtype.ext (by
      change x * DartLean.Ster2014.CornerRingClean.fS = x
      refine LinearMap.ext fun v => ?_
      have hS : x (eS F F' v) = 0 := by rw [eS_apply]; exact h1 _
      have hL : x (eLast F F' v) = 0 := by
        rw [← eS_mul_eLast, mul_apply_eq_comp, eS_apply]; exact h1 _
      rw [DartLean.Ster2014.CornerRingClean.fS_eq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply,
        one_apply_eq_self, map_sub, map_add, hS, hL, zero_add, sub_zero])⟩⟩

@[simp] theorem cEnd_ofT (x : S F F') (hT : x ∈ T F F') (h0 : ∀ v, x v 0 = 0)
    (h1 : ∀ c : F', x (Finsupp.single 0 c) = 0) : cEnd (ofT F x hT h0 h1) = x := rfl

/-- An `F'`-linear element of `S'` living on the coordinates `≥ 1`, as an element of `C`. -/
noncomputable def ofS' (F : Type u) [Field F] [Algebra F F'] [FiniteDimensional F F']
    (g : S' F') (h0 : ∀ v, g v 0 = 0) (h1 : ∀ c : F', g (Finsupp.single 0 c) = 0) : C F F' :=
  ofT F (incl g) (incl_mem_T g) h0 h1

@[simp] theorem cEnd_ofS' (g : S' F') (h0 : ∀ v, g v 0 = 0)
    (h1 : ∀ c : F', g (Finsupp.single 0 c) = 0) : cEnd (ofS' F g h0 h1) = incl g := rfl

theorem cEnd_mul_apply (a b : C F F') (v : V F') : cEnd (a * b) v = cEnd a (cEnd b v) := rfl

/-- `cEnd (a ^ m * c) = (cEnd a) ^ m * cEnd c` (`cEnd 1 = f₁`, so the bare power is off). -/
theorem cEnd_pow_mul (a c : C F F') (m : ℕ) : cEnd (a ^ m * c) = cEnd a ^ m * cEnd c := by
  induction m generalizing c with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ m ih => rw [pow_succ, mul_assoc, ih, cEnd_mul, pow_succ, mul_assoc]

/-! ### Coordinate projections -/

variable (F' : Type u) [Field F'] in
/-- The projection of `V` onto coordinate `m + 1`. -/
noncomputable def proj' (m : ℕ) : S' F' :=
  (Finsupp.lsingle (m + 1)).comp (FunLike.evalLinearMap F' (V F') (m + 1))

theorem proj'_apply (m : ℕ) (v : V F') : proj' F' m v = Finsupp.single (m + 1) (v (m + 1)) := rfl

variable (F F') in
/-- `πC m`: the projection onto coordinate `m + 1`, an element of `C`. -/
noncomputable def πC (m : ℕ) : C F F' :=
  ofS' F (proj' F' m) (fun v => by rw [proj'_apply, Finsupp.single_eq_of_ne (by omega)])
    (fun c => by rw [proj'_apply, Finsupp.single_eq_of_ne (by omega), Finsupp.single_zero])

theorem cEnd_πC_apply (m : ℕ) (v : V F') :
    cEnd (πC F F' m) v = Finsupp.single (m + 1) (v (m + 1)) := rfl

theorem πC_mul_πC (m m' : ℕ) : πC F F' m * πC F F' m' = if m = m' then πC F F' m else 0 := by
  refine DartLean.R_83.cEnd_injective (LinearMap.ext fun v => ?_)
  rw [cEnd_mul_apply, cEnd_πC_apply, cEnd_πC_apply, Finsupp.single_apply]
  by_cases h : m = m'
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, cEnd_πC_apply]
  · rw [ite_eq_right (show ¬ (m + 1 = m' + 1) by omega), ite_eq_right h, Finsupp.single_zero,
      map_zero]; rfl

theorem πC_idem (m : ℕ) : πC F F' m * πC F F' m = πC F F' m := by
  rw [πC_mul_πC, ite_eq_left rfl]

theorem πC_orth {m m' : ℕ} (h : m ≠ m') : πC F F' m * πC F F' m' = 0 := by
  rw [πC_mul_πC, ite_eq_right h]

theorem πC_ne_zero (m : ℕ) : πC F F' m ≠ 0 := by
  intro h
  have := congrArg (fun c => cEnd c (Finsupp.single (m + 1) (1 : F'))) h
  simp only [cEnd_πC_apply, Finsupp.single_eq_same, map_zero, LinearMap.zero_apply] at this
  exact one_ne_zero (Finsupp.single_eq_zero.mp this)

/-! ### Rank-one maps `coordinate 1 → coordinate m + 1` -/

variable (F' : Type u) [Field F'] in
noncomputable def alpha' (m : ℕ) : S' F' :=
  (Finsupp.lsingle (m + 1)).comp (FunLike.evalLinearMap F' (V F') 1)

theorem alpha'_apply (m : ℕ) (v : V F') : alpha' F' m v = Finsupp.single (m + 1) (v 1) := rfl

variable (F F') in
/-- `αC m : v ↦ v₁ e_{m+1}`, an element of `C`. -/
noncomputable def αC (m : ℕ) : C F F' :=
  ofS' F (alpha' F' m) (fun v => by rw [alpha'_apply, Finsupp.single_eq_of_ne (by omega)])
    (fun c => by rw [alpha'_apply, Finsupp.single_eq_of_ne (by omega), Finsupp.single_zero])

theorem cEnd_αC_apply (m : ℕ) (v : V F') :
    cEnd (αC F F' m) v = Finsupp.single (m + 1) (v 1) := rfl

theorem πC_mul_αC (m m' : ℕ) : πC F F' m * αC F F' m' = if m' = m then αC F F' m else 0 := by
  refine DartLean.R_83.cEnd_injective (LinearMap.ext fun v => ?_)
  rw [cEnd_mul_apply, cEnd_αC_apply, cEnd_πC_apply, Finsupp.single_apply]
  by_cases h : m' = m
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, cEnd_αC_apply]
  · rw [ite_eq_right (show ¬ (m + 1 = m' + 1) by omega), ite_eq_right h, Finsupp.single_zero,
      map_zero]; rfl

variable (F' : Type u) [Field F'] in
noncomputable def t' : S' F' := (Finsupp.lsingle 1).comp (FunLike.evalLinearMap F' (V F') 2)

variable (F F') in
/-- `tC : v ↦ v₂ e₁`, an element of `C`. -/
noncomputable def tC : C F F' :=
  ofS' F (t' F') (fun v => Finsupp.single_eq_of_ne (by omega))
    (fun c => by
      change Finsupp.single 1 ((Finsupp.single 0 c) 2) = 0
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_zero])

theorem cEnd_algebraMap_apply (lam : F) {w : V F'} (hw : w 0 = 0) :
    cEnd (algebraMap F (C F F') lam) w = lam • w := by
  change ((algebraMap F (S F F') lam * DartLean.Ster2014.CornerRingClean.fS : S F F')) w = lam • w
  rw [mul_apply_eq_comp, DartLean.Ster2014.CornerRingClean.fS_eq, LinearMap.sub_apply, LinearMap.add_apply,
    one_apply_eq_self, eS_apply_of hw, eLast_apply_of hw, zero_add, sub_zero]
  rfl

/-- `αC m · tC` is not `αC m` times a scalar. -/
theorem αC_mul_tC_ne (m : ℕ) (lam : F) :
    αC F F' m * tC F F' ≠ αC F F' m * algebraMap F (C F F') lam := by
  intro h
  have := congrArg (fun c => cEnd c (Finsupp.single 2 (1 : F'))) h
  simp only [cEnd_mul_apply] at this
  have hw : (Finsupp.single 2 (1 : F') : V F') 0 = 0 := Finsupp.single_eq_of_ne (by omega)
  rw [cEnd_algebraMap_apply lam hw, cEnd_αC_apply, cEnd_αC_apply] at this
  change Finsupp.single (m + 1) ((Finsupp.single 1 ((Finsupp.single 2 (1 : F')) 2)) 1)
    = Finsupp.single (m + 1) ((lam • Finsupp.single 2 (1 : F')) 1) at this
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, smul_apply,
    Finsupp.single_eq_of_ne (by omega), smul_zero, Finsupp.single_zero] at this
  exact one_ne_zero (Finsupp.single_eq_zero.mp this)

/-! ### The shift along the second `Nat.pair` index -/

/-- The index shift `pair i j + 1 ↦ pair i (j + 1) + 1`. -/
def shIdx (s : ℕ) : ℕ := Nat.pair (Nat.unpair s).1 ((Nat.unpair s).2 + 1) + 1

variable (F' : Type u) [Field F'] in
/-- The `F'`-linear shift `e_{pair i j + 1} ↦ e_{pair i (j+1) + 1}`, killing `e₀`. -/
noncomputable def sh' : S' F' :=
  Finsupp.linearCombination F' fun t : ℕ =>
    Nat.casesOn (motive := fun _ => V F') t 0 fun s => Finsupp.single (shIdx s) 1

theorem sh'_single_zero (c : F') : sh' F' (Finsupp.single 0 c) = 0 := by
  rw [sh', Finsupp.linearCombination_single]
  exact smul_zero c

theorem sh'_single_pair (i j : ℕ) (c : F') :
    sh' F' (Finsupp.single (Nat.pair i j + 1) c) = Finsupp.single (Nat.pair i (j + 1) + 1) c := by
  rw [sh', Finsupp.linearCombination_single]
  change c • Finsupp.single (shIdx (Nat.pair i j)) (1 : F') = _
  rw [shIdx, Nat.unpair_pair, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem sh'_single_apply_zero (t : ℕ) (c : F') : sh' F' (Finsupp.single t c) 0 = 0 := by
  rcases t with _ | s
  · rw [sh'_single_zero, zero_apply]
  · obtain ⟨i, j, rfl⟩ : ∃ i j, s = Nat.pair i j := ⟨_, _, (Nat.pair_unpair s).symm⟩
    rw [sh'_single_pair, Finsupp.single_eq_of_ne (by omega)]

variable (F F') in
/-- `shC`: the shift, an element of `C`. -/
noncomputable def shC : C F F' :=
  ofS' F (sh' F') (apply_zero_of_single (incl (sh' F')) fun t c => sh'_single_apply_zero t c)
    sh'_single_zero

theorem cEnd_shC_pow_single (m i j : ℕ) (c : F') :
    ((cEnd (shC F F')) ^ m) (Finsupp.single (Nat.pair i j + 1) c)
      = Finsupp.single (Nat.pair i (j + m) + 1) c := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      exact sh'_single_pair i (j + m) c

theorem cEnd_shC_pow_single_zero (m : ℕ) (c : F') :
    ((cEnd (shC F F')) ^ (m + 1)) (Finsupp.single 0 c) = 0 := by
  rw [pow_succ, mul_apply_eq_comp]
  change ((cEnd (shC F F')) ^ m) (sh' F' (Finsupp.single 0 c)) = 0
  rw [sh'_single_zero, map_zero]

/-- The three facts behind `¬ π-regular`: with `π = πC (pair k m)` and `yₖ = πC (pair k 0)`,
`π shᵐ sh = 0`, `π shᵐ y_{k'} = 0` for `k' ≠ k`, and `π shᵐ yₖ ≠ 0`. -/
theorem πC_mul_shC_pow_mul_shC (k m : ℕ) :
    πC F F' (Nat.pair k m) * (shC F F' ^ m * shC F F') = 0 := by
  refine DartLean.R_83.cEnd_injective (Finsupp.lhom_ext fun t c => ?_)
  rw [cEnd_mul, cEnd_pow_mul, map_zero, LinearMap.zero_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  rcases t with _ | s
  · change cEnd (πC F F' (Nat.pair k m)) ((cEnd (shC F F') ^ m) (sh' F' (Finsupp.single 0 c)))
      = 0
    rw [sh'_single_zero, map_zero, map_zero]
  · obtain ⟨i, j, rfl⟩ : ∃ i j, s = Nat.pair i j := ⟨_, _, (Nat.pair_unpair s).symm⟩
    change cEnd (πC F F' (Nat.pair k m))
      ((cEnd (shC F F') ^ m) (sh' F' (Finsupp.single (Nat.pair i j + 1) c))) = 0
    rw [sh'_single_pair, cEnd_shC_pow_single, cEnd_πC_apply, Finsupp.single_apply, ite_eq_right,
      Finsupp.single_zero]
    intro h
    have := (Nat.pair_eq_pair.mp (Nat.succ_injective h)).2
    omega

theorem cEnd_πC_mul_shC_pow_mul_πC_apply (k m k' : ℕ) (v : V F') :
    cEnd (πC F F' (Nat.pair k m) * (shC F F' ^ m * πC F F' (Nat.pair k' 0))) v
      = if k' = k then Finsupp.single (Nat.pair k m + 1) (v (Nat.pair k 0 + 1)) else 0 := by
  rw [cEnd_mul, cEnd_pow_mul, mul_apply_eq_comp, mul_apply_eq_comp, cEnd_πC_apply,
    cEnd_πC_apply, cEnd_shC_pow_single, zero_add, Finsupp.single_apply]
  by_cases h : k' = k
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right, ite_eq_right h, Finsupp.single_zero]
    intro h'
    exact h (Nat.pair_eq_pair.mp (Nat.succ_injective h')).1.symm

theorem πC_mul_shC_pow_mul_πC_of_ne {k m k' : ℕ} (h : k' ≠ k) :
    πC F F' (Nat.pair k m) * (shC F F' ^ m * πC F F' (Nat.pair k' 0)) = 0 :=
  DartLean.R_83.cEnd_injective (LinearMap.ext fun v => by
    rw [cEnd_πC_mul_shC_pow_mul_πC_apply, ite_eq_right h, map_zero, LinearMap.zero_apply])

theorem πC_mul_shC_pow_mul_πC_ne_zero (k m : ℕ) :
    πC F F' (Nat.pair k m) * (shC F F' ^ m * πC F F' (Nat.pair k 0)) ≠ 0 := by
  intro h
  have : cEnd (πC F F' (Nat.pair k m) * (shC F F' ^ m * πC F F' (Nat.pair k 0)))
      (Finsupp.single (Nat.pair k 0 + 1) (1 : F')) = 0 := by rw [h]; rfl
  rw [cEnd_πC_mul_shC_pow_mul_πC_apply, ite_eq_left rfl, Finsupp.single_eq_same] at this
  exact one_ne_zero (Finsupp.single_eq_zero.mp this)

/-! ### A non-`F'`-linear finite-rank map on each coordinate -/

variable (F) in
/-- `mσ σ m : v ↦ σ(v_{m+1}) e_{m+1}` for an `F`-linear `σ : F' → F'`. -/
noncomputable def mσ (σ : F' →ₗ[F] F') (m : ℕ) : S F F' :=
  (Finsupp.lsingle (m + 1)).comp (σ.comp (FunLike.evalLinearMap F (V F') (m + 1)))

omit [FiniteDimensional F F'] in
theorem mσ_apply (σ : F' →ₗ[F] F') (m : ℕ) (v : V F') :
    mσ F σ m v = Finsupp.single (m + 1) (σ (v (m + 1))) := rfl

theorem isFinRank_mσ (σ : F' →ₗ[F] F') (m : ℕ) : IsFinRank (mσ F σ m) := by
  have hle : LinearMap.range (mσ F σ m)
      ≤ LinearMap.range (Finsupp.lsingle (R := F) (M := F') (m + 1)) :=
    LinearMap.range_comp_le_range _ _
  exact Submodule.finiteDimensional_of_le hle

variable (F) in
/-- `mC σ m`, as an element of `C`. -/
noncomputable def mC (σ : F' →ₗ[F] F') (m : ℕ) : C F F' :=
  ofT F (mσ F σ m) (mem_T_of_isFinRank (isFinRank_mσ σ m))
    (fun v => by rw [mσ_apply, Finsupp.single_eq_of_ne (by omega)])
    (fun c => by rw [mσ_apply, Finsupp.single_eq_of_ne (by omega), map_zero, Finsupp.single_zero])

omit [FiniteDimensional F F'] in
theorem isFinRank_sub {x y : S F F'} (hx : IsFinRank x) (hy : IsFinRank y) :
    IsFinRank (x - y) := by
  exact (_root_.sub_eq_add_neg x y) ▸ hx.add hy.neg

omit [FiniteDimensional F F'] in
/-- The commutator of an element of `T` with the scalar `θ ∈ F'` has finite rank. -/
theorem isFinRank_commutator {x : S F F'} (hx : x ∈ T F F') (θ : F') :
    IsFinRank (x * incl (algebraMap F' (S' F') θ) - incl (algebraMap F' (S' F') θ) * x) := by
  obtain ⟨g, i, hi, rfl⟩ := mem_T.1 hx
  have hc : incl g * incl (F := F) (algebraMap F' (S' F') θ)
      = incl (algebraMap F' (S' F') θ) * incl g := by
    rw [← incl_mul, ← incl_mul, Algebra.commutes]
  have : (incl g + i) * incl (algebraMap F' (S' F') θ) - incl (algebraMap F' (S' F') θ) * (incl g + i)
      = i * incl (algebraMap F' (S' F') θ) - incl (algebraMap F' (S' F') θ) * i := by
    rw [add_mul, mul_add, hc]; abel
  rw [this]
  exact isFinRank_sub (hi.mul_right _) (hi.mul_left _)

end CElements

end R_83

end DartLean
