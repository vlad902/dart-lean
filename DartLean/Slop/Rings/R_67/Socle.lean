module

public import DartLean.Slop.Rings.R_67.Layers
public import DartLean.Slop.Socle.SocleLayersLoewy
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.RingTheorems.T_143
public import DartLean.Slop.RingTheorems.T_100058
import DartLean.Slop.Rings.R_67.P_70

@[expose] public section

/-! # Socle and Loewy length of `RING_000067`

`R = κ(F) + T ⊆ M_ω(B)`, `B = R_70F = S(F, F)`, with the layers `0 < M_fin(I_B) < T < R` of
`Layers.lean` (`I_B = ker ψ`, `ψ : B ↠ F((X))` the symbol).

* **Socle** (both sides): `Soc R = M_fin(I_B)`, the finite matrices all of whose entries have
  symbol `0`.  `⊇` is layer `1`; for `⊆`, an element `x` outside `M_fin(I_B)` admits an infinite
  separated family `u_j x t_m` (`LoewyLayers.notMem_socle_of_orthogonal`): if `x = κ(λ) + N` with
  `λ ≠ 0`, use the diagonal units `E_{kk}` far beyond the support of `N`; if some entry `x_{pq}` has
  nonzero symbol, invert it modulo `I_B` (`c x_{pq} = 1 + f`, `f` with rows vanishing past `n`)
  and use `(ε_{n+j} c) E_{0p}` and `ε_{n+m} E_{q0}`, `ε_k` the matrix units of `B`.
* **Loewy length `3`** (both sides): the layers give `≤ 3`; if `R / Soc R` were semisimple, the
  proper ideal `T ⊇ Soc R` would have a complement `x ∉ T` with `T x ⊆ Soc R`, but
  `E_{kk} x = κ(λ)_{kk} E_{kk}` for `k` past the support of `x - κ(λ)`, whose entry has symbol
  `λ ≠ 0`.
-/

universe u

namespace DartLean

namespace R_67.L

open SterS R_67 MulOpposite

variable {prm : R_67.Param.{u}}

/-! ### Closure of the layers under multiplication -/

theorem symbol_entry_mul_left_eq_zero {x : R_67 prm}
    (hx : ∀ i j, symbol (F_67 prm) (F_67 prm) (entry x.val i j) = 0) (a : R_67 prm) (i j : ℕ) :
    symbol (F_67 prm) (F_67 prm) (entry (a.val * x.val) i j) = 0 := by
  rw [entry_mul, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_mul, hx, mul_zero]

theorem symbol_entry_mul_right_eq_zero {x : R_67 prm}
    (hx : ∀ i j, symbol (F_67 prm) (F_67 prm) (entry x.val i j) = 0) (a : R_67 prm) (i j : ℕ) :
    symbol (F_67 prm) (F_67 prm) (entry (x.val * a.val) i j) = 0 := by
  rw [entry_mul, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_mul, hx, zero_mul]

theorem lay_mul_right : ∀ k ≤ 3, ∀ x, Lay prm k x → ∀ a, Lay prm k (x * a) := by
  intro k _ x hx a
  match k with
  | 0 =>
    change x * a = 0
    rw [show x = 0 from hx, zero_mul]
  | 1 => exact ⟨finEntries_mul_right a hx.1, symbol_entry_mul_right_eq_zero hx.2 a⟩
  | 2 => exact finEntries_mul_right a hx
  | _ + 3 => trivial

theorem lay_mul_left : ∀ k ≤ 3, ∀ x, Lay prm k x → ∀ a, Lay prm k (a * x) := by
  intro k _ x hx a
  match k with
  | 0 =>
    change a * x = 0
    rw [show x = 0 from hx, mul_zero]
  | 1 => exact ⟨finEntries_mul_left a hx.1, symbol_entry_mul_left_eq_zero hx.2 a⟩
  | 2 => exact finEntries_mul_left a hx
  | _ + 3 => trivial

theorem layOp_mul_right : ∀ k ≤ 3, ∀ x, LayOp prm k x → ∀ a, LayOp prm k (x * a) :=
  fun k hk x hx a => lay_mul_left k hk x.unop hx a.unop

/-! ### Single-entry matrices and the matrix units of `B` -/

/-- The `(k, k)` matrix unit of `B = S(F, F)`. -/
noncomputable def diagEps (k : ℕ) : R_70F prm :=
  ⟨elemAt k k, elemAt_mem_sub (F_67 prm) k k⟩

theorem diagEps_mul_eps (j m : ℕ) : (diagEps j : R_70F prm) * diagEps m = if j = m then diagEps j else 0 := by
  refine Subtype.ext ?_
  change (elemAt j j : E (F_67 prm)) * elemAt m m = _
  rw [elemAt_mul]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem diagEps_ne_zero (k : ℕ) : (diagEps k : R_70F prm) ≠ 0 := fun h =>
  elemAt_ne_zero (A := F_67 prm) k k (congrArg Subtype.val h)

theorem diagEps_mul_eq_zero {f : R_70F prm} {n k : ℕ} (hf : SterS.RowsVanish n (f : E (F_67 prm)))
    (hk : n ≤ k) : (diagEps k : R_70F prm) * f = 0 := by
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  change (elemAt k k : E (F_67 prm)) ((f : E (F_67 prm)) v) = 0
  rw [elemAt_apply, hf v k hk, Finsupp.single_zero]

/-! ### The left socle -/

/-- Elements outside layer `1` are not in the left socle. -/
theorem lay1_of_mem_socle {x : R_67 prm} (hx : x ∈ Ring.socle (R_67 prm)) : Lay prm 1 x := by
  by_cases hfin : FinEntries x.val
  · refine ⟨hfin, fun p q => ?_⟩
    by_contra hb
    obtain ⟨c, hc⟩ := exists_left_inv _ hb
    obtain ⟨n, hn⟩ := (SterS.symbol_eq_zero_iff _).mp hc
    have key : ∀ j m, n ≤ j → (diagEps j : R_70F prm) * c * entry x.val p q * diagEps m =
        if j = m then diagEps j else 0 := by
      intro j m hj
      have e1 : c * entry x.val p q = 1 + (c * entry x.val p q - 1) := by abel
      rw [mul_assoc (diagEps j), e1, mul_add, mul_one, diagEps_mul_eq_zero hn hj, add_zero, diagEps_mul_eps]
    refine LoewyLayers.notMem_socle_of_orthogonal (fun j => mk (diagEps (n + j) * c) 0 p)
      (fun m => mk (diagEps (n + m)) q 0) (fun j m hjm => ?_) (fun m => ?_) hx
    · rw [mk_mul_mul_mk, key _ _ (Nat.le_add_right n j), ite_eq_right (by omega), mk_zero]
    · rw [mk_mul_mul_mk, key _ _ (Nat.le_add_right n m), ite_eq_left rfl]
      exact mk_ne_zero (diagEps_ne_zero _) 0 0
  · exfalso
    obtain ⟨lam, hlam, N, ⟨S, h1, h2⟩, hxN⟩ := exists_lam_of_not_fin hfin
    set n := S.sup id + 1
    have hS : ∀ a, n ≤ a → a ∉ S := fun a ha haS => by
      have := Finset.le_sup (f := id) haS
      simp only [id] at this
      omega
    have hent : ∀ a b, n ≤ a → n ≤ b → entry x.val a b = if b = a then R_67.cF prm lam else 0 := by
      intro a b ha hb
      rw [hxN, entry_add, R_67.kappa_eq, entry_diag,
        FinEntries.entry_eq_zero h1 h2 (fun h => hS a ha h.1), add_zero]
    have hcF : R_67.cF prm lam ≠ 0 := (map_ne_zero (R_67.cF prm)).mpr hlam
    refine LoewyLayers.notMem_socle_of_orthogonal (fun j => mk 1 (n + j) (n + j))
      (fun m => mk 1 (n + m) (n + m)) (fun j m hjm => ?_) (fun m => ?_) hx
    · rw [mk_mul_mul_mk, hent _ _ (Nat.le_add_right n j) (Nat.le_add_right n m),
        ite_eq_right (by omega), mul_zero, zero_mul, mk_zero]
    · rw [mk_mul_mul_mk, hent _ _ (Nat.le_add_right n m) (Nat.le_add_right n m), ite_eq_left rfl,
        one_mul, mul_one]
      exact mk_ne_zero hcF _ _

theorem mem_socle_of_lay1 {x : R_67 prm} (hx : Lay prm 1 x) : x ∈ Ring.socle (R_67 prm) := by
  have h := LoewyLayers.mem_loewySeries_of_layers (n := 3) (P := Lay prm) (G := Gen prm)
    (fun _ h => h) lay_mul_right hspan_left hmin_left 1 (by norm_num) x hx
  rwa [Nat.cast_one, loewySeries_one] at h

theorem mem_socle_iff (x : R_67 prm) : x ∈ Ring.socle (R_67 prm) ↔ Lay prm 1 x :=
  ⟨lay1_of_mem_socle, mem_socle_of_lay1⟩

theorem isSemiprime (prm : R_67.Param.{u}) : P_11 (R_67 prm) :=
  T_143 (T_100058 (P_14_R_67 prm))

theorem op_mem_socle_op_iff (x : R_67 prm) : op x ∈ Ring.socle (R_67 prm)ᵐᵒᵖ ↔ Lay prm 1 x :=
  ⟨fun hx => (mem_socle_iff x).mp (SimpleInjectiveRules.mem_socle_of_op_mem (isSemiprime prm) hx),
    fun hx => SimpleInjectiveRules.op_mem_socle_op (isSemiprime prm) ((mem_socle_iff x).mpr hx)⟩

/-! ### Loewy length `3` -/

/-- The diagonal entry of `E_{kk} x` (or `x E_{kk}`) far out is `κ(λ)`'s, of symbol `λ`. -/
theorem exists_far_entry {x : R_67 prm} (hfin : ¬ FinEntries x.val) :
    ∃ n, ∀ k, n ≤ k → symbol (F_67 prm) (F_67 prm) (entry x.val k k) ≠ 0 := by
  obtain ⟨lam, hlam, N, ⟨S, h1, h2⟩, hxN⟩ := exists_lam_of_not_fin hfin
  refine ⟨S.sup id + 1, fun k hk => ?_⟩
  have hkS : k ∉ S := fun hkS => by
    have := Finset.le_sup (f := id) hkS
    simp only [id] at this
    omega
  rw [hxN, entry_add, R_67.kappa_eq, entry_diag, ite_eq_left rfl,
    FinEntries.entry_eq_zero h1 h2 (fun h => hkS h.1), add_zero]
  exact (map_ne_zero ((symbol (F_67 prm) (F_67 prm)).comp (R_67.cF prm))).mpr hlam

theorem symbol_entry_mk_one_mul (x : R_67 prm) (k : ℕ) :
    entry (mk 1 k k * x).val k k = entry x.val k k := by
  change entry (muAt 1 k k * x.val) k k = _
  rw [entry_muAt_mul, ite_eq_left rfl, one_mul]

theorem symbol_entry_mul_mk_one (x : R_67 prm) (k : ℕ) :
    entry (x * mk 1 k k).val k k = entry x.val k k := by
  change entry (x.val * muAt 1 k k) k k = _
  rw [entry_mul_muAt, ite_eq_left rfl, mul_one]

/-- `T` (finitely many nonzero entries), as a left ideal. -/
noncomputable def idealT (prm : R_67.Param.{u}) : Ideal (R_67 prm) where
  carrier := {x | FinEntries x.val}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := finEntries_zero
  smul_mem' a _ hx := finEntries_mul_left a hx

theorem loewyLengthLeft_le_three : loewyLengthLeft (R_67 prm) ≤ (3 : ℕ) :=
  LoewyLayers.loewyLengthLeft_le_of_layers (n := 3) (P := Lay prm) (G := Gen prm)
    (fun _ h => h) trivial lay_mul_right hspan_left hmin_left

theorem not_finEntries_one : ¬ FinEntries (1 : R_67 prm).val := by
  rintro ⟨S, h1, h2⟩
  have hkS : S.sup id + 1 ∉ S := fun hkS => by
    have := Finset.le_sup (f := id) hkS
    simp only [id] at this
    omega
  have := FinEntries.entry_eq_zero h1 h2 (a := S.sup id + 1) (b := S.sup id + 1)
    (fun h => hkS h.1)
  rw [show (1 : R_67 prm).val = 1 from rfl, entry_one, ite_eq_left rfl] at this
  exact one_ne_zero this

theorem idealT_ne_top : idealT prm ≠ ⊤ := fun h =>
  not_finEntries_one (h ▸ Submodule.mem_top : (1 : R_67 prm) ∈ idealT prm)

theorem not_loewyLengthLeft_le_two : ¬ loewyLengthLeft (R_67 prm) ≤ (2 : ℕ) := by
  intro h
  rw [loewyLengthLeft, Nat.cast_ofNat, loewyLength_le_two_iff] at h
  obtain ⟨x, hxK, hx⟩ := LoewyLayers.exists_notMem_mul_mem_of_isSemisimpleModule
    (A := R_67 prm) (S := Ring.socle (R_67 prm)) (K := idealT prm)
    (fun y hy => ((mem_socle_iff y).mp hy).1) idealT_ne_top
    (fun y hy z => finEntries_mul_right z hy)
  obtain ⟨n, hn⟩ := exists_far_entry hxK
  have := ((mem_socle_iff _).mp (hx (mk 1 n n) (finEntries_muAt 1 n n))).2 n n
  rw [symbol_entry_mk_one_mul] at this
  exact hn n le_rfl this

/-- **`DIM_000007` left for `RING_000067`: `3`.** -/
theorem loewyLengthLeft_eq_three : loewyLengthLeft (R_67 prm) = 3 := by
  have := LoewyLayers.loewyLength_eq_natCast_succ (n := 2)
    (loewyLengthLeft_le_three (prm := prm))
    not_loewyLengthLeft_le_two
  exact_mod_cast this

/-! ### The right side -/

/-- `T`, as a right ideal (a left ideal of `R_67ᵐᵒᵖ`). -/
noncomputable def idealTOp (prm : R_67.Param.{u}) : Ideal (R_67 prm)ᵐᵒᵖ where
  carrier := {x | FinEntries x.unop.val}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := finEntries_zero
  smul_mem' a _ hx := finEntries_mul_right a.unop hx

theorem idealTOp_ne_top : idealTOp prm ≠ ⊤ := fun h =>
  not_finEntries_one (h ▸ Submodule.mem_top : (1 : (R_67 prm)ᵐᵒᵖ) ∈ idealTOp prm)

theorem loewyLengthRight_le_three : loewyLengthRight (R_67 prm) ≤ (3 : ℕ) :=
  LoewyLayers.loewyLengthLeft_le_of_layers (n := 3) (P := LayOp prm) (G := GenOp prm)
    (fun _ h => unop_injective h) trivial layOp_mul_right hspan_right hmin_right

theorem not_loewyLengthRight_le_two : ¬ loewyLengthRight (R_67 prm) ≤ (2 : ℕ) := by
  intro h
  rw [loewyLengthRight, loewyLengthLeft, Nat.cast_ofNat, loewyLength_le_two_iff] at h
  obtain ⟨x, hxK, hx⟩ := LoewyLayers.exists_notMem_mul_mem_of_isSemisimpleModule
    (A := (R_67 prm)ᵐᵒᵖ) (S := Ring.socle (R_67 prm)ᵐᵒᵖ) (K := idealTOp prm)
    (fun y hy => ((op_mem_socle_op_iff y.unop).mp hy).1)
    idealTOp_ne_top
    (fun y hy z => finEntries_mul_left z.unop hy)
  obtain ⟨n, hn⟩ := exists_far_entry (x := x.unop) hxK
  have := ((op_mem_socle_op_iff _).mp (hx (op (mk 1 n n)) (finEntries_muAt 1 n n))).2 n n
  rw [unop_op, symbol_entry_mul_mk_one] at this
  exact hn n le_rfl this

/-- **`DIM_000007` right for `RING_000067`: `3`.** -/
theorem loewyLengthRight_eq_three : loewyLengthRight (R_67 prm) = 3 := by
  have := LoewyLayers.loewyLength_eq_natCast_succ (n := 2)
    (loewyLengthRight_le_three (prm := prm))
    not_loewyLengthRight_le_two
  exact_mod_cast this

end R_67.L

end DartLean
