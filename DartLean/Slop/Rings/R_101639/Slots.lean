module

public import DartLean.Slop.Rings.R_101639.Def
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # R_101639: coordinates and slot elements of `A∞`

* `mkA c ν` is the element of `A∞` with augmentation `c` and slot coordinates `ν n ∈ Hom_K(B n, K)`
  (`A∞ ≅ K × ∏ₙ Hom_K(B n, K)` as a vector space; `eq_mkA`).  So every `ev n` is onto
  (`ev_surjective`).
* `slot n μ = mkA 0 (Pi.single n μ)` is the **slot element**: `0` up to level `n`, `(0, μ)` at
  level `n+1`, and copied up by `inl` afterwards.  The key identity is
  `slot n μ * x = slot n (μ ⋆ x_n)` (`slot_mul`), where `(μ ⋆ b) c = μ (b c)`.
* Consequences: `r(J) = 0` (`eq_zero_of_forall_mul_eq_zero`) and `slot 0 μ · J = 0`
  (`slot_zero_mul_of_εA`). -/

namespace DartLean

namespace R_101639

variable {K : Type} [Field K]

/-- The components of `mkA c ν`. -/
noncomputable def seq (c : K) (ν : ∀ n, SlotN K n) : ∀ n, B K n
  | 0 => (show K from c)
  | n + 1 => mk n (seq c ν n) (ν n)

/-- The element of `A∞` with augmentation `c` and slot coordinates `ν`. -/
noncomputable def mkA (c : K) (ν : ∀ n, SlotN K n) : Ainf K := ⟨seq c ν, fun _ => rfl⟩

@[simp] theorem ev_mkA (c : K) (ν : ∀ n, SlotN K n) (n : ℕ) : ev n (mkA c ν) = seq c ν n := rfl

theorem ε_seq (c : K) (ν : ∀ n, SlotN K n) : ∀ n, ε K n (seq c ν n) = c
  | 0 => rfl
  | n + 1 => by rw [ε_succ]; exact ε_seq c ν n

theorem εA_mkA (c : K) (ν : ∀ n, SlotN K n) : εA K (mkA c ν) = c := ε_seq c ν 0

/-- `seq c ν m` only depends on `ν k` for `k < m`. -/
theorem seq_congr (c : K) {ν ν' : ∀ n, SlotN K n} :
    ∀ m, (∀ k < m, ν k = ν' k) → seq c ν m = seq c ν' m
  | 0, _ => rfl
  | m + 1, h => by
    change mk m (seq c ν m) (ν m) = mk m (seq c ν' m) (ν' m)
    rw [seq_congr c m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

/-- Every element of `A∞` is `mkA` of its coordinates. -/
theorem eq_mkA (x : Ainf K) : x = mkA (εA K x) (fun n => snd (ev (n + 1) x)) := by
  refine Ainf.ext fun n => ?_
  rw [ev_mkA]
  induction n with
  | zero => rfl
  | succ n ih =>
    change ev (n + 1) x = mk n (seq _ _ n) _
    rw [← ih, ← fst_ev n x, mk_fst_snd]

/-- Each projection `A∞ → B n` is onto. -/
theorem ev_surjective : ∀ (n : ℕ), Function.Surjective (ev (K := K) n)
  | 0 => fun d => ⟨mkA (show K from d) 0, rfl⟩
  | n + 1 => fun d => by
    obtain ⟨x, hx⟩ := ev_surjective n (fst d)
    refine ⟨mkA (εA K x) (Function.update (fun k => snd (ev (k + 1) x)) n (snd d)), ?_⟩
    rw [ev_mkA]
    change mk n (seq _ _ n) _ = d
    rw [Function.update_self, seq_congr _ n (fun k hk => Function.update_of_ne hk.ne _ _),
      ← ev_mkA, ← eq_mkA, hx, mk_fst_snd]

theorem seq_add (c c' : K) (ν ν' : ∀ n, SlotN K n) :
    ∀ n, seq (c + c') (ν + ν') n = seq c ν n + seq c' ν' n
  | 0 => rfl
  | n + 1 => by
    rw [ext_iff']
    exact ⟨by change seq _ _ n = fst (mk _ _ _ + mk _ _ _); rw [fst_add, fst_mk, fst_mk,
      seq_add c c' ν ν' n], rfl⟩

theorem seq_smul (k c : K) (ν : ∀ n, SlotN K n) :
    ∀ n, seq (k * c) (k • ν) n = k • seq c ν n
  | 0 => rfl
  | n + 1 => by
    rw [ext_iff']
    exact ⟨by change seq _ _ n = fst (k • mk _ _ _); rw [fst_smul, fst_mk, seq_smul k c ν n],
      rfl⟩

/-- The slot element `s(n, μ)`. -/
noncomputable def slot (n : ℕ) (μ : SlotN K n) : Ainf K := mkA 0 (Pi.single n μ)

theorem εA_slot (n : ℕ) (μ : SlotN K n) : εA K (slot n μ) = 0 := εA_mkA _ _

@[simp] theorem snd_ev_slot (n : ℕ) (μ : SlotN K n) : snd (ev (n + 1) (slot n μ)) = μ := by
  change (Pi.single n μ : ∀ k, SlotN K k) n = μ
  rw [Pi.single_eq_same]

theorem slot_add (n : ℕ) (μ μ' : SlotN K n) : slot n (μ + μ') = slot n μ + slot n μ' := by
  refine Ainf.ext fun k => ?_
  rw [map_add]
  change seq 0 (Pi.single n (μ + μ')) k = seq 0 _ k + seq 0 _ k
  rw [Pi.single_add, ← seq_add, add_zero]

theorem slot_smul (n : ℕ) (a : K) (μ : SlotN K n) : slot n (a • μ) = a • slot n μ := by
  refine Ainf.ext fun k => ?_
  rw [map_smul]
  change seq 0 (Pi.single n (a • μ)) k = a • seq 0 _ k
  rw [Pi.single_smul, ← seq_smul, mul_zero]

/-- The slot map, as a `K`-linear map. -/
noncomputable def slotL (n : ℕ) : SlotN K n →ₗ[K] Ainf K where
  toFun := slot n
  map_add' := slot_add n
  map_smul' := slot_smul n

@[simp] theorem slotL_apply (n : ℕ) (μ : SlotN K n) : slotL n μ = slot n μ := rfl

theorem slot_injective (n : ℕ) : Function.Injective (slot (K := K) n) := fun μ μ' h => by
  rw [← snd_ev_slot n μ, ← snd_ev_slot n μ', h]

theorem slot_eq_zero_iff {n : ℕ} {μ : SlotN K n} : slot n μ = 0 ↔ μ = 0 := by
  rw [← (slotL (K := K) n).map_zero]
  exact (slot_injective n).eq_iff

/-- **The slot product**: `s(n, μ) · x = s(n, μ ⋆ x_n)`. -/
theorem slot_mul (n : ℕ) (μ : SlotN K n) (x : Ainf K) :
    slot n μ * x = slot n (Slot.rsmul (ev n x) μ) := by
  refine Ainf.ext fun k => ?_
  rw [map_mul]
  change seq 0 (Pi.single n μ) k * ev k x = seq 0 (Pi.single n (Slot.rsmul (ev n x) μ)) k
  induction k with
  | zero => exact zero_mul _
  | succ k ih =>
    rw [ext_iff']
    refine ⟨?_, ?_⟩
    · change fst (mk k _ _ * ev (k + 1) x) = seq 0 _ k
      rw [fst_mul, fst_mk, fst_ev, ih]
    · change snd (mk k _ _ * ev (k + 1) x) = (Pi.single n (Slot.rsmul (ev n x) μ) : ∀ j, _) k
      rw [snd_mul, fst_mk, ε_seq, zero_smul, zero_add, snd_mk, fst_ev]
      by_cases hk : k = n
      · subst hk
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
        exact Slot.ext fun c => Slot.map_zero (0 : SlotN K k)

/-- **`r(J) = 0` in `A∞`**: an element killed on the left by every element of augmentation `0` is
`0` (test against the slot elements). -/
theorem eq_zero_of_forall_mul_eq_zero {x : Ainf K} (hx : ∀ j : Ainf K, εA K j = 0 → j * x = 0) :
    x = 0 := by
  refine Ainf.ext fun n => ?_
  rw [map_zero]
  have hμ : ∀ μ : SlotN K n, μ (ev n x) = 0 := fun μ => by
    have h := hx (slot n μ) (εA_slot n μ)
    rw [slot_mul, slot_eq_zero_iff] at h
    have := congrArg (fun ν : SlotN K n => ν 1) h
    simpa using this
  exact (Module.forall_dual_apply_eq_zero_iff K (ev n x)).mp fun φ => hμ (Slot.of φ)

/-- `s(0, μ) · J = 0`: the level-`0` slot elements lie in `l(J)`. -/
theorem slot_zero_mul_of_εA (μ : SlotN K 0) {j : Ainf K} (hj : εA K j = 0) :
    slot 0 μ * j = 0 := by
  rw [slot_mul, slot_eq_zero_iff]
  refine Slot.ext fun c => ?_
  rw [Slot.rsmul_apply, Slot.zero_apply]
  have : ev 0 j = 0 := hj
  rw [this, zero_mul, Slot.map_zero]

/-- A nonzero functional on `B 0 = K`. -/
noncomputable def slot0Fun : SlotN K 0 := Slot.of (LinearMap.id : K →ₗ[K] K)

/-- The nonzero element `w = s(0, id)` of `l(J)`. -/
noncomputable def w0 : Ainf K := slot 0 slot0Fun

theorem w0_ne_zero : (w0 : Ainf K) ≠ 0 := by
  rw [w0, Ne, slot_eq_zero_iff]
  intro h
  have : (1 : K) = 0 := congrArg (fun ν : SlotN K 0 => ν 1) h
  exact one_ne_zero this

theorem w0_mul_of_εA {j : Ainf K} (hj : εA K j = 0) : w0 * j = 0 := slot_zero_mul_of_εA _ hj

/-- `w0 · r = εA r · w0`. -/
theorem w0_mul (r : Ainf K) : w0 * r = εA K r • w0 := by
  have h : εA K (r - algebraMap K (Ainf K) (εA K r)) = 0 := by simp
  have := w0_mul_of_εA h
  rw [mul_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at this
  exact this

end R_101639

end DartLean
