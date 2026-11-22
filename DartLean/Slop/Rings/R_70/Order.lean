module

public import DartLean.Slop.Rings.R_70.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace DartLean

/-! # The diagonal order (Laurent symbol) of an eventually-Toeplitz matrix

Šter's ring `R_70` maps onto the field of formal Laurent series `F((X))` by reading off the
Toeplitz tail: the `d`-th diagonal of the tail carries a single constant `c_d`, and
`f ↦ ∑_d c_d X^{-d}` is a surjective ring map with kernel the finite-row matrices.

Building that ring map is more than is needed for `PROP_000052`.  What is needed is only the
*order* of the symbol and its leading coefficient, so this file develops those directly, with no
Laurent series in sight:

* `OrdGe f d` — every tail entry strictly below the `d`-th diagonal vanishes ("order `≥ d`");
* `Lead f d c` — the tail entries *on* the `d`-th diagonal are constantly `c`.

The three facts that matter are `ordGe_mul` / `lead_mul` (orders add and leading coefficients
multiply), `exists_ordGe` (every element of `R_70` has *some* order — this is where
column-finiteness enters) and `exists_lead_of_not_ordGe` (an element with a nonvanishing tail has
a well-defined leading coefficient — this is where the Toeplitz condition enters). -/

open Finsupp

universe u

variable {F : Type u} [Field F]

/-! ### Expanding a matrix product -/

/-- The `i`-th coordinate of `f v`, expanded over the support of `v`. -/
theorem apply_eq_sum_70 (f : E_70 F) (v : V_70 F) (i : ℕ) :
    f v i = ∑ m ∈ v.support, v m * entry_70 f i m := by
  have hv : v.sum (fun j c => c • e_70 j) = v := by
    simp [e_70, Finsupp.smul_single, Finsupp.sum_single]
  calc f v i = f (v.sum fun j c => c • e_70 j) i := by rw [hv]
    _ = (v.sum fun j c => c • f (e_70 j)) i := by rw [map_finsuppSum]; simp
    _ = ∑ m ∈ v.support, v m * entry_70 f i m := by
        rw [Finsupp.sum, Finsupp.finsetSum_apply]; rfl

/-- The entrywise matrix product: `(f g)_{i j} = ∑_m f_{i m} g_{m j}`, the sum being finite by
column-finiteness of `g`. -/
theorem entry_70_mul (f g : E_70 F) (i j : ℕ) :
    entry_70 (f * g) i j = ∑ m ∈ (g (e_70 j)).support, entry_70 g m j * entry_70 f i m := by
  change f (g (e_70 j)) i = _
  exact apply_eq_sum_70 f (g (e_70 j)) i

/-! ### Order and leading coefficient -/

/-- `OrdGe f d`: from some row on, every entry of `f` strictly below the `d`-th diagonal
(`j < i + d`) vanishes.  Equivalently the Laurent symbol of `f` has order `≥ d`. -/
def OrdGe (f : E_70 F) (d : ℤ) : Prop :=
  ∃ n : ℕ, ∀ i j : ℕ, n ≤ i → (j : ℤ) < (i : ℤ) + d → entry_70 f i j = 0

/-- `Lead f d c`: from some row on, the entries of `f` *on* the `d`-th diagonal (`j = i + d`) are
constantly `c`. -/
def Lead (f : E_70 F) (d : ℤ) (c : F) : Prop :=
  ∃ n : ℕ, ∀ i j : ℕ, n ≤ i → (j : ℤ) = (i : ℤ) + d → entry_70 f i j = c

theorem OrdGe.mono {f : E_70 F} {d d' : ℤ} (h : OrdGe f d) (hd : d' ≤ d) : OrdGe f d' := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun i j hi hij => hn i j hi (by omega)⟩

theorem OrdGe.sub {f g : E_70 F} {d : ℤ} (hf : OrdGe f d) (hg : OrdGe g d) : OrdGe (f - g) d := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, fun i j hi hij => ?_⟩
  rw [entry_70_sub, hn i j (le_trans (le_max_left n m) hi) hij,
    hm i j (le_trans (le_max_right n m) hi) hij, sub_zero]

theorem Lead.sub {f g : E_70 F} {d : ℤ} {c c' : F} (hf : Lead f d c) (hg : Lead g d c') :
    Lead (f - g) d (c - c') := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, fun i j hi hij => ?_⟩
  rw [entry_70_sub, hn i j (le_trans (le_max_left n m) hi) hij,
    hm i j (le_trans (le_max_right n m) hi) hij]

/-- Below the order, the diagonal is identically zero. -/
theorem lead_zero_of_ordGe {f : E_70 F} {d d' : ℤ} (h : OrdGe f d) (hd : d' < d) : Lead f d' 0 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun i j hi hij => hn i j hi (by omega)⟩

/-! ### The identity and the shift -/

theorem ordGe_one : OrdGe (1 : E_70 F) 0 :=
  ⟨0, fun i j _ hij => by rw [entry_70_one, ite_eq_right (by omega)]⟩

theorem lead_one : Lead (1 : E_70 F) 0 1 :=
  ⟨0, fun i j _ hij => by rw [entry_70_one, ite_eq_left (by omega)]⟩

theorem not_ordGe_one_one : ¬ OrdGe (1 : E_70 F) 1 := by
  rintro ⟨n, hn⟩
  have := hn n n le_rfl (by omega)
  rw [entry_70_one, ite_eq_left rfl] at this
  exact one_ne_zero this

theorem entry_70_shiftUp (i j : ℕ) : entry_70 (shiftUp : E_70 F) i j = if j + 1 = i then 1 else 0 := by
  simp [entry_70, e_70, Finsupp.single_apply]

theorem ordGe_shiftUp : OrdGe (shiftUp : E_70 F) (-1) :=
  ⟨0, fun i j _ hij => by rw [entry_70_shiftUp, ite_eq_right (by omega)]⟩

theorem lead_shiftUp : Lead (shiftUp : E_70 F) (-1) 1 :=
  ⟨1, fun i j hi hij => by rw [entry_70_shiftUp, ite_eq_left (by omega)]⟩

/-! ### Orders add, leading coefficients multiply -/

theorem ordGe_mul {f g : E_70 F} {d e : ℤ} (hf : OrdGe f d) (hg : OrdGe g e) :
    OrdGe (f * g) (d + e) := by
  obtain ⟨nf, hnf⟩ := hf
  obtain ⟨ng, hng⟩ := hg
  refine ⟨nf + ng + d.natAbs, fun i j hi hij => ?_⟩
  rw [entry_70_mul]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : (m : ℤ) < (i : ℤ) + d
  · rw [hnf i m (by omega) hm, mul_zero]
  · have hmg : ng ≤ m := by
      have : (ng : ℤ) ≤ (m : ℤ) := by
        have h1 : (nf : ℤ) + ng + d.natAbs ≤ i := by exact_mod_cast hi
        have h2 : -d ≤ (d.natAbs : ℤ) := by omega
        omega
      exact_mod_cast this
    rw [hng m j hmg (by omega), zero_mul]

theorem lead_mul {f g : E_70 F} {d e : ℤ} {c c' : F}
    (hfo : OrdGe f d) (hgo : OrdGe g e) (hfl : Lead f d c) (hgl : Lead g e c') :
    Lead (f * g) (d + e) (c' * c) := by
  obtain ⟨nf, hnf⟩ := hfo
  obtain ⟨ng, hng⟩ := hgo
  obtain ⟨nf', hnf'⟩ := hfl
  obtain ⟨ng', hng'⟩ := hgl
  refine ⟨nf + nf' + ng + ng' + d.natAbs, fun i j hi hij => ?_⟩
  have hib : (nf : ℤ) + nf' + ng + ng' + d.natAbs ≤ (i : ℤ) := by exact_mod_cast hi
  have hdabs : -d ≤ (d.natAbs : ℤ) := by omega
  -- the surviving index is `m₀ = i + d`
  have hm₀ : (0 : ℤ) ≤ (i : ℤ) + d := by omega
  set m₀ : ℕ := ((i : ℤ) + d).toNat with hm₀def
  have hm₀cast : (m₀ : ℤ) = (i : ℤ) + d := Int.toNat_of_nonneg hm₀
  have hm₀g : ng ≤ m₀ := by
    have : (ng : ℤ) ≤ (m₀ : ℤ) := by omega
    exact_mod_cast this
  have hm₀g' : ng' ≤ m₀ := by
    have : (ng' : ℤ) ≤ (m₀ : ℤ) := by omega
    exact_mod_cast this
  rw [entry_70_mul]
  rw [Finset.sum_eq_single m₀]
  · rw [hng' m₀ j hm₀g' (by omega), hnf' i m₀ (by omega) (by omega)]
  · intro m _ hmne
    by_cases hm : (m : ℤ) < (i : ℤ) + d
    · rw [hnf i m (by omega) hm, mul_zero]
    · have hmgt : (i : ℤ) + d < (m : ℤ) := by
        rcases lt_trichotomy ((m : ℤ)) ((i : ℤ) + d) with h | h | h
        · exact absurd h (by omega)
        · exact absurd (by exact_mod_cast h.trans hm₀cast.symm : m = m₀) hmne
        · exact h
      have hmg : ng ≤ m := by
        have : (ng : ℤ) ≤ (m : ℤ) := by omega
        exact_mod_cast this
      rw [hng m j hmg (by omega), zero_mul]
  · intro hnot
    have h0 : entry_70 g m₀ j = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [h0, zero_mul]

/-! ### Uniqueness -/

/-- A nonzero leading coefficient on the `d`-th diagonal caps the order at `d`. -/
theorem le_of_lead_of_ordGe {f : E_70 F} {d d' : ℤ} {c : F}
    (hl : Lead f d c) (hc : c ≠ 0) (ho : OrdGe f d') : d' ≤ d := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := hl
  obtain ⟨n', hn'⟩ := ho
  set N : ℕ := n + n' + d.natAbs with hN
  have hNb : (n : ℤ) + n' + d.natAbs ≤ (N : ℤ) := by exact_mod_cast le_rfl
  have hdabs : -d ≤ (d.natAbs : ℤ) := by omega
  have hpos : (0 : ℤ) ≤ (N : ℤ) + d := by omega
  set j : ℕ := ((N : ℤ) + d).toNat with hj
  have hjcast : (j : ℤ) = (N : ℤ) + d := Int.toNat_of_nonneg hpos
  have h1 : entry_70 f N j = c := hn N j (by omega) (by omega)
  have h2 : entry_70 f N j = 0 := hn' N j (by omega) (by omega)
  exact hc (by rw [← h1, h2])



/-! ### Every element of `R_70` has an order

This is where **column-finiteness** enters: along a fixed diagonal below the main one the tail
entries repeat the corresponding entry of column `0`, and column `0` is finitely supported. -/

/-- Entries are constant along a diagonal, once the row index is past the Toeplitz threshold. -/
theorem entry_70_diag_const {f : E_70 F} {n : ℕ}
    (hn : ∀ i j : ℕ, n ≤ i → entry_70 f (i + 1) (j + 1) = entry_70 f i j) :
    ∀ (i j t : ℕ), n ≤ i → entry_70 f (i + t) (j + t) = entry_70 f i j := by
  intro i j t hi
  induction t with
  | zero => rfl
  | succ t ih =>
      change entry_70 f (i + t + 1) (j + t + 1) = entry_70 f i j
      rw [hn (i + t) (j + t) (le_trans hi (Nat.le_add_right _ _))]
      exact ih

theorem exists_ordGe {f : E_70 F} (hf : Toeplitz_70 f) : ∃ d : ℤ, OrdGe f d := by
  classical
  obtain ⟨n, hn⟩ := hf
  set c : ℕ := (f (e_70 0)).support.sup id with hc
  set N : ℕ := n + c + 1 with hNdef
  refine ⟨1 - (N : ℤ), 0, fun i j _ hij => ?_⟩
  have hji : j + N ≤ i := by omega
  obtain ⟨k, hik⟩ : ∃ k, i = k + j := ⟨i - j, by omega⟩
  have hkN : N ≤ k := by omega
  have hstep : entry_70 f i j = entry_70 f k 0 := by
    have hdc := entry_70_diag_const hn k 0 j (show n ≤ k by omega)
    rw [Nat.zero_add] at hdc
    rw [hik]; exact hdc
  rw [hstep]
  have hks : k ∉ (f (e_70 0)).support := by
    intro hmem
    have hle : k ≤ c := Finset.le_sup (f := id) hmem
    omega
  exact Finsupp.notMem_support_iff.mp hks

/-! ### Extracting the leading coefficient -/

theorem exists_lead_of_not_ordGe {f : E_70 F} (hf : Toeplitz_70 f) {d₁ : ℤ}
    (h1 : ¬ OrdGe f d₁) :
    ∃ (d : ℤ) (c : F), d < d₁ ∧ OrdGe f d ∧ Lead f d c ∧ c ≠ 0 := by
  classical
  obtain ⟨nT, hnT⟩ := hf
  obtain ⟨d₀, hd₀⟩ := exists_ordGe ⟨nT, hnT⟩
  set D : ℤ := min d₀ (d₁ - 1) with hD
  have hD₀ : OrdGe f D := hd₀.mono (min_le_left _ _)
  set Q : ℕ → Prop := fun k => ¬ OrdGe f (D + (k : ℤ)) with hQ
  have hQn : Q (d₁ - D).toNat := by
    have hcast : D + (((d₁ - D).toNat : ℕ) : ℤ) = d₁ := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    change ¬ OrdGe f (D + (((d₁ - D).toNat : ℕ) : ℤ))
    rw [hcast]; exact h1
  have hex : ∃ k, Q k := ⟨_, hQn⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have : Q 0 := h ▸ Nat.find_spec hex
    exact this (by simpa using hD₀)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hOrd : OrdGe f (D + (m : ℤ)) :=
    not_not.mp (Nat.find_min hex (by omega) : ¬ Q m)
  have hNot : ¬ OrdGe f (D + (m : ℤ) + 1) := by
    have := hm ▸ Nat.find_spec hex
    simpa [hQ, add_assoc] using this
  set d : ℤ := D + (m : ℤ) with hd
  have hdlt : d < d₁ := by
    by_contra hcon
    exact h1 (hOrd.mono (by omega))
  -- now extract the leading coefficient on the `d`-th diagonal
  have hOrdc := hOrd
  obtain ⟨n₀, hn₀⟩ := hOrdc
  rw [OrdGe] at hNot
  push Not at hNot
  obtain ⟨i, j, hi, hij, hne⟩ := hNot (n₀ + nT + d.natAbs)
  have hdabs : -d ≤ (d.natAbs : ℤ) := by omega
  have hib : (n₀ : ℤ) + nT + d.natAbs ≤ (i : ℤ) := by exact_mod_cast hi
  have hjd : (j : ℤ) = (i : ℤ) + d := by
    by_contra hc
    exact hne (hn₀ i j (by omega) (by omega))
  refine ⟨d, entry_70 f i j, hdlt, hOrd, ⟨i, fun i' j' hi' hij' => ?_⟩, hne⟩
  obtain ⟨t, rfl⟩ : ∃ t, i' = i + t := ⟨i' - i, by omega⟩
  have hj' : j' = j + t := by
    have : (j' : ℤ) = (j : ℤ) + (t : ℤ) := by push_cast at hij' ⊢; omega
    exact_mod_cast this
  rw [hj']
  exact entry_70_diag_const hnT i j t (by omega)

/-! ### Positive order forces non-injectivity -/

/-- An eventually **strictly** upper triangular column-finite matrix is not injective: for
`m` past the threshold it maps the `(m+1)`-dimensional space spanned by `e₀, …, e_m` into the
`m`-dimensional space spanned by `e₀, …, e_{m-1}`. -/
theorem not_injective_of_ordGe_one {f : E_70 F} (h : OrdGe f 1) : ¬ Function.Injective f := by
  classical
  obtain ⟨n, hn⟩ := h
  intro hinj
  set emb : (Fin (n + 1) → F) →ₗ[F] V_70 F :=
    Fintype.linearCombination F (fun j : Fin (n + 1) => e_70 (j : ℕ)) with hemb
  set pr : V_70 F →ₗ[F] (Fin n → F) := LinearMap.pi (fun i : Fin n => Finsupp.lapply (i : ℕ)) with hpr
  set L : (Fin (n + 1) → F) →ₗ[F] (Fin n → F) := pr ∘ₗ (f ∘ₗ emb) with hL
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨lam, hlam, hlam0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hLlam : L lam = 0 := LinearMap.mem_ker.mp hlam
  have hembapp : ∀ (k : ℕ), (emb lam) k = ∑ j : Fin (n + 1), lam j * (e_70 (j : ℕ)) k := by
    intro k
    rw [hemb, Fintype.linearCombination_apply, Finsupp.finsetSum_apply]
    simp
  have hfemb : ∀ (i : ℕ), (f (emb lam)) i = ∑ j : Fin (n + 1), lam j * (f (e_70 (j : ℕ))) i := by
    intro i
    have : f (emb lam) = ∑ j : Fin (n + 1), lam j • f (e_70 (j : ℕ)) := by
      rw [hemb, Fintype.linearCombination_apply, map_sum]
      simp
    rw [this, Finsupp.finsetSum_apply]
    simp
  -- `f (emb lam) = 0`
  have hz : f (emb lam) = 0 := by
    refine Finsupp.ext fun i => ?_
    by_cases hi : i < n
    · have := congrFun hLlam ⟨i, hi⟩
      simpa [hL, hpr, Finsupp.lapply_apply] using this
    · rw [hfemb i, Finsupp.coe_zero, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (f (e_70 (j : ℕ))) i = 0 := hn i (j : ℕ) (by omega) (by
        have : (j : ℕ) < n + 1 := j.isLt
        omega)
      rw [this, mul_zero]
  -- `emb lam ≠ 0`
  have hnz : emb lam ≠ 0 := by
    intro hc
    refine hlam0 (funext fun j => ?_)
    have := congrArg (fun v : V_70 F => v (j : ℕ)) hc
    rw [hembapp] at this
    have hone : ∑ j' : Fin (n + 1), lam j' * (e_70 (j' : ℕ)) (j : ℕ) = lam j := by
      rw [Finset.sum_eq_single j]
      · rw [e_70, Finsupp.single_eq_same, mul_one]
      · intro b _ hb
        rw [e_70, Finsupp.single_eq_of_ne (by exact fun hcon => hb (Fin.ext hcon.symm)), mul_zero]
      · intro hc'
        exact absurd (Finset.mem_univ j) hc'
    rw [hone] at this
    simpa using this
  exact hnz (hinj (by rw [hz, map_zero]))

end DartLean
