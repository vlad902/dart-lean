module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.Valuation

@[expose] public noncomputable section

/-! # Cohn's embedding theorem, part 6: `D` is complete

`IsCompleteVal w`: every `w`-Cauchy sequence converges. `D` is complete (`isCompleteVal_valD`),
because `{w ≥ 0} = ι(S)`, `w(ι s) ≥ n ↔ sₙ = 0`, and `S` is the inverse limit of the `Sₙ`.
-/

namespace DartLean.CohnEmbedding

universe u

/-- A `ℤ`-valuation is **complete** if every Cauchy sequence converges. -/
def IsCompleteVal {K : Type*} [Ring K] (w : AddValuation K (WithTop ℤ)) : Prop :=
  ∀ f : ℕ → K, (∀ M : ℤ, ∃ N, ∀ m n, N ≤ m → N ≤ n → (M : WithTop ℤ) ≤ w (f m - f n)) →
    ∃ L, ∀ M : ℤ, ∃ N, ∀ n, N ≤ n → (M : WithTop ℤ) ≤ w (f n - L)

variable {R : Type u} [Ring R] (v : AddValuation R (WithTop ℤ))
variable [hsepF : Fact (Separated v)] [hOreF : Fact (LeadingLeftOre v)]

theorem wD_iotaD_tT_pow_mul {r : ℕ} {ε : LimS v} (hε : IsUnit ε) :
    wD v (iotaD v (tT v ^ r * ε)) = r := by
  refine wD_eq v hε ?_
  rw [RingHom.map_mul, iotaD_tT_pow, zpow_natCast]

theorem lev_tT_pow_mul_eq_zero {r n : ℕ} (hrn : n ≤ r) (ε : LimS v) :
    (tT v ^ r * ε).val n = 0 := by
  rw [LimS.mul_apply, LimS.pow_apply]
  obtain ⟨m, rfl⟩ : ∃ m, r = n + m := ⟨r - n, by omega⟩
  rw [pow_add, mul_assoc]
  exact tS_pow_self_mul v n _

theorem le_wD_iotaD_iff (s : LimS v) (n : ℕ) :
    (n : WithTop ℤ) ≤ wD v (iotaD v s) ↔ s.val n = 0 := by
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨r, ε, hε, rfl⟩ := exists_eq_tT_pow_mul_unit v hs
  rw [wD_iotaD_tT_pow_mul v hε]
  constructor
  · intro h
    exact lev_tT_pow_mul_eq_zero v (by exact_mod_cast h) ε
  · intro h
    by_contra hlt
    have hlt' : r + 1 ≤ n := by
      have : ¬ (n : ℤ) ≤ r := by exact_mod_cast hlt
      omega
    have h1 := (tT v ^ r * ε).compat hlt'
    rw [h, map_zero] at h1
    rw [LimS.mul_apply, LimS.pow_apply] at h1
    have hu : IsUnit (ε.val (r + 1)) := hε.map (Pi.evalRingHom _ (r + 1) |>.comp (limS v).subtype)
    exact tS_pow_ne_zero v r ((hu.mul_left_eq_zero).mp h1.symm)

theorem exists_iotaD_of_nonneg {d : CohnFieldL v} (hd : 0 ≤ wD v d) : ∃ s, d = iotaD v s := by
  by_cases h0 : d = 0
  · exact ⟨0, by rw [h0, RingHom.map_zero]⟩
  obtain ⟨k, ε, hε, rfl⟩ := exists_decomp v h0
  rw [wD_eq v hε rfl] at hd
  have hk : 0 ≤ k := by exact_mod_cast hd
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  exact ⟨tT v ^ m * ε, by rw [RingHom.map_mul, iotaD_tT_pow, zpow_natCast]⟩

theorem isCompleteVal_valD : IsCompleteVal (valD v) := by
  intro f hf
  choose N hN using hf
  -- a monotone modulus, starting at `N 0`
  let N' : ℕ → ℕ := fun k => Nat.rec (N 0) (fun j acc => max acc (N ((j + 1 : ℕ) : ℤ))) k
  have hN'succ : ∀ k : ℕ, N' (k + 1) = max (N' k) (N ((k + 1 : ℕ) : ℤ)) := fun k => rfl
  have hN'mono : Monotone N' := monotone_nat_of_le_succ fun k => by
    rw [hN'succ]; exact le_max_left _ _
  have hN'ge : ∀ k : ℕ, N (k : ℤ) ≤ N' k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => rw [hN'succ]; exact le_max_right _ _
  have hC : ∀ k : ℕ, ∀ m n, N' k ≤ m → N' k ≤ n → ((k : ℤ) : WithTop ℤ) ≤ wD v (f m - f n) :=
    fun k m n hm hn => hN k m n ((hN'ge k).trans hm) ((hN'ge k).trans hn)
  -- shift into `ι(S)`
  have hS : ∀ n, N' 0 ≤ n → ∃ s, f n - f (N' 0) = iotaD v s := fun n hn =>
    exists_iotaD_of_nonneg v (by
      have h := hC 0 n (N' 0) hn le_rfl
      rwa [Nat.cast_zero, WithTop.coe_zero] at h)
  choose! s hs using hS
  have hsdiff : ∀ k m n, N' k ≤ m → N' k ≤ n → (s m - s n).val k = 0 := by
    intro k m n hm hn
    rw [← le_wD_iotaD_iff, RingHom.map_sub, ← hs m ((hN'mono (Nat.zero_le k)).trans hm),
      ← hs n ((hN'mono (Nat.zero_le k)).trans hn), sub_sub_sub_cancel_right]
    exact_mod_cast hC k m n hm hn
  let L : LimS v := ⟨fun k => (s (N' k)).val k, fun j k hjk => by
    rw [(s (N' k)).compat hjk]
    have := hsdiff j (N' k) (N' j) (hN'mono hjk) le_rfl
    rwa [LimS.sub_apply, sub_eq_zero] at this⟩
  refine ⟨f (N' 0) + iotaD v L, fun M => ⟨N' M.toNat, fun n hn => ?_⟩⟩
  have hn0 : N' 0 ≤ n := (hN'mono (Nat.zero_le _)).trans hn
  have e : f n - (f (N' 0) + iotaD v L) = iotaD v (s n - L) := by
    rw [RingHom.map_sub, ← hs n hn0]; abel
  rw [e, valD_apply]
  refine le_trans (by exact_mod_cast Int.self_le_toNat M) ((le_wD_iotaD_iff v _ M.toNat).mpr ?_)
  rw [LimS.sub_apply]
  change (s n).val M.toNat - (s (N' M.toNat)).val M.toNat = 0
  have := hsdiff M.toNat n (N' M.toNat) hn le_rfl
  rwa [LimS.sub_apply] at this

end DartLean.CohnEmbedding
