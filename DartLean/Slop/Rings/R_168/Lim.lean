module

public import DartLean.Slop.Rings.R_168.UnitVectors

@[expose] public section

namespace DartLean

/-! # Pointwise operations, the limit map and the primes of `RING_000168`

* `R_168.map₁` / `R_168.map₂`: applying any function `ℤ → ℤ` (or `ℤ → ℤ → ℤ`) coordinatewise to
  eventually constant sequences gives an eventually constant sequence.
* `R_168.lim : R_168 →+* ℤ`, the eventual value; it kills every unit vector `e_k`.
* `R_168.exists_hom_of_isPrime`: every prime `P` contains the kernel of a surjection
  `φ : R_168 → ℤ` (a coordinate `ev k` when `e_k ∉ P`, else `lim`), and every element of `ker φ`
  is killed by an element outside `P` (`e_k`, resp. `1 - (e_0 + ⋯ + e_{N-1})`).  So
  `R_168 ⧸ ker φ ≅ ℤ` and `(R_168)_P ≅ ℤ_{φ(P)}`. -/

namespace R_168

/-- Coordinatewise application of a unary function. -/
def map₁ (f : ℤ → ℤ) (x : R_168) : R_168 :=
  ⟨fun n => f (ev n x), by
    obtain ⟨b, N, hN⟩ := mem_evConstIntSubring.mp x.property
    exact mem_evConstIntSubring.mpr ⟨f b, N, fun i hi => by
      change f (Subtype.val x i) = f b
      rw [hN i hi]⟩⟩

@[simp] theorem ev_map₁ (f : ℤ → ℤ) (x : R_168) (n : ℕ) : ev n (map₁ f x) = f (ev n x) := rfl

/-- Coordinatewise application of a binary function. -/
def map₂ (f : ℤ → ℤ → ℤ) (x y : R_168) : R_168 :=
  ⟨fun n => f (ev n x) (ev n y), by
    obtain ⟨b, N, hN⟩ := mem_evConstIntSubring.mp x.property
    obtain ⟨c, M, hM⟩ := mem_evConstIntSubring.mp y.property
    exact mem_evConstIntSubring.mpr ⟨f b c, max N M, fun i hi => by
      change f (Subtype.val x i) (Subtype.val y i) = f b c
      rw [hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi)]⟩⟩

@[simp] theorem ev_map₂ (f : ℤ → ℤ → ℤ) (x y : R_168) (n : ℕ) :
    ev n (map₂ f x y) = f (ev n x) (ev n y) := rfl

/-! ### The limit map -/

/-- The eventual value of `x`. -/
noncomputable def limVal (x : R_168) : ℤ := Classical.choose (mem_evConstIntSubring.mp x.property)

theorem exists_limVal (x : R_168) : ∃ N : ℕ, ∀ i ≥ N, ev i x = limVal x :=
  Classical.choose_spec (mem_evConstIntSubring.mp x.property)

theorem limVal_eq {x : R_168} {b : ℤ} {N : ℕ} (h : ∀ i ≥ N, ev i x = b) : limVal x = b := by
  obtain ⟨M, hM⟩ := exists_limVal x
  rw [← hM (max N M) (le_max_right _ _), h _ (le_max_left _ _)]

/-- The limit map `R_168 → ℤ`. -/
noncomputable def lim : R_168 →+* ℤ where
  toFun := limVal
  map_one' := limVal_eq (N := 0) fun i _ => map_one (ev i)
  map_mul' x y := by
    obtain ⟨N, hN⟩ := exists_limVal x
    obtain ⟨M, hM⟩ := exists_limVal y
    exact limVal_eq (N := max N M) fun i hi => by
      rw [map_mul, hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi)]
  map_zero' := limVal_eq (N := 0) fun i _ => map_zero (ev i)
  map_add' x y := by
    obtain ⟨N, hN⟩ := exists_limVal x
    obtain ⟨M, hM⟩ := exists_limVal y
    exact limVal_eq (N := max N M) fun i hi => by
      rw [map_add, hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi)]

theorem lim_apply (x : R_168) : lim x = limVal x := rfl

theorem exists_lim (x : R_168) : ∃ N : ℕ, ∀ i ≥ N, ev i x = lim x := exists_limVal x

theorem lim_eq {x : R_168} {b : ℤ} {N : ℕ} (h : ∀ i ≥ N, ev i x = b) : lim x = b := limVal_eq h

theorem lim_surjective : Function.Surjective lim := fun b =>
  ⟨(b : R_168), lim_eq (N := 0) fun i _ => map_intCast (ev i) b⟩

theorem lim_e (k : ℕ) : lim (R_168_e k) = 0 :=
  lim_eq (N := k + 1) fun i hi => by
    rw [ev_e]
    split_ifs with h
    · omega
    · rfl

theorem ev_surjective (n : ℕ) : Function.Surjective (ev n) := EvConst.eval_surjective ⊤ n

/-! ### Primes -/

/-- `E_N = e_0 + ⋯ + e_{N-1}`. -/
noncomputable def E (N : ℕ) : R_168 := ∑ k ∈ Finset.range N, R_168_e k

theorem ev_E (N n : ℕ) : ev n (E N) = if n < N then 1 else 0 := by
  rw [E, map_sum]
  simp only [ev_e]
  rw [Finset.sum_ite_eq (Finset.range N) n (fun _ => (1 : ℤ))]
  simp

theorem mul_e_eq_zero {x : R_168} {k : ℕ} (hx : ev k x = 0) : x * R_168_e k = 0 :=
  eq_zero_of_ev fun n => by
    rw [map_mul, ev_e]
    split_ifs with h
    · subst h; rw [hx, zero_mul]
    · rw [mul_zero]

/-- **Every prime of `R_168` sits over a surjection onto `ℤ` with locally zero kernel.** -/
theorem exists_hom_of_isPrime (P : Ideal R_168) [hP : P.IsPrime] :
    ∃ φ : R_168 →+* ℤ, Function.Surjective φ ∧ ∀ x, φ x = 0 → ∃ s ∉ P, x * s = 0 := by
  by_cases h : ∃ k, R_168_e k ∉ P
  · obtain ⟨k, hk⟩ := h
    exact ⟨ev k, ev_surjective k, fun x hx => ⟨R_168_e k, hk, mul_e_eq_zero hx⟩⟩
  · push Not at h
    refine ⟨lim, lim_surjective, fun x hx => ?_⟩
    obtain ⟨N, hN⟩ := exists_lim x
    refine ⟨1 - E N, fun hmem => hP.ne_top ?_, ?_⟩
    · have hE : E N ∈ P := Submodule.sum_mem _ fun k _ => h k
      rw [Ideal.eq_top_iff_one]
      simpa using P.add_mem hmem hE
    · refine eq_zero_of_ev fun n => ?_
      rw [map_mul, map_sub, map_one, ev_E]
      by_cases hn : n < N
      · simp [hn]
      · rw [hN n (by omega), hx, zero_mul]

theorem ker_le_of_forall {P : Ideal R_168} [hP : P.IsPrime] {φ : R_168 →+* ℤ}
    (h : ∀ x, φ x = 0 → ∃ s ∉ P, x * s = 0) : RingHom.ker φ ≤ P := fun x hx => by
  obtain ⟨s, hs, hxs⟩ := h x hx
  exact (hP.mem_or_mem (hxs ▸ P.zero_mem)).resolve_right hs

end R_168

end DartLean
