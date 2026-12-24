module

public import DartLean.Slop.FPF.NISemilocalFPF.Geometry
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.Radicals.NITwoPrimal

@[expose] public section

/-! # Left Ikeda–Nakayama NI rings are 2-primal

It suffices that every nilpotent element lies in every prime ideal `P` (`mem_of_isNilpotent`).
Write `l`, `r` for left and right annihilators, and call `f` *good* if `r(l(f)) ⊆ P`.

1. Good elements lie in `P`.  By the Ikeda–Nakayama condition they are closed under sums, hence
   under left multiplication by nilpotents, and finitely many of them can be killed on the left
   while a given bad element survives (`good_of_finset`).
2. Key proposition (`false_of_good_mul`): nilpotent `g, g' ∉ P` cannot have `g g'` good.  Choose
   `a`, `z` with `z a ∈ g g' R` and `h g' ∉ P`, where `h = g a z`.  The growth sequence of
   `NISemilocalFPF` started at `g'` gives `Tᵢ ∈ g' R` such that the exponents of `yᵢ = h Tᵢ` modulo
   `P` are unbounded and `x Tₖ = x Tᵢ` for `k ≥ i` whenever `x` kills `Cᵢ`.
3. The Ikeda–Nakayama condition, applied to the graph of `v ↦ lim v Tₖ g`, gives `β` with
   `v β = (lim v Tₖ g) a` for all `v` in its domain that kill `a` (`exists_multiplier`).
4. Let `yᵢ ^ E` be the first good power and let `p` kill it and the finitely many errors, with
   `p yᵢ ^ (E - 1) ≠ 0`.  Then right multiplication by `β z` sends `p yᵢ ^ m h` to
   `p yᵢ ^ (m + 1) h` for `m` in a window whose length grows with `i`.  As `β z` is nilpotent,
   `p yᵢ ^ (E - 1) = 0` for large `i`, a contradiction.
5. If `b ∉ P` is nilpotent, let `b ^ k` be its first good power and take `y ∈ r(l(b ^ (k - 1)))`
   outside `P`.  Then `b y` is good, and step 2 applies to `b` and a nilpotent multiple of `y`.

No published source is known; this is this project's own proof.
-/

namespace DartLean
namespace IkedaNakayamaNI

open NISemilocalFPF Filter

universe u
variable {R : Type u} [Ring R]

/-- `f` is good for `P` if `r(l(f)) ⊆ P`. -/
def Good (P : TwoSidedIdeal R) (f : R) : Prop := ∀ y, (∀ x, x * f = 0 → x * y = 0) → y ∈ P

variable {P : TwoSidedIdeal R}

theorem Good.mono {f f' : R} (hf : Good P f) (h : ∀ x, x * f = 0 → x * f' = 0) : Good P f' :=
  fun y hy => hf y fun x hx => hy x (h x hx)

theorem Good.mem {f : R} (hf : Good P f) : f ∈ P := hf f fun _ h => h

theorem Good.mul_right {f : R} (hf : Good P f) (r : R) : Good P (f * r) :=
  hf.mono fun x hx => by rw [← mul_assoc, hx, zero_mul]

theorem good_zero : Good P (0 : R) := fun y hy => by
  have : y = 0 := by simpa using hy 1 (mul_zero 1)
  exact this ▸ P.zero_mem

theorem Good.add (hIN : P_106.left R) {f f' : R} (hf : Good P f) (hf' : Good P f') :
    Good P (f + f') := by
  intro y hy
  obtain ⟨b, c, hb, hc, rfl⟩ := (hIN (lann f) (lann f') y).1 fun x hx => hy x (by
    rw [mul_add, mem_lann.mp hx.1, mem_lann.mp hx.2, add_zero])
  exact P.add_mem (hf b fun x hx => hb x (mem_lann.mpr hx)) (hf' c fun x hx => hc x (mem_lann.mpr hx))

/-- Good elements are closed under left multiplication by nilpotents `n`:
`n * f = (1 + n) * f - f`. -/
theorem Good.nil_mul (hIN : P_106.left R) {n f : R} (hn : IsNilpotent n) (hf : Good P f) :
    Good P (n * f) := by
  obtain ⟨u, hu⟩ := hn.isUnit_one_add
  have huf : Good P (u * f) := fun y hy => by
    have := P.mul_mem_left u _ (hf (↑u⁻¹ * y) fun x hx => by
      rw [← mul_assoc]
      exact hy _ (by rw [mul_assoc, Units.inv_mul_cancel_left, hx]))
    rwa [Units.mul_inv_cancel_left] at this
  have := huf.add hIN (hf.mul_right (-1))
  rwa [hu, show (1 + n) * f + f * -1 = n * f by noncomm_ring] at this

/-- Finitely many good elements can be killed on the left while a bad one survives. -/
theorem good_of_finset (hIN : P_106.left R) (s : Finset R) (hs : ∀ f ∈ s, Good P f) (y : R)
    (hy : ∀ p, (∀ f ∈ s, p * f = 0) → p * y = 0) : Good P y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => exact good_zero.mono fun p _ => hy p (by simp)
  | insert f s _ ih =>
    obtain ⟨b, c, hb, hc, rfl⟩ := (hIN (leftAnnihilator (s : Set R)) (lann f) y).1 fun x hx =>
      hy x fun f' hf' => by
        rcases Finset.mem_insert.mp hf' with rfl | h
        · exact mem_lann.mp hx.2
        · exact hx.1 f' h
    exact (ih (fun f' h => hs f' (Finset.mem_insert_of_mem h)) b fun p hp => hb p hp).add hIN
      ((hs f (Finset.mem_insert_self _ _)).mono fun p hp => hc p (mem_lann.mpr hp))

/-- The use of Ikeda–Nakayama on the graph of the limit of right multiplications by `D k`. -/
theorem exists_multiplier (hIN : P_106.left R) (D : ℕ → R) (a : R) :
    ∃ β : R, ∀ v y, v * a = 0 → (∀ᶠ k in atTop, v * D k = y) → (∀ᶠ k in atTop, y * D k = 0) →
      v * β = y * a := by
  let G : Submodule R (R × R) :=
    { carrier := {q | q.1 * a = 0 ∧ (∀ᶠ k in atTop, q.1 * D k = q.2) ∧
        ∀ᶠ k in atTop, q.2 * D k = 0}
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq => ⟨by simp [add_mul, hp.1, hq.1],
        by filter_upwards [hp.2.1, hq.2.1] with k h1 h2; simp [add_mul, h1, h2],
        by filter_upwards [hp.2.2, hq.2.2] with k h1 h2; simp [add_mul, h1, h2]⟩
      smul_mem' := fun r q hq => ⟨by simp [mul_assoc, hq.1],
        by filter_upwards [hq.2.1] with k h; simp [mul_assoc, h],
        by filter_upwards [hq.2.2] with k h; simp [mul_assoc, h]⟩ }
  obtain ⟨β, γ, hβ, hγ, h⟩ := (hIN (G.map (LinearMap.fst R R R - LinearMap.snd R R R))
    (G.map (LinearMap.snd R R R)) a).1 (by
      rintro x ⟨⟨⟨v, y⟩, ⟨hva, hv, hy⟩, rfl⟩, ⟨⟨v', y'⟩, ⟨-, -, hy'⟩, he⟩⟩
      obtain ⟨k, h1, h2, h3⟩ := (hv.and (hy.and hy')).exists
      simp only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply] at he h1 h2 h3 hva ⊢
      have : y = 0 := by rw [← h3, he, sub_mul, h1, h2, sub_zero]
      rw [this, sub_zero, hva])
  refine ⟨β, fun v y hva hv hy => ?_⟩
  have hG : (v, y) ∈ G := ⟨hva, hv, hy⟩
  have h1 := hβ _ ⟨_, hG, rfl⟩
  have h2 := hγ _ ⟨_, hG, rfl⟩
  simp only [LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h1 h2
  rw [sub_mul, sub_eq_zero] at h1
  rw [h1, h, mul_add, h2, add_zero]

/-- A pair of mutually inverse elements, both nonzero between `g` and `g'` modulo `P`. -/
theorem exists_unit_pair (hNI : P_33 R) (hP : IsPrimeIdeal P) {g g' : R} (hg : IsNilpotent g)
    (hgP : g ∉ P) (hg'P : g' ∉ P) (hgg : g * g' ∈ P) :
    ∃ u v : R, v * u = 1 ∧ g * u * g' ∉ P ∧ g * v * g' ∉ P := by
  classical
  obtain ⟨r, hr, hrP⟩ : ∃ r, IsNilpotent r ∧ g * r * g' ∉ P := by
    by_contra! h
    have h1 : ∀ n, IsNilpotent n → g * n ∈ P := fun n hn =>
      (hP.2 (g * n) g' fun r => by
        rw [mul_assoc g]; exact h _ (hNI.2.2 _ _ hn)).resolve_right hg'P
    exact hgP ((hP.2 g g fun r => by
      rw [mul_assoc]; exact h1 _ (hNI.2.1 _ _ hg)).elim id id)
  obtain ⟨M, hM⟩ := hr
  let j := Nat.findGreatest (fun j => g * r ^ j * g' ∉ P) M
  have hM1 : 1 ≤ M := by
    by_contra h0
    obtain rfl : M = 0 := by omega
    exact hrP (by rw [← mul_one r, ← pow_zero r, hM]; simp [P.zero_mem])
  have hj : g * r ^ j * g' ∉ P :=
    Nat.findGreatest_spec (P := fun j => g * r ^ j * g' ∉ P) hM1 (by simpa using hrP)
  have hj1 : 1 ≤ j := Nat.le_findGreatest hM1 (by simpa using hrP)
  have hbig : ∀ i, j < i → g * r ^ i * g' ∈ P := fun i hi => by
    by_cases hiM : i ≤ M
    · exact not_not.mp (Nat.findGreatest_is_greatest hi hiM)
    · rw [pow_eq_zero_of_le (by omega) hM]; simp [P.zero_mem]
  refine ⟨1 - r ^ j, ∑ i ∈ Finset.range (M + 1), (r ^ j) ^ i, ?_, fun h => hj ?_, fun h => hj ?_⟩
  · rw [geom_sum_mul_neg, ← pow_mul, pow_eq_zero_of_le (by nlinarith) hM, sub_zero]
  · have := P.sub_mem hgg h
    rwa [show g * g' - g * (1 - r ^ j) * g' = g * r ^ j * g' by noncomm_ring] at this
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 1 < M + 1)), pow_one,
      mul_add, add_mul] at h
    refine (add_sub_cancel_right (g * r ^ j * g') _) ▸ P.sub_mem h ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hgg
    · rw [← pow_mul]
      have : i ≠ 1 := (Finset.mem_erase.mp hi).1
      exact hbig _ (by nlinarith [show 2 ≤ i by omega])

/-- A nilpotent `t` with `a * t ∉ P` starts a growth sequence. -/
theorem exists_stage (hNI : P_33 R) {a t : R} (ht : IsNilpotent t)
    (hat : a * t ∉ P) : ∃ s : Stage a P, s.T = t := by
  classical
  have hex : ∃ n : ℕ, (a * t) ^ (n + 1) ∈ P := by
    obtain ⟨n, hn⟩ := hNI.2.1 t a ht
    exact ⟨n, by rw [pow_succ, hn, zero_mul]; exact P.zero_mem⟩
  have h1 : Nat.find hex ≠ 0 := fun h => hat (by simpa [h] using Nat.find_spec hex)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1
  exact ⟨⟨t, ht, Nat.find hex, by omega, by
    rw [hm]; exact Nat.find_min hex (by omega), Nat.find_spec hex⟩, rfl⟩

/-- All terms of the growth sequence are right multiples of the initial one. -/
theorem seqT_mem (hNI : P_33 R) (hP : IsPrimeIdeal P) {a : R} (s : Stage a P) (i : ℕ) :
    ∃ x, seqT hNI hP s i = s.T * x := by
  induction i with
  | zero => exact ⟨1, (mul_one _).symm⟩
  | succ i ih =>
    obtain ⟨x, hx⟩ := ih
    rw [seqT_succ]
    simp only [seqC]
    generalize seqY hNI hP s i ^ _ = q
    exact ⟨x + x * q * seqR hNI hP s i, by rw [hx]; noncomm_ring⟩

/-- **Key proposition.** If `g`, `g'` are nilpotent and `g * g'` is good for the prime `P`, then `g`
or `g'` lies in `P`. -/
theorem false_of_good_mul (hNI : P_33 R) (hIN : P_106.left R) (hP : IsPrimeIdeal P) {g g' : R}
    (hg : IsNilpotent g) (hg' : IsNilpotent g') (hgP : g ∉ P) (hg'P : g' ∉ P)
    (hgg : Good P (g * g')) : False := by
  classical
  obtain ⟨u, v, hvu, hu, hv⟩ := exists_unit_pair hNI hP hg hgP hg'P hgg.mem
  obtain ⟨c, hc⟩ : ∃ c, g * u * g' * c * (g * v * g') ∉ P := by
    by_contra! h
    exact (hP.2 _ _ h).elim hu hv
  let a := u * g' * c
  let z := g * v
  let h := g * a * z
  have hza : z * a = g * g' * c := by
    calc z * a = g * (v * u) * g' * c := by simp only [z, a]; noncomm_ring
      _ = _ := by rw [hvu, mul_one]
  have hhP : h * g' ∉ P := by
    rwa [show h * g' = g * u * g' * c * (g * v * g') by simp only [h, a, z]; noncomm_ring]
  obtain ⟨s, hs⟩ := exists_stage hNI hg' hhP
  let T := seqT hNI hP s
  obtain ⟨β, hβ⟩ := exists_multiplier hIN (fun k => T k * g) a
  obtain ⟨M, hM⟩ : IsNilpotent (β * z) := hNI.2.1 _ _ (hNI.2.2 _ _ hg)
  let i := M + 2
  let y := seqY hNI hP s i
  let n := seqN hNI hP s i
  have hyn : IsNilpotent y := seqY_nil hNI hP s i
  have hn : M + 2 ≤ n := by have := seqN_eq hNI hP s i; omega
  -- the last bad power of `y`
  have hex : ∃ N, Good P (y ^ N) := by
    obtain ⟨N, hN⟩ := hyn
    exact ⟨N, hN ▸ good_zero⟩
  let E := Nat.find hex
  have hE : Good P (y ^ E) := Nat.find_spec hex
  have hnE : n < E := by
    by_contra hle
    refine seq_last hNI hP s i ?_
    change y ^ n ∈ P
    rw [← Nat.add_sub_cancel' (not_lt.mp hle), pow_add]
    exact P.mul_mem_right _ _ hE.mem
  -- kill the errors
  let F : Finset R := insert (y ^ E) ((Finset.range E).image (fun m => y ^ (m + 1) * (g * g')) ∪
    (Finset.range E).image (fun m => y ^ (m + 1) * (g * a * (g * g'))))
  have hypow : ∀ m, IsNilpotent (y ^ (m + 1)) := fun m => hyn.pow_succ m
  have hF : ∀ f ∈ F, Good P f := by
    intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hf
    rcases hf with rfl | ⟨m, -, rfl⟩ | ⟨m, -, rfl⟩
    · exact hE
    · exact hgg.nil_mul hIN (hypow m)
    · exact (hgg.nil_mul hIN (hNI.2.2 _ a hg)).nil_mul hIN (hypow m)
  obtain ⟨p, hpF, hp⟩ : ∃ p, (∀ f ∈ F, p * f = 0) ∧ p * y ^ (E - 1) ≠ 0 := by
    by_contra! hcon
    exact Nat.find_min hex (show E - 1 < E by omega) (good_of_finset hIN F hF _ hcon)
  have hpE : ∀ m, E ≤ m → p * y ^ m = 0 := fun m hm => by
    rw [← Nat.add_sub_cancel' hm, pow_add, ← mul_assoc, hpF _ (by simp [F]), zero_mul]
  have hp1 : ∀ m, p * y ^ (m + 1) * (g * g') = 0 := fun m => by
    by_cases hm : m < E
    · rw [mul_assoc]
      exact hpF _ (by simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                      exact .inr (.inl ⟨m, Finset.mem_range.mpr hm, rfl⟩))
    · rw [hpE _ (by omega), zero_mul]
  have hp2 : ∀ m, p * y ^ (m + 1) * (g * a * (g * g')) = 0 := fun m => by
    by_cases hm : m < E
    · rw [mul_assoc]
      exact hpF _ (by simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                      exact .inr (.inr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
    · rw [hpE _ (by omega), zero_mul]
  have hhT : h * T i = y := rfl
  -- one step along the window
  have hstep : ∀ m, E ≤ m + 1 + n → p * y ^ (m + 1) * h * (β * z) = p * y ^ (m + 2) * h := by
    intro m hm
    have hmem : p * y ^ (m + 1) * h ∈ seqV hNI hP s i := by
      rw [mem_lann, mul_assoc _ h, seqT_mul_seqC]
      change p * y ^ (m + 1) * y ^ n = 0
      rw [mul_assoc, ← pow_add, hpE _ hm]
    have key := hβ (p * y ^ (m + 1) * h) (p * y ^ (m + 2) * g)
      (by
        calc p * y ^ (m + 1) * h * a = p * y ^ (m + 1) * (g * a * (z * a)) := by
              simp only [h]; noncomm_ring
          _ = p * y ^ (m + 1) * (g * a * (g * g')) * c := by rw [hza]; noncomm_ring
          _ = 0 := by rw [hp2, zero_mul])
      (by
        filter_upwards [eventually_ge_atTop i] with k hk
        rw [← mul_assoc, mul_seqT_eq_of_mem_seqV hNI hP s hmem hk, mul_assoc _ h]
        change p * y ^ (m + 1) * y * g = _
        rw [mul_assoc p, ← pow_succ])
      (Eventually.of_forall fun k => by
        obtain ⟨x, hx⟩ := seqT_mem hNI hP s k
        change p * y ^ (m + 2) * g * (seqT hNI hP s k * g) = 0
        rw [hx, hs]
        calc _ = p * y ^ (m + 1 + 1) * (g * g') * (x * g) := by noncomm_ring
          _ = 0 := by rw [hp1, zero_mul])
    rw [← mul_assoc, key]
    simp only [h]
    noncomm_ring
  have hiter : ∀ k, p * y ^ (E - n) * h * (β * z) ^ k = p * y ^ (E - n + k) * h := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih]
      have := hstep (E - n + k - 1) (by omega)
      rwa [show E - n + k - 1 + 1 = E - n + k by omega,
        show E - n + k - 1 + 2 = E - n + (k + 1) by omega] at this
  have hzero := congrArg (· * T i) (hiter M)
  simp only [hM, mul_zero, zero_mul] at hzero
  rw [mul_assoc _ h, hhT, mul_assoc, ← pow_succ] at hzero
  apply hp
  rw [show E - 1 = E - n + M + 1 + (n - M - 2) by omega, pow_add, ← mul_assoc, ← hzero, zero_mul]

/-- In a left Ikeda–Nakayama NI ring, every nilpotent element lies in every prime ideal. -/
theorem mem_of_isNilpotent (hNI : P_33 R) (hIN : P_106.left R) (hP : IsPrimeIdeal P) {b : R}
    (hb : IsNilpotent b) : b ∈ P := by
  classical
  by_contra hbP
  have hex : ∃ k, Good P (b ^ k) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m, hm ▸ good_zero⟩
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    have : Good P (b ^ 1) := by
      rw [← Nat.add_sub_cancel' (show Nat.find hex ≤ 1 by omega), pow_add]
      exact (Nat.find_spec hex).mul_right _
    exact hbP (by simpa using this.mem)
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  obtain ⟨y, hy, hyP⟩ : ∃ y, (∀ x, x * b ^ (Nat.find hex - 1) = 0 → x * y = 0) ∧ y ∉ P := by
    by_contra! h
    exact hmin h
  have hby : Good P (b * y) := (Nat.find_spec hex).mono fun x hx => by
    rw [← mul_assoc]
    exact hy _ (by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), hx])
  -- replace `y` by a nilpotent right multiple
  obtain ⟨r, hr⟩ : ∃ r, y * r * b ∉ P := by
    by_contra! h
    exact (hP.2 _ _ h).elim hyP hbP
  exact false_of_good_mul hNI hIN hP hb (hNI.2.1 _ _ hb) hbP hr
    (by simpa [mul_assoc] using hby.mul_right (r * b))

end IkedaNakayamaNI

universe u

variable {R : Type u} [Ring R]

/-- A left Ikeda–Nakayama NI ring is 2-primal. -/
@[dart_ring_theorem]
theorem T_102577 : P_106.left R ∧ P_33 R → P_34 R := fun ⟨hIN, hNI⟩ =>
  NITwoPrimal.P_34_of_P_33 hNI fun _ hP _ hx => IkedaNakayamaNI.mem_of_isNilpotent hNI hIN hP hx

/-- The right-handed form. -/
theorem T_102577_right : P_106.right R ∧ P_33 R → P_34 R := fun ⟨hIN, hNI⟩ =>
  (P_34.symmetric_iff R).mpr (T_102577 (R := Rᵐᵒᵖ) ⟨hIN, (P_33.symmetric_iff R).mp hNI⟩)

end DartLean
