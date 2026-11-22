module

public import DartLean.Slop.RingProperties.P_122.Def

@[expose] public section

/-! # Mori domains via the chain condition `CC¹` on principal quotients

Roitman's elementary characterization ([Roitman, *On Mori domains and commutative rings with
CC¹*, JPAA 56 (1989)], Thm 2.2, used throughout M. Roitman, *On Mori domains and commutative
rings with CC¹ II*, J. Pure Appl. Algebra **61** (1989) 53–77): a domain `A` is Mori iff every
`A/(c)`, `c ≠ 0`, has the chain condition on annihilators.  Stated here in sequence form, and in
the repository's `IsDivisorialIdeal` spelling of `P_122`, without any quotient ring:

* `CC1Viol r x y`: `r (y n) (x i)` for `i < n` but `¬ r (y n) (x n)` (a strictly monotone chain
  of annihilators); `CC1 r` says no such sequences exist.
* `wellFoundedGT_divisorial_of_cc1` / `cc1_of_wellFoundedGT_divisorial`: the two directions of
  "Mori ⟺ `CC1 (c ∣ · * ·)` for every `c ≠ 0`".
* Roitman's Lemma 1.1 (`cc1_dvd_of_dvd`), Lemma 1.7 (`cc1_pow_of`), Lemma 1.6
  (`exists_uniform_pow`) and Theorem 1.2 for `S = {aⁿ}` (`cc1_of_localization_factorial`), the
  latter with factoriality of `A[1/a]` abstracted into an elementary hypothesis.
-/

namespace DartLean

namespace MoriCC1

open Filter

section Seq

variable {α : Type*} (r : α → α → Prop)

/-- A violation of the chain condition `CC¹` for the "product is zero" relation `r`:
`r (y n) (x i)` for all `i < n`, but never `r (y n) (x n)`. -/
def CC1Viol (x y : ℕ → α) : Prop :=
  (∀ n i, i < n → r (y n) (x i)) ∧ ∀ n, ¬ r (y n) (x n)

/-- The chain condition `CC¹` for the relation `r`. -/
def CC1 : Prop := ∀ x y : ℕ → α, ¬ CC1Viol r x y

variable {r}

theorem CC1Viol.comp {x y : ℕ → α} (h : CC1Viol r x y) {s : ℕ → ℕ} (hs : StrictMono s) :
    CC1Viol r (x ∘ s) (y ∘ s) :=
  ⟨fun _ _ hi => h.1 _ _ (hs hi), fun _ => h.2 _⟩

/-- Under `CC¹`, the diagonal relation eventually holds for "upper-triangular" sequences. -/
theorem CC1.eventually (h : CC1 r) {x y : ℕ → α} (hxy : ∀ n i, i < n → r (y n) (x i)) :
    ∃ N, ∀ n ≥ N, r (y n) (x n) := by
  by_contra hne
  push Not at hne
  obtain ⟨s, hs, hsP⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hne)
  exact h (x ∘ s) (y ∘ s) ⟨fun n i hi => hxy _ _ (hs hi), hsP⟩

/-- Shifting a violation. -/
theorem CC1Viol.shift {x y : ℕ → α} (h : CC1Viol r x y) (k : ℕ) :
    CC1Viol r (fun n => x (n + k)) (fun n => y (n + k)) :=
  h.comp (s := fun n => n + k) (fun _ _ hab => by simpa using hab)

end Seq

section Domain

variable {A : Type*} [CommRing A] [IsDomain A]

/-- The relation "`c ∣ y * x`", i.e. `ȳ x̄ = 0` in `A/(c)`. -/
def dvdRel (c : A) (y x : A) : Prop := c ∣ y * x

/-- **Mori ⟸ CC¹.**  If every `A/(c)` (`c ≠ 0`) has `CC¹`, the nonzero divisorial ideals satisfy
the ACC. -/
theorem wellFoundedGT_divisorial_of_cc1 (h : ∀ c : A, c ≠ 0 → CC1 (dvdRel c)) :
    WellFoundedGT {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I} := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun e => ?_⟩
  set f : ℕ → {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I} := fun n => e n with hf
  have hmono : StrictMono f := fun _ _ hab => e.map_rel_iff.mpr hab
  obtain ⟨c, hc0, hc⟩ : ∃ c ∈ (f 0).val, c ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (f 0).property.1
  have hcmem : ∀ n, c ∈ (f n).val := fun n => (hmono.monotone (Nat.zero_le n)) hc0
  -- pick `x n ∈ f (n+1) \ f n` and the witness `y n` of `x n ∉ f n`
  have hstep : ∀ n, ∃ x y : A, x ∈ (f (n + 1)).val ∧ (∀ i ∈ (f n).val, c ∣ y * i) ∧ ¬ c ∣ y * x := by
    intro n
    have hlt : (f n).val < (f (n + 1)).val := hmono (Nat.lt_succ_self n)
    obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.exists_of_lt hlt
    have hdiv := (f n).property.2
    have : ¬ ∀ a b : A, b ≠ 0 → (∀ i ∈ (f n).val, b ∣ a * i) → b ∣ x * a :=
      fun hall => hx0 (hdiv x hall)
    push Not at this
    obtain ⟨a, b, hb, hab, hnot⟩ := this
    obtain ⟨d, hd⟩ := hab c (hcmem n)
    refine ⟨x, d, hx1, fun i hi => ?_, fun ⟨e, he⟩ => hnot ?_⟩
    · obtain ⟨e, he⟩ := hab i hi
      refine ⟨e, mul_left_cancel₀ hb ?_⟩
      calc b * (d * i) = (a * c) * i := by rw [hd]; ring
        _ = c * (a * i) := by ring
        _ = b * (c * e) := by rw [he]; ring
    · refine ⟨e, mul_right_cancel₀ hc ?_⟩
      calc x * a * c = x * (b * d) := by rw [← hd]; ring
        _ = b * (d * x) := by ring
        _ = b * e * c := by rw [he]; ring
  choose x y hx hy hxy using hstep
  refine h c hc x y ⟨fun n i hin => ?_, fun n => hxy n⟩
  exact hy n _ (hmono.monotone (Nat.succ_le_of_lt hin) (hx i))

omit [IsDomain A] in
/-- **Mori ⟹ CC¹.**  In a domain whose nonzero divisorial ideals satisfy the ACC, every
`A/(c)` (`c ≠ 0`) has `CC¹`. -/
theorem cc1_of_wellFoundedGT_divisorial
    (hwf : WellFoundedGT {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I}) {c : A} (hc : c ≠ 0) :
    CC1 (dvdRel c) := by
  rintro x y ⟨hlt, hdiag⟩
  let J : ℕ → Ideal A := fun n =>
    { carrier := {z | ∀ m, n < m → c ∣ y m * z}
      zero_mem' := fun m _ => by simp
      add_mem' := fun ha hb m hm => by rw [mul_add]; exact dvd_add (ha m hm) (hb m hm)
      smul_mem' := fun a z hz m hm => by
        simpa [smul_eq_mul, mul_left_comm] using dvd_mul_of_dvd_right (hz m hm) a }
  have hJmem : ∀ n z, z ∈ J n ↔ ∀ m, n < m → c ∣ y m * z := fun _ _ => Iff.rfl
  have hne : ∀ n, J n ≠ ⊥ := fun n hbot => by
    have : c ∈ J n := fun m _ => dvd_mul_left c _
    rw [hbot, Submodule.mem_bot] at this
    exact hc this
  have hdiv : ∀ n, IsDivisorialIdeal (J n) := fun n z hz m hm => by
    have := hz (y m) c hc (fun i hi => hi m hm)
    rwa [mul_comm] at this
  let f : ℕ → {I : Ideal A // I ≠ ⊥ ∧ IsDivisorialIdeal I} := fun n => ⟨J n, hne n, hdiv n⟩
  refine not_strictMono_of_wellFoundedGT f (strictMono_nat_of_lt_succ fun n => ?_)
  refine lt_of_le_of_ne (fun z hz m hm => hz m (by omega)) fun heq => ?_
  have hmem : x (n + 1) ∈ J (n + 1) := fun m hm => hlt m _ hm
  have : x (n + 1) ∈ J n := by
    have h' : (f n).val = (f (n + 1)).val := congrArg Subtype.val heq
    change x (n + 1) ∈ (f n).val
    rw [h']; exact hmem
  exact hdiag (n + 1) (this (n + 1) (Nat.lt_succ_self n))

/-- **Roitman, Lemma 1.1.**  A nonzero divisor of an element with `CC¹` has `CC¹`. -/
theorem cc1_dvd_of_dvd {a b : A} (hb : b ≠ 0) (hab : a ∣ b) (h : CC1 (dvdRel b)) :
    CC1 (dvdRel a) := by
  obtain ⟨q, rfl⟩ := hab
  have hq : q ≠ 0 := right_ne_zero_of_mul hb
  rintro x y ⟨hlt, hdiag⟩
  refine h x (fun n => q * y n) ⟨fun n i hin => ?_, fun n hn => hdiag n ?_⟩
  · obtain ⟨e, he⟩ := hlt n i hin
    exact ⟨e, by simp only [dvdRel] at *; rw [mul_assoc, he]; ring⟩
  · obtain ⟨e, he⟩ := hn
    refine ⟨e, mul_left_cancel₀ hq ?_⟩
    calc q * (y n * x n) = q * y n * x n := by ring
      _ = a * q * e := he
      _ = q * (a * e) := by ring

/-- **Roitman, Lemma 1.7.**  If `aᵏ ∣ b c` forces `a ∣ b` or `a ∣ c` and `A/(a^(k-1))` has `CC¹`,
then every `A/(aᵐ)` has `CC¹`. -/
theorem cc1_pow_of {a : A} (ha : a ≠ 0) (k : ℕ)
    (hprime : ∀ b c : A, a ^ k ∣ b * c → a ∣ b ∨ a ∣ c) (hk : CC1 (dvdRel (a ^ (k - 1)))) :
    ∀ m, CC1 (dvdRel (a ^ m)) := by
  intro m
  induction m with
  | zero => exact cc1_dvd_of_dvd (pow_ne_zero _ ha) (by simp) hk
  | succ m ih =>
    by_cases hmk : m + 1 ≤ k - 1
    · exact cc1_dvd_of_dvd (pow_ne_zero _ ha) (pow_dvd_pow a hmk) hk
    rintro x y ⟨hlt, hdiag⟩
    have hsplit : ∀ n i, i < n → a ∣ y n ∨ a ∣ x i := fun n i hin =>
      hprime _ _ ((pow_dvd_pow a (by omega)).trans (hlt n i hin))
    by_cases hx : ∀ i, a ∣ x i
    · choose x' hx' using hx
      refine ih x' y ⟨fun n i hin => ?_, fun n hn => hdiag n ?_⟩
      · obtain ⟨e, he⟩ := hlt n i hin
        refine ⟨e, mul_left_cancel₀ ha ?_⟩
        rw [hx' i] at he
        calc a * (y n * x' i) = y n * (a * x' i) := by ring
          _ = a ^ (m + 1) * e := he
          _ = a * (a ^ m * e) := by ring
      · obtain ⟨e, he⟩ := hn
        refine ⟨e, ?_⟩
        rw [hx' n]
        calc y n * (a * x' n) = a * (y n * x' n) := by ring
          _ = a ^ (m + 1) * e := by rw [he]; ring
    · push Not at hx
      obtain ⟨i0, hi0⟩ := hx
      have hy : ∀ n, i0 < n → a ∣ y n := fun n hn => (hsplit n i0 hn).resolve_right hi0
      have hy' : ∀ n, ∃ z, y (n + i0 + 1) = a * z := fun n => hy _ (by omega)
      choose y' hy' using hy'
      refine ih (fun n => x (n + i0 + 1)) y' ⟨fun n i hin => ?_, fun n hn => hdiag (n + i0 + 1) ?_⟩
      · obtain ⟨e, he⟩ := hlt (n + i0 + 1) (i + i0 + 1) (by omega)
        refine ⟨e, mul_left_cancel₀ ha ?_⟩
        simp only at he ⊢
        rw [hy' n] at he
        calc a * (y' n * x (i + i0 + 1)) = a * y' n * x (i + i0 + 1) := by ring
          _ = a ^ (m + 1) * e := he
          _ = a * (a ^ m * e) := by ring
      · obtain ⟨e, he⟩ := hn
        refine ⟨e, ?_⟩
        simp only at he ⊢
        rw [hy' n]
        calc a * y' n * x (n + i0 + 1) = a * (y' n * x (n + i0 + 1)) := by ring
          _ = a ^ (m + 1) * e := by rw [he]; ring

/-- **Roitman, Lemma 1.6 / Prop. 1.8(3).**  If `a³ ∣ b c` forces `a ∣ b ∨ a ∣ c` and every
nonzero element has bounded `a`-divisibility, then for each `p ≠ 0` there is a uniform `M` with
`p ∣ aⁿ c → p ∣ aᴹ c`. -/
theorem exists_uniform_pow {a : A} (ha : a ≠ 0)
    (hprime : ∀ b c : A, a ^ 3 ∣ b * c → a ∣ b ∨ a ∣ c)
    (hfin : ∀ p : A, p ≠ 0 → ∃ j, ¬ a ^ j ∣ p) {p : A} (hp : p ≠ 0) :
    ∃ M, ∀ n c, p ∣ a ^ n * c → p ∣ a ^ M * c := by
  classical
  have hex : ∃ j, ¬ a ^ (j + 1) ∣ p := by
    obtain ⟨j, hj⟩ := hfin p hp
    exact ⟨j, fun h => hj ((pow_dvd_pow a (Nat.le_succ j)).trans h)⟩
  set j0 := Nat.find hex with hj0
  have hj0not : ¬ a ^ (j0 + 1) ∣ p := Nat.find_spec hex
  have hj0dvd : a ^ j0 ∣ p := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · rw [h0]; simp
    · have := Nat.find_min hex (show j0 - 1 < j0 by omega)
      push Not at this
      rwa [show j0 - 1 + 1 = j0 by omega] at this
  obtain ⟨p', hp'⟩ := hj0dvd
  have hp'a : ¬ a ∣ p' := fun ⟨e, he⟩ => hj0not ⟨e, by rw [hp', he]; ring⟩
  refine ⟨j0 + 2, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc
    by_cases hn : n ≤ j0 + 2
    · exact hc.trans ⟨a ^ (j0 + 2 - n), by rw [mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hn]⟩
    obtain ⟨d, hd⟩ := hc
    have h3 : a ^ 3 ∣ p' * d := by
      refine ⟨a ^ (n - j0 - 3) * c, mul_left_cancel₀ (pow_ne_zero j0 ha) ?_⟩
      calc a ^ j0 * (p' * d) = p * d := by rw [hp']; ring
        _ = a ^ n * c := hd.symm
        _ = a ^ j0 * (a ^ 3 * (a ^ (n - j0 - 3) * c)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    obtain ⟨d', hd'⟩ := (hprime _ _ h3).resolve_left hp'a
    refine ih (n - 1) (by omega) c ⟨d', mul_left_cancel₀ ha ?_⟩
    calc a * (a ^ (n - 1) * c) = a ^ n * c := by
          rw [← mul_assoc, ← pow_succ']; congr 2; omega
      _ = p * d := hd
      _ = a * (p * d') := by rw [hd']; ring

/-- `p ∣ₐ x`: `p` divides `x` after multiplying by a power of `a`, i.e. `p ∣ x` in `A[1/a]`. -/
def DvdLoc (a p x : A) : Prop := ∃ n, p ∣ a ^ n * x

/-- **Roitman, Theorem 1.2** for the multiplicative set `S = {aⁿ}`, with factoriality of `A_a`
replaced by the elementary input `hfact`: every `b ≠ 0` either divides a power of `a`, or has a
factor `p` that is prime in `A_a`, and dividing `b` by such `p` decreases `b` in a well-founded
relation.  Together with `CC¹` for all `A/(aᵐ)` and the uniformity `huni` (Lemma 1.6), every
`A/(b)` has `CC¹`. -/
theorem cc1_of_localization_factorial {a : A} (ha : a ≠ 0)
    (hpow : ∀ m, CC1 (dvdRel (a ^ m)))
    (huni : ∀ p : A, p ≠ 0 → ∃ M, ∀ n c, p ∣ a ^ n * c → p ∣ a ^ M * c)
    {rel : A → A → Prop} (hwf : WellFounded rel)
    (hfact : ∀ b : A, b ≠ 0 → (∃ N, b ∣ a ^ N) ∨
      ∃ p : A, p ≠ 0 ∧ (∀ u v, DvdLoc a p (u * v) → DvdLoc a p u ∨ DvdLoc a p v) ∧
        DvdLoc a p b ∧ ∀ b' s, p * b' = a ^ s * b → rel b' b) :
    ∀ b : A, b ≠ 0 → CC1 (dvdRel b) := by
  intro b
  induction b using hwf.induction with
  | _ b ih =>
  intro hb
  rcases hfact b hb with ⟨N, hN⟩ | ⟨p, hp0, hprime, hpb, hdec⟩
  · exact cc1_dvd_of_dvd (pow_ne_zero N ha) hN (hpow N)
  rintro x y ⟨hlt, hdiag⟩
  obtain ⟨M, hM⟩ := huni p hp0
  obtain ⟨nb, hnb⟩ := hpb
  obtain ⟨bq, hbq⟩ := hM nb b hnb
  -- `b' = a^M · (a^M b / p)`, so `p b' = a^(2M) b`
  set b' := a ^ M * bq with hb'
  have hpb' : p * b' = a ^ (M + M) * b := by rw [hb', mul_left_comm, ← hbq, pow_add]; ring
  have hb'0 : b' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpb'
    exact (mul_ne_zero (pow_ne_zero _ ha) hb) hpb'.symm
  have hrel := hdec b' (M + M) hpb'
  have hstep : ∀ n, DvdLoc a p (y (n + 1)) ∨ DvdLoc a p (x n) := fun n => by
    refine hprime _ _ ?_
    obtain ⟨e, he⟩ := hlt (n + 1) n (Nat.lt_succ_self n)
    exact ⟨nb, by
      obtain ⟨q, hq⟩ := hnb
      exact ⟨q * e, by rw [he, ← mul_assoc, hq]; ring⟩⟩
  have hcancel : ∀ u v w : A, p * u = a ^ (M + M) * w → (b' ∣ u * v ↔ b ∣ w * v) := by
    intro u v w huw
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, mul_left_cancel₀ (pow_ne_zero (M + M) ha) ?_⟩
      calc a ^ (M + M) * (w * v) = p * u * v := by rw [huw]; ring
        _ = p * (b' * e) := by rw [mul_assoc p, he]
        _ = a ^ (M + M) * (b * e) := by rw [← mul_assoc p, hpb']; ring
    · rintro ⟨e, he⟩
      refine ⟨e, mul_left_cancel₀ hp0 ?_⟩
      calc p * (u * v) = a ^ (M + M) * (w * v) := by rw [← mul_assoc, huw]; ring
        _ = a ^ (M + M) * (b * e) := by rw [he]
        _ = p * (b' * e) := by rw [← mul_assoc, ← mul_assoc, hpb']
  by_cases hfy : ∀ N, ∃ n ≥ N, DvdLoc a p (y n)
  · obtain ⟨s, hs, hsP⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfy)
    have hq : ∀ k, ∃ q, p * q = a ^ (M + M) * y (s k) := fun k => by
      obtain ⟨n, hn⟩ := hsP k
      obtain ⟨q, hq⟩ := hM n _ hn
      exact ⟨a ^ M * q, by rw [pow_add, mul_left_comm, ← hq]; ring⟩
    choose q hq using hq
    refine ih b' hrel hb'0 (x ∘ s) q ⟨fun n i hin => ?_, fun n hn => ?_⟩
    · exact (hcancel _ _ _ (hq n)).mpr (hlt _ _ (hs hin))
    · exact hdiag (s n) ((hcancel _ _ _ (hq n)).mp hn)
  · push Not at hfy
    obtain ⟨N, hN⟩ := hfy
    have hfx : ∀ K, ∃ n ≥ K, DvdLoc a p (x n) := fun K =>
      ⟨K + N, by omega, (hstep (K + N)).resolve_left (hN _ (by omega))⟩
    obtain ⟨s, hs, hsP⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfx)
    have hq : ∀ k, ∃ q, p * q = a ^ (M + M) * x (s k) := fun k => by
      obtain ⟨n, hn⟩ := hsP k
      obtain ⟨q, hq⟩ := hM n _ hn
      exact ⟨a ^ M * q, by rw [pow_add, mul_left_comm, ← hq]; ring⟩
    choose q hq using hq
    have hc' : ∀ u w v : A, p * u = a ^ (M + M) * w → (b' ∣ v * u ↔ b ∣ v * w) := by
      intro u w v huw
      rw [mul_comm v u, mul_comm v w]; exact hcancel u v w huw
    refine ih b' hrel hb'0 q (y ∘ s) ⟨fun n i hin => ?_, fun n hn => ?_⟩
    · exact (hc' _ _ _ (hq i)).mpr (hlt _ _ (hs hin))
    · exact hdiag (s n) ((hc' _ _ _ (hq n)).mp hn)

end Domain

end MoriCC1

end DartLean
