module

public import DartLean.Slop.Rings.R_221.Dorroh
public import DartLean.Slop.Rings.R_221.Coord
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Ring

@[expose] public section

/-! # Coordinates on the Dorroh extensions `Unitization R_221 (⊕ D)`

For `D` a commutative ring, `R_221.DorrohExt D` is the Dorroh extension of `⊕ D` by the periodic
integer sequences (`RING_000228` is `D = ℤ`, `RING_000229` is `D = ℚ`).

* `DorrohExt.ev i` is the `i`-th coordinate `r i + v i` of `(r, v)`; for `D` of characteristic
  zero the coordinates separate points (`ext_ev`).
* `DorrohExt.fst` is the projection onto `R_221`, the periodic tail (`exists_tail`).
* `DorrohExt.glue N f r` has the arbitrary coordinates `f i` for `i < N` and `r i` for `i ≥ N`.
* `DorrohExt.exists_mul_eq_zero_of_isPrime`: each prime contains the kernel of `fst` or of
  some `ev i`, and that kernel dies in the localization. -/

namespace DartLean.R_221

/-- The Dorroh extension of `⊕ D` by `R_221`. -/
abbrev DorrohExt (D : Type*) [CommRing D] := Unitization R_221 (ℕ →₀ D)

namespace DorrohExt

variable {D : Type*} [CommRing D]

/-- The `i`-th coordinate of a periodic integer sequence, in `D`. -/
def cst (D : Type*) [CommRing D] (i : ℕ) : R_221 →+* D := (Int.castRingHom D).comp (R_221.ev i)

@[simp] theorem cst_apply (i : ℕ) (r : R_221) : cst D i r = ((r.val i : ℤ) : D) := rfl

/-- The `i`-th coordinate `r i + v i` of `(r, v)`. -/
noncomputable def ev (i : ℕ) : DorrohExt D →+* D :=
  (Pi.evalRingHom (fun _ : ℕ => D) i).comp (dorrohHom D)

theorem ev_apply (i : ℕ) (x : DorrohExt D) : ev i x = (x.fst.val i : D) + x.snd i := rfl

/-- The projection onto `R_221`. -/
noncomputable def fst : DorrohExt D →+* R_221 :=
  (Unitization.fstHom R_221 (ℕ →₀ D)).toRingHom

@[simp] theorem fst_apply (x : DorrohExt D) : fst x = x.fst := rfl

theorem fst_surjective : Function.Surjective (fst (D := D)) := fun r =>
  ⟨Unitization.inl r, rfl⟩

theorem ext_ev [CharZero D] {x y : DorrohExt D} (h : ∀ i, ev i x = ev i y) : x = y :=
  dorrohHom_injective D (funext h)

theorem eq_zero_of_ev [CharZero D] {x : DorrohExt D} (h : ∀ i, ev i x = 0) : x = 0 :=
  ext_ev fun i => by rw [h i, map_zero]

/-- The coordinates of `x` eventually agree with those of its periodic part. -/
theorem exists_tail (x : DorrohExt D) : ∃ N, ∀ i ≥ N, ev i x = cst D i (fst x) := by
  obtain ⟨N, hN⟩ := exists_eventually_eq_zero D x.snd
  exact ⟨N, fun i hi => by rw [ev_apply, hN i hi, add_zero]; rfl⟩

/-- The element with coordinates `f i` for `i < N` and `r i` for `i ≥ N`. -/
noncomputable def glue (N : ℕ) (f : ℕ → D) (r : R_221) : DorrohExt D :=
  Unitization.inl r + Unitization.inr
    (Finsupp.onFinset (Finset.range N) (fun i => if i < N then f i - cst D i r else 0)
      fun i hi => by
        by_contra h
        exact hi (ite_eq_right (by simpa using h)))

@[simp] theorem ev_glue (N : ℕ) (f : ℕ → D) (r : R_221) (i : ℕ) :
    ev i (glue N f r) = if i < N then f i else cst D i r := by
  rw [ev_apply]
  simp only [glue, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
    Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add,
    Finsupp.onFinset_apply, cst_apply]
  split_ifs <;> simp

@[simp] theorem fst_glue (N : ℕ) (f : ℕ → D) (r : R_221) : fst (glue N f r) = r :=
  add_zero r

theorem ev_surjective (i : ℕ) : Function.Surjective (ev (D := D) i) := fun d =>
  ⟨glue (i + 1) (fun _ => d) 0, by simp⟩

/-- `d` at coordinate `i`, zero elsewhere. -/
noncomputable def single (i : ℕ) (d : D) : DorrohExt D := Unitization.inr (Finsupp.single i d)

@[simp] theorem ev_single (i j : ℕ) (d : D) : ev j (single i d) = if i = j then d else 0 := by
  rw [ev_apply]
  simp [single, Finsupp.single_apply, eq_comm]

theorem mul_single [CharZero D] (x : DorrohExt D) (i : ℕ) (d : D) :
    x * single i d = single i (ev i x * d) :=
  ext_ev fun j => by
    rw [map_mul, ev_single, ev_single]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]

theorem single_eq_zero_iff {i : ℕ} {d : D} : single i d = 0 ↔ d = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [single, h]⟩
  simpa using congrArg (ev i) h

theorem exists_ev_ne_zero [CharZero D] {x : DorrohExt D} (hx : x ≠ 0) : ∃ i, ev i x ≠ 0 := by
  by_contra! h
  exact hx (eq_zero_of_ev h)

/-! ### Primes -/

/-- Every prime of `DorrohExt D` contains the kernel of a coordinate or of the projection to
`R_221`, and each element of that kernel is killed by an element outside the prime. -/
theorem exists_mul_eq_zero_of_isPrime [CharZero D] (P : Ideal (DorrohExt D)) [hP : P.IsPrime] :
    (∃ i, ∀ x, ev i x = 0 → ∃ s ∉ P, x * s = 0) ∨ ∀ x, fst x = 0 → ∃ s ∉ P, x * s = 0 := by
  by_cases h : ∃ i, single i 1 ∉ P
  · obtain ⟨i, hi⟩ := h
    exact .inl ⟨i, fun x hx => ⟨_, hi, by rw [mul_single, hx, zero_mul, single_eq_zero_iff]⟩⟩
  · push Not at h
    refine .inr fun x hx => ?_
    obtain ⟨N, hN⟩ := exists_tail x
    have hE : ∑ i ∈ Finset.range N, single i (1 : D) ∈ P := P.sum_mem fun i _ => h i
    refine ⟨1 - ∑ i ∈ Finset.range N, single i 1, fun hmem => hP.ne_top ?_, ?_⟩
    · rw [Ideal.eq_top_iff_one]
      simpa using P.add_mem hmem hE
    · refine eq_zero_of_ev fun n => ?_
      rw [map_mul, map_sub, map_one, map_sum]
      simp only [ev_single, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hn
      · rw [sub_self, mul_zero]
      · rw [hN n (by omega), hx, map_zero, zero_mul]

theorem ker_le_of_forall {T : Type*} [CommRing T] {P : Ideal (DorrohExt D)} [hP : P.IsPrime]
    {φ : DorrohExt D →+* T} (h : ∀ x, φ x = 0 → ∃ s ∉ P, x * s = 0) : RingHom.ker φ ≤ P :=
  fun x hx => by
    obtain ⟨s, hs, hxs⟩ := h x hx
    exact (hP.mem_or_mem (hxs ▸ P.zero_mem)).resolve_right hs

theorem ker_le_of_isPrime [CharZero D] (P : Ideal (DorrohExt D)) [P.IsPrime] :
    (∃ i, RingHom.ker (ev (D := D) i) ≤ P) ∨ RingHom.ker (fst (D := D)) ≤ P :=
  (exists_mul_eq_zero_of_isPrime P).imp (fun ⟨i, hi⟩ => ⟨i, ker_le_of_forall hi⟩)
    ker_le_of_forall

/-! ### Idempotents and zero divisors -/

variable [IsDomain D] [CharZero D]

theorem idempotents_eq :
    idempotents (DorrohExt D) = {x | ∀ i, ev i x = 0 ∨ ev i x = 1} := by
  ext x
  refine ⟨fun hx i => IsIdempotentElem.iff_eq_zero_or_one.mp (IsIdempotentElem.map hx (ev i)),
    fun hx => ext_ev fun i => ?_⟩
  rw [map_mul]
  rcases hx i with h | h <;> rw [h] <;> simp

theorem zeroDivisors_eq : zeroDivisors (DorrohExt D) = {x | ∃ i, ev i x = 0} := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨i, hi⟩ := exists_ev_ne_zero hy
    refine ⟨i, (mul_eq_zero.mp ?_).resolve_left hi⟩
    rw [← map_mul, hyx, map_zero]
  · rintro ⟨i, hi⟩
    exact ⟨single i 1, single_eq_zero_iff.not.mpr one_ne_zero, by
      rw [mul_comm, mul_single, hi, zero_mul, single_eq_zero_iff]⟩

end DorrohExt

end DartLean.R_221
