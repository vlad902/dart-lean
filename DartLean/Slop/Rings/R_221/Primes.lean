module

public import DartLean.Slop.Rings.R_221.Coord
public import DartLean.RingProperties.P_116.Def
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

namespace DartLean

/-! # Primes and localizations of `RING_000221` (periodic integer sequences)

For a periodic `f` and `c : ℤ`, `R_221.levelInd f c` is the indicator idempotent of the level set
`{k | f k = c}`.  If `n` is a period of `f`, then `∏_{i<n} (1 - levelInd f (f i)) = 0`, so every
prime `P` misses some `levelInd f c`; since `levelInd f c * (f - c) = 0`, `f ≡ c (mod P)` and
`f / 1 = c / 1` in `R_P`.  Consequences:

* `R_221.intCast_surjective_quotient`: `ℤ → R_221 ⧸ P` is surjective;
* `R_221.isLocalization_atPrime_int`: `R_P` is the localization of `ℤ` at `P ∩ ℤ` (injectivity
  because `R_221` is `ℤ`-torsion-free);
* `R_221.isRegularLocalRing_localization`: hence every `R_P` (`ℤ_(p)` or `ℚ`) is a regular local
  ring.
-/

namespace R_221

/-- The indicator idempotent of the level set `{k | f k = c}`. -/
def levelInd (f : R_221) (c : ℤ) : R_221 :=
  ⟨fun k => if f.val k = c then 1 else 0, by
    obtain ⟨n, hn, hf⟩ := f.property
    exact ⟨n, hn, fun k => by
      change (if f.val (k + n) = c then (1 : ℤ) else 0) = if f.val k = c then 1 else 0
      rw [hf k]⟩⟩

@[simp] theorem ev_levelInd (f : R_221) (c : ℤ) (k : ℕ) :
    ev k (levelInd f c) = if ev k f = c then 1 else 0 := rfl

theorem levelInd_mul_sub (f : R_221) (c : ℤ) : levelInd f c * (f - c) = 0 :=
  eq_zero_of_ev fun k => by
    simp only [map_mul, map_sub, map_intCast, ev_levelInd, Int.cast_id]
    split_ifs with h <;> simp [h]

/-- **Key lemma**: every prime misses the indicator of some level set of `f`. -/
theorem exists_levelInd_notMem (P : Ideal R_221) [hP : P.IsPrime] (f : R_221) :
    ∃ c : ℤ, levelInd f c ∉ P := by
  obtain ⟨n, hn, hf⟩ := f.property
  have hprod : ∏ i ∈ Finset.range n, (1 - levelInd f (f.val i)) = 0 :=
    eq_zero_of_ev fun k => by
      rw [map_prod]
      refine Finset.prod_eq_zero (i := k % n) (Finset.mem_range.mpr (Nat.mod_lt _ hn)) ?_
      have : f.val (k % n) = f.val k := level_apply_mod (n := n) hf k
      rw [this, map_sub, map_one, ev_levelInd, ev_apply]; simp
  have hmem : ∏ i ∈ Finset.range n, (1 - levelInd f (f.val i)) ∈ P := hprod ▸ P.zero_mem
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨f.val i, fun he => hP.ne_top ((Ideal.eq_top_iff_one P).mpr ?_)⟩
  simpa using P.add_mem hi he

/-- Every element is congruent to an integer modulo a prime, witnessed by an idempotent. -/
theorem exists_intCast_sub_mem (P : Ideal R_221) [P.IsPrime] (f : R_221) :
    ∃ c : ℤ, ∃ e ∉ P, e * (f - c) = 0 ∧ f - c ∈ P := by
  obtain ⟨c, hc⟩ := exists_levelInd_notMem P f
  refine ⟨c, levelInd f c, hc, levelInd_mul_sub f c, ?_⟩
  have h0 : levelInd f c * (f - c) ∈ P := (levelInd_mul_sub f c) ▸ P.zero_mem
  exact (Ideal.IsPrime.mem_or_mem inferInstance h0).resolve_left hc

/-- `ℤ → R_221 ⧸ P` is surjective for every prime `P`. -/
theorem intCast_surjective_quotient (P : Ideal R_221) [P.IsPrime] :
    Function.Surjective (Int.castRingHom (R_221 ⧸ P)) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, -, -, -, hc⟩ := exists_intCast_sub_mem P f
  refine ⟨c, ?_⟩
  rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk P), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  rw [← neg_mem_iff, neg_sub]
  exact hc

/-- `R_221 ⧸ P` is a finitely generated ring. -/
theorem finiteType_quotient (P : Ideal R_221) [P.IsPrime] :
    Algebra.FiniteType ℤ (R_221 ⧸ P) :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (R_221 ⧸ P))
    fun x => by
      obtain ⟨c, hc⟩ := intCast_surjective_quotient P x
      exact ⟨c, by rw [Algebra.ofId_apply, eq_intCast]; exact hc⟩

/-- `R_P` is the localization of `ℤ` at the prime `P ∩ ℤ`. -/
theorem isLocalization_atPrime_int (P : Ideal R_221) [P.IsPrime] :
    IsLocalization.AtPrime (Localization.AtPrime P) (P.comap (Int.castRingHom R_221)) := by
  have hcast : ∀ n : ℤ,
      algebraMap ℤ (Localization.AtPrime P) n = algebraMap R_221 (Localization.AtPrime P) n :=
    fun n => by
    rw [eq_intCast, map_intCast]
  have hunit : ∀ s : R_221, s ∉ P → IsUnit (algebraMap R_221 (Localization.AtPrime P) s) :=
    fun s hs =>
    IsLocalization.map_units (Localization.AtPrime P) (⟨s, hs⟩ : P.primeCompl)
  have hcong : ∀ f : R_221, ∃ c : ℤ, algebraMap R_221 (Localization.AtPrime P) f =
      algebraMap R_221 (Localization.AtPrime P) c ∧ f - c ∈ P := by
    intro f
    obtain ⟨c, e, he, hec, hc⟩ := exists_intCast_sub_mem P f
    refine ⟨c, ?_, hc⟩
    have h : algebraMap R_221 (Localization.AtPrime P) e *
        algebraMap R_221 (Localization.AtPrime P) (f - c) = 0 := by
      rw [← map_mul, hec, map_zero]
    rw [← sub_eq_zero, ← map_sub]
    exact (hunit e he).mul_right_eq_zero.mp h
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨y, hy⟩
    rw [hcast]
    exact hunit _ hy
  · intro z
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj P.primeCompl z
    obtain ⟨cr, hr, -⟩ := hcong r
    obtain ⟨cs, hs, hsP⟩ := hcong s
    have hcs : (cs : R_221) ∉ P := fun h => s.property (by simpa using P.add_mem hsP h)
    refine ⟨⟨cr, ⟨cs, hcs⟩⟩, ?_⟩
    rw [hcast, hcast, ← hr, ← hs]
    exact hz
  · intro x y hxy
    rw [hcast, hcast] at hxy
    obtain ⟨⟨t, ht⟩, htxy⟩ :=
      (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hxy
    have hxy' : x = y := by
      by_contra hne
      refine ht ?_
      have : t = 0 := eq_zero_of_ev fun k => by
        have := congrArg (ev k) htxy
        simp only [map_mul, map_intCast, Int.cast_id] at this
        have h2 : ev k t * (x - y) = 0 := by rw [mul_sub, this, sub_self]
        rcases mul_eq_zero.mp h2 with h | h
        · simpa using h
        · exact absurd (sub_eq_zero.mp h) hne
      rw [this]
      exact P.zero_mem
    exact ⟨1, by rw [hxy']⟩

/-- Every localization of `R_221` at a prime is a regular local ring (`ℤ_(p)` or `ℚ`). -/
theorem isRegularLocalRing_localization (P : Ideal R_221) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have := isLocalization_atPrime_int P
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv
      (M := (P.comap (Int.castRingHom R_221)).primeCompl)
      (T := (P.comap (Int.castRingHom R_221)).primeCompl)
      (Localization.AtPrime (P.comap (Int.castRingHom R_221))) (Localization.AtPrime P)
      (RingEquiv.refl ℤ) (by simp))

end R_221

end DartLean
