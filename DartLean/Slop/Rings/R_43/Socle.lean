module

public import DartLean.Slop.Socle.MinIdealSocle
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.Rings.R_43.Def
public import DartLean.Slop.Idealization.TrivialExtensionBezout
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.GroupTheory.GroupAction.Ring

@[expose] public section

namespace DartLean

/-! # The minimal ideals and the socle of `RING_000043`

`R_43 = ℤ ⋉ M` with `M = ⨁_{p prime} ℤ/p`.  For each prime `p` the ideal

```
K p = R ∙ (0, single p 1) = { (0, single p c) : c ∈ ℤ/p }
```

is a **minimal** ideal (its nonzero elements all generate it, because `ℤ/p` is a field), and the
`K p` are pairwise incomparable: `p` annihilates `K p` but not `K q` for `q ≠ p`.

That single computation feeds four DART cells for this ring: `PROP_000101` (essential socle,
true), `PROP_000099` (finitely generated socle, false), `PROP_000085` (finite uniform dimension,
false) and `PROP_000167` (torch, false — the unique minimal prime `0 ⋉ M` is not uniserial). -/

namespace R_43

open TrivSqZeroExt

/-- `n • single p x = single p (n • x)`. -/
theorem single_zsmul (n : ℤ) (p : Nat.Primes) (x : ZMod (p : ℕ)) :
    n • R_43M.single p x = R_43M.single p (n • x) :=
  (map_zsmul (DirectSum.of (fun p : Nat.Primes => ZMod (p : ℕ)) p) n x).symm

theorem single_zero (p : Nat.Primes) : R_43M.single p 0 = 0 := map_zero _

theorem inr_single_zero (p : Nat.Primes) :
    (inr (R_43M.single p 0) : TrivSqZeroExt ℤ R_43M) = 0 := by
  rw [single_zero]
  exact TrivSqZeroExt.inr_zero _

/-- The minimal ideal at the prime `p`. -/
noncomputable def K (p : Nat.Primes) : Ideal (TrivSqZeroExt ℤ R_43M) :=
  Ideal.span {inr (R_43M.single p 1)}

theorem mem_K_iff {p : Nat.Primes} {x : TrivSqZeroExt ℤ R_43M} :
    x ∈ K p ↔ ∃ c : ZMod (p : ℕ), x = inr (R_43M.single p c) := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨((TrivSqZeroExt.fst r : ℤ) : ZMod (p : ℕ)), ?_⟩
    rw [← hr, TrivInt.mul_inr, single_zsmul]
    congr 2
    rw [zsmul_eq_mul, mul_one]
  · rintro ⟨c, rfl⟩
    have : (inr (R_43M.single p c) : TrivSqZeroExt ℤ R_43M)
        = inl ((c.val : ℤ)) * inr (R_43M.single p 1) := by
      rw [TrivInt.mul_inr, fst_inl, single_zsmul]
      congr 2
      rw [zsmul_eq_mul, mul_one]
      push_cast
      simp
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem K_le_kerIdeal (p : Nat.Primes) : K p ≤ kerIdeal ℤ R_43M := by
  intro x hx
  obtain ⟨c, rfl⟩ := mem_K_iff.mp hx
  exact TrivInt.mem_kerIdeal_iff_fst.mpr (fst_inr _ _)

theorem inr_single_ne_zero {p : Nat.Primes} {c : ZMod (p : ℕ)} (hc : c ≠ 0) :
    (inr (R_43M.single p c) : TrivSqZeroExt ℤ R_43M) ≠ 0 := fun h => by
  have := congrArg TrivSqZeroExt.snd h
  rw [snd_inr, snd_zero] at this
  exact hc (R_43M.single_eq_zero_iff.mp this)

theorem K_ne_bot (p : Nat.Primes) : K p ≠ ⊥ := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  intro h
  have hmem : (inr (R_43M.single p 1) : TrivSqZeroExt ℤ R_43M) ∈ K p :=
    Ideal.mem_span_singleton_self _
  rw [h, Ideal.mem_bot] at hmem
  exact inr_single_ne_zero (p := p) (c := 1) one_ne_zero hmem

/-- **`K p` is a minimal ideal**: any nonzero element `(0, single p c)` has `c` invertible in the
field `ℤ/p`, so it regenerates `K p`. -/
theorem isAtom_K (p : Nat.Primes) : IsAtom (K p) := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  refine ⟨K_ne_bot p, fun I hI => ?_⟩
  by_contra hIbot
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
  obtain ⟨c, rfl⟩ := mem_K_iff.mp (hI.le hxI)
  have hc : c ≠ 0 := fun h => hx0 (by rw [h, inr_single_zero])
  obtain ⟨d, hd⟩ : ∃ d : ZMod (p : ℕ), d * c = 1 := by
    refine ⟨c⁻¹, ?_⟩
    exact inv_mul_cancel₀ (a := c) hc
  have hgen : (inr (R_43M.single p 1) : TrivSqZeroExt ℤ R_43M) ∈ I := by
    have : (inr (R_43M.single p 1) : TrivSqZeroExt ℤ R_43M)
        = inl ((d.val : ℤ)) * inr (R_43M.single p c) := by
      rw [TrivInt.mul_inr, fst_inl, single_zsmul]
      congr 2
      rw [zsmul_eq_mul]
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id, hd]
    rw [this]
    exact Ideal.mul_mem_left _ _ hxI
  exact absurd (le_antisymm hI.le (by rw [K, Ideal.span_le, Set.singleton_subset_iff]; exact hgen))
    (ne_of_lt hI)

/-- `p` annihilates `K p`. -/
theorem zsmul_mem_K_eq_zero {p : Nat.Primes} {x : TrivSqZeroExt ℤ R_43M} (hx : x ∈ K p) :
    ((p : ℕ) : ℤ) • x = 0 := by
  obtain ⟨c, rfl⟩ := mem_K_iff.mp hx
  have h1 : ((p : ℕ) : ℤ) • (inr (R_43M.single p c) : TrivSqZeroExt ℤ R_43M)
      = inr (R_43M.single p (((p : ℕ) : ℤ) • c)) := by
    rw [← single_zsmul]
    exact (TrivSqZeroExt.inr_smul _ _ _).symm
  have h2 : (((p : ℕ) : ℤ) • c) = 0 := by
    rw [zsmul_eq_mul]; push_cast; rw [ZMod.natCast_self, zero_mul]
  rw [h1, h2, inr_single_zero]

/-- `p` does **not** annihilate `K q` for a different prime `q`, so `K q ≰ K p`. -/
theorem K_not_le {p q : Nat.Primes} (hpq : p ≠ q) : ¬ K q ≤ K p := by
  have : Fact (Nat.Prime (q : ℕ)) := ⟨q.property⟩
  intro hle
  have hmem : (inr (R_43M.single q 1) : TrivSqZeroExt ℤ R_43M) ∈ K q :=
    Ideal.mem_span_singleton_self _
  have h0 := zsmul_mem_K_eq_zero (hle hmem)
  rw [show ((p : ℕ) : ℤ) • (inr (R_43M.single q 1) : TrivSqZeroExt ℤ R_43M)
      = inr (R_43M.single q (((p : ℕ) : ℤ) • (1 : ZMod (q : ℕ)))) by
    rw [← single_zsmul]; exact (TrivSqZeroExt.inr_smul _ _ _).symm] at h0
  refine inr_single_ne_zero (p := q) (c := ((p : ℕ) : ℤ) • (1 : ZMod (q : ℕ))) ?_ h0
  rw [zsmul_eq_mul, mul_one]
  intro hc
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  have hdvd : (q : ℕ) ∣ (p : ℕ) := by exact_mod_cast hc
  exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hdvd).symm)


/-! ### Torsion: every element of `M` is killed by some positive integer -/

/-- **Every element of `⨁_p ℤ/p` is torsion.**  Proved by `DirectSum.induction_on`, so no
`support` bookkeeping is needed.  Stated on the bare `DirectSum` so the induction principle's
instances line up; `exists_pos_zsmul_eq_zero` is the version for `R_43M`. -/
theorem exists_pos_zsmul_eq_zero' (m : DirectSum Nat.Primes fun p : Nat.Primes => ZMod (p : ℕ)) :
    ∃ d : ℕ, 0 < d ∧ ((d : ℤ)) • m = 0 := by
  induction m using DirectSum.induction_on with
  | zero => exact ⟨1, one_pos, by rw [Nat.cast_one, one_smul]⟩
  | of p x =>
    refine ⟨(p : ℕ), p.property.pos, ?_⟩
    have h2 : (((p : ℕ) : ℤ)) • x = 0 := by
      rw [zsmul_eq_mul]
      push_cast
      rw [ZMod.natCast_self, zero_mul]
    rw [← map_zsmul (DirectSum.of (fun p : Nat.Primes => ZMod (p : ℕ)) p) _ x, h2, map_zero]
  | add x y hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    push_cast
    rw [smul_add, mul_smul (a : ℤ) (b : ℤ) y, hb', smul_zero, add_zero,
      mul_comm (a : ℤ) (b : ℤ), mul_smul, ha', smul_zero]

theorem exists_pos_zsmul_eq_zero (m : R_43M) : ∃ d : ℕ, 0 < d ∧ ((d : ℤ)) • m = 0 :=
  exists_pos_zsmul_eq_zero' m

/-- `n • (0, m) = (0, n • m)`. -/
theorem zsmul_inr (n : ℤ) (m : R_43M) :
    n • (inr m : TrivSqZeroExt ℤ R_43M) = inr (n • m) :=
  (TrivSqZeroExt.inr_smul _ _ _).symm

/-! ### An element killed by a prime spans a minimal ideal -/

/-- **If `x ≠ 0` is killed by a prime `q`, then `R ∙ (0, x)` is a minimal ideal.**  Every nonzero
element of it is `(0, n • x)` with `q ∤ n`, and Bézout then recovers `x` from `n • x`. -/
theorem isAtom_span_inr {x : R_43M} (hx : x ≠ 0) {q : Nat.Primes}
    (hq : ((q : ℕ) : ℤ) • x = 0) :
    IsAtom (Ideal.span {(inr x : TrivSqZeroExt ℤ R_43M)}) := by
  refine isAtom_span_singleton_of_regenerates (fun h => hx (by
    have := congrArg TrivSqZeroExt.snd h
    rwa [snd_inr, snd_zero] at this)) ?_
  intro z hz hz0
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
  rw [TrivInt.mul_inr] at hr
  have hnx : TrivSqZeroExt.fst r • x ≠ 0 := by
    intro h
    refine hz0 ?_
    rw [← hr, h]
    exact TrivSqZeroExt.inr_zero _
  have hnd : ¬ (((q : ℕ) : ℤ) ∣ TrivSqZeroExt.fst r) := by
    rintro ⟨k, hk⟩
    refine hnx ?_
    rw [hk, mul_comm, mul_smul, hq, smul_zero]
  have hprime : Prime (((q : ℕ) : ℤ)) := Nat.prime_iff_prime_int.mp q.property
  obtain ⟨u, v, huv⟩ := (hprime.coprime_iff_not_dvd.mpr hnd).symm
  have hxu : u • (TrivSqZeroExt.fst r • x) = x := by
    rw [smul_smul]
    have h1 : u * TrivSqZeroExt.fst r = 1 - v * ((q : ℕ) : ℤ) := by linarith [huv]
    rw [h1, sub_smul, one_smul, mul_smul, hq, smul_zero, sub_zero]
  refine Ideal.mem_span_singleton'.mpr ⟨inl u, ?_⟩
  rw [← hr, TrivInt.mul_inr, fst_inl, hxu]

/-- **Every nonzero `m` has a nonzero integer multiple killed by a prime.**  Take the least
positive exponent `d` of `m` and a prime `q ∣ d`; then `(d/q) • m` works. -/
theorem exists_prime_killed_multiple {m : R_43M} (hm : m ≠ 0) :
    ∃ (n : ℤ) (q : Nat.Primes), n • m ≠ 0 ∧ ((q : ℕ) : ℤ) • (n • m) = 0 := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ((d : ℤ)) • m = 0 := exists_pos_zsmul_eq_zero m
  obtain ⟨hdpos, hdz⟩ := Nat.find_spec hex
  have hd1 : Nat.find hex ≠ 1 := by
    intro h
    rw [h, Nat.cast_one, one_smul] at hdz
    exact hm hdz
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨e, he⟩ := hqd
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [he] at hdpos; simp at hdpos
    · exact h
  have helt : e < Nat.find hex := by
    have h2 := hqp.two_le
    calc e = 1 * e := (one_mul e).symm
      _ < q * e := (Nat.mul_lt_mul_right hepos).mpr (by omega)
      _ = Nat.find hex := he.symm
  refine ⟨(e : ℤ), ⟨q, hqp⟩, ?_, ?_⟩
  · intro hc
    exact Nat.find_min hex helt ⟨hepos, hc⟩
  · rw [smul_smul, ← Int.natCast_mul, ← he]
    exact hdz

/-! ### The socle sits inside `0 ⋉ M`, and contains every `K p` -/

theorem exists_prime_not_dvd (n : ℤ) (hn : n ≠ 0) : ∃ p : Nat.Primes, ¬ (((p : ℕ) : ℤ) ∣ n) := by
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  refine ⟨⟨p, hp⟩, fun hdvd => ?_⟩
  have h2 : p ∣ n.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_natCast] at this
  have h3 : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h2
  omega

theorem mem_K_of_mul (z : TrivSqZeroExt ℤ R_43M) {p : Nat.Primes}
    (hp : ¬ (((p : ℕ) : ℤ) ∣ TrivSqZeroExt.fst z)) :
    z * inr (R_43M.single p 1) ∈ K p ∧ z * inr (R_43M.single p 1) ≠ 0 := by
  refine ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  rw [TrivInt.mul_inr, single_zsmul]
  refine inr_single_ne_zero ?_
  rw [zsmul_eq_mul, mul_one]
  intro hc
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  exact hp hc

/-- **The socle of `R_43` is contained in the square-zero ideal `0 ⋉ M`.** -/
theorem socle_le_kerIdeal : Ring.socle (TrivSqZeroExt ℤ R_43M) ≤ kerIdeal ℤ R_43M := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun A hA => ?_
  by_contra hAle
  obtain ⟨z, hzA, hz⟩ : ∃ z ∈ A, TrivSqZeroExt.fst z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hAle fun x hx => TrivInt.mem_kerIdeal_iff_fst.mpr (hc x hx)
  obtain ⟨p, hp⟩ := exists_prime_not_dvd _ hz
  obtain ⟨hmemK, hne⟩ := mem_K_of_mul z hp
  have hmem : z * inr (R_43M.single p 1) ∈ A ⊓ kerIdeal ℤ R_43M :=
    ⟨Ideal.mul_mem_right _ _ hzA, K_le_kerIdeal p hmemK⟩
  have hbot : A ⊓ kerIdeal ℤ R_43M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact hne hmem
  have heq : A ⊓ kerIdeal ℤ R_43M = A := by
    rcases lt_or_eq_of_le (inf_le_left : A ⊓ kerIdeal ℤ R_43M ≤ A) with hlt | heq
    · exact absurd (hA.2 _ hlt) hbot
    · exact heq
  exact hz (TrivInt.mem_kerIdeal_iff_fst.mp ((heq ▸ inf_le_right : A ≤ kerIdeal ℤ R_43M) hzA))

theorem K_le_socle (p : Nat.Primes) : K p ≤ Ring.socle (TrivSqZeroExt ℤ R_43M) := by
  rw [socle_eq_sSup_atoms]
  exact le_sSup (isAtom_K p)

end R_43

end DartLean
