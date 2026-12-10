module

public import DartLean.Slop.Rings.R_43.Socle
public import DartLean.Slop.Rings.R_43.Subsets
public import DartLean.Slop.RingProperties.P_179.Elementwise

@[expose] public section

open TrivSqZeroExt

namespace DartLean

namespace R_43

/-- The `p`-component of `M = ⨁_p ℤ/p`. -/
noncomputable def ev (p : Nat.Primes) : R_43M →+ ZMod (p : ℕ) :=
  DFinsupp.evalAddMonoidHom (β := fun p : Nat.Primes => ZMod (p : ℕ)) p

/-- An element of `M` killed by a prime `q` is supported at `q`. -/
theorem eq_single_of_zsmul_eq_zero {q : Nat.Primes} {x : R_43M} (hx : ((q : ℕ) : ℤ) • x = 0) :
    x = R_43M.single q (ev q x) := by
  refine DFinsupp.ext fun p => ?_
  by_cases hpq : p = q
  · subst hpq
    exact (DirectSum.of_eq_same (β := fun p : Nat.Primes => ZMod (p : ℕ)) p (ev p x)).symm
  · rw [R_43M.single, DirectSum.of_eq_of_ne (β := fun p : Nat.Primes => ZMod (p : ℕ)) q p _
      (fun h => hpq h)]
    have : Fact (p : ℕ).Prime := ⟨p.property⟩
    have h1 : ev p (((q : ℕ) : ℤ) • x) = 0 := by rw [hx, map_zero]
    have h2 : ((q : ℕ) : ZMod (p : ℕ)) * ev p x = 0 := by
      rw [map_zsmul, zsmul_eq_mul] at h1
      simpa using h1
    have h3 : ((q : ℕ) : ZMod (p : ℕ)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd))
    exact (mul_eq_zero.mp h2).resolve_left h3

end R_43

/-- **`R_43` is left mininjective.**  `R = ℤ ⋉ M` is commutative, its minimal ideals lie in the
socle `0 ⋉ M` and are `R·(0, m)` with `m ≠ 0` killed by a prime `q`; then `m` is supported at the
single prime `q` (as is any `t` with `q t = 0`), so `(0, t) = (0, m) · (k, 0)` for a suitable
integer `k`.  Hence `l(a) ⊆ l(b)` forces `b ∈ aR` (Nicholson–Yousif Lemma 2.1). -/
theorem R_43.exists_eq_mul (a : TrivSqZeroExt ℤ R_43M)
    (ha : IsAtom (Ideal.span ({a} : Set (TrivSqZeroExt ℤ R_43M))))
    (b : TrivSqZeroExt ℤ R_43M) (hb : ∀ x : TrivSqZeroExt ℤ R_43M, x * a = 0 → x * b = 0) :
    ∃ c : TrivSqZeroExt ℤ R_43M, b = a * c := by
  have hsoc : a ∈ Ring.socle (TrivSqZeroExt ℤ R_43M) := by
    have : Ideal.span {a} ≤ Ring.socle (TrivSqZeroExt ℤ R_43M) := by
      rw [socle_eq_sSup_atoms]; exact le_sSup ha
    exact this (Ideal.mem_span_singleton_self a)
  have hfst : TrivSqZeroExt.fst a = 0 := by
    have h : a ∈ (Ring.socle R_43 : Set R_43) := hsoc
    rw [R_43_socle_eq] at h
    exact h
  have hane : a ≠ 0 := fun h => ha.1 (by rw [h]; exact Ideal.span_singleton_eq_bot.2 rfl)
  obtain ⟨m, rfl⟩ : ∃ m : R_43M, a = inr m :=
    ⟨a.snd, TrivSqZeroExt.ext (by simp [hfst]) (by simp)⟩
  have hm : m ≠ 0 := fun h => hane (by rw [h]; exact TrivSqZeroExt.inr_zero _)
  obtain ⟨n, q, hn, hq⟩ := R_43.exists_prime_killed_multiple hm
  -- `m` itself is killed by `q`
  have hatom : IsAtom (Ideal.span {(inr (n • m) : TrivSqZeroExt ℤ R_43M)}) :=
    R_43.isAtom_span_inr hn hq
  have hle : Ideal.span {(inr (n • m) : TrivSqZeroExt ℤ R_43M)} ≤ Ideal.span {inr m} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨inl n, by rw [TrivInt.mul_inr, fst_inl]⟩
  have heq := (ha.le_iff.1 hle).resolve_left hatom.1
  have hmem : (inr m : TrivSqZeroExt ℤ R_43M) ∈ Ideal.span {(inr (n • m) : TrivSqZeroExt ℤ R_43M)} :=
    heq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [TrivInt.mul_inr] at hr
  have hqm : ((q : ℕ) : ℤ) • m = 0 := by
    have : m = TrivSqZeroExt.fst r • n • m := by
      simpa using (congrArg TrivSqZeroExt.snd hr).symm
    rw [this, smul_comm _ (TrivSqZeroExt.fst r), hq, smul_zero]
  -- the annihilator condition applied to `(q, 0)`
  have h0 : (inl ((q : ℕ) : ℤ) : TrivSqZeroExt ℤ R_43M) * inr m = 0 := by
    rw [TrivInt.mul_inr, fst_inl, hqm, TrivSqZeroExt.inr_zero]
  have hb0 := hb _ h0
  have hs := congrArg TrivSqZeroExt.fst hb0
  have ht := congrArg TrivSqZeroExt.snd hb0
  rw [fst_mul, fst_inl, fst_zero] at hs
  have hbs : b.fst = 0 := by
    have hqne : (((q : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast q.property.ne_zero
    exact (mul_eq_zero.mp hs).resolve_left hqne
  rw [TrivInt.snd_mul', snd_inl, smul_zero, add_zero, fst_inl, snd_zero] at ht
  -- both `m` and `b.snd` are supported at `q`
  have e1 := R_43.eq_single_of_zsmul_eq_zero hqm
  have e2 := R_43.eq_single_of_zsmul_eq_zero ht
  have hc : R_43.ev q m ≠ 0 := by
    intro h; rw [h] at e1; exact hm (e1.trans (R_43M.single_eq_zero_iff.2 rfl))
  generalize R_43.ev q m = c at e1 hc
  generalize R_43.ev q b.snd = d at e2
  refine ⟨inl ((d * c⁻¹).val : ℤ), ?_⟩
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_inr, hbs, zero_mul]
  · rw [TrivInt.snd_mul', fst_inr, snd_inl, smul_zero, zero_add, snd_inr, fst_inl]
    have : Fact (q : ℕ).Prime := ⟨q.property⟩
    conv_lhs => rw [e2]
    conv_rhs => rw [e1]
    rw [R_43.single_zsmul]
    congr 1
    rw [zsmul_eq_mul]
    simp [mul_assoc, inv_mul_cancel₀ hc]

@[dart_ring_property]
theorem P_179_left_R_43 : P_179.left R_43 :=
  P_179_left_iff_elementwise.2 fun a ha b hb => R_43.exists_eq_mul a ha b hb

/-- **`R_43` is right mininjective**: it is commutative, so this is `P_179_left_R_43`
transported along `R_43 ≃+* R_43ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_179_right_R_43 : P_179.right R_43 :=
  P_179_transfer (RingEquiv.toOpposite R_43) P_179_left_R_43

end DartLean
