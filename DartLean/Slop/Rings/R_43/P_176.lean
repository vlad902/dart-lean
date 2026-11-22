module

public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.Rings.R_43.Socle

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-! # `RING_000043` is semi-Noetherian (`PROP_000176`)

By the commutative criterion `P_176_of_forall_exists_maximal_mul_ne` it suffices to find, for each
nonzero ideal `N`, a maximal ideal `𝔪` with `𝔪 N ≠ N`.  The maximal ideals used are
`𝔪_p = pℤ ⋉ M`.

* If some `x ∈ N` has `x.fst ≠ 0`, take a prime `p ∤ x.fst`: then `x ∉ 𝔪_p ⊇ 𝔪_p N`.
* Otherwise `N ⊆ 0 ⋉ M`; pick `x ∈ N` with a nonzero `p`-component.  Every element of `𝔪_p N` has
  zero `p`-component (`(a, m)(0, n) = (0, a n)` with `p ∣ a`), so `x ∉ 𝔪_p N`.

(This replaces the planned "`J` semisimple + extension closure" route: it is shorter.) -/

namespace R_43

/-- Local shorthand: the underlying `TrivSqZeroExt` type of `R_43` (definitionally `R_43`). -/
local notation "T" => TrivSqZeroExt ℤ R_43M

/-- The `p`-component of `M = ⨁_p ℤ/p`. -/
noncomputable def comp (p : Nat.Primes) : R_43M →+ ZMod (p : ℕ) :=
  DFinsupp.evalAddMonoidHom (β := fun p : Nat.Primes => ZMod (p : ℕ)) p

theorem eq_zero_of_comp {m : R_43M} (h : ∀ p, comp p m = 0) : m = 0 :=
  DFinsupp.ext (β := fun p : Nat.Primes => ZMod (p : ℕ)) h

/-- `T → ℤ/p`, `(a, m) ↦ a mod p`. -/
noncomputable def φ (p : Nat.Primes) : T →+* ZMod (p : ℕ) :=
  (Int.castRingHom (ZMod (p : ℕ))).comp (TrivInt.fstR R_43M)

theorem φ_surjective (p : Nat.Primes) : Function.Surjective (φ p) := fun z =>
  ⟨inl (z.val : ℤ), by simp [φ]⟩

/-- `𝔪_p = pℤ ⋉ M`. -/
noncomputable abbrev m (p : Nat.Primes) : Ideal T := RingHom.ker (φ p)

theorem m_isMaximal (p : Nat.Primes) : (m p).IsMaximal := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  exact RingHom.ker_isMaximal_of_surjective _ (φ_surjective p)

theorem mem_m {p : Nat.Primes} {x : T} : x ∈ m p ↔ ((p : ℕ) : ℤ) ∣ x.fst := by
  change ((x.fst : ℤ) : ZMod (p : ℕ)) = 0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem exists_maximal_mul_ne (N : Ideal T) (hN : N ≠ ⊥) :
    ∃ m : Ideal T, m.IsMaximal ∧ m * N ≠ N := by
  by_cases hfst : ∃ x ∈ N, x.fst ≠ 0
  · obtain ⟨x, hxN, hx⟩ := hfst
    obtain ⟨p, hp⟩ := R_43.exists_prime_not_dvd x.fst hx
    refine ⟨m p, m_isMaximal p, fun h => hp (mem_m.mp ?_)⟩
    have hx' : x ∈ m p * N := by rw [h]; exact hxN
    exact Ideal.mul_le_left (I := m p) (J := N) hx'
  · push Not at hfst
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hsnd : x.snd ≠ 0 := fun h => hx0 (TrivSqZeroExt.ext (hfst x hxN) h)
    obtain ⟨p, hp⟩ : ∃ p, comp p x.snd ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hsnd (eq_zero_of_comp hc)
    refine ⟨m p, m_isMaximal p, fun h => hp ?_⟩
    have key : ∀ y ∈ m p * N, comp p y.snd = 0 := by
      intro y hy
      refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun y z hy hz => ?_)
      · rw [TrivInt.snd_mul', hfst b hb, zero_smul, add_zero, map_zsmul, zsmul_eq_mul]
        obtain ⟨k, hk⟩ := mem_m.mp ha
        rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_mul]
      · rw [snd_add, map_add, hy, hz, add_zero]
    have hx' : x ∈ m p * N := by rw [h]; exact hxN
    exact key x hx'

end R_43

/-- **`RING_000043` is (left) semi-Noetherian** (`PROP_000176`). -/
@[dart_ring_property]
theorem P_176_left_R_43 : P_176.left R_43 :=
  P_176_of_forall_exists_maximal_mul_ne (R := TrivSqZeroExt ℤ R_43M) R_43.exists_maximal_mul_ne

end DartLean
