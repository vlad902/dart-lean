module

public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2CentralInvolution

@[expose] public section

/-! # An atomless Boolean ring, and `MP_13` for `P_99`

`perSubring ⊆ 𝔽₂^ℕ` is the Boolean ring of sequences that factor through `n ↦ n mod 2ᵏ` for some
`k` (the `2`-power-periodic sequences, i.e. the clopen algebra of `ℤ₂`).  It is **atomless**: a
nonzero `x` of period `2ᵏ` with `x m = 1` strictly dominates `x · [n ≡ m (mod 2ᵏ⁺¹)]`.  So its socle
is `0`, and so is the socle of `R_100208 = ∏_ℕ perSubring` (`PiSocle.socle_le_pi`).

Evaluating each factor at `0` is a surjection `R_100208 ↠ 𝔽₂^ℕ` whose kernel is idempotent
(`R_100208` is Boolean), so the completion of `R_100208` along it is `𝔽₂^ℕ`,
whose socle `⊕_ℕ 𝔽₂` is not finitely
generated.  Hence `MP_13` fails for `P_99` (finitely generated socle). -/

universe u

namespace DartLean

namespace R_100207

theorem mod_mod_of_le {n m k K : ℕ} (hkK : k ≤ K) (h : n % 2 ^ K = m % 2 ^ K) :
    n % 2 ^ k = m % 2 ^ k := by
  have hd : 2 ^ k ∣ 2 ^ K := pow_dvd_pow 2 hkK
  rw [← Nat.mod_mod_of_dvd n hd, h, Nat.mod_mod_of_dvd m hd]

/-- Sequences `ℕ → 𝔽₂` that factor through `n ↦ n mod 2ᵏ` for some `k`. -/
def perSubring : Subring (ℕ → ZMod 2) where
  carrier := {f | ∃ k : ℕ, ∀ n m, n % 2 ^ k = m % 2 ^ k → f n = f m}
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨max k l, fun n m h => by
      simp only [Pi.add_apply]
      rw [hk n m (mod_mod_of_le (le_max_left k l) h), hl n m (mod_mod_of_le (le_max_right k l) h)]⟩
  mul_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨max k l, fun n m h => by
      simp only [Pi.mul_apply]
      rw [hk n m (mod_mod_of_le (le_max_left k l) h), hl n m (mod_mod_of_le (le_max_right k l) h)]⟩
  neg_mem' := by
    rintro f ⟨k, hk⟩
    exact ⟨k, fun n m h => by simp only [Pi.neg_apply]; rw [hk n m h]⟩

end R_100207

/-- **R_100207**: the atomless Boolean ring of `2`-power-periodic `𝔽₂`-sequences. -/
abbrev R_100207 : Type := R_100207.perSubring

namespace R_100207

theorem mul_self (x : R_100207) : x * x = x :=
  Subtype.ext (funext fun n => DartLean.GroupAlgebraF2.sq_mul_self (x.val n))

theorem two_pow_mod_ne (m k : ℕ) : (m + 2 ^ k) % 2 ^ (k + 1) ≠ m % 2 ^ (k + 1) := by
  intro h
  have h1 : 2 ^ k % 2 ^ (k + 1) = 0 % 2 ^ (k + 1) :=
    Nat.ModEq.add_left_cancel' m (by simpa [Nat.ModEq] using h)
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)),
    Nat.zero_mod] at h1
  exact (pow_pos (by norm_num : 0 < 2) k).ne' h1

/-- `R_100207` has no minimal ideals. -/
theorem not_isAtom (I : Ideal R_100207) : ¬ IsAtom I := by
  intro hI
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI.1
  obtain ⟨k, hk⟩ := x.property
  have hm : ∃ m, x.val m ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Subtype.ext (funext h))
  obtain ⟨m, hm⟩ := hm
  let δ : R_100207 := ⟨fun n => if n % 2 ^ (k + 1) = m % 2 ^ (k + 1) then 1 else 0,
    ⟨k + 1, fun n n' h => by simp only [h]⟩⟩
  have hlt : Ideal.span {δ * x} < I := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem I).mpr (I.mul_mem_left δ hxI))
      fun heq => ?_
    have hx : x ∈ Ideal.span {δ * x} := heq ▸ hxI
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    have h1 := congrFun (congrArg Subtype.val hr) (m + 2 ^ k)
    have hδ : δ.val (m + 2 ^ k) = 0 := by simp [δ, two_pow_mod_ne m k]
    have hper : x.val (m + 2 ^ k) = x.val m := hk _ _ (by simp)
    change r.val (m + 2 ^ k) * (δ.val (m + 2 ^ k) * x.val (m + 2 ^ k)) = x.val (m + 2 ^ k) at h1
    rw [hδ, hper] at h1
    exact hm (by simpa using h1.symm)
  have hbot := hI.2 _ hlt
  have hmem : δ * x ∈ Ideal.span {δ * x} := Ideal.mem_span_singleton_self _
  rw [hbot, Submodule.mem_bot] at hmem
  apply hm
  have := congrFun (congrArg Subtype.val hmem) m
  change (if m % 2 ^ (k + 1) = m % 2 ^ (k + 1) then (1 : ZMod 2) else 0) * x.val m = 0 at this
  simpa using this

end R_100207

theorem R_100207_socle_eq : Ring.socle R_100207 = ⊥ := by
  rw [socle_eq_sSup_atoms]
  exact sSup_eq_bot.mpr fun I hI => absurd hI (R_100207.not_isAtom I)

theorem not_P_100_left_R_100207 : ¬ P_100.left R_100207 := fun h => h R_100207_socle_eq

/-- **R_100208**: the product `∏_ℕ R_100207`. -/
abbrev R_100208 : Type := ℕ → R_100207

theorem R_100208_socle_eq : Ring.socle R_100208 = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have h := PiSocle.socle_le_pi (R := fun _ : ℕ => R_100207) hx
  funext i
  have hi : x i ∈ Ring.socle R_100207 := h i
  rw [R_100207_socle_eq, Submodule.mem_bot] at hi
  exact hi

theorem P_99_left_R_100208 : P_99.left R_100208 := by
  change (Ring.socle R_100208).FG
  rw [R_100208_socle_eq]
  exact Submodule.fg_bot

namespace R_100207

/-- `𝔽₂^ℕ` does not have finitely generated socle. -/
theorem not_P_99_left_pi : ¬ P_99.left (ℕ → ZMod 2) := fun h => by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin := PiSocle.finite_support_of_fg_socle (R := fun _ : ℕ => ZMod 2) h
  have huniv : {i : ℕ | Ring.socle (ZMod 2) ≠ ⊥} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [(socle_eq_top_iff_isSemisimpleRing (ZMod 2)).2 inferInstance]
    exact top_ne_bot
  rw [huniv] at hfin
  exact Set.infinite_univ (α := ℕ) hfin

/-- Evaluate every factor at `0`. -/
def evalZero : R_100208 →+* (ℕ → ZMod 2) :=
  RingHom.pi fun i => ((Pi.evalRingHom _ 0).comp perSubring.subtype).comp (Pi.evalRingHom _ i)

theorem evalZero_surjective : Function.Surjective evalZero := fun c =>
  ⟨fun i => ⟨fun _ => c i, ⟨0, fun _ _ _ => rfl⟩⟩, rfl⟩

end R_100207

end DartLean
