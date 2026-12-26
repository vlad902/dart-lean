module

public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.RingProperties.P_108.Def
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # A locally FI-injective ring that is not simple-injective

`R_100219 = {(a, b) ∈ (ℕ → 𝔽₂) × ℤ/4 : aₙ ≡ b mod 2 for all n ≫ 0}`, a subring of
`(ℕ → 𝔽₂) × ℤ/4` (a pullback of the eventually-constant sequences over `𝔽₂` along `ℤ/4 → 𝔽₂`).

* **Globally not simple-injective** (`not_P_107_left_R_100219`).  The ideal `T = {x : x.2 ∈ {0, 2}}` maps
  onto the simple ideal `{0, (0, 2)}` by `f (a, b) = (0, b)`.  An extension would be
  multiplication by some `c`; testing on the idempotents `e k = (δₖ, 0) ∈ T` forces `c.1 = 0`, so
  `c.2 ∈ {0, 2}`, and then `f (0, 2) = (0, 2 c.2) = 0 ≠ (0, 2)`.
* **Every stalk is FI-injective** (`P_108_left_localization`).  If some `e k ∉ 𝔭` then
  `(R_100219)_𝔭 = 𝔽₂` (every `x` satisfies `x e k ∈ {0, e k}`); otherwise every `e k ∈ 𝔭`, so every
  `u N = (1_{≥ N}, 1) ∉ 𝔭`, and `x = g x.2` after multiplying by `u N`, so `(R_100219)_𝔭` is a
  quotient of `ℤ/4`.  Fields and quotients of `ℤ/4` are FI-injective (indeed self-injective).

So neither `P_108` (FI-injective) nor `P_107` (simple-injective, `T_159`) is a local property
(`MP_11`). -/

namespace DartLean.R_100219

/-- Reduction `ℤ/4 → 𝔽₂`. -/
def π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

theorem π_eq_zero : ∀ a : ZMod 4, π a = 0 → a = 0 ∨ a = 2 := by decide

theorem π_two : π 2 = 0 := by decide

/-- The subring `R_100219` of `(ℕ → 𝔽₂) × ℤ/4`: pairs whose sequence is eventually the
reduction of the second coordinate. -/
def S : Subring ((ℕ → ZMod 2) × ZMod 4) where
  carrier := {p | ∃ N, ∀ n, N ≤ n → p.1 n = π p.2}
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  one_mem' := ⟨0, fun n _ => by simp⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨0, fun n _ => by simp⟩
  neg_mem' := by
    rintro a ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp [hN n hn]⟩

end DartLean.R_100219

namespace DartLean

/-- **R_100219**: the eventually-constant `𝔽₂`-sequences with the limit lifted to `ℤ/4`. -/
abbrev R_100219 : Type := R_100219.S

end DartLean

namespace DartLean.R_100219

/-- `𝔪_∞ = {x : x.2 ∈ {0, 2}}`. -/
def T : Ideal R_100219 := RingHom.ker (π.comp ((RingHom.snd _ _).comp S.subtype))

theorem mem_T {x : R_100219} : x ∈ T ↔ π x.val.2 = 0 := Iff.rfl

/-- The element `(0, 2)`, spanning the simple ideal `f(T)`. -/
def c2 : R_100219 := ⟨(0, 2), ⟨0, fun _ _ => π_two.symm⟩⟩

/-- `f (a, b) = (0, b)` on `T`; it does not extend to `E`. -/
def f : T →ₗ[R_100219] R_100219 where
  toFun x := ⟨(0, x.val.val.2), ⟨0, fun n _ => by simpa using (mem_T.mp x.property).symm⟩⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem range_f {z : R_100219} (hz : z ∈ LinearMap.range f) : z = 0 ∨ z = c2 := by
  obtain ⟨x, rfl⟩ := hz
  rcases π_eq_zero _ (mem_T.mp x.property) with h | h
  · left; ext <;> simp [f, h]
  · right; ext <;> simp [f, h, c2]

theorem c2_mem : c2 ∈ LinearMap.range f :=
  ⟨⟨c2, mem_T.mpr π_two⟩, by ext <;> simp [f, c2]⟩

theorem c2_ne_zero : c2 ≠ 0 := fun h => by
  have : (2 : ZMod 4) = 0 := congrArg (fun x : R_100219 => x.val.2) h
  exact absurd this (by decide)

theorem isSimple_range : IsSimpleModule R_100219 (LinearMap.range f) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => c2_ne_zero (by simpa [h] using c2_mem), fun N hN => ?_⟩
  by_contra hne
  obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply (lt_iff_le_not_ge.mp hN).2
  intro z hz
  rcases range_f hz with rfl | rfl
  · exact N.zero_mem
  · rcases range_f (hN.le hyN) with rfl | rfl
    · exact absurd rfl hy0
    · exact hyN

/-- The idempotent `(δₖ, 0)`. -/
def e (k : ℕ) : R_100219 := ⟨(Pi.single k 1, 0), ⟨k + 1, fun n hn => by
  simp [show n ≠ k by omega]⟩⟩

theorem e_mem (k : ℕ) : e k ∈ T := mem_T.mpr (by simp [e])

end DartLean.R_100219

namespace DartLean

open R_100219 in
/-- `R_100219` is not (left) simple-injective. -/
theorem not_P_107_left_R_100219 : ¬ P_107.left R_100219 := by
  intro h
  obtain ⟨c, hc⟩ := (P_107_left_iff R_100219).mp h T f isSimple_range
  have h1 : ∀ k, c.val.1 k = 0 := fun k => by
    have := congrArg (fun x : R_100219 => x.val.1 k) (hc (e k) (e_mem k))
    simpa [f, e] using this.symm
  obtain ⟨N, hN⟩ := c.property
  have hπ : π c.val.2 = 0 := by rw [← hN N le_rfl, h1]
  have h2 : (2 : ZMod 4) = 2 * c.val.2 :=
    congrArg (fun x : R_100219 => x.val.2) (hc c2 (mem_T.mpr π_two))
  rcases π_eq_zero _ hπ with h0 | h0 <;> rw [h0] at h2 <;> exact absurd h2 (by decide)


end DartLean

namespace DartLean.R_100219

/-! ### Stalks -/

/-- A commutative ring that is a surjective image of `ℤ/4` is FI-injective (indeed self-injective). -/
theorem P_108_left_of_surjective {L : Type*} [CommRing L] (φ : ZMod 4 →+* L) (hφ : Function.Surjective φ) :
    P_108.left L := by
  intro T f _
  rw [extends_iff_eq_mulRight]
  have hodd : ∀ b : ZMod 4, b = 1 ∨ b = 3 → IsUnit (φ b) := by
    rintro b (rfl | rfl)
    · simp
    · exact IsUnit.of_mul_eq_one (φ 3) (by rw [← map_mul]; simpa using congrArg φ (by decide : (3 : ZMod 4) * 3 = 1))
  by_cases h1 : (1 : L) ∈ T
  · refine ⟨f ⟨1, h1⟩, fun x hx => ?_⟩
    have : (⟨x, hx⟩ : T) = x • (⟨1, h1⟩ : T) := by ext; simp
    rw [this, map_smul, smul_eq_mul]
  -- every element of `T` is `0` or `φ 2`
  have hT : ∀ x ∈ T, x = 0 ∨ x = φ 2 := by
    intro x hx
    obtain ⟨b, rfl⟩ := hφ x
    have key : ∀ b : ZMod 4, b = 0 ∨ b = 2 ∨ b = 1 ∨ b = 3 := by decide
    rcases key b with rfl | rfl | h | h
    · simp
    · simp
    · exact absurd (by simpa using T.mul_mem_left (↑((hodd b (Or.inl h)).unit⁻¹) : L) hx) h1
    · exact absurd (by simpa using T.mul_mem_left (↑((hodd b (Or.inr h)).unit⁻¹) : L) hx) h1
  by_cases h2 : φ 2 ∈ T
  · obtain ⟨j, hj⟩ := hφ (f ⟨φ 2, h2⟩)
    have h2j : φ (2 * j) = 0 := by
      have : (φ 2) • (⟨φ 2, h2⟩ : T) = 0 := by
        ext; simp [← map_mul, show (2 : ZMod 4) * 2 = 0 by decide]
      have := congrArg f this
      rw [map_smul, map_zero, smul_eq_mul, ← hj, ← map_mul] at this
      exact this
    -- choose `c` with `φ 2 * c = f (φ 2)`
    obtain ⟨c, hc⟩ : ∃ c : L, φ 2 * c = φ j := by
      have key : ∀ b : ZMod 4, b = 0 ∨ b = 2 ∨ b = 1 ∨ b = 3 := by decide
      rcases key j with rfl | rfl | h | h
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have : φ 2 = 0 := by
          rw [map_mul] at h2j
          exact (hodd j (Or.inl h)).mul_left_eq_zero.mp h2j
        refine ⟨0, ?_⟩
        rw [mul_zero, hj]
        have : (⟨φ 2, h2⟩ : T) = 0 := by ext; simpa using this
        rw [this, map_zero]
      · have : φ 2 = 0 := by
          rw [map_mul] at h2j
          exact (hodd j (Or.inr h)).mul_left_eq_zero.mp h2j
        refine ⟨0, ?_⟩
        rw [mul_zero, hj]
        have : (⟨φ 2, h2⟩ : T) = 0 := by ext; simpa using this
        rw [this, map_zero]
    refine ⟨c, fun x hx => ?_⟩
    rcases hT x hx with rfl | rfl
    · exact (f.map_zero).trans (zero_mul c).symm
    · rw [hc, hj]
  · refine ⟨0, fun x hx => ?_⟩
    rcases hT x hx with rfl | rfl
    · exact (f.map_zero).trans (zero_mul _).symm
    · exact absurd hx h2

/-- A field is FI-injective. -/
theorem P_108_left_of_isField {L : Type*} [CommRing L] (hL : IsField L) : P_108.left L := by
  intro T f _
  rw [extends_iff_eq_mulRight]
  let := hL.toField
  rcases Ideal.eq_bot_or_top T with rfl | rfl
  · exact ⟨0, fun x hx => by
      rw [Ideal.mem_bot] at hx; subst hx; exact (f.map_zero).trans (zero_mul _).symm⟩
  · refine ⟨f ⟨1, trivial⟩, fun x hx => ?_⟩
    have : (⟨x, hx⟩ : (⊤ : Ideal L)) = x • (⟨1, trivial⟩ : (⊤ : Ideal L)) := by ext; simp
    rw [this, map_smul, smul_eq_mul]

/-- The diagonal map `ℤ/4 → R_100219`, `b ↦ (π b, b)`. -/
def g : ZMod 4 →+* R_100219 where
  toFun b := ⟨(fun _ => π b, b), ⟨0, fun _ _ => rfl⟩⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem mul_e (x : R_100219) (k : ℕ) : x * e k = 0 ∨ x * e k = e k := by
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases this (x.val.1 k) with h | h
  · left; ext n
    · by_cases hn : n = k
      · subst hn; simp [e, h]
      · simp [e, hn]
    · simp [e]
  · right; ext n
    · by_cases hn : n = k
      · subst hn; simp [e, h]
      · simp [e, hn]
    · simp [e]

/-- `u N = (1_{≥ N}, 1)`; not in any prime containing every `e k` (`u_not_mem`). -/
def u (N : ℕ) : R_100219 :=
  ⟨(fun n => if N ≤ n then 1 else 0, 1), ⟨N, fun n hn => by simp [hn]⟩⟩

theorem u_succ (N : ℕ) : u N = u (N + 1) + e N := by
  ext n
  · rcases lt_trichotomy n N with h | rfl | h
    · simp [u, e, h.ne, show ¬ N ≤ n by omega]; omega
    · simp [u, e]
    · simp [u, e, h.ne', show N ≤ n by omega]; omega
  · simp [u, e]

theorem u_not_mem (𝔭 : Ideal R_100219) [𝔭.IsPrime] (he : ∀ k, e k ∈ 𝔭) :
    ∀ N, u N ∉ 𝔭
  | 0 => by
      have : u 0 = 1 := by ext n <;> simp [u]
      rw [this]; exact Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
  | N + 1 => fun h => u_not_mem 𝔭 he N (by rw [u_succ]; exact 𝔭.add_mem h (he N))

/-- Every localization of `R_100219` at a prime is FI-injective:
it is `𝔽₂` or a quotient of `ℤ/4`. -/
theorem P_108_left_localization (𝔭 : Ideal R_100219) [𝔭.IsPrime] :
    P_108.left (Localization.AtPrime 𝔭) := by
  set L := Localization.AtPrime 𝔭
  by_cases hk : ∃ k, e k ∉ 𝔭
  · obtain ⟨k, hk⟩ := hk
    have hu : IsUnit (algebraMap R_100219 L (e k)) :=
      IsLocalization.map_units L (⟨e k, hk⟩ : 𝔭.primeCompl)
    have h01 : ∀ x : R_100219,
        algebraMap R_100219 L x = 0 ∨ algebraMap R_100219 L x = 1 := fun x => by
      rcases mul_e x k with h | h
      · left
        have := congrArg (algebraMap R_100219 L) h
        rw [map_mul, map_zero] at this
        exact hu.mul_left_eq_zero.mp this
      · right
        have := congrArg (algebraMap R_100219 L) h
        rw [map_mul] at this
        exact hu.mul_eq_right.mp this
    have hz : ∀ z : L, z = 0 ∨ z = 1 := fun z => by
      obtain ⟨⟨a, s⟩, hzz⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
      simp only at hzz; subst hzz
      have hs1 : algebraMap R_100219 L s = 1 := by
        rcases h01 s with h | h
        · exact absurd (h ▸ IsLocalization.map_units L s) not_isUnit_zero
        · exact h
      rw [IsLocalization.mk'_eq_iff_eq_mul.mpr
        (by rw [hs1, mul_one] : algebraMap R_100219 L a = _ * _)]
      exact h01 a
    refine P_108_left_of_isField ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {z} hz0 => ⟨1, ?_⟩⟩
    rcases hz z with rfl | rfl
    · exact absurd rfl hz0
    · exact one_mul 1
  · push Not at hk
    have hx : ∀ x : R_100219,
        algebraMap R_100219 L x = algebraMap R_100219 L (g x.val.2) := fun x => by
      obtain ⟨N, hN⟩ := x.property
      refine (IsLocalization.eq_iff_exists 𝔭.primeCompl L).mpr ⟨⟨u N, u_not_mem 𝔭 hk N⟩, ?_⟩
      ext n
      · by_cases h : N ≤ n
        · simp [u, g, h, hN n h]
        · simp [u, g, h]
      · simp [u, g]
    refine P_108_left_of_surjective ((algebraMap R_100219 L).comp g) fun z => ?_
    obtain ⟨⟨a, s⟩, hzz⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
    simp only at hzz; subst hzz
    have hsu := IsLocalization.map_units L s
    have hπ : π s.val.val.2 ≠ 0 := fun h0 => by
      have hsq : s.val.val.2 * s.val.val.2 = 0 := by
        rcases π_eq_zero _ h0 with h | h <;> rw [h] <;> decide
      have : algebraMap R_100219 L s * algebraMap R_100219 L s = 0 := by
        rw [hx s, ← map_mul, ← map_mul, hsq, map_zero, map_zero]
      exact not_isUnit_zero (this ▸ hsu.mul hsu)
    have hinv : s.val.val.2 * s.val.val.2 = 1 := by
      have : ∀ b : ZMod 4, π b ≠ 0 → b * b = 1 := by decide
      exact this _ hπ
    refine ⟨a.val.2 * s.val.val.2, ?_⟩
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, hx a, hx s]
    simp only [RingHom.comp_apply, ← map_mul, mul_assoc, hinv, mul_one]

instance : Nontrivial R_100219 := ⟨⟨0, c2, c2_ne_zero.symm⟩⟩

end DartLean.R_100219
