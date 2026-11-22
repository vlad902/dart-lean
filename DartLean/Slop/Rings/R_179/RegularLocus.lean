module

public import DartLean.Slop.Rings.R_179.Def
public import DartLean.Slop.Idealization.NilKernelTransfer
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Rings.R_100204.Def

@[expose] public section

/-!
# The regular locus of `R_179 = ∏_{n ≥ 1} ℤ/2ⁿ`

`Reg(R_179) = D(e₀)`, where `e₀ = Pi.single 0 1` is the coordinate idempotent of the factor
`ℤ/2 = 𝔽₂`.  The single prime `P₀ = ker(R_179 → 𝔽₂)` avoiding `e₀` has `(R_179)_{P₀} ≅ 𝔽₂`, a
field.  Every prime `P ∋ e₀` is singular: `x = (2^(n - ⌊n/2⌋))ₙ` squares to zero, and `s x = 0`
forces `s³ (1 - e₀) = 0` (in `ℤ/2ⁿ`, `n ≥ 2`, `s·2^(n-⌊n/2⌋) = 0` gives `2^⌊n/2⌋ ∣ s`, and
`3⌊n/2⌋ ≥ n`), so `s ∈ P` since `1 - e₀ ∉ P`.  Hence `x/1 ≠ 0` is a nonzero nilpotent of `R_P`.

So `Reg` is open (J-1) and nonempty (J-0 holds: `D(e₀)` is a nonempty open subset of `Reg`).
-/

namespace DartLean

namespace R_179

/-- The coordinate idempotent of the `ℤ/2` factor. -/
def e0 : R_179 := Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1

/-- The square-zero witness `x = (2^(n - ⌊n/2⌋))` with `n = i + 1`. -/
def xw : R_179 := fun i => (2 : ZMod (2 ^ (i + 1))) ^ ((i + 1) - (i + 1) / 2)

theorem pow_two_eq_zero {n m : ℕ} (h : n ≤ m) : (2 : ZMod (2 ^ n)) ^ m = 0 := by
  have : ((2 ^ m : ℕ) : ZMod (2 ^ n)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 h)
  simpa using this

theorem xw_mul_self : xw * xw = 0 := by
  funext i
  change (2 : ZMod (2 ^ (i + 1))) ^ ((i + 1) - (i + 1) / 2) *
    (2 : ZMod (2 ^ (i + 1))) ^ ((i + 1) - (i + 1) / 2) = 0
  rw [← pow_add]
  exact pow_two_eq_zero (by omega)

/-- In `ℤ/2ⁿ` with `n ≥ 2`, `a · 2^(n - ⌊n/2⌋) = 0` forces `a³ = 0`. -/
theorem cube_eq_zero {n : ℕ} (hn : 2 ≤ n) {a : ZMod (2 ^ n)}
    (ha : a * (2 : ZMod (2 ^ n)) ^ (n - n / 2) = 0) : a ^ 3 = 0 := by
  rw [← ZMod.natCast_zmod_val a] at ha ⊢
  have h1 : ((a.val * 2 ^ (n - n / 2) : ℕ) : ZMod (2 ^ n)) = 0 := by simpa using ha
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hsplit : 2 ^ n = 2 ^ (n / 2) * 2 ^ (n - n / 2) := by
    rw [← pow_add]; congr 1; omega
  have h1' : 2 ^ (n / 2) * 2 ^ (n - n / 2) ∣ a.val * 2 ^ (n - n / 2) := hsplit ▸ h1
  have h2 : 2 ^ (n / 2) ∣ a.val :=
    Nat.dvd_of_mul_dvd_mul_right (by positivity) h1'
  have h3 : 2 ^ n ∣ a.val ^ 3 :=
    (Nat.pow_dvd_pow 2 (by omega : n ≤ n / 2 * 3)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h2 3)
  have : ((a.val ^ 3 : ℕ) : ZMod (2 ^ n)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
  rw [← Nat.cast_pow]
  exact this

theorem cube_mul_eq_zero {s : R_179} (hs : s * xw = 0) : s ^ 3 * (1 - e0) = 0 := by
  funext i
  have hi := congrFun hs i
  change s i * (2 : ZMod (2 ^ (i + 1))) ^ ((i + 1) - (i + 1) / 2) = 0 at hi
  change s i ^ 3 * (1 - Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i) = 0
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · rw [cube_eq_zero (by omega) hi, zero_mul]

theorem e0_mul_self : e0 * e0 = e0 := by
  funext i
  change Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i *
    Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i =
    Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i
  rcases eq_or_ne i 0 with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- Every element of `R_179` is killed by `e₀` modulo `ℤ/2`-data: `e₀ x = x₀ e₀` and `x₀ ∈ 𝔽₂`,
so `e₀ x ∈ {0, e₀}`. -/
theorem e0_mul_eq (x : R_179) : e0 * x = 0 ∨ e0 * x = e0 := by
  have hx0 : ∀ a : ZMod (2 ^ (0 + 1)), a = 0 ∨ a = 1 := by decide
  rcases hx0 (x 0) with h | h
  · left
    funext i
    change Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i * x i = 0
    rcases eq_or_ne i 0 with rfl | hi
    · simp [h]
    · simp [Pi.single_eq_of_ne hi]
  · right
    funext i
    change Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i * x i =
      Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [h]
    · simp [Pi.single_eq_of_ne hi]

/-- **The regular locus of `R_179` is `D(e₀)`.** -/
theorem regularLocus_eq :
    regularLocus R_179 = (PrimeSpectrum.basicOpen e0 : Set (PrimeSpectrum R_179)) := by
  ext P
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hreg he
    refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero P xw xw_mul_self
      (fun s hs hsx => ?_) hreg
    have h1 : (1 - e0) ∉ P.asIdeal := fun h =>
      P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        simpa using P.asIdeal.add_mem h he))
    have h3 : s ^ 3 * (1 - e0) ∈ P.asIdeal := by
      rw [cube_mul_eq_zero hsx]; exact P.asIdeal.zero_mem
    rcases P.isPrime.mem_or_mem h3 with h | h
    · exact hs (P.isPrime.mem_of_pow_mem 3 h)
    · exact h1 h
  · intro he
    refine NilKernel.mem_regularLocus_of_forall_exists_mul_eq_zero P fun x hx => ⟨e0, he, ?_⟩
    rcases e0_mul_eq x with h | h
    · exact h
    · exact absurd (h ▸ P.asIdeal.mul_mem_left e0 hx) he

/-- The regular locus of `R_179` is nonempty: the kernel of the projection onto `ℤ/2` avoids
`e₀`. -/
theorem basicOpen_e0_nonempty :
    (PrimeSpectrum.basicOpen e0 : Set (PrimeSpectrum R_179)).Nonempty := by
  have : Fact (Nat.Prime (2 ^ (0 + 1))) := ⟨Nat.prime_two⟩
  let f : R_179 →+* ZMod (2 ^ (0 + 1)) := Pi.evalRingHom (fun i : ℕ => ZMod (2 ^ (i + 1))) 0
  refine ⟨⟨RingHom.ker f, RingHom.ker_isPrime f⟩, ?_⟩
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  change f e0 ∉ ({0} : Set _)
  change Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 0 1 0 ≠ 0
  simp

/-- **`R_179` is J-0** (`PROP_000142`): `D(e₀)` is a nonempty open subset of the regular locus.
Stated under a neutral name (not `P_142_R_179`) because the recorded DART verdict for
this cell is the opposite. -/
theorem isJ0 : P_142 R_179 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum R_179), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R_179
  exact ⟨_, PrimeSpectrum.isOpen_basicOpen, basicOpen_e0_nonempty, regularLocus_eq.symm.subset⟩

end R_179

end DartLean
