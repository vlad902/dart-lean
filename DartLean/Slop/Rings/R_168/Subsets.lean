module

public import DartLean.Slop.Rings.R_168.Def
public import DartLean.Slop.Rings.R_168.Properties
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_168_nilpotents_eq : nilpotents R_168 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_168_singularIdeal_eq : singularIdeal R_168 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_168_isLeftNonsingular

@[dart_ring_fact]
theorem R_168_singularIdeal_op_eq : singularIdeal R_168ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (isLeftNonsingular_of_isReduced inferInstance)

/-- DART's `SUBSET_000001` (Jacobson radical) for `RING_000168`: `{0}`.  If `x ∈ J`, then
`1 + 3x` is a unit, so each coordinate `1 + 3xₙ` is `±1`, forcing `xₙ = 0`. -/
@[dart_ring_fact]
theorem R_168_jacobson_eq : Ring.jacobson R_168 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine R_168.eq_zero_of_ev fun n => ?_
  have h := R_168.isUnit_ev ((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) 3) n
  simp only [map_add, map_one, map_mul, map_ofNat] at h
  omega

/-- DART's `SUBSET_000008` (left socle) for `RING_000168`: `{0}` (`not_P_100_left_R_168`). -/
@[dart_ring_fact]
theorem R_168_socle_eq : Ring.socle R_168 = ⊥ := not_not.mp not_P_100_left_R_168

/-- DART's `SUBSET_000007` (right socle) for `RING_000168`: `{0}`; `R_168` is commutative. -/
@[dart_ring_fact]
theorem R_168_socle_op_eq : Ring.socle R_168ᵐᵒᵖ = ⊥ := by
  rw [socle_op_eq_map_toOpposite, R_168_socle_eq, Ideal.map_bot]

/-- The idempotents of the eventually-constant integer sequences are the `0/1` sequences. -/
theorem R_168_mem_idempotents_iff (x : R_168) :
    x ∈ idempotents R_168 ↔ ∀ i, x.val i = 0 ∨ x.val i = 1 :=
  isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℤ) _

/-- `idempotents R_168` as a set (`R_168_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_168_idempotents_eq :
    (idempotents R_168 : Set R_168) = {x : R_168 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun y => R_168_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_168_units_eq : units R_168 = {x | ∀ n, x.val n = 1 ∨ x.val n = -1} := by
  ext x
  constructor
  · intro hx n
    have : IsUnit (x.val n) := (hx : IsUnit x).map
      ((Pi.evalRingHom (fun _ : ℕ => ℤ) n).comp (Subring.subtype evConstIntSubring))
    simpa [Int.isUnit_iff] using this
  · intro h
    refine IsUnit.of_mul_eq_one x (Subtype.ext (funext fun n => ?_))
    change x.val n * x.val n = 1
    rcases h n with h | h <;> simp [h]

@[dart_ring_fact]
theorem R_168_zeroDivisors_eq : zeroDivisors R_168 = {x | ∃ n, x.val n = 0} := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp (fun h => hy (Subtype.ext h) : y.val ≠ 0)
    refine ⟨n, ?_⟩
    have h1 : y.val n * x.val n = 0 := congrFun (congrArg Subtype.val hyx) n
    exact (mul_eq_zero.mp h1).resolve_left hn
  · rintro ⟨n, hn⟩
    refine ⟨⟨Pi.single n 1, mem_evConstIntSubring.mpr ⟨0, n + 1, fun i hi => ?_⟩⟩, ?_, ?_⟩
    · exact Pi.single_eq_of_ne (by omega) _
    · intro h
      have h1 : (Pi.single n (1 : ℤ) : ℕ → ℤ) n = (0 : ℕ → ℤ) n :=
        congrFun (congrArg Subtype.val h) n
      simp at h1
    · refine Subtype.ext (funext fun i => ?_)
      change (Pi.single n (1 : ℤ) : ℕ → ℤ) i * x.val i = 0
      by_cases hi : i = n
      · subst hi; simp [hn]
      · simp [hi]

end DartLean
