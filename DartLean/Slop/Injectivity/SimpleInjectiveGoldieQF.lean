module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingTheorems.T_463
public import DartLean.Slop.RingTheorems.T_417
public import DartLean.Slop.RingTheorems.T_78
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # Simple-injective rings with ACC on annihilators and essential socle

Shared groundwork from W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge
Tracts in Math. 158 (2003), Theorems 6.44 and 8.5, stated left-handedly (the mirror of the book).

* `isEssential_leftAnnihilator_of_mem_jacobson` — in a left mininjective ring with essential left
  socle, `J ⊆ Z(_R R)`: N-Y Theorem 2.21(c) gives `Sl ⊆ Sr`, so `Sl J = 0`.
* `P_19_of_P_107_left_of_P_24` — **left simple-injective ∧ ACC on left annihilators ∧ essential
  left socle ∧ semilocal ⟹ quasi-Frobenius**: `J ⊆ Z` is nilpotent (Mewborn–Winton), so `R` is
  semiprimary; Baba–Oshiro (`T_463`) makes it left self-injective, and Rutter (`T_417`) with
  `T_78` gives QF.
-/

namespace SimpleInjectiveQF

open MulOpposite MinInjKasch

variable {R : Type u} [Ring R]

/-- **N-Y Theorem 2.21(c) (mirrored) in the form `Sl · J = 0`**: in a left mininjective ring the
left socle is killed on the right by `J` (each minimal left ideal `Rk` has `kR` minimal, and `J`
kills minimal right ideals). -/
theorem socle_mul_eq_zero (hmi : MinInjective R) {j s : R} (hj : j ∈ Ring.jacobson R)
    (hs : s ∈ Ring.socle R) : s * j = 0 := by
  have hle : Ring.socle R ≤ leftAnnihilator ({j} : Set R) := by
    refine TauCeti.socle_le fun p hp => fun x hx => ?_
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul]
    have hatom : IsAtom (Ideal.span ({x} : Set R)) := by
      have hpat := isSimpleModule_iff_isAtom.1 hp
      rw [(hpat.le_iff.1 (span_singleton_le_iff.2 hx)).resolve_left (span_singleton_ne_bot hx0)]
      exact hpat
    have h := jacobson_mul_eq_zero_of_isAtom (R := Rᵐᵒᵖ)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj) (isAtom_op hmi hatom)
    rw [← op_mul] at h
    exact op_injective (h.trans op_zero.symm)
  simpa using hle hs

/-- In a left mininjective ring with essential left socle, `J ⊆ Z(_R R)`. -/
theorem isEssential_leftAnnihilator_of_mem_jacobson (hmi : MinInjective R) (h101 : P_101.left R)
    {j : R} (hj : j ∈ Ring.jacobson R) : IsEssential (leftAnnihilator ({j} : Set R)) :=
  IsEssential.mono (fun s hs => by simpa using socle_mul_eq_zero hmi hj hs) h101

/-- **Mewborn–Winton**: with ACC on left annihilators, an element with essential left annihilator
lies in `J` (the left singular ideal is nilpotent). -/
theorem mem_jacobson_of_isEssential (h89 : P_89.left R) {x : R}
    (hx : IsEssential (leftAnnihilator ({x} : Set R))) : x ∈ Ring.jacobson R := by
  have hnil := isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
    (I := singularSubmodule R R)
    (fun a ha r => mem_singularSubmodule_self.2
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.1 ha) r))
    (fun a ha => mem_singularSubmodule_self.1 ha)
  obtain ⟨n, hn⟩ := hnil
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine IsNilpotent.isUnit_one_add ⟨n, ?_⟩
  have hyx : y * x ∈ singularSubmodule R R :=
    Submodule.smul_mem _ y (mem_singularSubmodule_self.2 hx)
  have := pow_mem_pow_of_mem hyx n
  rw [hn] at this
  simpa using this

/-- In a left mininjective ring with ACC on left annihilators and essential left socle, `J` is
nilpotent. -/
theorem isNilpotent_jacobson (hmi : MinInjective R) (h89 : P_89.left R) (h101 : P_101.left R) :
    IsNilpotent (Ring.jacobson R) :=
  isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
    (fun _ ha r => Ideal.mul_mem_right r _ ha)
    (fun _ ha => isEssential_leftAnnihilator_of_mem_jacobson hmi h101 ha)

/-- **Left simple-injective ∧ ACC on left annihilators ∧ essential left socle ∧ semilocal ⟹ QF**
(the mirror of N-Y Theorem 8.5 / 6.44). -/
theorem P_19_of_P_107_left_of_P_24 (h107 : P_107.left R) (h89 : P_89.left R)
    (h101 : P_101.left R) (h24 : P_24 R) : P_19 R := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hsp : IsSemiprimaryRing R :=
    ⟨hss, isNilpotent_jacobson (minInjective_of_P_107 h107) h89 h101⟩
  have h80 : P_80.left R := T_463 ⟨hsp, h107⟩
  have h63 : P_63.right R := T_417_mirror ⟨h89, pInjective_of_injective h80⟩
  have : IsArtinianRing Rᵐᵒᵖ := h63
  exact T_78.2 ⟨(inferInstance : IsNoetherianRing Rᵐᵒᵖ), h80⟩

end SimpleInjectiveQF

end DartLean
