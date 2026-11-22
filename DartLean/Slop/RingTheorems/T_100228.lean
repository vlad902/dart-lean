module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Distributive.UniserialNoetherian
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

universe u

namespace DartLean

/-! # `T_100228` — a local FPF ring is uniform

**Citation** (`T_100228/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Proposition 3.1A.4 (under the standing right FPF hypothesis of §3.1A).

**Proof** (left-handed, Faith–Page 3.1A.2/3.1A.4).  If `I ⊓ K = 0` for left ideals `I, K`, the
module `M = R/I × R/K` is cyclic-by-two and faithful, so by FPF some `f : Mⁿ → R` is onto.
Writing a preimage of `1` in terms of the generators `(1̄, 0)`, `(0, 1̄)` gives
`1 = ∑ⱼ aⱼ cⱼ + ∑ⱼ bⱼ dⱼ` with `I cⱼ = 0` and `K dⱼ = 0`.  In a local ring one summand is a
unit, so `cⱼ` (or `dⱼ`) is a unit and `I = 0` (or `K = 0`).

**Statement vs. entry.** Same as the entry (left-handed form of DaRT's right-handed row). -/

variable {R : Type u} [Ring R]

open UniserialNoeth in
/-- In a left FPF local ring, two left ideals with zero intersection: one of them is zero. -/
theorem eq_bot_or_eq_bot_of_P_79_left_of_isLocalRing [IsLocalRing R] (hR : P_79.left R)
    (I K : Ideal R) (hIK : I ⊓ K = ⊥) : I = ⊥ ∨ K = ⊥ := by
  classical
  have hfaith : FaithfulSMul R ((R ⧸ I) × (R ⧸ K)) := by
    refine ⟨fun {r s} h ↦ ?_⟩
    have h1 := congrArg Prod.fst (h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1))
    have h2 := congrArg Prod.snd (h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1))
    rw [Prod.smul_fst, Prod.smul_fst, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Submodule.Quotient.eq] at h1
    rw [Prod.smul_snd, Prod.smul_snd, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Submodule.Quotient.eq] at h2
    have : r - s ∈ I ⊓ K := ⟨h1, h2⟩
    rw [hIK, Submodule.mem_bot, sub_eq_zero] at this
    exact this
  have : Module.Finite R (R ⧸ I) := Module.Finite.of_surjective I.mkQ I.mkQ_surjective
  have : Module.Finite R (R ⧸ K) := Module.Finite.of_surjective K.mkQ K.mkQ_surjective
  obtain ⟨n, f, hf⟩ := hR ((R ⧸ I) × (R ⧸ K)) inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  choose a ha using fun j ↦ Submodule.Quotient.mk_surjective I (v j).1
  choose b hb using fun j ↦ Submodule.Quotient.mk_surjective K (v j).2
  set e₁ : Fin n → (Fin n → (R ⧸ I) × (R ⧸ K)) := fun j ↦ Pi.single j (Submodule.Quotient.mk 1, 0)
  set e₂ : Fin n → (Fin n → (R ⧸ I) × (R ⧸ K)) := fun j ↦ Pi.single j (0, Submodule.Quotient.mk 1)
  have hvsum : v = ∑ j, (a j • e₁ j + b j • e₂ j) := by
    ext j : 1
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, e₁, e₂, Pi.single_apply,
      smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ext
    · simp [← Submodule.Quotient.mk_smul, ha]
    · simp [← Submodule.Quotient.mk_smul, hb]
  have h1 : IsUnit (∑ j, (a j * f (e₁ j) + b j * f (e₂ j))) := by
    have : f v = ∑ j, (a j * f (e₁ j) + b j * f (e₂ j)) := by
      rw [hvsum, map_sum]
      simp [map_add, map_smul]
    rw [← this, hv]
    exact isUnit_one
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum h1
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hj with hj | hj
  · left
    have hc : IsUnit (f (e₁ j)) := by
      by_contra hc
      exact not_isUnit_mul_left hc (a j) hj
    refine (Submodule.eq_bot_iff _).mpr fun i hi ↦ ?_
    have : i * f (e₁ j) = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      have : i • e₁ j = 0 := by
        have h0 : i • ((Submodule.Quotient.mk 1, 0) : (R ⧸ I) × (R ⧸ K)) = 0 := by
          rw [Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
            (Submodule.Quotient.mk_eq_zero I).mpr hi]
          rfl
        simp only [e₁, ← Pi.single_smul, h0, Pi.single_zero]
      rw [this, map_zero]
    exact (hc.mul_left_eq_zero).mp this
  · right
    have hc : IsUnit (f (e₂ j)) := by
      by_contra hc
      exact not_isUnit_mul_left hc (b j) hj
    refine (Submodule.eq_bot_iff _).mpr fun i hi ↦ ?_
    have : i * f (e₂ j) = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      have : i • e₂ j = 0 := by
        have h0 : i • ((0, Submodule.Quotient.mk 1) : (R ⧸ I) × (R ⧸ K)) = 0 := by
          rw [Prod.smul_mk, smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
            (Submodule.Quotient.mk_eq_zero K).mpr hi]
          rfl
        simp only [e₂, ← Pi.single_smul, h0, Pi.single_zero]
      rw [this, map_zero]
    exact (hc.mul_left_eq_zero).mp this

/-- **T_100228**: *left FPF ∧ local ⟹ left uniform.* -/
@[dart_ring_theorem]
theorem T_100228 : P_79.left R ∧ P_23 R → P_105.left R := by
  rintro ⟨hfpf, hloc⟩
  have : IsLocalRing R := hloc
  refine ⟨inferInstance, fun I K hI hK hIK ↦ ?_⟩
  rcases eq_bot_or_eq_bot_of_P_79_left_of_isLocalRing hfpf I K hIK with h | h
  · exact hI h
  · exact hK h

end DartLean
