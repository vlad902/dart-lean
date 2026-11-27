module

public import DartLean.Slop.RingTheorems.T_101307.Completion
public import DartLean.Slop.RingTheorems.T_101307.Exhaustion
public import DartLean.Slop.RingTheorems.T_101307.Nilpotence
public import DartLean.Slop.RingTheorems.T_106

@[expose] public section

/-! # One-sided self-injective left perfect rings are semiprimary

"ring is self-injective on the left or right AND ring is perfect on the left ===> ring is
semiprimary".  Both cases reduce to `PerfectSelfInjective.semiprimary_of_perfect`: a left
self-injective ring that is perfect on either side is semiprimary (for right self-injective `R`,
apply it to `Rᵐᵒᵖ`, which is then right perfect).

Baer extension makes the quotient by the right annihilator of the finite right Loewy layers
complete for their annihilator filtration. Ordered T-nilpotence and a nested-coset argument
give a nilpotent radical in this quotient. The finite right Loewy layers then stabilize,
and perfectness forces the stable layer to be the whole ring.

Under right perfectness the layers are exhausted by using left self-injectivity to put the left
socle inside the right socle: if the right layers stabilize at the annihilator of `J^n`, a left
socle element above this layer annihilates `J^(n+1)` on the right, a contradiction.
-/

namespace DartLean

open MulOpposite

namespace PerfectSelfInjective

private theorem perfect_of_surjective {R A : Type*} [Ring R] [Ring A]
    (f : R →+* A) (hf : Function.Surjective f) (hp : P_82.left R) : P_82.left A := by
  have : RingHomSurjective f := ⟨hf⟩
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hp.1
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hj := JacobsonQuotient.jacobson_eq_map f
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) :=
    JacobsonQuotient.isSemisimpleRing_quotient_jacobson f
  refine ⟨inferInstanceAs (IsArtinianRing (A ⧸ Ring.jacobson A)), ?_⟩
  intro a ha
  choose b hb hab using fun n =>
    (Ideal.mem_map_iff_of_surjective f hf).mp (hj ▸ ha n)
  obtain ⟨n, hn⟩ := hp.2 b hb
  refine ⟨n, ?_⟩
  have heq : (List.ofFn (fun i : Fin (n + 1) => b i)).map f =
      List.ofFn (fun i : Fin (n + 1) => a i) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => hab i)
  rw [← heq, ← map_list_prod, hn, map_zero]

/-- Either handedness of perfectness forces radical nilpotence in a left self-injective ring. -/
theorem semiprimary_of_perfect {R : Type*} [Ring R] (hsi : P_80.left R)
    (hp : P_82.left R ∨ P_82.right R) : P_20 R := by
  have hsp := T_106 hp
  have hsl : P_24 R := hsp.1
  let π : R →+* Quotient R := Ideal.Quotient.mk (base R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hperf : P_82.left (Quotient R) ∨ P_82.right (Quotient R) := by
    rcases hp with hl | hr
    · exact Or.inl (perfect_of_surjective π hπ hl)
    · apply Or.inr
      exact perfect_of_surjective π.op (fun x => by
        obtain ⟨a, ha⟩ := hπ x.unop
        exact ⟨op a, congrArg op ha⟩) hr
  have hsep (a : Quotient R) (ha : ∀ n, a ∈ quotFiltration R n) : a = 0 := by
    have h := (Submodule.mem_iInf _).mpr ha
    rw [quotFiltration_iInf_eq_bot] at h
    exact h
  obtain ⟨n, hn⟩ := exists_pow_eq_bot_of_complete (quotFiltration R)
    (quotFiltration_antitone R) hsep (pow_jacobson_le_quotFiltration hsl)
    (exists_quotFiltration_le_jacobson hsp) (exists_compatible_quotient_representative hsi) hperf
  have hpow : Ring.jacobson R ^ n ≤ base R := by
    rw [jacobson_quotient_eq_map hsl, ← Ideal.map_pow_of_surjective π hπ] at hn
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := Ideal.mem_map_of_mem π hx
    rw [hn] at h
    exact h
  have hstable : leftLayer R (n + 1) = leftLayer R n := by
    apply le_antisymm ?_ (leftLayer_monotone R (Nat.le_succ n))
    intro a ha
    apply (mem_leftLayer R).mpr
    intro x hx
    exact (mem_filtration R).mp (base_le_filtration R (n + 1) (hpow hx)) a ha
  have htop := eq_top_of_stable_layer hsi hp (leftLayer R n)
    (fun _ => mem_leftLayer R) (fun _ => hstable ▸ mem_leftLayer R)
  have h1 : (1 : R) ∈ leftLayer R n := htop ▸ Submodule.mem_top
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hsl
  refine ⟨IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R),
    ⟨n, eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr ?_⟩⟩
  simpa using (mem_leftLayer R).mp h1 x hx

end PerfectSelfInjective

/-- One-sided self-injective left perfect rings are semiprimary. -/
@[dart_ring_theorem]
theorem T_101307 {R : Type*} [Ring R] : (P_80.left R ∨ P_80.right R) ∧ P_82.left R → P_20 R
  | ⟨.inl hsi, hp⟩ => PerfectSelfInjective.semiprimary_of_perfect hsi (Or.inl hp)
  | ⟨.inr hsi, hp⟩ => (SymmetricRingProperty.symmetric_iff R P_20).mpr
    (PerfectSelfInjective.semiprimary_of_perfect (R := Rᵐᵒᵖ) hsi
      (Or.inr ((RingProperty.left_iff_right_op R).mp hp)))

/-- One-sided self-injective right perfect rings are semiprimary. -/
theorem T_101307_right {R : Type*} [Ring R] :
    (P_80.left R ∨ P_80.right R) ∧ P_82.right R → P_20 R :=
  fun ⟨hsi, hp⟩ => (SymmetricRingProperty.symmetric_iff R P_20).mpr
    (T_101307 (R := Rᵐᵒᵖ) ⟨hsi.symm.imp (RingProperty.right_iff_left_op R).1
      (RingProperty.left_iff_right_op R).1, hp⟩)

end DartLean
