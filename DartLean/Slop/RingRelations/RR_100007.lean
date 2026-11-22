module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_150.Def
public import DartLean.Slop.NCAdicCompletion.Comparison
public import DartLean.Slop.Completion.CompletionBaseChange
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

/-! # `RING_000150` (10-adic numbers) `COMPLETION_OF` `RING_000001` (`ℤ`)

`R_150 = ℤ_2 × ℤ_5` is the `(10)`-adic completion of `ℤ`: the CRT splitting of completions
(`NCAdicCompletion.piEquivOfCofinal`, `(10) = (2) ⊓ (5)` with `(2) ⊔ (5) = ⊤`) reduces it to the
`(p)`-adic completion of `ℤ`, which is `ℤ_[p]` levelwise (`ℤ ⧸ pⁿ ≅ ℤ_[p] ⧸ pⁿ`). Not a DaRT row;
proposed upstream as a witness for `METAPROP_000013` refutations. -/

namespace DartLean

namespace CompletionOf_R_150

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

theorem map_span_le : (Ideal.span {(p : ℤ)}).map (Int.castRingHom ℤ_[p]) ≤ maximalIdeal ℤ_[p] := by
  rw [Ideal.map_span, Set.image_singleton, PadicInt.maximalIdeal_eq_span_p]
  simp

/-- `ℤ` completed at `(p)` is `ℤ_[p]`. -/
noncomputable def intAdicEquiv : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ ≃+* ℤ_[p] :=
  (adicCompletionEquivOfLevelwise (Int.castRingHom ℤ_[p]) (map_span_le p) fun n =>
    bijective_level _ (map_span_le p) n
      (fun y => ⟨(PadicInt.appr y n : ℤ), by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, eq_intCast,
          Int.cast_natCast, ← neg_sub]
        exact neg_mem (PadicInt.appr_spec n y)⟩)
      (fun x hx => by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, eq_intCast,
          ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_int_le_pow_iff_dvd] at hx
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact_mod_cast hx)).trans
    (AdicCompletion.ofAlgEquiv (maximalIdeal ℤ_[p])).symm.toRingEquiv

/-- The two prime factors of `10`. -/
def P : Fin 2 → Ideal ℤ := ![Ideal.span {2}, Ideal.span {5}]

theorem P_sup (i j : Fin 2) (hij : i ≠ j) : P i ⊔ P j = ⊤ := by
  have h25 : Ideal.span {(2 : ℤ)} ⊔ Ideal.span {5} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨-4, Ideal.mem_span_singleton.2 ⟨-2, by norm_num⟩, 5, Ideal.mem_span_singleton_self 5,
      by norm_num⟩
  fin_cases i <;> fin_cases j <;> simp_all [P, sup_comm]

theorem le_P (i : Fin 2) : Ideal.span {(10 : ℤ)} ≤ P i := by
  fin_cases i <;> simp only [P] <;>
    exact Ideal.span_singleton_le_span_singleton.2 (by norm_num)

theorem cofinal (n : ℕ) : (⨅ i, P i ^ n) ≤ Ideal.span {(10 : ℤ)} ^ n := by
  intro x hx
  rw [Ideal.mem_iInf] at hx
  have h2 := hx 0
  have h5 := hx 1
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h2 h5
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    show (10 : ℤ) ^ n = 2 ^ n * 5 ^ n by rw [← mul_pow]; norm_num]
  exact (IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))).mul_dvd h2 h5

/-- `ℤ` completed at `(10)` is `ℤ_2 × ℤ_5`. -/
noncomputable def equiv : NCAdicCompletion (Ideal.span {(10 : ℤ)}) ℤ ≃+* ℤ_[2] × ℤ_[5] :=
  (NCAdicCompletion.piEquivOfCofinal P _ P_sup le_P fun n => ⟨n, cofinal n⟩).trans <|
    (RingEquiv.piFinTwo fun i => NCAdicCompletion (P i) ℤ).trans <|
      RingEquiv.prodCongr ((NCAdicCompletion.equivAdicCompletion _).trans (intAdicEquiv 2))
        ((NCAdicCompletion.equivAdicCompletion _).trans (intAdicEquiv 5))

end CompletionOf_R_150

/-- `RING_000150` (10-adic numbers, `ℤ_2 × ℤ_5`) `COMPLETION_OF` `RING_000001` (`ℤ`), at the
proper ideal `(10)`. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100007 : CompletionOf R_150 R_1 := by
  refine ⟨(Ideal.span {(10 : ℤ)} : Ideal ℤ), inferInstance, ?_, ⟨CompletionOf_R_150.equiv.symm⟩⟩
  rw [Ne, Ideal.span_singleton_eq_top]
  decide +kernel

end DartLean
