module

public import DartLean.Slop.Completion.AdicCompleteQuotient
public import DartLean.Slop.CommutativeAlgebra.MarotFinite
public import DartLean.Slop.Excellence.MoriNagata
public import DartLean.Slop.Excellence.NagataTheorem
public import DartLean.Slop.Excellence.N2Japanese

@[expose] public section

/-! # Marot's lifting theorem: the ideal-adic completion of a Nagata ring is Nagata

J. Marot, *Sur les anneaux universellement japonais*, Bull. Soc. Math. France **103** (1975)
103–111.

* `isN2_of_isAdicComplete_of_forall_quotient` — the core of **Proposition 2.1**: a Noetherian
  domain `B`, `𝔟`-adically complete, with `B ⧸ p` N-2 for every prime `p ⊇ 𝔟` and for every prime
  `p ≠ 0`, is N-2.  The integral closure `B'` of `B` in a finite extension is Noetherian (Lemma 1.2,
  `isNoetherianRing_integralClosure_of_forall_isN2`), its prime quotients `B' ⧸ P` with
  `P ⊇ 𝔟 B'` are finite over `B` (Lemma 1.1, `finite_quotient_integralClosure_of_isN2`), and then
  `finite_of_isPrecomplete_of_forall_isPrime` (`DartLean/Slop/CommutativeAlgebra/MarotFinite.lean`) makes `B'` finite.
* `isN2_quotient_of_isAdicComplete` — **Proposition 2.3**, in the form "every `A ⧸ P` is N-2":
  Noetherian induction on `P`.
* `P_139_adicCompletion` / `isNoetherianRing_adicCompletion` — **Proposition 3.3**: the `I`-adic
  completion of a Noetherian universally Japanese ring is Noetherian and universally Japanese.
  The last step is Nagata's theorem (`P_139_of_isN2_quotient`, Stacks 0334).

Marot's Lemma 1.2 (`isNoetherianRing_integralClosure_of_forall_isN2`, `DartLean/Slop/Excellence/MoriNagata.lean`)
and Nagata's theorem (`DartLean/Slop/Excellence/NagataTheorem.lean`) are proved.
-/

namespace DartLean

universe u

/-! ### Transport of N-2 along quotient identifications -/

/-- `(A ⧸ P) ⧸ q ≃+* A ⧸ (q ∩ A)`. -/
noncomputable def quotientQuotientComapEquiv {A : Type u} [CommRing A] (P : Ideal A)
    (q : Ideal (A ⧸ P)) : (A ⧸ P) ⧸ q ≃+* A ⧸ q.comap (Ideal.Quotient.mk P) :=
  (Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q).symm).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact q.zero_mem))

/-- A domain which is a quotient of a universally Japanese ring is N-2. -/
theorem isN2_of_surjective_of_P_139 {R A : Type u} [CommRing R] [CommRing A] [IsDomain A]
    (hR : P_139 R) (f : R →+* A) (hf : Function.Surjective f) : IsN2 A := by
  obtain ⟨_, hJ⟩ := hR
  let _ : Algebra R A := f.toAlgebra
  have hft : Algebra.FiniteType R A :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_surjective f hf)
  exact IsN2.of_isJapanese (hJ A hft inferInstance)

/-! ### Proposition 2.1 (core) -/

/-- **Marot, Proposition 2.1 (core).**  Let `B` be a Noetherian domain which is `𝔟`-adically
complete.  If `B ⧸ p` is N-2 for every prime `p ⊇ 𝔟`, and for every nonzero prime `p`, then `B`
is N-2. -/
theorem isN2_of_isAdicComplete_of_forall_quotient {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (𝔟 : Ideal B) [IsAdicComplete 𝔟 B]
    (h𝔟 : ∀ p : Ideal B, p.IsPrime → 𝔟 ≤ p → IsN2 (B ⧸ p))
    (hH : ∀ q : Ideal B, q.IsPrime → q ≠ ⊥ → IsN2 (B ⧸ q)) : IsN2 B := by
  intro K _ _ _ L _ _ _ _ hKL
  have := isNoetherianRing_integralClosure_of_forall_isN2 K L hH
  refine finite_of_isPrecomplete_of_forall_isPrime 𝔟 (by rw [Ideal.jacobson_bot]; exact IsAdicComplete.le_jacobson 𝔟)
    fun P hP hle => ?_
  refine finite_quotient_integralClosure_of_isN2 K L P (h𝔟 _ (Ideal.comap_isPrime P (algebraMap B (integralClosure B L))) ?_)
  exact Ideal.map_le_iff_le_comap.mp hle

/-! ### Proposition 2.3 -/

/-- **Marot, Proposition 2.3.**  Let `A` be a Noetherian ring which is `𝔞`-adically complete, and
suppose `A ⧸ p` is N-2 for every prime `p ⊇ 𝔞` (e.g. `A ⧸ 𝔞` universally Japanese).  Then
`A ⧸ P` is N-2 for **every** prime `P`, i.e. `A` is a Nagata ring (Stacks 032R).

Noetherian induction on `P`: for `B = A ⧸ P`, the primes `q ≠ 0` of `B` are the primes `Q ⊋ P`
of `A`, and `B` is `𝔞 B`-adically complete (`isAdicComplete_quotient_of_isAdicComplete`), so
`isN2_of_isAdicComplete_of_forall_quotient` applies. -/
theorem isN2_quotient_of_isAdicComplete {A : Type u} [CommRing A] [IsNoetherianRing A]
    (𝔞 : Ideal A) [IsAdicComplete 𝔞 A] (h : ∀ p : Ideal A, p.IsPrime → 𝔞 ≤ p → IsN2 (A ⧸ p))
    (P : Ideal A) [hP : P.IsPrime] : IsN2 (A ⧸ P) := by
  suffices H : ∀ P : Ideal A, P.IsPrime → IsN2 (A ⧸ P) from H P hP
  intro P
  induction P using WellFoundedGT.induction with
  | _ P ih =>
  intro hP
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  have : IsAdicComplete (𝔞.map (algebraMap A (A ⧸ P))) (A ⧸ P) :=
    isAdicComplete_quotient_of_isAdicComplete 𝔞 P
  -- transport N-2 from `A ⧸ (q ∩ A)` to `(A ⧸ P) ⧸ q`
  have htrans : ∀ q : Ideal (A ⧸ P), q.IsPrime → IsN2 (A ⧸ q.comap (Ideal.Quotient.mk P)) →
      IsN2 ((A ⧸ P) ⧸ q) := fun q hq hN => by
    have : (q.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.comap_isPrime q (Ideal.Quotient.mk P)
    exact IsN2.of_ringEquiv (quotientQuotientComapEquiv P q).symm hN
  refine isN2_of_isAdicComplete_of_forall_quotient (𝔞.map (algebraMap A (A ⧸ P)))
    (fun q hq hle => htrans q hq ?_) (fun q hq hne => htrans q hq ?_)
  · refine h _ (Ideal.comap_isPrime q (Ideal.Quotient.mk P)) ?_
    exact (Ideal.map_le_iff_le_comap.mp hle)
  · have hPQ : P < q.comap (Ideal.Quotient.mk P) := by
      refine lt_of_le_of_ne (fun x hx => ?_) fun heq => hne ?_
      · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact q.zero_mem
      · rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q, ← heq,
          Ideal.map_quotient_self]
    have : (q.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.comap_isPrime q (Ideal.Quotient.mk P)
    exact ih _ hPQ this

/-! ### Proposition 3.3: the ideal-adic completion -/

section Completion

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

/-- For a prime `p ⊇ I Â` of the completion `Â`, the ring `Â ⧸ p` is a quotient of `R`. -/
theorem surjective_quotient_adicCompletion (p : Ideal (AdicCompletion I R))
    (hp : I.map (algebraMap R (AdicCompletion I R)) ≤ p) :
    Function.Surjective ((Ideal.Quotient.mk p).comp (algebraMap R (AdicCompletion I R))) := by
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I z)
  refine ⟨r, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq]
  refine hp ?_
  rw [← AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing, RingHom.mem_ker]
  change AdicCompletion.evalOneₐ I (algebraMap R _ r - z) = 0
  rw [map_sub, AlgHom.commutes, ← hr]
  exact sub_eq_zero.mpr rfl

/-- **Marot, Proposition 3.3** (the N-2 half): the `I`-adic completion `Â` of a Noetherian
universally Japanese ring is a **Nagata ring**: `Â ⧸ P` is N-2 for every prime `P`. -/
theorem isN2_quotient_adicCompletion (hR : P_139 R) (P : Ideal (AdicCompletion I R))
    [P.IsPrime] : IsN2 (AdicCompletion I R ⧸ P) := by
  have : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  refine isN2_quotient_of_isAdicComplete (I.map (algebraMap R (AdicCompletion I R)))
    (fun p hp hle => ?_) P
  exact isN2_of_surjective_of_P_139 hR _ (surjective_quotient_adicCompletion I p hle)

/-- **Marot, Proposition 3.3**: the `I`-adic completion of a Noetherian universally Japanese ring
is universally Japanese. -/
theorem P_139_adicCompletion (hR : P_139 R) : P_139 (AdicCompletion I R) :=
  P_139_of_isN2_quotient _ fun P _ => isN2_quotient_adicCompletion I hR P

end Completion

end DartLean
