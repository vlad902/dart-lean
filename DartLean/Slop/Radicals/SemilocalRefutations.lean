module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.Triangular.TriangularRing
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

namespace DartLean

namespace SemilocalRefute

universe u v

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-! # Generic engines for `PROP_000024` ("semilocal")

`P_24 R` is *defined* as `IsArtinianRing (R ⧸ Ring.jacobson R)`, so both directions are quotient
bookkeeping:

* to **refute** it, produce a surjection `R ↠ S` onto a non-Artinian `S` whose kernel *contains*
  `J(R)` (`not_P_24_of_surjective`), or an infinite orthogonal family of nonzero idempotents
  (`not_P_24_of_orthogonalIdempotents`, a repackaging of
  `orthogonallyFinite_of_isArtinianRing_quotient`);
* to **prove** it, produce a surjection `R ↠ S` onto an Artinian `S` whose kernel is *contained*
  in `J(R)` (`P_24_of_surjective`).

The two "surjective" lemmas are exact mirrors: `J(R) ≤ ker f` makes `S` a quotient of `R ⧸ J(R)`,
`ker f ≤ J(R)` makes `R ⧸ J(R)` a quotient of `S`. -/

/-- **Refutation engine.** If `f : R ↠ S` is surjective with `J(R) ≤ ker f`, then `S` is a
quotient of `R ⧸ J(R)`; a non-Artinian `S` therefore refutes `P_24 R`. -/
theorem not_P_24_of_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hker : Ring.jacobson R ≤ RingHom.ker f) (hS : ¬ IsArtinianRing S) : ¬ P_24 R := by
  intro h
  refine hS ?_
  have hsurj : Function.Surjective
      (Ideal.Quotient.lift (Ring.jacobson R) f (fun a ha => RingHom.mem_ker.mp (hker ha))) :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  exact hsurj.isArtinianRing (H := h)

/-- **Proof engine.** If `f : R ↠ S` is surjective with `ker f ≤ J(R)` and `S` is Artinian, then
`R ⧸ J(R)` is a quotient of `R ⧸ ker f ≅ S`, hence Artinian: `P_24 R`. -/
theorem P_24_of_surjective (f : R →+* S) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ring.jacobson R) (hS : IsArtinianRing S) : P_24 R := by
  have _ : IsArtinianRing S := hS
  have _ : IsArtinianRing (R ⧸ RingHom.ker f) :=
    (RingHom.quotientKerEquivOfSurjective hf).symm.isArtinianRing
  exact (Ideal.Quotient.factor_surjective hker).isArtinianRing

/-- **Refutation engine.** An infinite orthogonal family of nonzero idempotents refutes `P_24`
(a semilocal ring is orthogonally finite). -/
theorem not_P_24_of_orthogonalIdempotents (f : ℕ → R) (hf : OrthogonalIdempotents f)
    (h0 : ∀ n, f n ≠ 0) : ¬ P_24 R :=
  fun h => orthogonallyFinite_of_isArtinianRing_quotient h ⟨f, hf, h0⟩


/-- **Refutation engine for infinite products.**  An infinite product of nontrivial rings carries
the infinite orthogonal family `Pi.single i 1`, so it is never semilocal. -/
theorem not_P_24_pi_of_infinite {ι : Type*} [Infinite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Nontrivial (A i)] : ¬ P_24 (∀ i, A i) := by
  classical
  set e := Infinite.natEmbedding ι with he
  refine not_P_24_of_orthogonalIdempotents (fun n => Pi.single (e n) 1) ⟨?_, ?_⟩ ?_
  · intro n
    change (Pi.single (e n) 1 : ∀ i, A i) * Pi.single (e n) 1 = Pi.single (e n) 1
    funext i
    rcases eq_or_ne i (e n) with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  · intro m n hmn
    funext i
    rw [Pi.mul_apply, Pi.zero_apply]
    rcases eq_or_ne i (e m) with rfl | h
    · have h2 : e m ≠ e n := fun hc => hmn (e.injective hc)
      rw [Pi.single_eq_of_ne h2, mul_zero]
    · rw [Pi.single_eq_of_ne h, zero_mul]
  · intro n hn
    have := congrFun hn (e n)
    simp at this

/-- **A local ring is semilocal**: `R ⧸ J(R) = R ⧸ 𝔪` is a field. -/
theorem P_24_of_isLocalRing (A : Type u) [CommRing A] [IsLocalRing A] : P_24 A := by
  have hJ : Ring.jacobson A = IsLocalRing.maximalIdeal A :=
    (Ideal.jacobson_bot (R := A)).symm.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top)
  have _ : IsArtinianRing (A ⧸ IsLocalRing.maximalIdeal A) :=
    inferInstanceAs (IsArtinianRing (IsLocalRing.ResidueField A))
  exact (Ideal.quotEquivOfEq hJ.symm).isArtinianRing


/-- **Refutation engine, commutative.** A commutative ring with infinitely many maximal ideals is
not semilocal.  Every maximal ideal contains `J(A)`, so `I ↦ I.map (mk J)` injects the maximal
ideals of `A` into those of `A ⧸ J(A)` (`DoubleQuot.quotQuotEquivQuotOfLE` makes the image
maximal), and an Artinian commutative ring has only finitely many
(`IsArtinianRing.setOfPred_isMaximal_finite`). -/
theorem not_P_24_of_infinite_maximal {A : Type u} [CommRing A]
    (h : {I : Ideal A | I.IsMaximal}.Infinite) : ¬ P_24 A := by
  intro hart
  have _ : IsArtinianRing (A ⧸ Ring.jacobson A) := hart
  have hfin : {I : Ideal (A ⧸ Ring.jacobson A) | I.IsMaximal}.Finite :=
    IsArtinianRing.setOfPred_isMaximal_finite _
  refine h (Set.Finite.subset
    (hfin.image (Ideal.comap (Ideal.Quotient.mk (Ring.jacobson A)))) ?_)
  intro I hI
  have hI' : I.IsMaximal := hI
  have _ : I.IsMaximal := hI'
  have hJI : Ring.jacobson A ≤ I := Ring.jacobson_le_of_isMaximal I
  have hker : RingHom.ker (Ideal.Quotient.mk (Ring.jacobson A)) ≤ I := by
    rwa [Ideal.mk_ker]
  have hcm : Ideal.comap (Ideal.Quotient.mk (Ring.jacobson A))
      (I.map (Ideal.Quotient.mk (Ring.jacobson A))) = I := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left]
    exact hker
  refine ⟨I.map (Ideal.Quotient.mk (Ring.jacobson A)), ?_, hcm⟩
  rw [Set.mem_ofPred_eq, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (DoubleQuot.quotQuotEquivQuotOfLE hJI).toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mp hI')

/-- `ℤ` has infinitely many maximal ideals. -/
theorem infinite_setOf_isMaximal_int : {I : Ideal ℤ | I.IsMaximal}.Infinite := by
  have hinj : Set.InjOn (fun p : ℕ => Ideal.span {(p : ℤ)}) {p : ℕ | p.Prime} := by
    intro p hp q hq hpq
    simp only at hpq
    have hd : ((q : ℤ)) ∈ Ideal.span {(p : ℤ)} := by
      rw [hpq]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hd)
  refine ((Nat.infinite_setOfPred_prime.image hinj)).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

/-! ## Products of two rings -/

/-- `(A × B) ⧸ J ≃+* (A ⧸ J A) × (B ⧸ J B)`, the `Prod` counterpart of
`PiIdeal.piQuotJacobsonEquiv`. -/
noncomputable def prodQuotJacobsonEquiv (A B : Type u) [Ring A] [Ring B] :
    ((A × B) ⧸ Ring.jacobson (A × B)) ≃+*
      (A ⧸ Ring.jacobson A) × (B ⧸ Ring.jacobson B) := by
  refine (Ideal.quotEquivOfEq ?_).trans (RingHom.quotientKerEquivOfSurjective
    (f := RingHom.prod ((Ideal.Quotient.mk (Ring.jacobson A)).comp (RingHom.fst A B))
      ((Ideal.Quotient.mk (Ring.jacobson B)).comp (RingHom.snd A B))) ?_)
  · ext p
    rw [RingHom.mem_ker, mem_jacobson_prod_iff, RingHom.prod_apply, Prod.ext_iff]
    simp [Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(a, b), rfl⟩

/-- **A product of two semilocal rings is semilocal.** -/
theorem P_24_prod {A B : Type u} [Ring A] [Ring B] (hA : P_24 A) (hB : P_24 B) : P_24 (A × B) := by
  have _ : IsArtinianRing (A ⧸ Ring.jacobson A) := hA
  have _ : IsArtinianRing (B ⧸ Ring.jacobson B) := hB
  have _ : IsArtinianRing ((A ⧸ Ring.jacobson A) × (B ⧸ Ring.jacobson B)) := inferInstance
  exact (prodQuotJacobsonEquiv A B).symm.isArtinianRing


/-- **A trivial square-zero extension is semilocal iff its base is.** (Only the direction needed
here.)  `x ∈ J(R ⋉ M) ↔ x.fst ∈ J(R)` (`TrivSqZeroExt.mem_jacobson_iff`), so `R ⋉ M` and `R` have
the *same* radical quotient. -/
theorem P_24_trivSqZeroExt {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] (h : P_24 A) : P_24 (TrivSqZeroExt A M) := by
  have _ : IsArtinianRing (A ⧸ Ring.jacobson A) := h
  refine P_24_of_surjective ((Ideal.Quotient.mk (Ring.jacobson A)).comp
    (TrivSqZeroExt.fstRingHom A M)) ?_ ?_ inferInstance
  · exact Ideal.Quotient.mk_surjective.comp (fun a => ⟨TrivSqZeroExt.inl a, by simp⟩)
  · intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, TrivSqZeroExt.fstRingHom_apply,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    exact TrivSqZeroExt.mem_jacobson_iff.mpr hx

/-! ## Small non-Artinian witnesses -/

/-- `ℤ` is not Artinian: `⊥` is prime but not maximal. -/
theorem not_isArtinianRing_int : ¬ IsArtinianRing ℤ := by
  intro h
  have hm : (⊥ : Ideal ℤ).IsMaximal := IsArtinianRing.isMaximal_of_isPrime ⊥
  have hlt : (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)} := by
    refine lt_of_le_of_ne bot_le fun hEq => ?_
    have : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hEq ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at this
    exact absurd this (by norm_num)
  have hone : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := hm.out.2 _ hlt ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at hone
  omega

/-- A commutative domain that is not a field is not Artinian
(`IsArtinianRing.isField_of_isDomain`). -/
theorem not_isArtinianRing_of_isDomain (A : Type u) [CommRing A] [IsDomain A] (h : ¬ IsField A) :
    ¬ IsArtinianRing A := fun _ => h (IsArtinianRing.isField_of_isDomain A)

/-- A semiprimitive commutative domain that is not a field is not semilocal. -/
theorem not_P_24_of_isDomain (A : Type u) [CommRing A] [IsDomain A]
    (hJ : Ring.jacobson A = ⊥) (h : ¬ IsField A) : ¬ P_24 A :=
  not_P_24_of_surjective (RingHom.id A) Function.surjective_id
    (by rw [hJ]; exact bot_le) (not_isArtinianRing_of_isDomain A h)

end SemilocalRefute

end DartLean
