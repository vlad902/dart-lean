module

public import DartLean.Slop.Annihilators.AbelianHelpers
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.Divisibility.PIRGoldieDecomposition

@[expose] public section

/-! # NI left principal ideal rings split into "local" factors (T_100733, T_100734)

`exists_decomposition`: a nontrivial NI left principal ideal ring `R` is a finite product
`∏ R ⧸ I i` of nontrivial rings, each carrying a nilpotent completely prime two-sided ideal `Q i`,
so `PIRNilDomain` applies factorwise.

* `N`, the ideal of nilpotents, is nilpotent (Levitzki) and semiprime, so `N = ⋂ P i` for finitely
  many pairwise comaximal primes (`PIRSemiprimeSplit.exists_prime_split`).
* The CRT idempotents of `R ⧸ N` lift along the nil ideal `N` to idempotents `e i`, central because
  `R` is Abelian (T_100574, `P_40_of_P_33_of_span_pair`); nilpotent idempotents vanish, so the `e i`
  are orthogonal with sum `1`, and `R ≃+* ∏ R ⧸ R (1 - e i)` (`ringEquivPiOfPairwiseSup`).
* `R ⧸ P i` is reduced (`z² ∈ P i` gives `(z e i)² ∈ N`), hence `P i` is completely prime, and
  `Q i`, the image of `P i`, is the image of `P i e i ⊆ N`, hence nilpotent.

This replaces A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962)
213–221, Theorems A and B (the classical route) by the prime split of `N`.
-/

universe u

namespace DartLean.PIRNIDecomposition

open _root_.Ideal

variable {R : Type u} [Ring R]

/-- A nilpotent ideal of a nontrivial ring has a top nonzero power. -/
theorem exists_top_pow [Nontrivial R] {Q : Ideal R} {t : ℕ} (ht : Q ^ t = ⊥) :
    ∃ m, Q ^ (m + 1) = ⊥ ∧ Q ^ m ≠ ⊥ := by
  classical
  have hP : ∃ j, Q ^ j = ⊥ := ⟨t, ht⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hP = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hP
    rw [h0, Submodule.pow_zero, one_eq_top] at this
    exact top_ne_bot this
  exact ⟨m, hm ▸ Nat.find_spec hP, Nat.find_min hP (by omega)⟩

/-- **The decomposition.** -/
theorem exists_decomposition [IsPrincipalIdealRing R] [Nontrivial R] (hNI : P_33 R) :
    ∃ (k : ℕ) (I : Fin k → Ideal R) (_ : ∀ i, (I i).IsTwoSided),
      Nonempty (Fin k) ∧ Nonempty (R ≃+* ∀ i, R ⧸ I i) ∧
      ∀ i, Nontrivial (R ⧸ I i) ∧ ∃ Q : Ideal (R ⧸ I i), Q.IsTwoSided ∧ (∃ t, Q ^ t = ⊥) ∧
        ∀ a b, a * b ∈ Q → a ∈ Q ∨ b ∈ Q := by
  classical
  have hab : P_40 R := P_40_of_P_33_of_span_pair hNI fun u v => IsPrincipalIdealRing.principal _
  set N := NITwoPrimal.nilIdeal hNI with hNdef
  have hNmem : ∀ x, x ∈ N ↔ IsNilpotent x := fun x => Iff.rfl
  obtain ⟨t, ht⟩ : ∃ t, N ^ t = ⊥ := by
    obtain ⟨t, ht⟩ := Levitzki.isNilpotent_of_nil N fun a ha => ha
    exact ⟨t, ht⟩
  have hNtop : N ≠ ⊤ := fun h =>
    not_isNilpotent_one ((hNmem 1).mp (h ▸ Submodule.mem_top))
  have hsemi : ∀ x, (∀ r, x * r * x ∈ N) → x ∈ N := fun x h => by
    obtain ⟨n, hn⟩ := (hNmem _).mp (h 1)
    rw [mul_one] at hn
    exact ⟨2 * n, by rw [pow_mul, sq, hn]⟩
  obtain ⟨k, P, hP2, hNP, hPtop, hPprime, hPcomax, hPinf⟩ :=
    PIRSemiprimeSplit.exists_prime_split N hNtop hsemi
  have : ∀ i, (P i).IsTwoSided := hP2
  have hk : Nonempty (Fin k) := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hNtop
    rw [← hPinf]
    exact iInf_of_empty _
  have hmemN : ∀ y, (∀ l, y ∈ P l) → y ∈ N := fun y h => by
    rw [← hPinf]
    exact (Submodule.mem_iInf _).mpr h
  -- CRT elements.
  have hx : ∀ i, ∃ x : R, 1 - x ∈ P i ∧ ∀ j, j ≠ i → x ∈ P j := by
    intro i
    obtain ⟨x, hx⟩ := PIRGoldieDecomposition.quotientInfToPiQuotient_surjective P hPcomax
      (fun j => if j = i then 1 else 0)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hxj := fun j => congrFun hx j
    simp only [quotientInfToPiQuotient_mk'] at hxj
    refine ⟨x, ?_, fun j hj => ?_⟩
    · have := hxj i
      simp only [↓reduceIte] at this
      rw [← map_one (Ideal.Quotient.mk (P i)), Ideal.Quotient.eq] at this
      rw [← neg_sub]
      exact neg_mem this
    · have := hxj j
      simp only [hj, ↓reduceIte] at this
      rw [Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
  choose x hx1 hx2 using hx
  -- Lift to idempotents.
  let π := Ideal.Quotient.mk N
  have hker : ∀ y ∈ RingHom.ker π, IsNilpotent y := fun y hy =>
    (hNmem y).mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  have hxidem : ∀ i, IsIdempotentElem (π (x i)) := by
    intro i
    change π (x i) * π (x i) = π (x i)
    rw [← map_mul, Ideal.Quotient.eq]
    refine hmemN _ fun l => ?_
    by_cases hl : l = i
    · subst hl
      have : x l * x l - x l = -(x l * (1 - x l)) := by noncomm_ring
      rw [this]
      exact neg_mem ((P l).mul_mem_left _ (hx1 l))
    · exact sub_mem ((P l).mul_mem_right _ (hx2 i l hl)) (hx2 i l hl)
  choose e he hπe using fun i =>
    exists_isIdempotentElem_eq_of_ker_isNilpotent π hker (π (x i)) ⟨x i, rfl⟩ (hxidem i)
  have hex : ∀ i, e i - x i ∈ N := fun i => Ideal.Quotient.eq.mp (hπe i)
  have hcent : ∀ i r, e i * r = r * e i := fun i => hab (e i) (he i)
  have heP : ∀ i j, j ≠ i → e i ∈ P j := fun i j hj => by
    have := add_mem (hNP j (hex i)) (hx2 i j hj)
    rwa [sub_add_cancel] at this
  have h1eP : ∀ i, 1 - e i ∈ P i := fun i => by
    have := sub_mem (hx1 i) (hNP i (hex i))
    rwa [sub_sub_sub_cancel_right] at this
  have hortho : ∀ i j, i ≠ j → e i * e j = 0 := by
    intro i j hij
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ ((hNmem _).mp (hmemN _ fun l => ?_))
    · change e i * e j * (e i * e j) = e i * e j
      rw [mul_assoc, ← mul_assoc (e j), ← hcent i (e j), mul_assoc, (he j).eq, ← mul_assoc,
        (he i).eq]
    · by_cases hl : l = i
      · subst hl
        exact (P l).mul_mem_left _ (heP j l hij)
      · exact (P l).mul_mem_right _ (heP i l hl)
  have horth : OrthogonalIdempotents e := ⟨he, fun i j hij => hortho i j hij⟩
  have hsum : ∑ i, e i = 1 := by
    have h1 : IsIdempotentElem (1 - ∑ i, e i) := horth.isIdempotentElem_sum.one_sub
    have := IsIdempotentElem.eq_zero_of_isNilpotent h1 ((hNmem _).mp (hmemN _ fun l => ?_))
    · exact (sub_eq_zero.mp this).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← sub_sub]
    refine sub_mem (h1eP l) (Submodule.sum_mem _ fun j hj => heP j l ?_)
    exact Ne.symm (Finset.ne_of_mem_erase hj)
  -- The factor ideals `R (1 - e i)`.
  let I : Fin k → Ideal R := fun i => span {1 - e i}
  have hI2 : ∀ i, (I i).IsTwoSided := fun i =>
    PIRJohnson.isTwoSided_span_singleton_of _ fun r =>
      ⟨r, by rw [mul_sub, sub_mul, mul_one, one_mul, hcent]⟩
  have : ∀ i, (I i).IsTwoSided := hI2
  have hIP : ∀ i, I i ≤ P i := fun i => (span_singleton_le_iff_mem _).mpr (h1eP i)
  have hmemI : ∀ i y, y ∈ I i → y * e i = 0 := by
    intro i y hy
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hy
    rw [mul_assoc, sub_mul, one_mul, (he i).eq, sub_self, mul_zero]
  have hcomax : ∀ i j, i ≠ j → I i ⊔ I j = ⊤ := by
    intro i j hij
    rw [eq_top_iff_one]
    have hj : e j ∈ I i := mem_span_singleton'.mpr ⟨e j, by
      rw [mul_sub, mul_one, hortho j i (Ne.symm hij), sub_zero]⟩
    have := add_mem (mem_sup_left hj) (mem_sup_right (mem_span_singleton_self (1 - e j)) :
      1 - e j ∈ I i ⊔ I j)
    rwa [add_sub_cancel] at this
  have hinf : (⨅ i, I i) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_iInf] at hy
    rw [Submodule.mem_bot, ← mul_one y, ← hsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => hmemI i y (hy i)
  refine ⟨k, I, hI2, hk, ⟨PIRGoldieDecomposition.ringEquivPiOfPairwiseSup I hcomax hinf⟩,
    fun i => ⟨Ideal.Quotient.nontrivial_iff.mpr fun h => hPtop i (top_le_iff.mp (h ▸ hIP i)), ?_⟩⟩
  -- The factor `R ⧸ I i`.
  -- `z e i ∈ N` for `z ∈ P i`.
  have hzeN : ∀ z ∈ P i, z * e i ∈ N := fun z hz => hmemN _ fun l => by
    by_cases hl : l = i
    · subst hl; exact (P l).mul_mem_right _ hz
    · exact (P l).mul_mem_left _ (heP i l hl)
  -- `R ⧸ P i` is reduced.
  have hsq : ∀ z, z * z ∈ P i → z ∈ P i := by
    intro z hz
    have hze : z * e i ∈ N := by
      refine (hNmem _).mpr ?_
      have h2 : z * e i * (z * e i) ∈ N := by
        rw [mul_assoc, ← mul_assoc (e i) z, hcent i z, mul_assoc z (e i), (he i).eq,
          ← mul_assoc]
        exact hzeN _ hz
      obtain ⟨n, hn⟩ := (hNmem _).mp h2
      exact ⟨2 * n, by rw [pow_mul, sq, hn]⟩
    have : z = z * e i + z * (1 - e i) := by rw [mul_sub, mul_one, add_sub_cancel]
    rw [this]
    exact add_mem (hNP i hze) ((P i).mul_mem_left _ (h1eP i))
  have hdomR : ∀ a b, a * b ∈ P i → a ∈ P i ∨ b ∈ P i := by
    intro a b hab'
    have hba : b * a ∈ P i := hsq _ (by
      rw [mul_assoc, ← mul_assoc a]
      exact (P i).mul_mem_left _ ((P i).mul_mem_right _ hab'))
    refine hPprime i a b fun r => hsq _ ?_
    have : a * r * b * (a * r * b) = a * r * (b * a) * (r * b) := by simp only [mul_assoc]
    rw [this]
    exact (P i).mul_mem_right _ ((P i).mul_mem_left _ hba)
  let ρ := Ideal.Quotient.mk (I i)
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective
  let Q : Ideal (R ⧸ I i) := (P i).map ρ
  have hQmem : ∀ y, ρ y ∈ Q ↔ y ∈ P i := by
    intro y
    refine ⟨fun hy => ?_, fun hy => mem_map_of_mem _ hy⟩
    obtain ⟨z, hz, hzy⟩ := (mem_map_iff_of_surjective ρ hρ).mp hy
    have hd : z - y ∈ P i := hIP i (Ideal.Quotient.eq.mp hzy)
    have := sub_mem hz hd
    rwa [sub_sub_cancel] at this
  refine ⟨Q, inferInstance, ⟨t, ?_⟩, fun a b hab' => ?_⟩
  · have hle : Q ≤ N.map ρ := by
      intro y hy
      obtain ⟨z, rfl⟩ := hρ y
      have hz := (hQmem z).mp hy
      have : ρ z = ρ (z * e i) := Ideal.Quotient.eq.mpr (by
        rw [show z - z * e i = z * (1 - e i) by rw [mul_sub, mul_one]]
        exact (I i).mul_mem_left z (mem_span_singleton_self _))
      rw [this]
      exact mem_map_of_mem _ (hzeN z hz)
    rw [eq_bot_iff]
    calc Q ^ t ≤ (N.map ρ) ^ t := pow_right_mono hle t
      _ ≤ (N ^ t).map ρ := PIRSimpleInjective.map_pow_le_of_surjective ρ hρ N t
      _ = ⊥ := by rw [ht, Ideal.map_bot]
  · obtain ⟨a, rfl⟩ := hρ a
    obtain ⟨b, rfl⟩ := hρ b
    rw [← map_mul, hQmem] at hab'
    rw [hQmem, hQmem]
    exact hdomR a b hab'

/-- Transport a property through `R ≃+* ∏ T i`, `i : Fin k`, using its finite-product
meta-property. -/
theorem left_of_ringEquiv_pi {P : RingProperty} (hP : MP_5.{u} P) {k : ℕ} [Nonempty (Fin k)]
    (T : Fin k → Type u) [∀ i, Ring (T i)] (E : R ≃+* ∀ i, T i) (h : ∀ i, P.left (T i)) :
    P.left R := by
  have : P.left (∀ a : ULift.{u} (Fin k), T (Equiv.ulift a)) :=
    hP (fun a => T (Equiv.ulift a)) fun a => h _
  exact P.well_defined ((RingEquiv.piCongrLeft T Equiv.ulift).trans E.symm) this

/-- A factor of a reversible product is reversible. -/
theorem reversible_factor {ι : Type*} {T : ι → Type*} [∀ i, Ring (T i)]
    (h : ∀ a b : ∀ i, T i, a * b = 0 → b * a = 0) (i : ι) (a b : T i) (hab : a * b = 0) :
    b * a = 0 := by
  classical
  have := h (Pi.single i a) (Pi.single i b) (by rw [← Pi.single_mul, hab, Pi.single_zero])
  rw [← Pi.single_mul] at this
  simpa using congrFun this i

end DartLean.PIRNIDecomposition
