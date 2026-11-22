module

public import DartLean.Slop.Products.PiIntegerRegularLocus
public import DartLean.Slop.Products.UltrafilterPiPrime
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

universe u

namespace DartLean

/-! # `R_100054 = ∏_ℕ ℤ` is not J-1

The `MP_6` (arbitrary products) refutation for `PROP_000141` (J-1, "the regular locus of `Spec R`
is open").  Every factor `ℤ` is a Dedekind domain, hence `IsRegularRing`, hence J-1
with `regularLocus ℤ = Set.univ`; but `regularLocus (∏_ℕ ℤ)` is **not** open.

The two points of `Spec (∏_ℕ ℤ)` that do the work both live over a fixed non-principal
ultrafilter `𝒰` on `ℕ` (`Filter.hyperfilter ℕ`), and both are germ primes in the sense of
`DartLean/Slop/Products/UltrafilterPiPrime.lean`:

* `N = nilGerm 𝒰 = {a | aᵢ = 0 for 𝒰-almost all i}` is a **minimal** prime, and `∏_ℕ ℤ` is
  reduced, so its stalk is a **field** — a regular local ring.  So `N ∈ regularLocus (∏_ℕ ℤ)`.
* Given any `f ∉ N`, choose for each `i` a rational prime `pᵢ > |fᵢ|` and set
  `Q = germIdeal 𝒰 (fun i ↦ (pᵢ))`.  Then `f ∉ Q` (as `pᵢ ∤ fᵢ` whenever `fᵢ ≠ 0`, which happens
  `𝒰`-often), so `Q` lies in the basic open `D(f)`; but the stalk at `Q` is **not Noetherian**:
  the element `d = (pᵢ^i)ᵢ` is nonzero there while lying in `𝔪ⁿ` for every `n`, because
  `d - uⁿ·(pᵢ^{i-n})ᵢ` vanishes on the cofinite — hence `𝒰`-large — set `{i | i ≥ n}`, and the
  nil-germ dies in the stalk.  Krull's intersection theorem then forbids Noetherianity, and
  `IsRegularLocalRing` bundles `IsNoetherianRing`.

So every basic open neighbourhood of the regular point `N` contains a non-regular point, and the
regular locus is not open.  Note this is a purely non-Noetherian failure — classically J-1 is
posed for Noetherian rings and an infinite product of nontrivial rings is never Noetherian — so
`P_141` is formalized here without a Noetherian hypothesis (`P_141/Def.lean`).

No Łoś/`Filter.Germ` machinery is used anywhere: choosing the primes `pᵢ` *linearly* (rather than
extracting a prime element of the ultrapower `*ℤ`) keeps the whole argument inside `Ideal`s of the
product.
-/

/-- `R_100054 = ∏_{n ∈ ℕ} ℤ`. -/
abbrev R_100054 : Type := ℕ → ℤ

namespace R_100054

open Filter UPi

/-! ## The regular point: the nil-germ prime -/

/-- The nil-germ prime `{a | aᵢ = 0 for `𝒰`-almost all `i`}` of `∏_ℕ ℤ`. -/
noncomputable def N : Ideal R_100054 := nilGerm (R := fun _ : ℕ => ℤ) PiIntJ1.Uf

instance : N.IsPrime := nilGerm_isPrime (R := fun _ : ℕ => ℤ) PiIntJ1.Uf

/-- **The stalk at `N` is a field**, hence a regular local ring: `N` is a minimal prime of the
reduced ring `∏_ℕ ℤ`. -/
theorem isRegularLocalRing_atPrime_N : IsRegularLocalRing (Localization.AtPrime N) := by
  have : (nilGerm (R := fun _ : ℕ => ℤ) PiIntJ1.Uf).IsPrime := nilGerm_isPrime _
  have hF : IsField (Localization.AtPrime N) :=
    isField_localization_nilGerm (R := fun _ : ℕ => ℤ) PiIntJ1.Uf
  let : Field (Localization.AtPrime N) := hF.toField
  infer_instance

theorem N_mem_regularLocus :
    (⟨N, inferInstance⟩ : PrimeSpectrum R_100054) ∈ regularLocus R_100054 :=
  isRegularLocalRing_atPrime_N

/-! ## The non-regular points: germ primes over a linear family of rational primes -/

/-- For `f : ∏_ℕ ℤ`, a coordinatewise choice of a rational prime strictly larger than `|fᵢ|`. -/
noncomputable def bigPrime (f : R_100054) (i : ℕ) : ℕ :=
  (Nat.exists_infinite_primes ((f i).natAbs + 1)).choose

theorem bigPrime_prime (f : R_100054) (i : ℕ) : (bigPrime f i).Prime :=
  (Nat.exists_infinite_primes ((f i).natAbs + 1)).choose_spec.2

theorem lt_bigPrime (f : R_100054) (i : ℕ) : (f i).natAbs < bigPrime f i :=
  (Nat.exists_infinite_primes ((f i).natAbs + 1)).choose_spec.1

theorem bigPrime_pos (f : R_100054) (i : ℕ) : 0 < bigPrime f i := (bigPrime_prime f i).pos

/-- The coordinatewise prime ideals `(pᵢ) ⊆ ℤ`. -/
noncomputable def bigIdeal (f : R_100054) (i : ℕ) : Ideal ℤ := Ideal.span {(bigPrime f i : ℤ)}

theorem bigIdeal_isPrime (f : R_100054) (i : ℕ) : (bigIdeal f i).IsPrime := by
  refine (Ideal.span_singleton_prime ?_).mpr ?_
  · exact_mod_cast (bigPrime_pos f i).ne'
  · exact Nat.prime_iff_prime_int.mp (bigPrime_prime f i)

/-- The germ prime `Q_f = {a | pᵢ ∣ aᵢ for `𝒰`-almost all `i`}`. -/
noncomputable def Qof (f : R_100054) : Ideal R_100054 := germIdeal PiIntJ1.Uf (bigIdeal f)

instance (f : R_100054) : (Qof f).IsPrime := germIdeal_isPrime _ _ (bigIdeal_isPrime f)

theorem N_le_Qof (f : R_100054) : N ≤ Qof f := nilGerm_le _ _

/-- **`f` escapes `Q_f`.**  `pᵢ > |fᵢ|` forces `pᵢ ∤ fᵢ` whenever `fᵢ ≠ 0`, and `fᵢ ≠ 0` holds
`𝒰`-often precisely because `f ∉ N`. -/
theorem notMem_Qof {f : R_100054} (hf : f ∉ N) : f ∉ Qof f := by
  intro hmem
  have hA : {i : ℕ | f i ≠ 0} ∈ PiIntJ1.Uf := by
    have : {i : ℕ | f i = 0} ∉ PiIntJ1.Uf := fun h => hf (mem_nilGerm.mpr h)
    have hc := (Ultrafilter.compl_mem_iff_notMem (f := PiIntJ1.Uf)).mpr this
    simpa [Set.compl_ofPred] using hc
  have hboth : ({i : ℕ | f i ∈ bigIdeal f i} ∩ {i : ℕ | f i ≠ 0}) ∈ PiIntJ1.Uf :=
    Filter.inter_mem hmem hA
  obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem hboth
  have hdvd : ((bigPrime f i : ℤ)) ∣ f i := Ideal.mem_span_singleton.mp hi1
  have hnat : bigPrime f i ∣ (f i).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hpos : 0 < (f i).natAbs := Int.natAbs_pos.mpr hi2
  have := Nat.le_of_dvd hpos hnat
  exact absurd (lt_bigPrime f i) (by omega)

/-! ## The stalk at `Q_f` is not Noetherian -/

/-- The uniformizer `u = (pᵢ)ᵢ`, which lies in `Q_f`. -/
noncomputable def uElt (f : R_100054) : R_100054 := fun i => (bigPrime f i : ℤ)

/-- The deep element `d = (pᵢ^i)ᵢ`. -/
noncomputable def dElt (f : R_100054) : R_100054 := fun i => (bigPrime f i : ℤ) ^ i

theorem uElt_mem_Qof (f : R_100054) : uElt f ∈ Qof f := by
  refine Filter.mem_of_superset Filter.univ_mem ?_
  intro i _
  exact Ideal.mem_span_singleton_self _

/-- `d ≡ uⁿ · (pᵢ^{i-n})ᵢ` modulo the nil-germ, for every `n`: the two agree on the cofinite
set `{i | n ≤ i}`. -/
theorem dElt_deep (f : R_100054) (n : ℕ) :
    ∃ c : R_100054, dElt f - uElt f ^ n * c ∈ N := by
  refine ⟨fun i => (bigPrime f i : ℤ) ^ (i - n), ?_⟩
  refine mem_nilGerm.mpr (Filter.mem_of_superset (PiIntJ1.tail_mem_Uf n) ?_)
  intro i hi
  have hi' : n ≤ i := hi
  change (dElt f - uElt f ^ n * fun i => (bigPrime f i : ℤ) ^ (i - n)) i = 0
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, dElt, uElt]
  rw [← pow_add, Nat.add_sub_cancel' hi', sub_self]

theorem dElt_ne_zero_in_stalk (f : R_100054) :
    algebraMap R_100054 (Localization.AtPrime (Qof f)) (dElt f) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Qof f).primeCompl
    (Localization.AtPrime (Qof f)) (dElt f)).mp h0
  have hzero : (m : R_100054) = 0 := by
    funext i
    have hi := congrFun hm i
    simp only [Pi.mul_apply, Pi.zero_apply, dElt] at hi
    have hne : ((bigPrime f i : ℤ)) ^ i ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (bigPrime_pos f i).ne')
    exact (mul_eq_zero.mp hi).resolve_right hne
  exact m.property (hzero ▸ (Qof f).zero_mem)

theorem not_isNoetherian_atPrime_Qof (f : R_100054) :
    ¬ IsNoetherianRing (Localization.AtPrime (Qof f)) :=
  not_isNoetherianRing_localization_of_deep (Qof f) (N_le_Qof f) (uElt_mem_Qof f)
    (dElt_deep f) (dElt_ne_zero_in_stalk f)

theorem Qof_notMem_regularLocus (f : R_100054) :
    (⟨Qof f, inferInstance⟩ : PrimeSpectrum R_100054) ∉ regularLocus R_100054 := by
  intro h
  have : IsRegularLocalRing (Localization.AtPrime (Qof f)) := h
  exact not_isNoetherian_atPrime_Qof f inferInstance

/-! ## The regular locus of `∏_ℕ ℤ` is not open -/

/-- **The headline computation.** -/
theorem not_isOpen_regularLocus_piZ : ¬ IsOpen (regularLocus R_100054) := by
  intro hopen
  obtain ⟨v, hv, hmemv, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := (⟨N, inferInstance⟩ : PrimeSpectrum R_100054)) N_mem_regularLocus hopen
  obtain ⟨f, rfl⟩ := hv
  have hfN : f ∉ N := by simpa [PrimeSpectrum.mem_basicOpen] using hmemv
  have hQ : (⟨Qof f, inferInstance⟩ : PrimeSpectrum R_100054) ∈
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R_100054)) := by
    simpa [PrimeSpectrum.mem_basicOpen] using notMem_Qof hfN
  exact Qof_notMem_regularLocus f (hsub hQ)

/-- Transport along a ring isomorphism: the regular locus of anything isomorphic to `∏_ℕ ℤ`
(in any universe) is not open. -/
theorem not_isOpen_regularLocus_of_ringEquiv {X : Type*} [CommRing X] (e : X ≃+* R_100054) :
    ¬ IsOpen (regularLocus X) := by
  intro hopen
  refine not_isOpen_regularLocus_piZ ?_
  rw [regularLocus_eq_preimage e]
  exact hopen.preimage (PrimeSpectrum.continuous_comap _)

/-! ## The `MP_6`-shaped witness -/

/-- The index type of the standing infinite product, in `Type u`. -/
abbrev Ix : Type u := ULift.{u} ℕ

/-- `ℤ` in `Type u`. -/
abbrev ZW : Type u := ULift.{u} ℤ

/-- `∏_{n ∈ ℕ} ℤ` written as a literal dependent product over `Type u`, the shape `MP_6`
quantifies over. -/
abbrev PiZW : Type u := ∀ _ : Ix.{u}, ZW.{u}

/-- `PiZW ≃+* ∏_ℕ ℤ`: only the `ULift`s move. -/
def piZWEquiv : PiZW.{u} ≃+* R_100054 where
  toFun g := fun n => (g (ULift.up n)).down
  invFun h := fun m => ULift.up (h m.down)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance : IsRegularRing ZW.{u} := IsRegularRing.of_ringEquiv (ULift.ringEquiv (R := ℤ)).symm

/-- **Each factor is J-1**: `ℤ` is a Dedekind domain, hence a regular ring, so every point of its
spectrum is regular. -/
theorem P_141_ZW : P_141.left ZW.{u} := by
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus ZW.{u})
  rw [PiIntJ1.regularLocus_eq_univ_of_isRegularRing]
  exact isOpen_univ

/-- **The product is not J-1.** -/
theorem not_P_141_PiZW : ¬ P_141.left PiZW.{u} := by
  intro h
  obtain ⟨hcomm, hopen⟩ := h
  let : CommRing PiZW.{u} := IsMulCommutative.instCommRing
  exact not_isOpen_regularLocus_of_ringEquiv piZWEquiv.{u} hopen

end R_100054

end DartLean
