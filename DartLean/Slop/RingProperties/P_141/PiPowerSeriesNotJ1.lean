module

public import DartLean.Slop.Products.PiIntegerRegularLocus
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Products.PiPowerSeriesDomainNotJ1

@[expose] public section

/-! # `∏ K` is J-1 but `(∏ K)⟦X⟧ ≅ ∏ K⟦X⟧` is not

For a field `K` and an infinite index set, the von Neumann regular ring `∏ K` has a field at every
stalk, so its regular locus is everything (J-1, `P_141`).  But `∏ K⟦X⟧` (which is
`(∏ K)⟦X⟧`, `PiPowerSeries.lean`) is not J-1:

* the nil-germ prime `N = {a | aᵢ = 0 for `𝒰`-almost all `i`}` is a regular point (field stalk,
  `UPi.isField_localization_nilGerm`);
* given a basic open `D(f) ∋ N`, put `eᵢ = ord(fᵢ) + 1` and
  `Q_f = {a | ∀ n, ord(aᵢ) ≥ n·eᵢ for `𝒰`-almost all `i`}`.  This is a prime (orders add),
  it contains `N`, and it misses `f` (take `n = 1`).  It is **not** a germ prime of coordinatewise
  primes — in `K⟦X⟧` the only nonzero prime is `(X)`, and `f` may well lie in the germ of `(X)`,
  which is why the `∏_ℕ ℤ` argument (`R_100054/Def.lean`) does not transfer verbatim;
* the stalk at `Q_f` is not Noetherian: `u = (X^{i·eᵢ})ᵢ ∈ Q_f` and `d = (X^{i²·eᵢ})ᵢ` is
  `uⁿ`-divisible modulo `N` for every `n` (`UPi.not_isNoetherianRing_localization_of_deep`).

So every neighbourhood of the regular point `N` contains a non-regular point.  This is the
`MP_14` counterexample for J-1 (`P_141`).
-/

noncomputable section

namespace DartLean
namespace PiPowerSeriesJ1

open PowerSeries UPi

universe u v

/-! ## The base: every stalk of a product of fields is a field -/

section Base

variable {ι : Type u} (K : ι → Type v) [∀ i, Field (K i)]

/-- **Every stalk of `∏ K` is a field.**  For `a ∈ p`, the idempotent `e = a·a⁻¹` lies in `p`, so
`1 - e ∉ p`, and `a·(1 - e) = 0` kills `a` in the stalk. -/
theorem isField_localization_pi (p : Ideal (∀ i, K i)) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro a ha
  rw [RingHom.mem_ker]
  have he : a * a⁻¹ ∈ p := p.mul_mem_right _ ha
  have hne : (1 - a * a⁻¹) ∈ p.primeCompl := by
    intro hmem
    exact (‹p.IsPrime›.ne_top) ((Ideal.eq_top_iff_one _).mpr (by
      simpa using p.add_mem he hmem))
  have hzero : a * (1 - a * a⁻¹) = 0 := by
    funext i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.inv_apply, Pi.zero_apply]
    by_cases hai : a i = 0
    · simp [hai]
    · rw [mul_inv_cancel₀ hai, sub_self, mul_zero]
  exact (IsLocalization.map_eq_zero_iff p.primeCompl _ a).mpr ⟨⟨_, hne⟩, by
    rw [mul_comm]; exact hzero⟩

omit [∀ i, Field (K i)] in
theorem regularLocus_pi_eq_univ [∀ i, Field (K i)] : regularLocus (∀ i, K i) = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true]
  have hF := isField_localization_pi K p.asIdeal
  let : Field (Localization.AtPrime p.asIdeal) := hF.toField
  change IsRegularLocalRing (Localization.AtPrime p.asIdeal)
  infer_instance

/-- **`∏ K` is J-1.** -/
theorem P_141_pi : P_141.left (∀ i, K i) := by
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus (∀ i, K i))
  rw [regularLocus_pi_eq_univ]
  exact isOpen_univ

end Base

/-! ## The power series side -/

section PS

variable {ι : Type u} (K : Type v) [Field K] (𝒰 : Ultrafilter ι) (h : ι → ℕ)

variable {K}

/-- `eᵢ = ord(fᵢ) + 1` (with `ord 0` read as `0`). -/
def e (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) (i : ι) : ℕ := (f i).order.toNat + 1

/-- The prime `Q_f = {a | ∀ n, n·eᵢ ≤ ord(aᵢ) for `𝒰`-almost all `i`}`. -/
def Q (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) : Ideal (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) where
  carrier := {a | ∀ n : ℕ, {i | ((n * e f i : ℕ) : ℕ∞) ≤ (a i).order} ∈ 𝒰}
  zero_mem' n := Filter.mem_of_superset Filter.univ_mem fun i _ => by simp
  add_mem' {a b} ha hb n := by
    refine Filter.mem_of_superset (Filter.inter_mem (ha n) (hb n)) fun i ⟨hai, hbi⟩ => ?_
    exact (le_min hai hbi).trans (min_order_le_order_add _ _)
  smul_mem' c a ha n := by
    refine Filter.mem_of_superset (ha n) fun i hai => ?_
    change _ ≤ (c i * a i).order
    rw [order_mul]
    exact hai.trans le_add_self

variable {𝒰}

theorem mem_Q {f a : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K} :
    a ∈ Q 𝒰 f ↔ ∀ n : ℕ, {i | ((n * e f i : ℕ) : ℕ∞) ≤ (a i).order} ∈ 𝒰 := Iff.rfl

theorem notMem_Q_iff {f a : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K} :
    a ∉ Q 𝒰 f ↔ ∃ n : ℕ, {i | (a i).order < ((n * e f i : ℕ) : ℕ∞)} ∈ 𝒰 := by
  rw [mem_Q, not_forall]
  refine exists_congr fun n => ?_
  rw [← Ultrafilter.compl_mem_iff_notMem]
  simp [Set.compl_def, not_le]

instance (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) : (Q 𝒰 f).IsPrime where
  ne_top' htop := by
    have h1 : (1 : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) ∈ Q 𝒰 f := htop ▸ Submodule.mem_top
    have hs := h1 1
    have : {i | ((1 * e f i : ℕ) : ℕ∞) ≤ ((1 : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) i).order} = ∅ := by
      ext i
      simp [e, order_one]
    rw [this] at hs
    exact 𝒰.empty_notMem hs
  mem_or_mem' {a b} hab := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := notMem_Q_iff.mp hcon.1
    obtain ⟨m, hm⟩ := notMem_Q_iff.mp hcon.2
    have hs := Filter.inter_mem (Filter.inter_mem hn hm) (hab (n + m))
    obtain ⟨i, ⟨hai, hbi⟩, habi⟩ := Filter.nonempty_of_mem hs
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, order_mul] at hai hbi habi
    have := ENat.add_lt_add hai hbi
    rw [← Nat.cast_add, ← add_mul] at this
    exact absurd habi (not_le.mpr this)

theorem nilGerm_le_Q (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) : nilGerm (R := fun _ : ι => PowerSeries K) 𝒰 ≤ Q 𝒰 f :=
  fun a ha n => Filter.mem_of_superset (mem_nilGerm.mp ha) fun i hi => by
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [hi, order_zero]
    exact le_top

theorem notMem_Q_self {f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K} (hf : f ∉ nilGerm (R := fun _ : ι => PowerSeries K) 𝒰) :
    f ∉ Q 𝒰 f := by
  intro hmem
  have hA : {i | f i ≠ 0} ∈ 𝒰 := by
    have hc := (Ultrafilter.compl_mem_iff_notMem (f := 𝒰)).mpr (fun h' => hf (mem_nilGerm.mpr h'))
    simpa [Set.compl_def] using hc
  obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hmem 1) hA)
  simp only [Set.mem_ofPred_eq, one_mul, e] at hi1 hi2
  have hfin : (f i).order ≠ ⊤ := fun h' => hi2 (order_eq_top.mp h')
  rw [← ENat.natCast_toNat hfin] at hi1
  simp only [ENat.toNat_natCast] at hi1
  have := ENat.natCast_le_natCast.mp hi1
  omega

/-- The uniformizer-like element `u = (X^{hᵢ·eᵢ})ᵢ`. -/
def uElt (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K := fun i => X ^ (h i * e f i)

/-- The deep element `d = (X^{hᵢ·hᵢ·eᵢ})ᵢ`. -/
def dElt (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K := fun i => X ^ (h i * h i * e f i)

variable {h}

theorem uElt_mem_Q (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) :
    uElt h f ∈ Q 𝒰 f := fun n =>
  Filter.mem_of_superset (htail n) fun i hi => by
    simp only [Set.mem_ofPred_eq, uElt, order_X_pow] at hi ⊢
    exact_mod_cast Nat.mul_le_mul_right _ hi

theorem dElt_deep (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) (n : ℕ) :
    ∃ c : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K,
      dElt h f - uElt h f ^ n * c ∈ nilGerm (R := fun _ : ι => PowerSeries K) 𝒰 := by
  refine ⟨fun i => X ^ ((h i - n) * h i * e f i), ?_⟩
  refine mem_nilGerm.mpr (Filter.mem_of_superset (htail n) fun i hi => ?_)
  simp only [Set.mem_ofPred_eq] at hi
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, dElt, uElt]
  rw [← pow_mul, ← pow_add, sub_eq_zero]
  congr 1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  rw [hk, Nat.add_sub_cancel_left]
  ring

theorem dElt_ne_zero_in_stalk (f : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) :
    algebraMap (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) (Localization.AtPrime (Q 𝒰 f)) (dElt h f) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Q 𝒰 f).primeCompl
    (Localization.AtPrime (Q 𝒰 f)) (dElt h f)).mp h0
  have hzero : (m : DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) = 0 := by
    funext i
    have hi := congrFun hm i
    simp only [Pi.mul_apply, Pi.zero_apply, dElt] at hi
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero _ X_ne_zero)
  exact m.property (hzero ▸ (Q 𝒰 f).zero_mem)

/-- **The headline computation**: for any ultrafilter `𝒰` along which some `h : ι → ℕ` tends to
infinity, `∏ K⟦X⟧` is not J-1. -/
theorem not_isOpen_regularLocus (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) :
    ¬ IsOpen (regularLocus (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K)) := by
  intro hopen
  have : (nilGerm (R := fun _ : ι => PowerSeries K) 𝒰).IsPrime := nilGerm_isPrime _
  have hN : (⟨_, this⟩ : PrimeSpectrum (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K)) ∈ regularLocus (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K) := by
    have hF : IsField (Localization.AtPrime (nilGerm (R := fun _ : ι => PowerSeries K) 𝒰)) :=
      isField_localization_nilGerm (R := fun _ : ι => PowerSeries K) 𝒰
    let : Field (Localization.AtPrime (nilGerm (R := fun _ : ι => PowerSeries K) 𝒰)) :=
      hF.toField
    change IsRegularLocalRing (Localization.AtPrime _)
    infer_instance
  obtain ⟨v, hv, hmemv, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hN hopen
  obtain ⟨f, rfl⟩ := hv
  have hfN : f ∉ nilGerm (R := fun _ : ι => PowerSeries K) 𝒰 := by
    simpa [PrimeSpectrum.mem_basicOpen] using hmemv
  have hQ : (⟨Q 𝒰 f, inferInstance⟩ : PrimeSpectrum (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K)) ∈
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (DartLean.PiPowerSeriesDomainJ1.T (ι := ι) K))) := by
    simpa [PrimeSpectrum.mem_basicOpen] using notMem_Q_self hfN
  have hreg : IsRegularLocalRing (Localization.AtPrime (Q 𝒰 f)) := hsub hQ
  exact not_isNoetherianRing_localization_of_deep (Q 𝒰 f) (nilGerm_le_Q f) (uElt_mem_Q htail f)
    (dElt_deep htail f) (dElt_ne_zero_in_stalk f) inferInstance

end PS

/-! ## The `MP_14`-shaped witness -/

/-- The index `ℕ` in `Type u`. -/
abbrev Ix : Type u := ULift.{u} ℕ

/-- The ultrafilter on `Ix` transported from the hyperfilter on `ℕ`. -/
def Uf' : Ultrafilter Ix.{u} := PiIntJ1.Uf.map ULift.up

theorem tail_mem_Uf' (n : ℕ) : {i : Ix.{u} | n ≤ i.down} ∈ Uf'.{u} := by
  change ULift.up ⁻¹' {i : Ix.{u} | n ≤ i.down} ∈ PiIntJ1.Uf
  exact PiIntJ1.tail_mem_Uf n

/-- `∏_ℕ ℚ` is J-1. -/
theorem P_141_piQ : P_141.left (∀ _ : Ix.{u}, QWitness.{u}) :=
  P_141_pi (fun _ : Ix.{u} => QWitness.{u})

/-- `∏_ℕ ℚ⟦X⟧` is not J-1. -/
theorem not_P_141_piQPowerSeries : ¬ P_141.left (∀ _ : Ix.{u}, PowerSeries QWitness.{u}) := by
  rintro ⟨_, hopen⟩
  exact not_isOpen_regularLocus (K := QWitness.{u}) (h := ULift.down) tail_mem_Uf' hopen

end PiPowerSeriesJ1
end DartLean
