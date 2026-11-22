module

public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Products.UltrafilterPiPrime

@[expose] public section

/-! # `∏ᵢ Aᵢ` is not J-1 when every factor is a domain with a prime of finite multiplicity

The argument of `DartLean/Slop/RingProperties/P_141/PiPowerSeriesNotJ1.lean` (for `∏ K⟦X⟧`) with the `X`-adic order
replaced by `ordᵢ = emultiplicity πᵢ` for a prime `πᵢ ∈ Aᵢ` such that every nonzero element of
`Aᵢ` has finite `πᵢ`-multiplicity (e.g. `Aᵢ = ℤ_p`, `πᵢ = p`, giving `Ẑ = ∏_p ℤ_p`):

* the nil-germ prime `N = {a | aᵢ = 0 for 𝒰-almost all i}` is a regular point (field stalk);
* for a basic open `D(f) ∋ N`, put `eᵢ = ordᵢ(fᵢ) + 1` and
  `Q_f = {a | ∀ n, n·eᵢ ≤ ordᵢ(aᵢ) for 𝒰-almost all i}`: a prime containing `N`, missing `f`;
* the stalk at `Q_f` is not Noetherian: `u = (πᵢ^{hᵢ eᵢ})ᵢ ∈ Q_f` and `d = (πᵢ^{hᵢ² eᵢ})ᵢ` is
  `uⁿ`-divisible modulo `N` for every `n`, for any `h` tending to infinity along `𝒰`. -/

noncomputable section

namespace DartLean
namespace PiPrimeOrderJ1

open UPi

universe u v

variable {ι : Type u} {A : ι → Type v} [∀ i, CommRing (A i)] (π : ∀ i, A i)
  (𝒰 : Ultrafilter ι) (h : ι → ℕ)

/-- `ordᵢ(a) = emultiplicity πᵢ a`. -/
def ord (i : ι) (a : A i) : ℕ∞ := emultiplicity (π i) a

/-- `eᵢ = ordᵢ(fᵢ) + 1` (with `ord = ⊤` read as `0`). -/
def e (f : ∀ i, A i) (i : ι) : ℕ := (ord π i (f i)).toNat + 1

/-- The ideal `Q_f = {a | ∀ n, n·eᵢ ≤ ordᵢ(aᵢ) for 𝒰-almost all i}`. -/
def Q (f : ∀ i, A i) : Ideal (∀ i, A i) where
  carrier := {a | ∀ n : ℕ, {i | ((n * e π f i : ℕ) : ℕ∞) ≤ ord π i (a i)} ∈ 𝒰}
  zero_mem' n := Filter.mem_of_superset Filter.univ_mem fun i _ => by
    simp [ord, emultiplicity_zero_right]
  add_mem' {a b} ha hb n := by
    refine Filter.mem_of_superset (Filter.inter_mem (ha n) (hb n)) fun i ⟨hai, hbi⟩ => ?_
    exact (le_min hai hbi).trans min_le_emultiplicity_add
  smul_mem' c a ha n := by
    refine Filter.mem_of_superset (ha n) fun i hai => ?_
    change _ ≤ emultiplicity (π i) (c i * a i)
    exact hai.trans (emultiplicity_le_emultiplicity_of_dvd_right (dvd_mul_left _ _))

/-- The element `u = (πᵢ^{hᵢ·eᵢ})ᵢ`. -/
def uElt (f : ∀ i, A i) : ∀ i, A i := fun i => π i ^ (h i * e π f i)

/-- The deep element `d = (πᵢ^{hᵢ·hᵢ·eᵢ})ᵢ`. -/
def dElt (f : ∀ i, A i) : ∀ i, A i := fun i => π i ^ (h i * h i * e π f i)

variable {π 𝒰}

theorem mem_Q {f a : ∀ i, A i} :
    a ∈ Q π 𝒰 f ↔ ∀ n : ℕ, {i | ((n * e π f i : ℕ) : ℕ∞) ≤ ord π i (a i)} ∈ 𝒰 := Iff.rfl

theorem notMem_Q_iff {f a : ∀ i, A i} :
    a ∉ Q π 𝒰 f ↔ ∃ n : ℕ, {i | ord π i (a i) < ((n * e π f i : ℕ) : ℕ∞)} ∈ 𝒰 := by
  rw [mem_Q, not_forall]
  refine exists_congr fun n => ?_
  rw [← Ultrafilter.compl_mem_iff_notMem]
  simp [Set.compl_def, not_le]

theorem Q_isPrime [∀ i, IsDomain (A i)] (hπ : ∀ i, Prime (π i)) (f : ∀ i, A i) : (Q π 𝒰 f).IsPrime where
  ne_top' htop := by
    have h1 : (1 : ∀ i, A i) ∈ Q π 𝒰 f := htop ▸ Submodule.mem_top
    have hs := h1 1
    have : {i | ((1 * e π f i : ℕ) : ℕ∞) ≤ ord π i ((1 : ∀ i, A i) i)} = ∅ := by
      ext i
      simp [e, ord, emultiplicity_of_one_right (hπ i).not_isUnit]
    rw [this] at hs
    exact 𝒰.empty_notMem hs
  mem_or_mem' {a b} hab := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := notMem_Q_iff.mp hcon.1
    obtain ⟨m, hm⟩ := notMem_Q_iff.mp hcon.2
    have hs := Filter.inter_mem (Filter.inter_mem hn hm) (hab (n + m))
    obtain ⟨i, ⟨hai, hbi⟩, habi⟩ := Filter.nonempty_of_mem hs
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, ord, emultiplicity_mul (hπ i)] at hai hbi habi
    have := ENat.add_lt_add hai hbi
    rw [← Nat.cast_add, ← add_mul] at this
    exact absurd habi (not_le.mpr this)

theorem nilGerm_le_Q (f : ∀ i, A i) : nilGerm (R := A) 𝒰 ≤ Q π 𝒰 f :=
  fun a ha n => Filter.mem_of_superset (mem_nilGerm.mp ha) fun i hi => by
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [hi, ord, emultiplicity_zero_right]
    exact le_top

theorem notMem_Q_self (hfin : ∀ i (a : A i), a ≠ 0 → FiniteMultiplicity (π i) a)
    {f : ∀ i, A i} (hf : f ∉ nilGerm (R := A) 𝒰) : f ∉ Q π 𝒰 f := by
  intro hmem
  have hA : {i | f i ≠ 0} ∈ 𝒰 := by
    have hc := (Ultrafilter.compl_mem_iff_notMem (f := 𝒰)).mpr (fun h' => hf (mem_nilGerm.mpr h'))
    simpa [Set.compl_def] using hc
  obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hmem 1) hA)
  simp only [Set.mem_ofPred_eq, one_mul, e] at hi1 hi2
  have hfin' : ord π i (f i) ≠ ⊤ := (emultiplicity_lt_top.mpr (hfin i _ hi2)).ne
  rw [← ENat.natCast_toNat hfin'] at hi1
  simp only [ENat.toNat_natCast] at hi1
  have := ENat.natCast_le_natCast.mp hi1
  omega

variable {h}

theorem uElt_mem_Q [∀ i, IsDomain (A i)] (hπ : ∀ i, Prime (π i)) (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰)
    (f : ∀ i, A i) : uElt π h f ∈ Q π 𝒰 f := fun n =>
  Filter.mem_of_superset (htail n) fun i hi => by
    simp only [Set.mem_ofPred_eq, uElt, ord, emultiplicity_pow_self_of_prime (hπ i)] at hi ⊢
    exact_mod_cast Nat.mul_le_mul_right _ hi

theorem dElt_deep (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) (f : ∀ i, A i) (n : ℕ) :
    ∃ c : ∀ i, A i, dElt π h f - uElt π h f ^ n * c ∈ nilGerm (R := A) 𝒰 := by
  refine ⟨fun i => π i ^ ((h i - n) * h i * e π f i), ?_⟩
  refine mem_nilGerm.mpr (Filter.mem_of_superset (htail n) fun i hi => ?_)
  simp only [Set.mem_ofPred_eq] at hi
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, dElt, uElt]
  rw [← pow_mul, ← pow_add, sub_eq_zero]
  congr 1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  rw [hk, Nat.add_sub_cancel_left]
  ring

theorem dElt_ne_zero_in_stalk [∀ i, IsDomain (A i)] (hπ : ∀ i, Prime (π i)) (f : ∀ i, A i)
    [(Q π 𝒰 f).IsPrime] :
    algebraMap (∀ i, A i) (Localization.AtPrime (Q π 𝒰 f)) (dElt π h f) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Q π 𝒰 f).primeCompl
    (Localization.AtPrime (Q π 𝒰 f)) (dElt π h f)).mp h0
  have hzero : (m : ∀ i, A i) = 0 := by
    funext i
    have hi := congrFun hm i
    simp only [Pi.mul_apply, Pi.zero_apply, dElt] at hi
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero _ (hπ i).ne_zero)
  exact m.property (hzero ▸ (Q π 𝒰 f).zero_mem)

/-- **Headline**: if every `Aᵢ` is a domain with a prime `πᵢ` of finite multiplicity on nonzero
elements, and some `h : ι → ℕ` tends to infinity along `𝒰`, then `∏ᵢ Aᵢ` is not J-1. -/
theorem not_isOpen_regularLocus [∀ i, IsDomain (A i)] (hπ : ∀ i, Prime (π i))
    (hfin : ∀ i (a : A i), a ≠ 0 → FiniteMultiplicity (π i) a)
    (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) :
    ¬ IsOpen (regularLocus (∀ i, A i)) := by
  intro hopen
  have : (nilGerm (R := A) 𝒰).IsPrime := nilGerm_isPrime _
  have hN : (⟨_, this⟩ : PrimeSpectrum (∀ i, A i)) ∈ regularLocus (∀ i, A i) := by
    have hF : IsField (Localization.AtPrime (nilGerm (R := A) 𝒰)) :=
      isField_localization_nilGerm (R := A) 𝒰
    let : Field (Localization.AtPrime (nilGerm (R := A) 𝒰)) := hF.toField
    change IsRegularLocalRing (Localization.AtPrime _)
    infer_instance
  obtain ⟨v, hv, hmemv, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hN hopen
  obtain ⟨f, rfl⟩ := hv
  have hfN : f ∉ nilGerm (R := A) 𝒰 := by
    simpa [PrimeSpectrum.mem_basicOpen] using hmemv
  have := Q_isPrime (𝒰 := 𝒰) hπ f
  have hQ : (⟨Q π 𝒰 f, inferInstance⟩ : PrimeSpectrum (∀ i, A i)) ∈
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (∀ i, A i))) := by
    simpa [PrimeSpectrum.mem_basicOpen] using notMem_Q_self hfin hfN
  have hreg : IsRegularLocalRing (Localization.AtPrime (Q π 𝒰 f)) := hsub hQ
  exact not_isNoetherianRing_localization_of_deep (Q π 𝒰 f) (nilGerm_le_Q f)
    (uElt_mem_Q hπ htail f) (dElt_deep htail f) (dElt_ne_zero_in_stalk hπ f) inferInstance

end PiPrimeOrderJ1
end DartLean
