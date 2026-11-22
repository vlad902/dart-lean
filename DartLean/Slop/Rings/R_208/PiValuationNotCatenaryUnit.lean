module

public import DartLean.Slop.Dimension.NoCoverQuotient

@[expose] public section

namespace DartLean

/-! # `PiValCat` with divisibility only up to a `π`-unit

`PiValCat` needs divisibility to be total in every factor (valuation rings).  Below `Q_1` it is
enough that any two elements become comparable after multiplying one of them by an element `u`
**not divisible by `π`** (e.g. `ℚ[x]` with `π = x`: compare `x^k a'` and `x^l b'`): such `u` lie
outside `Q_1`, hence outside every prime `P ⊆ Q_1`, so primes between the nil-germ and `Q_1` are
still totally ordered (`le_of_mem_of_notMem'`), and the no-cover obstruction below `Q_1` goes through
verbatim (`exists_noCover_ultra'`). -/

namespace PiValCat

open UPi PiPrimeOrderJ1

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] {π : ∀ i, A i} {𝒰 : Ultrafilter ι}

theorem notMem_Qe_one_of_not_dvd {u : ∀ i, A i} (hu : ∀ i, ¬ π i ∣ u i) :
    u ∉ Qe π 𝒰 (fun _ => 1) := by
  intro hmem
  have h1 := hmem 1
  have : {i | (((1 * 1 : ℕ)) : ℕ∞) ≤ ord π i (u i)} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ord,
      emultiplicity_eq_zero.mpr (hu i)]
    simp
  rw [this] at h1
  exact Filter.empty_notMem _ h1

/-- Primes between the nil-germ and `Q_1` are totally ordered under unit-twisted divisibility. -/
theorem le_of_mem_of_notMem'
    (hval : ∀ i (a b : A i), ∃ u, ¬ π i ∣ u ∧ (a ∣ b * u ∨ b ∣ a * u))
    {P Q : Ideal (∀ i, A i)} (hPp : P.IsPrime) (hQp : Q.IsPrime)
    (hP : nilGerm (R := A) 𝒰 ≤ P) (hQ : nilGerm (R := A) 𝒰 ≤ Q)
    (hP1 : P ≤ Qe π 𝒰 (fun _ => 1)) (hQ1 : Q ≤ Qe π 𝒰 (fun _ => 1)) {b : ∀ i, A i}
    (hbQ : b ∈ Q) (hbP : b ∉ P) : P ≤ Q := by
  intro x hx
  by_contra hxQ
  choose u hu hdiv using fun i => hval i (x i) (b i)
  have huQ1 := notMem_Qe_one_of_not_dvd (𝒰 := 𝒰) hu
  have hU : {i | x i ∣ b i * u i} ∪ {i | b i ∣ x i * u i} ∈ 𝒰 := by
    have : {i | x i ∣ b i * u i} ∪ {i | b i ∣ x i * u i} = Set.univ := by
      ext i
      simpa using hdiv i
    rw [this]
    exact Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.mp hU with h | h
  · obtain ⟨c, hc⟩ := exists_sub_mul_mem_nilGerm (y := b * u) h
    have hbu : b * u ∈ P := by simpa using P.add_mem (P.mul_mem_right c hx) (hP hc)
    rcases hPp.mem_or_mem hbu with h' | h'
    · exact hbP h'
    · exact huQ1 (hP1 h')
  · obtain ⟨c, hc⟩ := exists_sub_mul_mem_nilGerm (y := x * u) h
    have hxu : x * u ∈ Q := by simpa using Q.add_mem (Q.mul_mem_right c hbQ) (hQ hc)
    rcases hQp.mem_or_mem hxu with h' | h'
    · exact hxQ h'
    · exact huQ1 (hQ1 h')

variable [∀ i, IsDomain (A i)]

/-- **No lower cover of `Q_1` above the nil-germ** (unit-twisted version). -/
theorem exists_between_Qe_one' (hπ : ∀ i, Prime (π i))
    (hfin : ∀ i (a : A i), a ≠ 0 → FiniteMultiplicity (π i) a)
    (hval : ∀ i (a b : A i), ∃ u, ¬ π i ∣ u ∧ (a ∣ b * u ∨ b ∣ a * u)) {P' : Ideal (∀ i, A i)}
    (hP'p : P'.IsPrime) (hP' : nilGerm (R := A) 𝒰 ≤ P') (hlt : P' < Qe π 𝒰 (fun _ => 1)) :
    ∃ g : ι → ℕ, {i | 1 ≤ g i} ∈ 𝒰 ∧ P' < Qe π 𝒰 g ∧ Qe π 𝒰 g < Qe π 𝒰 (fun _ => 1) := by
  obtain ⟨b, hbQ, hbP⟩ := IsConcreteLE.exists_of_lt hlt
  have hbN : {i | b i ≠ 0} ∈ 𝒰 := by
    have hc := (Ultrafilter.compl_mem_iff_notMem (f := 𝒰)).mpr
      (fun h => hbP (hP' (mem_nilGerm.mpr h)))
    simpa [Set.compl_def] using hc
  set g : ι → ℕ := fun i => Nat.sqrt (ord π i (b i)).toNat with hgdef
  have hgn : ∀ n : ℕ, {i | n ≤ g i ∧ ((n * g i : ℕ) : ℕ∞) ≤ ord π i (b i)} ∈ 𝒰 := by
    intro n
    refine Filter.mem_of_superset (Filter.inter_mem (hbQ (n * n)) hbN) fun i ⟨h1, h2⟩ => ?_
    simp only [Set.mem_ofPred_eq, mul_one] at h1 h2 ⊢
    have hfin' : ord π i (b i) ≠ ⊤ := (emultiplicity_lt_top.mpr (hfin i _ h2)).ne
    have heq := ENat.natCast_toNat hfin'
    rw [← heq] at h1 ⊢
    have h1' := ENat.natCast_le_natCast.mp h1
    have hng : n ≤ g i := Nat.le_sqrt.mpr h1'
    refine ⟨hng, ENat.natCast_le_natCast.mpr ?_⟩
    calc n * g i ≤ g i * g i := Nat.mul_le_mul_right _ hng
      _ ≤ _ := Nat.sqrt_le _
  have hg : ∀ n : ℕ, {i | n ≤ g i} ∈ 𝒰 := fun n =>
    Filter.mem_of_superset (hgn n) fun i hi => hi.1
  have hg1 := hg 1
  have hQg := Qe_isPrime (𝒰 := 𝒰) hπ hg1
  refine ⟨g, hg1, ?_, ?_⟩
  · have hbg : b ∈ Qe π 𝒰 g := fun n => Filter.mem_of_superset (hgn n) fun i hi => hi.2
    have hle := le_of_mem_of_notMem' hval hP'p hQg hP' (nilGerm_le_Qe g) hlt.le
      (Qe_le_Qe_one hg1) hbg hbP
    exact lt_of_le_of_ne hle fun heq => hbP (heq ▸ hbg)
  · refine lt_of_le_of_ne (Qe_le_Qe_one hg1) fun heq => ?_
    exact pow_notMem_Qe hπ hg1 (heq ▸ pow_mem_Qe_one hπ hg)

/-- **The ultraproduct is not catenary** (unit-twisted version), in the no-cover form. -/
theorem exists_noCover_ultra' (π : ∀ i, A i) (𝒰 : Ultrafilter ι) (hπ : ∀ i, Prime (π i))
    (hfin : ∀ i (a : A i), a ≠ 0 → FiniteMultiplicity (π i) a)
    (hval : ∀ i (a b : A i), ∃ u, ¬ π i ∣ u ∧ (a ∣ b * u ∨ b ∣ a * u)) {h : ι → ℕ}
    (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) :
    ∃ p q : PrimeSpectrum ((∀ i, A i) ⧸ nilGerm (R := A) 𝒰), p < q ∧
      ∀ r, p ≤ r → r < q → ∃ r', r < r' ∧ r' < q := by
  have hP := Qe_isPrime (𝒰 := 𝒰) hπ (htail 1)
  have hQ := Qe_isPrime (𝒰 := 𝒰) (e := fun _ => 1) hπ
    (by simp only [le_refl, Set.ofPred_true]; exact Filter.univ_mem)
  refine noCover_quotient (nilGerm (R := A) 𝒰) (p := ⟨Qe π 𝒰 h, hP⟩)
    (q := ⟨Qe π 𝒰 (fun _ => 1), hQ⟩) (nilGerm_le_Qe h) ?_ fun r hpr hrq => ?_
  · change Qe π 𝒰 h < Qe π 𝒰 (fun _ => 1)
    refine lt_of_le_of_ne (Qe_le_Qe_one (htail 1)) fun heq => ?_
    exact pow_notMem_Qe hπ (htail 1) (heq ▸ pow_mem_Qe_one hπ htail)
  · have hrN : nilGerm (R := A) 𝒰 ≤ r.asIdeal := (nilGerm_le_Qe h).trans hpr
    obtain ⟨g, hg1, h1, h2⟩ := exists_between_Qe_one' hπ hfin hval r.isPrime hrN hrq
    exact ⟨⟨Qe π 𝒰 g, Qe_isPrime hπ hg1⟩, h1, h2⟩

end PiValCat

end DartLean
