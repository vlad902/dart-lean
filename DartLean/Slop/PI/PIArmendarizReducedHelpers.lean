module

public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.Socle.MarkovMaxPIPrime
public import DartLean.Slop.Radicals.ArmendarizPrimeRadical
public import DartLean.Slop.RingProperties.P_11.Meta
public import DartLean.Slop.RingProperties.P_155.Meta
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal

@[expose] public section

/-! # A semiprime PI Armendariz ring is reduced

**Theorem** (`PIArmReduced.isReduced_of_semiprime_of_P_51_of_P_155`).  A semiprime ring with a
polynomial identity that is Armendariz is reduced.

The proof needs no finiteness of minimal primes (no Rowen 4.5.7).  Pass to `S[X]`, which is
semiprime, PI, Armendariz (Anderson–Camillo) and semiprimitive (`PISemiprimeNil`), so the
Rowen–Razmyslov core applies.  Let `a² = 0`, `a ≠ 0`, `I = SaS`.

1. **Relative Formanek coordinates** (`PIRowen.exists_core_rel`, the core of McConnell–Robson 13.6.4 with
   the Cramer identity for `z ∈ I`): there are `c ≠ 0` central in `I` and central-valued `φⱼ` with
   `φⱼ(x) ∈ SxS` and `c x = ∑ φⱼ(x) vⱼ` for all `x`.
2. Let `Z` be the centre (reduced, since `S` is semiprime) and `𝔭` a minimal prime of `Z` with
   `c ∉ 𝔭`.  Put `N = {x | ∃ s ∈ Z ∖ 𝔭, s x = 0}` (`torsionIdeal`).  Every `z ∈ 𝔭` is killed by
   some `s ∉ 𝔭`, so the coordinates show: `x ∉ N` ⟹ some `φⱼ(x) ∉ 𝔭`.  Hence `N` is prime
   (`isPrimeIdeal_torsionIdeal`): if `x, y ∉ N` and `xSy ⊆ N`, then `φⱼ(x) φₖ(y) ∈ N ∩ Z ⊆ 𝔭`.
3. `S ⧸ N` is Armendariz (`P_155_quotient_torsionIdeal`: clear the finitely many coefficients of
   `fg` with one `s ∉ 𝔭`), prime and PI, hence left Goldie (`T_100138`) and left McCoy, hence
   reduced (`isReduced_of_semiprime_of_goldie_of_mcCoy`).  So `a ∈ N`, hence `c ∈ I ⊆ N` and
   `c ∈ 𝔭`, a contradiction.
-/

universe u

namespace DartLean

namespace PIArmReduced

open P51 CentralPoly PIRowen Polynomial

/-! ### Razmyslov values in ideals -/

section Core

variable {S : Type u} [Ring S] {t : ℕ}

/-- `razVal` lies in every two-sided ideal containing one of its `v`-arguments. -/
theorem razVal_mem_of_mem {J : TwoSidedIdeal S} (v w : Fin t → S) (z : S) (i : Fin t)
    (hi : v i ∈ J) : razVal v w z ∈ J := by
  classical
  rw [← MarkovMaxPI.mk'_eq_zero_iff, map_razVal]
  have hv : (fun j => J.ringCon.mk' (v j)) =
      Function.update (fun j => J.ringCon.mk' (v j)) i 0 := by
    funext j
    by_cases hj : j = i
    · subst hj; simpa using (MarkovMaxPI.mk'_eq_zero_iff J (v j)).mpr hi
    · simp [hj]
  rw [hv, ← razAlt_apply ℤ]
  exact AlternatingMap.map_update_zero _ _ _

end Core

/-! ### Minimal primes of a reduced commutative ring -/

/-- In a reduced commutative ring, an element of a minimal prime `𝔭` is killed by an element
outside `𝔭`. -/
theorem exists_mul_eq_zero_of_mem_minimalPrimes {Z : Type*} [CommRing Z] [IsReduced Z]
    {p : Ideal Z} (hp : p ∈ minimalPrimes Z) {x : Z} (hx : x ∈ p) : ∃ s ∉ p, s * x = 0 := by
  have hpp : p.IsPrime := hp.1.1
  have := IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes p hp
    (Localization.AtPrime p)
  have hnil : IsNilpotent (algebraMap Z (Localization.AtPrime p) x) := by
    rw [nilpotent_iff_mem_prime]
    intro J hJ
    have hJm : J = IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
      congrArg PrimeSpectrum.asIdeal
        (Subsingleton.elim (⟨J, hJ⟩ : PrimeSpectrum _)
          ⟨_, (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩)
    rw [hJm]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p x).mpr hx
  obtain ⟨n, hn⟩ := hnil
  rw [← map_pow, IsLocalization.map_eq_zero_iff p.primeCompl] at hn
  obtain ⟨⟨m, hm⟩, hmx⟩ := hn
  refine ⟨m, hm, IsNilpotent.eq_zero ⟨n + 1, ?_⟩⟩
  calc (m * x) ^ (n + 1) = m ^ n * x * (m * x ^ n) := by ring
    _ = 0 := by simp only at hmx; rw [hmx, mul_zero]

/-! ### The central torsion ideal at a prime of the centre -/

section Torsion

variable {S : Type u} [Ring S] (p : Ideal (Subring.center S)) [hp : p.IsPrime]

/-- `N_𝔭 = {x | ∃ s ∈ Z(S) ∖ 𝔭, s x = 0}`, the kernel of the central localization at `𝔭`. -/
def torsionIdeal : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {x | ∃ s : Subring.center S, s ∉ p ∧ (s : S) * x = 0}
    ⟨1, (Ideal.ne_top_iff_one p).mp hp.ne_top, mul_zero _⟩
    (by
      rintro x y ⟨s, hs, hx⟩ ⟨s', hs', hy⟩
      refine ⟨s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
      have e1 : (s : S) * s' * x = s' * (s * x) := by rw [DartLean.MarkovMaxPICore.center_comm s (s' : S), mul_assoc]
      rw [Subring.coe_mul, mul_add, e1, mul_assoc, hx, hy, mul_zero, mul_zero, add_zero])
    (by
      rintro x ⟨s, hs, hx⟩
      exact ⟨s, hs, by rw [mul_neg, hx, neg_zero]⟩)
    (by
      rintro x y ⟨s, hs, hy⟩
      exact ⟨s, hs, by rw [← mul_assoc, DartLean.MarkovMaxPICore.center_comm s, mul_assoc, hy, mul_zero]⟩)
    (by
      rintro x y ⟨s, hs, hx⟩
      exact ⟨s, hs, by rw [← mul_assoc, hx, zero_mul]⟩)

theorem mem_torsionIdeal {x : S} :
    x ∈ torsionIdeal p ↔ ∃ s : Subring.center S, s ∉ p ∧ (s : S) * x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- Finitely many elements of `N_𝔭` share an annihilator outside `𝔭`. -/
theorem exists_common {ι : Type*} (F : Finset ι) (f : ι → S)
    (h : ∀ i ∈ F, f i ∈ torsionIdeal p) :
    ∃ s : Subring.center S, s ∉ p ∧ ∀ i ∈ F, (s : S) * f i = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one p).mp hp.ne_top, by simp⟩
  | insert j F hj ih =>
    obtain ⟨s, hs, hsF⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨s', hs', hs'j⟩ := (mem_torsionIdeal p).mp (h j (Finset.mem_insert_self j F))
    refine ⟨s * s', fun h => (hp.mem_or_mem h).elim hs hs', fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Subring.coe_mul, mul_assoc, hs'j, mul_zero]
    · rw [Subring.coe_mul, DartLean.MarkovMaxPICore.center_comm s, mul_assoc, hsF i hi, mul_zero]

/-- A central element of `N_𝔭` lies in `𝔭`. -/
theorem mem_of_coe_mem {z : Subring.center S} (hz : (z : S) ∈ torsionIdeal p) : z ∈ p := by
  obtain ⟨s, hs, hsz⟩ := (mem_torsionIdeal p).mp hz
  have : s * z = 0 := Subtype.ext (by simpa using hsz)
  exact (hp.mem_or_mem (this ▸ p.zero_mem)).resolve_left hs

/-- At a minimal prime of a reduced centre, `𝔭 ⊆ N_𝔭`. -/
theorem coe_mem_of_mem [IsReduced (Subring.center S)] (hmin : p ∈ minimalPrimes _)
    {z : Subring.center S} (hz : z ∈ p) : (z : S) ∈ torsionIdeal p := by
  obtain ⟨s, hs, hsz⟩ := exists_mul_eq_zero_of_mem_minimalPrimes hmin hz
  exact (mem_torsionIdeal p).mpr ⟨s, hs, by rw [← Subring.coe_mul, hsz]; rfl⟩

/-- **`S ⧸ N_𝔭` is Armendariz** when `S` is. -/
theorem P_155_quotient_torsionIdeal (h155 : P_155 S) :
    P_155 (torsionIdeal p).ringCon.Quotient := by
  classical
  set N := torsionIdeal p
  set π := N.ringCon.mk'
  have hπs : Function.Surjective π := N.ringCon.mk'_surjective
  intro F G hFG i j
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective π hπs F
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective π hπs G
  rw [← Polynomial.map_mul] at hFG
  have hmem : ∀ n, (f * g).coeff n ∈ N := fun n => by
    have := congrArg (fun q => q.coeff n) hFG
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact (MarkovMaxPI.mk'_eq_zero_iff N _).mp this
  obtain ⟨s, hs, hsk⟩ := exists_common p (f * g).support (fun n => (f * g).coeff n)
    (fun n _ => hmem n)
  have h0 : (C (s : S) * f) * g = 0 := by
    ext n
    rw [mul_assoc, coeff_C_mul, coeff_zero]
    by_cases hn : n ∈ (f * g).support
    · exact hsk n hn
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
  have := h155 _ _ h0 i j
  rw [coeff_C_mul, mul_assoc] at this
  rw [Polynomial.coeff_map, Polynomial.coeff_map, ← map_mul]
  exact (MarkovMaxPI.mk'_eq_zero_iff N _).mpr ((mem_torsionIdeal p).mpr ⟨s, hs, this⟩)

/-- If `a r b ∈ N` for all `r`, then `(SaS)(SbS) ⊆ N`. -/
theorem mul_mem_of_span {N : TwoSidedIdeal S} {a b : S} (hab : ∀ r, a * r * b ∈ N) {x y : S}
    (hx : x ∈ TwoSidedIdeal.span {a}) (hy : y ∈ TwoSidedIdeal.span {b}) : x * y ∈ N := by
  let B : TwoSidedIdeal S := TwoSidedIdeal.mk' {y | ∀ r, a * r * y ∈ N}
    (fun r => by rw [mul_zero]; exact N.zero_mem)
    (fun h1 h2 r => by rw [mul_add]; exact N.add_mem (h1 r) (h2 r))
    (fun h r => by rw [mul_neg]; exact N.neg_mem (h r))
    (fun {x y} h r => by rw [← mul_assoc, mul_assoc a]; exact h (r * x))
    (fun {x y} h r => by rw [← mul_assoc]; exact N.mul_mem_right _ _ (h r))
  have hB : TwoSidedIdeal.span {b} ≤ B :=
    TwoSidedIdeal.span_le.mpr (by
      rintro _ rfl
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hab)
  let A : TwoSidedIdeal S := TwoSidedIdeal.mk' {x | ∀ y ∈ TwoSidedIdeal.span {b}, x * y ∈ N}
    (fun y _ => by rw [zero_mul]; exact N.zero_mem)
    (fun h1 h2 y hy => by rw [add_mul]; exact N.add_mem (h1 y hy) (h2 y hy))
    (fun h y hy => by rw [neg_mul]; exact N.neg_mem (h y hy))
    (fun {x z} h y hy => by rw [mul_assoc]; exact N.mul_mem_left _ _ (h y hy))
    (fun {x z} h y hy => by
      rw [mul_assoc]; exact h _ ((TwoSidedIdeal.span {b}).mul_mem_left _ _ hy))
  have hA : TwoSidedIdeal.span {a} ≤ A :=
    TwoSidedIdeal.span_le.mpr (by
      rintro _ rfl
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun y hy => ?_
      have := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hB hy) 1
      rwa [mul_one] at this)
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp (hA hx) y hy

end Torsion

/-! ### The main theorem -/

section Main

variable {S : Type u} [Ring S]

/-- The centre of a semiprime ring is reduced. -/
theorem isReduced_center (hsemi : P_11 S) : IsReduced (Subring.center S) := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx => Subtype.ext (hsemi _ fun r => ?_)
  have hx' : (x : S) * x = 0 := by
    have := congrArg Subtype.val hx
    simpa [pow_two] using this
  rw [mul_assoc, ← DartLean.MarkovMaxPICore.center_comm x r, ← mul_assoc, hx', zero_mul]

/-- **Semiprimitive ∧ semiprime ∧ PI ∧ Armendariz ⟹ reduced.** -/
theorem isReduced_of_jacobson_eq_bot (hJ : Ring.jacobson S = ⊥) (hsemi : P_11 S)
    (h51 : P_51 S) (h155 : P_155 S) : IsReduced S := by
  classical
  refine DartLean.DuoDistributive.isReduced_of_sq fun a ha => ?_
  by_contra ha0
  set I : TwoSidedIdeal S := TwoSidedIdeal.span {a} with hIdef
  have haI : a ∈ I := TwoSidedIdeal.subset_span rfl
  have hI : I ≠ ⊥ := fun h => ha0 (by rw [h] at haI; exact (TwoSidedIdeal.mem_bot S).mp haI)
  obtain ⟨t, ⟨v₀, w₀, z₀, hz₀, hc0⟩, hcen, hcr⟩ := exists_core_rel h51 hJ I hI
  have hcenZ : ∀ (v : Fin t → S), razVal v w₀ z₀ ∈ Subring.center S := fun v =>
    Subring.mem_center_iff.mpr fun s => (hcen v w₀ z₀ hz₀ s).symm
  -- the coordinates
  set φ : S → Fin t → S := fun s j => (-1 : ℤ) ^ (j : ℕ) •
      razVal (Fin.removeNth j.succ (Fin.cons s v₀ : Fin (t + 1) → S)) w₀ z₀ with hφ
  have hφZ : ∀ s j, φ s j ∈ Subring.center S := fun s j =>
    Subring.zsmul_mem _ (hcenZ _) _
  have hφJ : ∀ (J : TwoSidedIdeal S) (s : S), s ∈ J → ∀ j, φ s j ∈ J := fun J s hs j =>
    J.zsmul_mem _ (razVal_mem_of_mem (Fin.removeNth j.succ (Fin.cons s v₀ : Fin (t + 1) → S))
      w₀ z₀ ⟨0, j.pos⟩ (by
      have : (j.succ.succAbove ⟨0, j.pos⟩ : Fin (t + 1)) = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      simpa [Fin.removeNth_apply, this] using hs))
  have hcoord : ∀ s, razVal v₀ w₀ z₀ * s = ∑ j, φ s j * v₀ j := fun s => by
    have h := hcr w₀ z₀ hz₀ (Fin.cons s v₀)
    rw [Fin.sum_univ_succ] at h
    have h0 : Fin.removeNth 0 (Fin.cons s v₀ : Fin (t + 1) → S) = v₀ := by
      simp [Fin.removeNth_zero]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ,
      h0] at h
    rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ, pow_succ, mul_neg_one, neg_smul, neg_neg, smul_mul_assoc]
  -- a minimal prime of the centre avoiding `c`
  have hZred := isReduced_center hsemi
  set cZ : Subring.center S := ⟨_, hcenZ v₀⟩
  obtain ⟨p, hp, hcp⟩ : ∃ p ∈ minimalPrimes (Subring.center S), cZ ∉ p := by
    by_contra hcon
    push Not at hcon
    have hrad : cZ ∈ (⊥ : Ideal (Subring.center S)).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.mpr fun q hq => hcon q hq
    obtain ⟨n, hn⟩ := hrad
    have : cZ = 0 := IsNilpotent.eq_zero ⟨n, (Submodule.mem_bot _).mp hn⟩
    exact hc0 (congrArg Subtype.val this)
  have hpp : p.IsPrime := hp.1.1
  set N := torsionIdeal p
  -- `x ∉ N` ⟹ some coordinate of `x` is outside `𝔭`
  have hA : ∀ x, x ∉ N → ∃ j, (⟨φ x j, hφZ x j⟩ : Subring.center S) ∉ p := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hsφ⟩ := exists_common p Finset.univ (fun j => φ x j)
      (fun j _ => coe_mem_of_mem p hp (hcon j))
    refine hx ((mem_torsionIdeal p).mpr ⟨s * cZ, fun h => (hpp.mem_or_mem h).elim hs hcp, ?_⟩)
    rw [Subring.coe_mul, mul_assoc]
    change (s : S) * (razVal v₀ w₀ z₀ * x) = 0
    rw [hcoord, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← mul_assoc, hsφ j (Finset.mem_univ _), zero_mul]
  -- `N` is prime
  have hNprime : IsPrimeIdeal N := by
    refine ⟨fun h => ?_, fun x y hxy => ?_⟩
    · have h1 : (1 : S) ∈ N := h ▸ trivial
      obtain ⟨s, hs, hs1⟩ := (mem_torsionIdeal p).mp h1
      have hs0 : s = 0 := by simpa using hs1
      exact hs (hs0 ▸ p.zero_mem)
    · by_contra hcon
      push Not at hcon
      obtain ⟨j, hj⟩ := hA x hcon.1
      obtain ⟨k, hk⟩ := hA y hcon.2
      have hmem : φ x j * φ y k ∈ N :=
        mul_mem_of_span hxy (hφJ _ x (TwoSidedIdeal.subset_span rfl) j)
          (hφJ _ y (TwoSidedIdeal.subset_span rfl) k)
      have := mem_of_coe_mem p (z := ⟨φ x j, hφZ x j⟩ * ⟨φ y k, hφZ y k⟩) hmem
      exact (hpp.mem_or_mem this).elim hj hk
  -- the prime quotient is a domain
  obtain ⟨hnt, hQ9⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hNprime
  have hQ51 : P_51 N.ringCon.Quotient :=
    P51.P_51_of_surjective N.ringCon.mk' N.ringCon.mk'_surjective h51
  have hQ155 : P_155 N.ringCon.Quotient := P_155_quotient_torsionIdeal p h155
  have hQred : IsReduced N.ringCon.Quotient :=
    isReduced_of_semiprime_of_goldie_of_mcCoy (T_29 hQ9) (T_100138_left hQ9 hQ51)
      (ArmendarizPrimeRadical.P_156_left_of_P_155 hQ155)
  have haN : a ∈ N := by
    rw [← MarkovMaxPI.mk'_eq_zero_iff]
    exact IsNilpotent.eq_zero ⟨2, by rw [← map_pow, pow_two, ha, map_zero]⟩
  have hIN : I ≤ N := TwoSidedIdeal.span_le.mpr (by rintro _ rfl; exact haN)
  exact hcp (mem_of_coe_mem p (hIN (razVal_mem v₀ w₀ hz₀)))

/-- **A semiprime PI Armendariz ring is reduced.** -/
theorem isReduced_of_semiprime_of_P_51_of_P_155 (hsemi : P_11 S) (hpi : P_51 S)
    (h : P_155 S) : IsReduced S := by
  have hX : IsReduced S[X] :=
    isReduced_of_jacobson_eq_bot (PISemiprimeNil.jacobson_polynomial_eq_bot hsemi hpi)
      (MP_12_P_11 hsemi) (P51.P_51_polynomial hpi) (MP_12_P_155 h)
  exact isReduced_of_injective (C : S →+* S[X]) C_injective

end Main

end PIArmReduced

end DartLean
