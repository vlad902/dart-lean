module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Framework.LocalizationMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # `T_100675` — commutative ∧ principal ideal ring ∧ ¬J-0 ⟹ Artinian

**Proof.**  Elementary; no literature source known for the rule (it also follows from
the Zariski–Samuel structure theorem for PIRs, *Commutative Algebra* I, Ch. IV §15, Thm 33, but the
argument below is shorter than that theorem).  Let `R` be a commutative PIR that is not Artinian.
1. `R` is Noetherian, so it has primes `𝔭 ⊊ 𝔮` (Artinian ⟺ Noetherian of dimension `0`).
2. Write `𝔮 = (t)`, `𝔭 = (p)`, `p = a t`.  As `t ∉ 𝔭`, `a ∈ 𝔭`, `a = b p`, and
   `f := 1 - b t ∉ 𝔮` satisfies `f p = p - b p t = p - a t = 0`, i.e. `f 𝔭 = 0`.
3. For `P ∈ D(f)`: `f 𝔭 = 0 ⊆ P` gives `𝔭 ⊆ P`, and every `x ∈ 𝔭` dies in `R_P` (`f x = 0`).  So
   `R_P` is a domain (`x y = 0` in `R_P` means `u x y = 0 ∈ 𝔭` with `u ∉ P ⊇ 𝔭`), a PIR, and
   local, hence regular (Mathlib's `IsRegularLocalRing` instance for local PIDs).
So `D(f) ∋ 𝔮` is a nonempty open subset of the regular locus: `R` is J-0.
-/

namespace PIRJZero

variable {A : Type u} [CommRing A]

/-- If a prime `𝔭` is killed by `f`, then for every prime `P ∌ f` the localization `A_P` is a
domain. -/
theorem isDomain_localization {𝔭 : Ideal A} (h𝔭 : 𝔭.IsPrime) {f : A}
    (hf : ∀ x ∈ 𝔭, f * x = 0) (P : Ideal A) [P.IsPrime] (hfP : f ∉ P) :
    IsDomain (Localization.AtPrime P) := by
  have hle : 𝔭 ≤ P := fun x hx =>
    ((inferInstance : P.IsPrime).mem_or_mem (hf x hx ▸ P.zero_mem)).resolve_left hfP
  have hkill : ∀ x ∈ 𝔭, ∀ s : P.primeCompl,
      IsLocalization.mk' (Localization.AtPrime P) x s = 0 := by
    intro x hx s
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨f, hfP⟩, hf x hx⟩
  have : NoZeroDivisors (Localization.AtPrime P) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
    obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨⟨m, hm⟩, hmxy⟩ := hab
    have hmem : m * (x * y) ∈ 𝔭 := hmxy ▸ 𝔭.zero_mem
    rcases h𝔭.mem_or_mem hmem with h | h
    · exact absurd (hle h) hm
    · rcases h𝔭.mem_or_mem h with h | h
      · exact Or.inl (hkill x h s)
      · exact Or.inr (hkill y h t)
  exact NoZeroDivisors.to_isDomain _

/-- **T_100675, core.** A commutative principal ideal ring that is not Artinian is J-0. -/
theorem J0_of_not_isArtinianRing [IsPrincipalIdealRing A] (hA : ¬ IsArtinianRing A) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus A := by
  classical
  -- primes `𝔭 ⊊ 𝔮`
  obtain ⟨𝔭, h𝔭, h𝔭max⟩ : ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ ¬ 𝔭.IsMaximal := by
    by_contra hcon
    push Not at hcon
    exact hA (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
      ⟨inferInstance, Ring.krullDimLE_zero_iff.mpr hcon⟩)
  obtain ⟨𝔮, h𝔮, h𝔭𝔮⟩ := Ideal.exists_le_maximal 𝔭 h𝔭.ne_top
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal 𝔮).principal
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal 𝔭).principal
  have ht' : 𝔮 = Ideal.span {t} := ht
  have hp' : 𝔭 = Ideal.span {p} := hp
  have htq : t ∉ 𝔭 := by
    intro htp
    apply h𝔭max
    have : 𝔮 ≤ 𝔭 := by rw [ht', Ideal.span_le]; simpa using htp
    exact le_antisymm h𝔭𝔮 this ▸ h𝔮
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (ht' ▸ h𝔭𝔮 (hp' ▸ Ideal.mem_span_singleton_self p))
  have haP : a ∈ 𝔭 := (h𝔭.mem_or_mem (ha ▸ hp' ▸ Ideal.mem_span_singleton_self p)).resolve_right htq
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hp' ▸ haP)
  set f := 1 - b * t with hfdef
  have hfp : f * p = 0 := by
    rw [hfdef, sub_mul, one_mul, mul_comm b t, mul_assoc, hb, mul_comm, ha, sub_self]
  have hf : ∀ x ∈ 𝔭, f * x = 0 := by
    intro x hx
    rw [hp'] at hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_left_comm, hfp, mul_zero]
  have hfq : f ∉ 𝔮 := by
    intro hfq
    have hbt : b * t ∈ 𝔮 := 𝔮.mul_mem_left b (ht' ▸ Ideal.mem_span_singleton_self t)
    exact h𝔮.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa [hfdef] using 𝔮.add_mem hfq hbt))
  refine ⟨PrimeSpectrum.basicOpen f, (PrimeSpectrum.basicOpen f).isOpen,
    ⟨⟨𝔮, h𝔮.isPrime⟩, hfq⟩, ?_⟩
  intro P hP
  change IsRegularLocalRing (Localization.AtPrime P.asIdeal)
  have : IsDomain (Localization.AtPrime P.asIdeal) := isDomain_localization h𝔭 hf P.asIdeal hP
  have : IsPrincipalIdealRing (Localization.AtPrime P.asIdeal) :=
    isPrincipalIdealRing_localization P.asIdeal.primeCompl inferInstance
  infer_instance

end PIRJZero

variable {R : Type u} [Ring R]

/-- **T_100675** (matching `T_100675/LOG.yaml`, side codes `0:1 ∧ 2:66 ∧ ¬0:142 ⟹ 2:63`):
*a commutative principal ideal ring that is not J-0 is Artinian.* -/
@[dart_ring_theorem]
theorem T_100675 : P_1 R ∧ P_66.left R ∧ ¬ P_142 R → P_63.left R := by
  rintro ⟨hc, h66, h142⟩
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsPrincipalIdealRing R := h66
  by_contra hA
  exact h142 ⟨hc', PIRJZero.J0_of_not_isArtinianRing hA⟩

end DartLean
