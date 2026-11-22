module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100856` — commutative ∧ π-regular ∧ Kasch ⟹ J-1

**Proof.**  Let `R` be commutative, π-regular and Kasch.
1. Every prime `𝔭` is maximal: for `x ∉ 𝔭`, `xⁿ z xⁿ = xⁿ` gives `xⁿ (z xⁿ - 1) = 0 ∈ 𝔭`, so
   `z xⁿ ≡ 1 (mod 𝔭)`.
2. Let `𝔭` be a regular point, so `R_𝔭` is a domain (a regular local ring is a domain).  By Kasch,
   `R ⧸ 𝔭` embeds in `R`: there is `a ≠ 0` with `𝔭 a = 0`.  Then `a ∉ 𝔭`: otherwise `a² = 0`, so
   `a / 1 = 0` in the domain `R_𝔭`, i.e. `s a = 0` for some `s ∉ 𝔭`, and `1 = m + t s` (`m ∈ 𝔭`)
   gives `a = 0`.
3. `D(a) = {𝔭}`: if `a ∉ 𝔮` then `𝔭 a = 0 ⊆ 𝔮` gives `𝔭 ⊆ 𝔮`, so `𝔮 = 𝔭`.  Hence every regular
   point is an open point and the regular locus is open.

Kasch cannot be dropped (`A ⋉ ⊕ₙ A/Pₙ`, `A` the eventually constant rational sequences, `Pₙ` the
kernel of the `n`-th coordinate: zero-dimensional, regular locus `{∞}` not open); the rule is not an
iff (`ℤ` is J-1 but neither π-regular nor Kasch).  Our own
argument.
-/

namespace T100856

variable {R : Type u} [CommRing R]

/-- In a commutative π-regular ring every prime ideal is maximal. -/
theorem isMaximal_of_isPrime (h46 : P_46 R) {p : Ideal R} (hp : p.IsPrime) : p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun J x hpJ hxp hxJ => ?_⟩
  obtain ⟨z, n, hn, hz⟩ := h46 x
  have hxn : x ^ n ∉ p := fun h => hxp (hp.mem_of_pow_mem n h)
  have h0 : x ^ n * (z * x ^ n - 1) ∈ p := by
    have : x ^ n * (z * x ^ n - 1) = 0 := by rw [mul_sub, ← mul_assoc, hz, mul_one, sub_self]
    rw [this]; exact p.zero_mem
  have hmem : z * x ^ n - 1 ∈ J := hpJ ((hp.mem_or_mem h0).resolve_left hxn)
  have hzx : z * x ^ n ∈ J := J.mul_mem_left z (J.pow_mem_of_mem hxJ n hn)
  have := J.sub_mem hzx hmem
  rwa [sub_sub_cancel] at this

/-- **Commutative ∧ π-regular ∧ Kasch: every regular point is an open point.** -/
theorem exists_basicOpen_eq (h46 : P_46 R) (h81 : P_81.left R) (p : PrimeSpectrum R)
    (hreg : p ∈ regularLocus R) : ∃ a : R, (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) = {p} := by
  have hmax := isMaximal_of_isPrime h46 p.isPrime
  obtain ⟨a, ha0, hann⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hmax
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hreg
  -- `a ∉ p`
  have hap : a ∉ p.asIdeal := by
    intro hap
    have haa : a * a = 0 := hann a hap
    have h1 : algebraMap R (Localization.AtPrime p.asIdeal) a = 0 := by
      have : (algebraMap R (Localization.AtPrime p.asIdeal) a) ^ 2 = 0 := by
        rw [← map_pow, pow_two, haa, map_zero]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ a).mp h1
    have hs' : s ∉ p.asIdeal := hs
    obtain ⟨t, m, hm, htm⟩ := hmax.exists_inv hs'
    have hsa' : s * a = 0 := hsa
    apply ha0
    calc a = (t * s + m) * a := by rw [htm, one_mul]
      _ = 0 := by rw [add_mul, mul_assoc, hsa', mul_zero, zero_add, hann m hm]
  refine ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨hap, fun q hq => ?_⟩⟩
  have hq' : a ∉ q.asIdeal := hq
  have hle : p.asIdeal ≤ q.asIdeal := fun x hx =>
    (q.isPrime.mem_or_mem (show x * a ∈ q.asIdeal by rw [hann x hx]; exact q.asIdeal.zero_mem)).resolve_right hq'
  exact (PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hle)).symm

/-- **Commutative ∧ π-regular ∧ Kasch ⟹ J-1** (commutative form). -/
theorem isOpen_regularLocus (h46 : P_46 R) (h81 : P_81.left R) : IsOpen (regularLocus R) := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨a, ha⟩ := exists_basicOpen_eq h46 h81 p hp
  exact ⟨_, ha.le.trans (Set.singleton_subset_iff.mpr hp), (PrimeSpectrum.basicOpen a).isOpen,
    ha ▸ rfl⟩

end T100856

variable {R : Type u} [Ring R]

/-- **T_100856** (`T_100856/LOG.yaml`, `0:1 ∧ 0:46 ∧ 2:81 ⟹ 0:141`): *commutative ∧ π-regular ∧
left Kasch ⟹ J-1.* -/
@[dart_ring_theorem]
theorem T_100856 : P_1 R ∧ P_46 R ∧ P_81.left R → P_141 R := by
  rintro ⟨h1, h46, h81⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, T100856.isOpen_regularLocus h46 h81⟩

end DartLean
