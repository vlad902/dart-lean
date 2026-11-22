module

public import DartLean.Slop.Rings.R_100225.HochsterCusp
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

open PowerSeries

namespace DartLean

/-! # The element `c = Σ_{j ≥ 1} X_j² T^{2j}` of `R⟦T⟧` has no square root in `Frac R⟦T⟧`

Nishimura, *On ideal-adic completion of Noetherian rings* (1981), (5.2.4)–(5.2.8).

Inside `F⟦T⟧`, `F = Frac 𝔽₂[X_j]`, the element `c` is the square of `ω = Σ_{j ≥ 1} X_j T^j`
(`map_cc`).  If `α ω = β` with `α, β ∈ R⟦T⟧`, `α ≠ 0`, then comparing coefficients shows
`X_l · a^l ∈ R` for every `l ≥ 1`, where `a` is the lowest nonzero coefficient of `α`
(`xF_mul_pow_mem_range`).  But `a` avoids some maximal ideal `Q_l` (finite character), and
`X_l ∉ R_{Q_l}` because `R'` has no monomial with an exponent `1` (`X_mul_notMem_cusp`).

This is the form used for the formal fibre: `c` is not a square in `Frac(R⟦T⟧)`
(`not_map_eq_omega_mul`). -/

namespace R_100225

/-! ### `c` and its truncations in `R⟦T⟧` -/

/-- `X_j² ∈ R`. -/
noncomputable def sq (j : ℕ) : HRing := algebraMap Base HRing (xPow j 2 (by norm_num))

/-- `c = Σ_{j ≥ 1} X_j² T^{2j} ∈ R⟦T⟧`. -/
noncomputable def cc : HRing⟦X⟧ := mk fun n => if Even n ∧ n ≠ 0 then sq (n / 2) else 0

/-- `Σ_{1 ≤ j < n} X_j² T^{2j}`. -/
noncomputable def csum (n : ℕ) : HRing⟦X⟧ := ∑ j ∈ Finset.Ico 1 n, C (sq j) * X ^ (2 * j)

theorem coeff_sum_C_mul_X_pow {R : Type*} [CommSemiring R] (s : Finset ℕ) (a : ℕ → R)
    (k : ℕ → ℕ) (m : ℕ) :
    coeff m (∑ j ∈ s, C (a j) * X ^ (k j)) = ∑ j ∈ s, if m = k j then a j else 0 := by
  simp [map_sum]

theorem X_pow_dvd_cc_sub_csum (n : ℕ) : X ^ (2 * n) ∣ cc - csum n := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, csum, coeff_sum_C_mul_X_pow, cc, coeff_mk, sub_eq_zero]
  split_ifs with h
  · obtain ⟨⟨k, rfl⟩, h0⟩ := h
    rw [Finset.sum_eq_single_of_mem k (by rw [Finset.mem_Ico]; omega)]
    · rw [ite_eq_left (by ring), show (k + k) / 2 = k by omega]
    · intro b _ hb
      rw [ite_eq_right]
      omega
  · symm
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ite_eq_right]
    rintro rfl
    rw [Finset.mem_Ico] at hj
    exact h ⟨⟨j, by ring⟩, by omega⟩

/-! ### The ambient field `F = Frac 𝔽₂[X_j]` -/

/-- `F = Frac 𝔽₂[X_j ∣ j]`. -/
abbrev F : Type := FractionRing Poly

instance : CharP F 2 := charP_of_injective_algebraMap (IsFractionRing.injective Poly F) 2

instance : CharP F⟦X⟧ 2 :=
  charP_of_injective_algebraMap (PowerSeries.C_injective (R := F)) 2

/-- `X_j ∈ F`. -/
noncomputable def xF (j : ℕ) : F := algebraMap Poly F (MvPolynomial.X j)

theorem algebraMap_ne_zero_of_mem_S {s : Base} (hs : s ∈ S) : algebraMap Poly F s ≠ 0 := by
  intro h
  have h0 : (s : Poly) = 0 := (IsFractionRing.to_map_eq_zero_iff).mp h
  exact (iUnionPrimeCompl_le_primeCompl P P_isPrime 0 hs)
    ((show s = 0 from Subtype.ext h0) ▸ (P 0).zero_mem)

/-- `ι : R → F`. -/
noncomputable def ι : HRing →+* F :=
  IsLocalization.lift (M := S) (g := (algebraMap Poly F).comp cusp.val.toRingHom)
    fun s => IsUnit.mk0 _ (algebraMap_ne_zero_of_mem_S s.property)

theorem ι_algebraMap (f : Base) : ι (algebraMap Base HRing f) = algebraMap Poly F f :=
  IsLocalization.lift_eq _ _

theorem ι_mk'_mul (f : Base) (s : S) :
    ι (IsLocalization.mk' HRing f s) * algebraMap Poly F s = algebraMap Poly F f := by
  rw [← ι_algebraMap, ← ι_algebraMap, ← map_mul, IsLocalization.mk'_spec]

theorem ι_sq (j : ℕ) : ι (sq j) = xF j ^ 2 := by
  rw [sq, ι_algebraMap, coe_xPow, map_pow, xF]

/-! ### `ω` and `c = ω²` in `F⟦T⟧` -/

/-- `ω = Σ_{j ≥ 1} X_j T^j ∈ F⟦T⟧`. -/
noncomputable def ω : F⟦X⟧ := mk fun n => if n ≠ 0 then xF n else 0

/-- `Σ_{1 ≤ j < n} X_j T^j`. -/
noncomputable def ωsum (n : ℕ) : F⟦X⟧ := ∑ j ∈ Finset.Ico 1 n, C (xF j) * X ^ j

theorem X_pow_dvd_ω_sub (n : ℕ) : X ^ n ∣ ω - ωsum n := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, ωsum, coeff_sum_C_mul_X_pow, ω, coeff_mk, sub_eq_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem m (by rw [Finset.mem_Ico]; omega)]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right]
      omega
  · symm
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ite_eq_right]
    rintro rfl
    rw [Finset.mem_Ico] at hj
    omega

theorem ωsum_sq (n : ℕ) : ωsum n ^ 2 = map ι (csum n) := by
  rw [ωsum, sum_pow_char, csum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_C, map_X, ι_sq, mul_pow, ← map_pow, ← pow_mul, mul_comm j 2]

theorem eq_zero_of_forall_X_pow_dvd {R : Type*} [Semiring R] {φ : R⟦X⟧}
    (h : ∀ n, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact X_pow_dvd_iff.mp (h (m + 1)) m (Nat.lt_succ_self m)

/-- **`c = ω²` in `F⟦T⟧`.** -/
theorem map_cc : map ι cc = ω ^ 2 := by
  symm
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_X_pow_dvd fun n => ?_
  have e : ω ^ 2 - map ι cc = (ω - ωsum n) * (ω + ωsum n) + (ωsum n ^ 2 - map ι (csum n)) -
      (map ι cc - map ι (csum n)) := by ring
  rw [e, ωsum_sq, sub_self, add_zero]
  refine dvd_sub (dvd_mul_of_dvd_left (X_pow_dvd_ω_sub n) _) ?_
  have h := map_dvd (map ι) (X_pow_dvd_cc_sub_csum n)
  rw [map_pow, map_X, map_sub] at h
  exact (pow_dvd_pow X (by omega : n ≤ 2 * n)).trans h

/-! ### `X_l ∉ R_{Q_l}` -/

theorem X_mul_notMem_cusp {l : ℕ} {h : Base} (hh : h ∉ P l) :
    MvPolynomial.X l * (h : Poly) ∉ cusp := by
  classical
  rw [mem_P] at hh
  push Not at hh
  obtain ⟨d, hd, hdl⟩ := hh
  intro hmem
  have hsupp : d + Finsupp.single l 1 ∈ (MvPolynomial.X l * (h : Poly)).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul', ite_eq_left (by simp),
      add_tsub_cancel_right]
    exact MvPolynomial.mem_support_iff.mp hd
  exact hmem _ hsupp l (by simp [hdl])

/-- If `a ∉ Q_l`, then `X_l · a^l ∉ R` (inside `F`). -/
theorem xF_mul_pow_notMem_range {l : ℕ} {a : HRing} (ha : a ∉ Q l) (r : HRing)
    (hr : ι r = xF l * ι a ^ l) : False := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective S a
  change IsLocalization.mk' HRing f s = a at hfs
  obtain ⟨⟨g, t⟩, hgt⟩ := IsLocalization.mk'_surjective S r
  change IsLocalization.mk' HRing g t = r at hgt
  have e1 := ι_mk'_mul f s
  have e2 := ι_mk'_mul g t
  rw [hfs] at e1
  rw [hgt] at e2
  have key : algebraMap Poly F ((g : Poly) * (s : Poly) ^ l) =
      algebraMap Poly F (MvPolynomial.X l * ((f : Poly) ^ l * (t : Poly))) := by
    rw [map_mul, map_pow, ← e2, hr, map_mul, map_mul, map_pow, ← e1]
    rw [xF]
    ring
  have key' := IsFractionRing.injective Poly F key
  have hfP : f ∉ P l := by
    intro hf
    apply ha
    have hsQ : algebraMap Base HRing s ∉ Q l := by
      rw [← Ideal.mem_comap, comap_Q]
      exact mem_iUnionPrimeCompl.mp s.property l
    have hmem : a * algebraMap Base HRing s ∈ Q l := by
      rw [← hfs, IsLocalization.mk'_spec]
      exact Ideal.mem_map_of_mem _ hf
    exact ((Q_isPrime l).mem_or_mem hmem).resolve_right hsQ
  have htP : (t : Base) ∉ P l := mem_iUnionPrimeCompl.mp t.property l
  have hprod : f ^ l * (t : Base) ∉ P l := fun h =>
    ((P_isPrime l).mem_or_mem h).elim (fun h' => hfP ((P_isPrime l).mem_of_pow_mem l h')) htP
  apply X_mul_notMem_cusp hprod
  have : ((f ^ l * (t : Base) : Base) : Poly) = (f : Poly) ^ l * (t : Poly) := by simp
  rw [this, ← key']
  exact (g * (s : Base) ^ l).property

/-! ### No square root -/

/-- **`c` is not a square in `Frac R⟦T⟧`**, in the form: there are no `α, β ∈ R⟦T⟧`, `β ≠ 0`,
with `α = ω β` in `F⟦T⟧`. -/
theorem not_map_eq_omega_mul (α β : HRing⟦X⟧) (hβ : β ≠ 0) : map ι α ≠ ω * map ι β := by
  classical
  intro h
  have hex : ∃ n, coeff n β ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hβ (ext fun n => by simp [hne n])
  set m0 := Nat.find hex with hm0
  set a := coeff m0 β with ha_def
  have ha : a ≠ 0 := Nat.find_spec hex
  have hlow : ∀ k < m0, coeff k β = 0 := fun k hk => not_not.mp (Nat.find_min hex hk)
  -- `X^{m0}` divides `β`
  have hdvdβ : X ^ m0 ∣ map ι β := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [coeff_map, hlow k hk, map_zero]
  -- the coefficient identity
  have hcoeff : ∀ l, 1 ≤ l → ι (coeff (m0 + l) α) =
      ∑ j ∈ Finset.Ico 1 (l + 1), xF j * ι (coeff (m0 + l - j) β) := by
    intro l hl
    have := congrArg (coeff (m0 + l)) h
    rw [coeff_map] at this
    rw [this]
    obtain ⟨r, hr⟩ := X_pow_dvd_ω_sub (l + 1)
    obtain ⟨b, hb⟩ := hdvdβ
    have hω : ω = ωsum (l + 1) + X ^ (l + 1) * r := by rw [← hr]; ring
    rw [hω, add_mul, map_add]
    have hz : coeff (m0 + l) (X ^ (l + 1) * r * map ι β) = 0 := by
      rw [hb]
      have : X ^ (l + 1) * r * (X ^ m0 * b) = X ^ (m0 + l + 1) * (r * b) := by ring
      rw [this, coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [hz, add_zero, ωsum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega), coeff_map]
  -- `X_l a^l ∈ R`
  have key : ∀ l, 1 ≤ l → xF l * ι a ^ l ∈ ι.range := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl
      have hsplit := hcoeff l hl
      rw [Finset.sum_Ico_succ_top hl, Nat.add_sub_cancel, ← ha_def] at hsplit
      have hx : xF l * ι a = ι (coeff (m0 + l) α) -
          ∑ j ∈ Finset.Ico 1 l, xF j * ι (coeff (m0 + l - j) β) := by
        rw [hsplit]; ring
      have hpow : xF l * ι a ^ l = ι (a ^ (l - 1) * coeff (m0 + l) α) -
          ∑ j ∈ Finset.Ico 1 l, (xF j * ι a ^ j) * ι (a ^ (l - 1 - j) * coeff (m0 + l - j) β) := by
        have e : xF l * ι a ^ l = ι a ^ (l - 1) * (xF l * ι a) := by
          rw [show ι a ^ l = ι a ^ (l - 1) * ι a by rw [← pow_succ, Nat.sub_add_cancel hl]]
          ring
        rw [e, hx, mul_sub, Finset.mul_sum, map_mul, map_pow]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [map_mul, map_pow,
          show ι a ^ (l - 1) = ι a ^ j * ι a ^ (l - 1 - j) by
            rw [← pow_add]; congr 1; omega]
        ring
      rw [hpow]
      refine Subring.sub_mem _ ⟨_, rfl⟩ (Subring.sum_mem _ fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      exact Subring.mul_mem _ (ih j hj.2 hj.1) ⟨_, rfl⟩
  -- pick `l ≥ 1` with `a ∉ Q_l`
  obtain ⟨l, hl1, hl⟩ : ∃ l, 1 ≤ l ∧ a ∉ Q l := by
    obtain ⟨l, hl⟩ := ((Set.Ici_infinite 1).sdiff (finite_setOf_mem_Q a ha)).nonempty
    exact ⟨l, hl.1, hl.2⟩
  obtain ⟨r, hr⟩ := key l hl1
  exact xF_mul_pow_notMem_range hl r hr

end R_100225

end DartLean
