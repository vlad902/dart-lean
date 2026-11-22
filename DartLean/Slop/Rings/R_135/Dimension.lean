module

public import DartLean.Slop.Rings.R_135.Def
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_135.P_8
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import DartLean.Slop.Framework.CardinalityTools

@[expose] public section

open PowerSeries

namespace DartLean

universe u

namespace R_135

variable {k : Type u} [Field k] (prm : R_135.FieldParam k)

/-! ### Elementary facts about `R = k[x, z₁, z₂, …]` -/

theorem x_mem_m : x_135 prm ∈ m_135 prm := Ideal.mem_span_singleton_self _

theorem x_sub_one_mem_n : x_135 prm - 1 ∈ n_135 prm := Ideal.subset_span (Set.mem_insert _ _)

theorem x_notMem_n : x_135 prm ∉ n_135 prm := fun h =>
  (n_135_isMaximal prm).ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
    simpa using Ideal.sub_mem _ h (x_sub_one_mem_n prm)

theorem one_notMem_m : (1 : R_135T prm) ∉ m_135 prm := fun h =>
  (m_135_isMaximal prm).ne_top ((Ideal.eq_top_iff_one _).mpr h)

theorem x_ne_zero : x_135 prm ≠ 0 := by
  intro h
  have := congrArg (fun f : R_135T prm => coeff 1 (f : PowerSeries (R_135k prm))) h
  simp [x_135] at this

theorem x_sub_one_ne_zero : x_135 prm - 1 ≠ 0 := by
  intro h
  have := congrArg (fun f : R_135T prm => coeff 0 (f : PowerSeries (R_135k prm))) h
  simp [x_135] at this

theorem n_eq_J : n_135 prm = J_135 prm :=
  (n_135_isMaximal prm).eq_of_le ((Ideal.ne_top_iff_one _).mpr (one_notMem_J_135 prm))
    (n_135_le_J_135 prm)

/-- `z = x·z₁`, as an element of `R`. -/
noncomputable def zR (prm : R_135.FieldParam k) : R_135T prm := x_135 prm * z_135 prm 0

theorem coe_zR : ((zR prm : R_135T prm) : PowerSeries (R_135k prm)) = prm.z := by
  have h := X_pow_mul_tail prm 1 prm.z
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    prm.constantCoeff_eq, map_zero, sub_zero] at h
  exact h

theorem zR_mem_m : zR prm ∈ m_135 prm := Ideal.mul_mem_right _ _ (x_mem_m prm)

theorem z0_mem_n : z_135 prm 0 ∈ n_135 prm := by
  have h : z_135 prm 0 + algebraMap (R_135k prm) (R_135T prm)
      (∑ i ∈ Finset.range (0 + 1), a_135 prm i) ∈ n_135 prm :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  simpa [a_135, prm.constantCoeff_eq] using h

theorem zR_mem_n : zR prm ∈ n_135 prm := Ideal.mul_mem_left _ _ (z0_mem_n prm)

/-- **The only primes inside `𝔪 = (x)` are `0` and `𝔪`** (`R_𝔪` is a DVR with uniformizer `x`):
a nonzero `f ∈ P ⊆ 𝔪` is `x·g`, and `g` has smaller `x`-adic order. -/
theorem x_mem_of_prime_le_m (P : Ideal (R_135T prm)) [hP : P.IsPrime] (hPm : P ≤ m_135 prm)
    (hne : P ≠ ⊥) : x_135 prm ∈ P := by
  suffices key : ∀ n : ℕ, ∀ f : R_135T prm, coeff n (f : PowerSeries (R_135k prm)) ≠ 0 →
      f ∈ P → x_135 prm ∈ P by
    obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have : (f : PowerSeries (R_135k prm)) ≠ 0 := fun h => hf0 (Subtype.ext h)
    obtain ⟨n, hn⟩ : ∃ n, coeff n (f : PowerSeries (R_135k prm)) ≠ 0 := by
      by_contra h
      push Not at h
      exact this (PowerSeries.ext fun n => by simpa using h n)
    exact key n f hn hfP
  intro n
  induction n with
  | zero =>
      intro f hf hfP
      exfalso
      have hm := hPm hfP
      rw [← ker_cc_135, RingHom.mem_ker, cc_135_apply, ← coeff_zero_eq_constantCoeff_apply] at hm
      exact hf hm
  | succ n ih =>
      intro f hf hfP
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (hPm hfP)
      rcases hP.mem_or_mem (hg ▸ hfP) with hgP | hxP
      · refine ih g ?_ hgP
        have := congrArg (fun f : R_135T prm => coeff (n + 1) (f : PowerSeries (R_135k prm))) hg
        simp only [x_135, Subalgebra.coe_mul] at this
        rw [mul_comm, coeff_succ_X_mul] at this
        rwa [this]
      · exact hxP

theorem prime_le_m (P : Ideal (R_135T prm)) [P.IsPrime] (hPm : P ≤ m_135 prm) :
    P = ⊥ ∨ P = m_135 prm := by
  by_cases hne : P = ⊥
  · exact Or.inl hne
  · refine Or.inr (le_antisymm hPm ?_)
    rw [m_135, Ideal.span_le, Set.singleton_subset_iff]
    exact x_mem_of_prime_le_m prm P hPm hne

/-! ### `k[x][z] → R` and the map `θ : R → k[z]`, `x ↦ 1` -/

/-- `Φ` with codomain `R`: `k[x][z] → R`, `x ↦ x`, `z ↦ z`. -/
noncomputable def phiR (prm : R_135.FieldParam k) :
    Polynomial (Polynomial (R_135k prm)) →+* R_135T prm :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap (R_135k prm) (R_135T prm))
    (x_135 prm)) (zR prm)

theorem coe_phiR (P : Polynomial (Polynomial (R_135k prm))) :
    ((phiR prm P : R_135T prm) : PowerSeries (R_135k prm)) = phi_135 prm P := by
  have : (R_135Sub prm).val.toRingHom.comp (phiR prm) = phi_135 prm := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro a
        simp [phiR, phi_135]
      · simp [phiR, phi_135, x_135]
    · simp [phiR, phi_135, coe_zR]
  exact congrArg (fun φ => φ P) this

theorem phiR_injective : Function.Injective (phiR prm) := fun P Q h =>
  phi_135_injective prm (by rw [← coe_phiR, ← coe_phiR, h])

/-- Every `f ∈ R` has `xᴺ f ∈ k[x, z]`. -/
theorem exists_phiR (f : R_135T prm) :
    ∃ (N : ℕ) (P : Polynomial (Polynomial (R_135k prm))), x_135 prm ^ N * f = phiR prm P := by
  obtain ⟨N, P, hP⟩ := exists_phi_135_of_mem_R_135Sub prm (f : PowerSeries (R_135k prm)) f.property
  exact ⟨N, P, Subtype.ext (by rw [coe_phiR, ← hP]; simp [x_135])⟩

@[simp] theorem phiR_C (p : Polynomial (R_135k prm)) :
    phiR prm (Polynomial.C p) = Polynomial.eval₂ (algebraMap (R_135k prm) (R_135T prm))
      (x_135 prm) p := by
  simp [phiR]

@[simp] theorem phiR_C_X_pow (N : ℕ) :
    phiR prm (Polynomial.C (Polynomial.X ^ N)) = x_135 prm ^ N := by
  rw [phiR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  simp

@[simp] theorem phiR_X : phiR prm Polynomial.X = zR prm := by simp [phiR]

/-- `ε₁ : k[x][z] → k[z]`, `x ↦ 1`. -/
noncomputable def eps1 (prm : R_135.FieldParam k) :
    Polynomial (Polynomial (R_135k prm)) →+* Polynomial (R_135k prm) :=
  Polynomial.mapRingHom (Polynomial.evalRingHom 1)

@[simp] theorem eps1_C_X : eps1 prm (Polynomial.C Polynomial.X) = 1 := by
  simp [eps1]

@[simp] theorem eps1_C_X_pow (N : ℕ) : eps1 prm (Polynomial.C (Polynomial.X ^ N)) = 1 := by
  simp [eps1]

/-- Two presentations of the same element agree after `x ↦ 1`. -/
theorem eps1_eq_of_rep {f : R_135T prm} {N M : ℕ} {P Q : Polynomial (Polynomial (R_135k prm))}
    (hP : x_135 prm ^ N * f = phiR prm P) (hQ : x_135 prm ^ M * f = phiR prm Q) :
    eps1 prm P = eps1 prm Q := by
  have h : Polynomial.C (Polynomial.X ^ M) * P = Polynomial.C (Polynomial.X ^ N) * Q := by
    apply phiR_injective prm
    rw [map_mul, map_mul, phiR_C_X_pow, phiR_C_X_pow, ← hP, ← hQ]
    ring
  have := congrArg (eps1 prm) h
  simpa using this

/-- **`θ : R → k[z]`**, `x ↦ 1`, `z ↦ z`: `θ(f) = ε₁(P)` for any `xᴺ f = P(x, z)`. -/
noncomputable def theta (prm : R_135.FieldParam k) : R_135T prm →+* Polynomial (R_135k prm) where
  toFun f := eps1 prm (exists_phiR prm f).choose_spec.choose
  map_one' := by
    have h1 := (exists_phiR prm 1).choose_spec.choose_spec
    rw [eps1_eq_of_rep prm h1 (M := 0) (Q := 1) (by simp)]
    simp
  map_mul' f g := by
    have hf := (exists_phiR prm f).choose_spec.choose_spec
    have hg := (exists_phiR prm g).choose_spec.choose_spec
    have hfg := (exists_phiR prm (f * g)).choose_spec.choose_spec
    rw [eps1_eq_of_rep prm hfg (M := (exists_phiR prm f).choose + (exists_phiR prm g).choose)
      (Q := (exists_phiR prm f).choose_spec.choose * (exists_phiR prm g).choose_spec.choose)
      (by rw [map_mul, ← hf, ← hg]; ring), map_mul]
  map_zero' := by
    have h0 := (exists_phiR prm 0).choose_spec.choose_spec
    rw [eps1_eq_of_rep prm h0 (M := 0) (Q := 0) (by simp)]
    simp
  map_add' f g := by
    have hf := (exists_phiR prm f).choose_spec.choose_spec
    have hg := (exists_phiR prm g).choose_spec.choose_spec
    have hfg := (exists_phiR prm (f + g)).choose_spec.choose_spec
    set N := (exists_phiR prm f).choose
    set M := (exists_phiR prm g).choose
    set P := (exists_phiR prm f).choose_spec.choose
    set Q := (exists_phiR prm g).choose_spec.choose
    rw [eps1_eq_of_rep prm hfg (M := N + M)
      (Q := Polynomial.C (Polynomial.X ^ M) * P + Polynomial.C (Polynomial.X ^ N) * Q)
      (by rw [map_add, map_mul, map_mul, phiR_C_X_pow, phiR_C_X_pow, ← hf, ← hg]; ring)]
    simp

theorem theta_eq {f : R_135T prm} {N : ℕ} {P : Polynomial (Polynomial (R_135k prm))}
    (h : x_135 prm ^ N * f = phiR prm P) : theta prm f = eps1 prm P :=
  eps1_eq_of_rep prm (exists_phiR prm f).choose_spec.choose_spec h

theorem theta_x_sub_one : theta prm (x_135 prm - 1) = 0 := by
  rw [theta_eq prm (N := 0) (P := Polynomial.C Polynomial.X - 1) (by simp [phiR])]
  simp [eps1]

theorem theta_zR : theta prm (zR prm) = Polynomial.X := by
  rw [theta_eq prm (N := 0) (P := Polynomial.X) (by simp)]
  simp [eps1]

/-- `𝔭 = ker θ`, the height-one prime `(x − 1)` sitting strictly inside `𝔫`. -/
noncomputable def p1 (prm : R_135.FieldParam k) : Ideal (R_135T prm) := RingHom.ker (theta prm)

instance p1_isPrime : (p1 prm).IsPrime := RingHom.ker_isPrime _

theorem p1_le_n : p1 prm ≤ n_135 prm := by
  intro f hf
  rw [n_eq_J]
  obtain ⟨N, P, hP⟩ := exists_phiR prm f
  refine ⟨N, P, by rw [← coe_phiR, ← hP]; simp [x_135], ?_⟩
  have h0 : theta prm f = 0 := hf
  rw [theta_eq prm hP] at h0
  simp only [eps1, Polynomial.coe_mapRingHom] at h0
  simp only [eps_135, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map, h0,
    Polynomial.eval_zero]

theorem x_sub_one_mem_p1 : x_135 prm - 1 ∈ p1 prm := theta_x_sub_one prm

theorem zR_notMem_p1 : zR prm ∉ p1 prm := by
  intro h
  have : theta prm (zR prm) = 0 := h
  rw [theta_zR] at this
  exact Polynomial.X_ne_zero this

/-! ### `dim R ≤ 2` -/

theorem ringKrullDim_T :
    ringKrullDim (Polynomial (Polynomial (R_135k prm))) = 2 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  rfl

/-- Contraction to `k[x, z]` is strictly monotone on primes avoiding `x`. -/
theorem comap_phiR_lt {p q : PrimeSpectrum (R_135T prm)} (hpq : p < q)
    (hx : x_135 prm ∉ p.asIdeal) :
    PrimeSpectrum.comap (phiR prm) p < PrimeSpectrum.comap (phiR prm) q := by
  refine lt_of_le_of_ne (show Ideal.comap (phiR prm) p.asIdeal ≤ Ideal.comap (phiR prm) q.asIdeal
    from Ideal.comap_mono hpq.le) fun h => ?_
  obtain ⟨f, hfq, hfp⟩ := IsConcreteLE.exists_of_lt (show p.asIdeal < q.asIdeal from hpq)
  obtain ⟨N, P, hP⟩ := exists_phiR prm f
  have hPq : P ∈ Ideal.comap (phiR prm) q.asIdeal := by
    rw [Ideal.mem_comap, ← hP]; exact Ideal.mul_mem_left _ _ hfq
  have hPp : P ∈ Ideal.comap (phiR prm) p.asIdeal := by
    have := congrArg PrimeSpectrum.asIdeal h
    simp only [PrimeSpectrum.comap_asIdeal] at this
    rw [this]; exact hPq
  rw [Ideal.mem_comap, ← hP] at hPp
  rcases p.isPrime.mem_or_mem hPp with h1 | h1
  · exact hx (p.isPrime.mem_of_pow_mem _ h1)
  · exact hfp h1

theorem ltSeries_length_le_two (s : LTSeries (PrimeSpectrum (R_135T prm))) : s.length ≤ 2 := by
  by_cases hx : x_135 prm ∈ s.last.asIdeal
  · have hlast : s.last.asIdeal = m_135 prm :=
      ((m_135_isMaximal prm).eq_of_le s.last.isPrime.ne_top
        (by rw [m_135, Ideal.span_le, Set.singleton_subset_iff]; exact hx)).symm
    by_contra hlen
    push Not at hlen
    have h01 : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
    have h12 : s ⟨1, by omega⟩ < s ⟨2, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
    have h2 : s ⟨2, by omega⟩ ≤ s.last := s.monotone (Fin.le_last _)
    have hle : (s ⟨1, by omega⟩).asIdeal ≤ m_135 prm := hlast ▸ (h12.le.trans h2)
    rcases prime_le_m prm _ hle with h | h
    · have : (s ⟨0, by omega⟩).asIdeal < (s ⟨1, by omega⟩).asIdeal := h01
      rw [h] at this
      exact not_lt_bot this
    · have : (s ⟨1, by omega⟩).asIdeal < s.last.asIdeal := lt_of_lt_of_le h12 h2
      rw [h, hlast] at this
      exact lt_irrefl _ this
  · have hxs : ∀ i, x_135 prm ∉ (s i).asIdeal := fun i h => hx (s.monotone (Fin.le_last i) h)
    let t : LTSeries (PrimeSpectrum (Polynomial (Polynomial (R_135k prm)))) :=
      LTSeries.mk s.length (fun i => PrimeSpectrum.comap (phiR prm) (s i))
        (fun i j hij => comap_phiR_lt prm (s.strictMono hij) (hxs i))
    have := Order.LTSeries.length_le_krullDim t
    change (s.length : WithBot ℕ∞) ≤ ringKrullDim _ at this
    rw [ringKrullDim_T] at this
    exact_mod_cast this

theorem ringKrullDim_R_le : ringKrullDim (R_135T prm) ≤ 2 := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun s => ?_
  exact_mod_cast ltSeries_length_le_two prm s

/-! ### `B = S⁻¹R`: exactly two maximal ideals, `𝔪B` and `𝔫B`, both with residue field `k` -/

noncomputable instance instAlgebraRB : Algebra (R_135T prm) (B_135 prm) :=
  inferInstanceAs (Algebra (R_135T prm) (Localization (S_135 prm)))

instance instIsLocalizationRB : IsLocalization (S_135 prm) (B_135 prm) :=
  inferInstanceAs (IsLocalization (S_135 prm) (Localization (S_135 prm)))

theorem kToB_eq (c : R_135k prm) :
    kToB_135 prm c = algebraMap (R_135T prm) (B_135 prm) (algebraMap (R_135k prm) _ c) := rfl

theorem algebraMap_RB_injective : Function.Injective (algebraMap (R_135T prm) (B_135 prm)) :=
  IsLocalization.injective (M := S_135 prm) (B_135 prm) (S_135_le_nonZeroDivisors prm)

/-- `𝔪B`. -/
noncomputable def mB (prm : R_135.FieldParam k) : Ideal (B_135 prm) :=
  Ideal.map (algebraMap (R_135T prm) (B_135 prm)) (m_135 prm)

/-- `𝔫B`. -/
noncomputable def nB (prm : R_135.FieldParam k) : Ideal (B_135 prm) :=
  Ideal.map (algebraMap (R_135T prm) (B_135 prm)) (n_135 prm)

/-- `𝔭B`. -/
noncomputable def pB (prm : R_135.FieldParam k) : Ideal (B_135 prm) :=
  Ideal.map (algebraMap (R_135T prm) (B_135 prm)) (p1 prm)

theorem disjoint_m : Disjoint (S_135 prm : Set (R_135T prm)) (m_135 prm) :=
  Set.disjoint_left.mpr fun _ hs => hs.1

theorem disjoint_n : Disjoint (S_135 prm : Set (R_135T prm)) (n_135 prm) :=
  Set.disjoint_left.mpr fun _ hs => hs.2

theorem disjoint_p1 : Disjoint (S_135 prm : Set (R_135T prm)) (p1 prm) :=
  Set.disjoint_left.mpr fun _ hs h => hs.2 (p1_le_n prm h)

instance mB_isPrime : (mB prm).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (S_135 prm) _ _ inferInstance (disjoint_m prm)

instance nB_isPrime : (nB prm).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (S_135 prm) _ _ inferInstance (disjoint_n prm)

instance pB_isPrime : (pB prm).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (S_135 prm) _ _ inferInstance (disjoint_p1 prm)

theorem under_mB : Ideal.comap (algebraMap (R_135T prm) (B_135 prm)) (mB prm) = m_135 prm :=
  IsLocalization.under_map_of_isPrime_disjoint (S_135 prm) _ inferInstance (disjoint_m prm)

theorem under_nB : Ideal.comap (algebraMap (R_135T prm) (B_135 prm)) (nB prm) = n_135 prm :=
  IsLocalization.under_map_of_isPrime_disjoint (S_135 prm) _ inferInstance (disjoint_n prm)

theorem under_pB : Ideal.comap (algebraMap (R_135T prm) (B_135 prm)) (pB prm) = p1 prm :=
  IsLocalization.under_map_of_isPrime_disjoint (S_135 prm) _ inferInstance (disjoint_p1 prm)

/-- A prime of `R` avoiding `S = R ∖ (𝔪 ∪ 𝔫)` lies in `𝔪` or in `𝔫`. -/
theorem le_m_or_le_n (P : Ideal (R_135T prm)) (hP : Disjoint (S_135 prm : Set (R_135T prm)) P) :
    P ≤ m_135 prm ∨ P ≤ n_135 prm := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, haP, ham⟩, ⟨b, hbP, hbn⟩⟩ := And.intro (Set.not_subset.mp h.1) (Set.not_subset.mp h.2)
  have hS : ∀ f ∈ P, f ∈ m_135 prm ∨ f ∈ n_135 prm := by
    intro f hf
    by_contra hf'
    push Not at hf'
    exact Set.disjoint_left.mp hP ⟨hf'.1, hf'.2⟩ hf
  have han : a ∈ n_135 prm := (hS a haP).resolve_left ham
  have hbm : b ∈ m_135 prm := (hS b hbP).resolve_right hbn
  rcases hS (a + b) (P.add_mem haP hbP) with h1 | h1
  · exact ham (by simpa using Ideal.sub_mem _ h1 hbm)
  · exact hbn (by simpa using Ideal.sub_mem _ h1 han)

/-- Every prime of `B` lies in `𝔪B` or in `𝔫B`. -/
theorem prime_le_mB_or_nB (Q : Ideal (B_135 prm)) [Q.IsPrime] : Q ≤ mB prm ∨ Q ≤ nB prm := by
  have hd : Disjoint (S_135 prm : Set (R_135T prm)) (Ideal.under (R_135T prm) Q) :=
    (IsLocalization.isPrime_iff_isPrime_disjoint (S_135 prm) (B_135 prm) Q).mp inferInstance |>.2
  have hQ : Ideal.map (algebraMap (R_135T prm) (B_135 prm)) (Ideal.under (R_135T prm) Q) = Q :=
    IsLocalization.map_under (S_135 prm) (B_135 prm) Q
  rcases le_m_or_le_n prm _ hd with h | h
  · exact Or.inl (hQ ▸ Ideal.map_mono h)
  · exact Or.inr (hQ ▸ Ideal.map_mono h)

theorem not_n_le_m : ¬ n_135 prm ≤ m_135 prm := fun h =>
  x_notMem_n prm <| ((n_135_isMaximal prm).eq_of_le (m_135_isMaximal prm).ne_top h) ▸ x_mem_m prm

theorem not_m_le_n : ¬ m_135 prm ≤ n_135 prm := fun h => x_notMem_n prm (h (x_mem_m prm))

theorem isMaximal_eq (M : Ideal (B_135 prm)) [hM : M.IsMaximal] : M = mB prm ∨ M = nB prm := by
  rcases prime_le_mB_or_nB prm M with h | h
  · exact Or.inl (hM.eq_of_le (mB_isPrime prm).ne_top h)
  · exact Or.inr (hM.eq_of_le (nB_isPrime prm).ne_top h)

instance mB_isMaximal : (mB prm).IsMaximal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (mB_isPrime prm).ne_top
  rcases isMaximal_eq prm M with rfl | rfl
  · exact hM
  · exfalso
    apply not_m_le_n prm
    rw [← under_mB, ← under_nB]
    exact Ideal.comap_mono hle

instance nB_isMaximal : (nB prm).IsMaximal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (nB_isPrime prm).ne_top
  rcases isMaximal_eq prm M with rfl | rfl
  · exfalso
    apply not_n_le_m prm
    rw [← under_mB, ← under_nB]
    exact Ideal.comap_mono hle
  · exact hM

theorem jacobson_eq : Ring.jacobson (B_135 prm) = mB prm ⊓ nB prm := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  apply le_antisymm
  · exact le_inf (sInf_le (mB_isMaximal prm)) (sInf_le (nB_isMaximal prm))
  · refine le_sInf fun M hM => ?_
    have : M.IsMaximal := hM
    rcases isMaximal_eq prm M with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right

/-- Residue fields: modulo a prime `I ⊆ R` avoiding `S` along which every element of `R` is
congruent to a scalar, every element of `B` is congruent to a scalar. -/
theorem exists_sub_kToB_mem (I : Ideal (R_135T prm)) [I.IsPrime]
    (hS : Disjoint (S_135 prm : Set (R_135T prm)) I)
    (hI : ∀ f : R_135T prm, ∃ c : R_135k prm, f - algebraMap (R_135k prm) _ c ∈ I)
    (β : B_135 prm) :
    ∃ c : R_135k prm, β - kToB_135 prm c ∈ Ideal.map (algebraMap (R_135T prm) (B_135 prm)) I := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_135 prm) β
  obtain ⟨cr, hcr⟩ := hI r
  obtain ⟨cs, hcs⟩ := hI s
  have hsI : (s : R_135T prm) ∉ I := fun h => Set.disjoint_left.mp hS s.property h
  have hcs0 : cs ≠ 0 := by
    rintro rfl
    exact hsI (by simpa using hcs)
  refine ⟨cr / cs, ?_⟩
  have hk : kToB_135 prm (cr / cs) = IsLocalization.mk' (B_135 prm)
      (algebraMap (R_135k prm) (R_135T prm) (cr / cs) * s) s := by
    rw [kToB_eq, IsLocalization.mk'_mul_cancel_right]
  have hmem : r - algebraMap (R_135k prm) (R_135T prm) (cr / cs) * s ∈ I := by
    have : r - algebraMap (R_135k prm) (R_135T prm) (cr / cs) * s
        = (r - algebraMap (R_135k prm) _ cr)
          - algebraMap (R_135k prm) (R_135T prm) (cr / cs) * (s - algebraMap (R_135k prm) _ cs) := by
      have hc : algebraMap (R_135k prm) (R_135T prm) (cr / cs)
          * algebraMap (R_135k prm) (R_135T prm) cs = algebraMap (R_135k prm) (R_135T prm) cr := by
        rw [← map_mul, div_mul_cancel₀ _ hcs0]
      linear_combination -hc
    rw [this]
    exact I.sub_mem hcr (I.mul_mem_left _ hcs)
  change IsLocalization.mk' (B_135 prm) r s - _ ∈ _
  rw [hk, IsLocalization.mk'_eq_mul_mk'_one r, IsLocalization.mk'_eq_mul_mk'_one (_ * _),
    ← sub_mul, ← map_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)

theorem exists_sub_mem_mB (β : B_135 prm) : ∃ c : R_135k prm, β - kToB_135 prm c ∈ mB prm :=
  exists_sub_kToB_mem prm (m_135 prm) (disjoint_m prm)
    (fun f => ⟨cc_135 prm f, by
      rw [← ker_cc_135, RingHom.mem_ker, map_sub]
      simp [cc_135_apply]⟩) β

theorem exists_sub_mem_nB (β : B_135 prm) : ∃ c : R_135k prm, β - kToB_135 prm c ∈ nB prm :=
  exists_sub_kToB_mem prm (n_135 prm) (disjoint_n prm)
    (fun f => exists_sub_algebraMap_mem_n_135 prm f.val f.property) β

/-! ### `A = k + rad(B)` inside `B` -/

theorem mem_A_of_mem_mB_nB {y : B_135 prm} (h1 : y ∈ mB prm) (h2 : y ∈ nB prm) :
    y ∈ A_135 prm :=
  ⟨0, y, by rw [jacobson_eq]; exact ⟨h1, h2⟩, by simp⟩

theorem kToB_mem_A (c : R_135k prm) : kToB_135 prm c ∈ A_135 prm :=
  ⟨c, 0, Submodule.zero_mem _, by simp⟩

/-- The image of `x` in `B`. -/
noncomputable def xB (prm : R_135.FieldParam k) : B_135 prm :=
  algebraMap (R_135T prm) (B_135 prm) (x_135 prm)

theorem xB_mem_mB : xB prm ∈ mB prm := Ideal.mem_map_of_mem _ (x_mem_m prm)

theorem xB_sub_one_mem_nB : xB prm - 1 ∈ nB prm := by
  have := Ideal.mem_map_of_mem (algebraMap (R_135T prm) (B_135 prm)) (x_sub_one_mem_n prm)
  rwa [map_sub, map_one] at this

/-- **`B = A + A·x`.** -/
theorem exists_eq_add_mul_xB (β : B_135 prm) :
    ∃ a ∈ A_135 prm, ∃ c : R_135k prm, β = a + kToB_135 prm c * xB prm := by
  obtain ⟨c1, h1⟩ := exists_sub_mem_mB prm β
  obtain ⟨c2, h2⟩ := exists_sub_mem_nB prm β
  set r := β - kToB_135 prm c1 - kToB_135 prm (c2 - c1) * xB prm
  have hrm : r ∈ mB prm := (mB prm).sub_mem h1 ((mB prm).mul_mem_left _ (xB_mem_mB prm))
  have hrn : r ∈ nB prm := by
    have : r = (β - kToB_135 prm c2) - kToB_135 prm (c2 - c1) * (xB prm - 1) := by
      simp only [r, map_sub]; ring
    rw [this]
    exact (nB prm).sub_mem h2 ((nB prm).mul_mem_left _ (xB_sub_one_mem_nB prm))
  refine ⟨kToB_135 prm c1 + r, ⟨c1, r, by rw [jacobson_eq]; exact ⟨hrm, hrn⟩, rfl⟩, c2 - c1, ?_⟩
  simp only [r]; ring

theorem span_eq_top :
    Submodule.span (A_135 prm) ({1, xB prm} : Set (B_135 prm)) = ⊤ := by
  refine eq_top_iff.mpr fun β _ => ?_
  obtain ⟨a, ha, c, rfl⟩ := exists_eq_add_mul_xB prm β
  refine Submodule.mem_span_pair.mpr ⟨⟨a, ha⟩, ⟨kToB_135 prm c, kToB_mem_A prm c⟩, ?_⟩
  simp [Subring.smul_def]

instance instFiniteAB : Module.Finite (A_135 prm) (B_135 prm) := by
  classical
  exact ⟨⟨{1, xB prm}, by simpa using span_eq_top prm⟩⟩

instance instIsIntegralAB : Algebra.IsIntegral (A_135 prm) (B_135 prm) :=
  Algebra.IsIntegral.of_finite _ _

/-! ### The dimension -/

theorem ringKrullDim_A_le_B : ringKrullDim (A_135 prm) ≤ ringKrullDim (B_135 prm) := by
  unfold ringKrullDim
  conv_lhs => unfold Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B_135 prm)
    l.head.asIdeal ⊥ (by
      intro a ha
      have : (a : B_135 prm) = 0 := by simpa using ha
      rw [show a = 0 from Subtype.ext this]
      exact Ideal.zero_mem _)
  have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

theorem ringKrullDim_B_le_R : ringKrullDim (B_135 prm) ≤ ringKrullDim (R_135T prm) :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (R_135T prm) (B_135 prm)))
    (Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
      (PrimeSpectrum.localization_comap_injective _ (S_135 prm)))

/-- `𝔭_A = 𝔭B ∩ A`. -/
noncomputable def pA (prm : R_135.FieldParam k) : Ideal (A_135 prm) :=
  Ideal.comap (algebraMap (A_135 prm) (B_135 prm)) (pB prm)

/-- `𝔫_A = 𝔫B ∩ A`. -/
noncomputable def nA (prm : R_135.FieldParam k) : Ideal (A_135 prm) :=
  Ideal.comap (algebraMap (A_135 prm) (B_135 prm)) (nB prm)

/-- `x(x − 1) ∈ 𝔭B ∩ rad(B)`. -/
theorem w1_mem_A : xB prm * (xB prm - 1) ∈ A_135 prm :=
  mem_A_of_mem_mB_nB prm ((mB prm).mul_mem_right _ (xB_mem_mB prm))
    ((nB prm).mul_mem_left _ (xB_sub_one_mem_nB prm))

/-- `z ∈ rad(B)`. -/
theorem w2_mem_A : algebraMap (R_135T prm) (B_135 prm) (zR prm) ∈ A_135 prm :=
  mem_A_of_mem_mB_nB prm (Ideal.mem_map_of_mem _ (zR_mem_m prm))
    (Ideal.mem_map_of_mem _ (zR_mem_n prm))

theorem bot_lt_pA : (⊥ : Ideal (A_135 prm)) < pA prm := by
  refine bot_lt_iff_ne_bot.mpr fun h => ?_
  have hmem : (⟨_, w1_mem_A prm⟩ : A_135 prm) ∈ pA prm := by
    change xB prm * (xB prm - 1) ∈ pB prm
    have := Ideal.mem_map_of_mem (algebraMap (R_135T prm) (B_135 prm)) (x_sub_one_mem_p1 prm)
    rw [map_sub, map_one] at this
    exact (pB prm).mul_mem_left _ this
  rw [h, Ideal.mem_bot] at hmem
  have h0 : xB prm * (xB prm - 1) = 0 := congrArg Subtype.val hmem
  have : algebraMap (R_135T prm) (B_135 prm) (x_135 prm * (x_135 prm - 1)) = 0 := by
    rw [map_mul, map_sub, map_one]; exact h0
  rw [← map_zero (algebraMap (R_135T prm) (B_135 prm))] at this
  exact mul_ne_zero (x_ne_zero prm) (x_sub_one_ne_zero prm) (algebraMap_RB_injective prm this)

theorem pA_lt_nA : pA prm < nA prm := by
  refine lt_of_le_of_ne (Ideal.comap_mono (Ideal.map_mono (p1_le_n prm))) fun h => ?_
  have hn : (⟨_, w2_mem_A prm⟩ : A_135 prm) ∈ nA prm :=
    show algebraMap (R_135T prm) (B_135 prm) (zR prm) ∈ nB prm from
      Ideal.mem_map_of_mem _ (zR_mem_n prm)
  rw [← h] at hn
  have : zR prm ∈ Ideal.comap (algebraMap (R_135T prm) (B_135 prm)) (pB prm) := hn
  rw [under_pB] at this
  exact zR_notMem_p1 prm this

instance pA_isPrime : (pA prm).IsPrime := Ideal.comap_isPrime _ _
instance nA_isPrime : (nA prm).IsPrime := Ideal.comap_isPrime _ _

theorem two_le_ringKrullDim_A : (2 : WithBot ℕ∞) ≤ ringKrullDim (A_135 prm) := by
  let l : LTSeries (PrimeSpectrum (A_135 prm)) :=
    LTSeries.mk 2 ![⟨⊥, Ideal.isPrime_bot⟩, ⟨pA prm, inferInstance⟩, ⟨nA prm, inferInstance⟩]
      (Fin.strictMono_iff_lt_succ.mpr fun i => by
        fin_cases i
        · exact bot_lt_pA prm
        · exact pA_lt_nA prm)
  exact Order.LTSeries.length_le_krullDim l

end R_135

/-- **DART `DIM_000001` for `RING_000135` is `2`.** `2 ≤`: the chain `0 ⊊ 𝔭_A ⊊ 𝔫_A`, with
`𝔭 = ker(θ : R → k[z], x ↦ 1)`.  `≤ 2`: `B = A + A·x` is finite over `A` (going up), `B` is a
localization of `R`, and a chain of primes of `R` either ends at `𝔪 = (x)` — then it has length
`≤ 1`, since `R_𝔪` is a DVR — or avoids `x` and contracts strictly into `k[x, z]`. -/
@[dart_ring_fact]
theorem R_135_krullDim_eq (prm : R_135.Param.{u}) :
    ringClassicalKrullDim (R_135 prm) = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (A_135 prm) = 2
  exact le_antisymm
    ((R_135.ringKrullDim_A_le_B prm).trans
      ((R_135.ringKrullDim_B_le_R prm).trans (R_135.ringKrullDim_R_le prm)))
    (R_135.two_le_ringKrullDim_A prm)

/-- The right-hand `DIM_000001` cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_135_krullDim_op_eq (prm : R_135.Param.{u}) :
    ringClassicalKrullDim (R_135 prm)ᵐᵒᵖ = 2 := by
  rw [ringClassicalKrullDim_op]; exact R_135_krullDim_eq prm

/-- `#A = max ℵ₀ #k`: `A ⊆ B`, a localization of `T = k[x, z₁, z₂, …]`, a countably generated
`k`-algebra, so `#A ≤ #T ≤ max ℵ₀ #k`; conversely `k ⊆ A`, and `A` is infinite, having Krull
dimension `2`. -/
theorem R_135_card_eq_max (prm : R_135.Param.{u}) :
    Cardinal.mk (R_135 prm) = max Cardinal.aleph0 (Cardinal.mk (R_135k prm)) := by
  have : Infinite (R_135 prm) :=
    infinite_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_135_krullDim_eq _))]; exact two_ne_zero)
  refine CardFam.mk_eq_max_of_le
    ((kToB_135 prm).codRestrict (A_135 prm) (R_135.kToB_mem_A prm)) ?_
  refine (Cardinal.mk_subtype_le _).trans ?_
  change Cardinal.mk (Localization (S_135 prm)) ≤ _
  refine (IsLocalization.cardinalMk_le (S_135 prm)).trans ?_
  refine (Algebra.cardinalMk_adjoin_le _ _).trans ?_
  refine max_le (max_le (le_max_right _ _) ((Cardinal.mk_le_aleph0_iff.mpr ?_).trans
    (le_max_left _ _))) (le_max_left _ _)
  exact ((Set.countable_range _).insert _).to_subtype

/-- **`RING_000135` is countable** (`DIM_000003`): `#A = max ℵ₀ #ℚ = ℵ₀`. -/
@[dart_ring_fact]
theorem R_135_card_eq (prm : R_135.Param.{u}) : Cardinal.mk (R_135 prm) = Cardinal.aleph0 := by
  rw [R_135_card_eq_max]
  change max Cardinal.aleph0 (Cardinal.mk (ULift.{u} ℚ)) = _
  rw [Cardinal.mk_uLift, Cardinal.mkRat, Cardinal.lift_aleph0, max_self]

end DartLean
