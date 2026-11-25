module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_111.Def
public import DartLean.Slop.Rings.R_111.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Polynomial.Cardinal

public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.RingTheorems.T_100310
public import DartLean.Slop.RingTheorems.T_100363
public import DartLean.Slop.RingTheorems.T_425
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Dimension.AuslanderFiltration
public import DartLean.Slop.Dimension.CountablyGeneratedIdealsGlobalDim
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

/-!
# `RING_000111`: dimensions

Cardinality, classical Krull dimension, and right global dimension.
-/

open Cardinal

namespace DartLean

namespace R_111

/-- `#A ≤ max ℵ₀ #k`: `A` is a localization of `F[y]`, `F = k(t₀, t₁, …)`. -/
theorem mk_Aalg_le (prm : R_111.Param.{u}) : #(Aalg prm) ≤ max ℵ₀ #prm.k := by
  refine (IsLocalization.cardinalMk_le (den prm)).trans ?_
  rw [Polynomial.cardinalMk_eq_max, IsFractionRing.cardinalMk (R := ShiftBase.P prm.k)]
  exact max_le (CardFam.mk_mvPolynomial_le₀) (le_max_left _ _)

/-- The coefficient field `k` inside `A`. -/
noncomputable def kToA (prm : R_111.Param.{u}) : prm.k →+* Aalg prm :=
  (algebraMap (Polynomial (F prm)) (Aalg prm)).comp
    (Polynomial.C.comp ((algebraMap (ShiftBase.P prm.k) (F prm)).comp MvPolynomial.C))

end R_111

/-- **`RING_000111` has cardinality `#k ^ ℵ₀`** (`DIM_000003`).  `R_111` is (the opposite of) a
skew power series ring over `A`, so `#R_111 = #A ^ ℵ₀`, and `k ↪ A` with `#A ≤ max ℵ₀ #k`. -/
@[dart_ring_fact]
theorem R_111_card_eq (prm : R_111.Param.{u}) : Cardinal.mk (R_111 prm) = (#prm.k) ^ ℵ₀ := by
  have e : R_111 prm ≃ (ℕ → R_111.Aalg prm) :=
    MulOpposite.opEquiv.symm.trans
      ⟨SkewPowerSeries.coeff, SkewPowerSeries.ofCoeff, fun _ => rfl, fun _ => rfl⟩
  rw [e.cardinal_eq, CardFam.mk_nat_arrow]
  exact CardFam.power_aleph0_eq_of_le (R_111.kToA prm).injective (R_111.mk_Aalg_le prm)

/-- **`DIM_000001` for `RING_000111`: classical Krull dimension `2`.**  `R_111` is the
opposite of `S = A[[x; φ]]` (Puninski convention), whose primes are exactly
`0 ⊊ {f₀ = 0} ⊊ {f₀ ∈ yA}` (`R_111.ringClassicalKrullDim_S`). -/
@[dart_ring_fact]
theorem R_111_krullDim_eq (prm : R_111.Param.{u}) :
    ringClassicalKrullDim (R_111 prm) = 2 := by
  change ringClassicalKrullDim (R_111.S prm)ᵐᵒᵖ = 2
  rw [ringClassicalKrullDim_op]
  exact R_111.ringClassicalKrullDim_S prm

end DartLean

/-! ## The right global dimension of `RING_000111`

The right global dimension is two over every base field. We work with left modules over
the skew-series ring in the convention opposite to DaRT's.
-/

namespace DartLean.R_111

open SkewPowerSeries

universe u

variable (prm : Param.{u})

private noncomputable abbrev x' : S prm := X

private noncomputable abbrev y' : S prm := C (yA prm)

private theorem x'_ne_zero : x' prm ≠ 0 := by
  intro h
  have h' := congrArg (fun f : S prm => f.coeff 1) h
  simp [x'] at h'

private theorem y'_ne_zero : y' prm ≠ 0 := by
  intro h
  have h' := congrArg (fun f : S prm => f.coeff 0) h
  exact yA_ne_zero (prm := prm) (by simpa [y'] using h')

private theorem coeff_x'_pow_mul (f : S prm) (m n : ℕ) :
    ((x' prm) ^ m * f).coeff (m + n) = f.coeff n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, show m + 1 + n = (m + n) + 1 by omega]
    exact (coeff_succ_X_mul (x' prm ^ m * f) (m + n)).trans ih

private theorem coeff_x'_pow_mul_of_lt (f : S prm) (m n : ℕ) (h : n < m) :
    ((x' prm) ^ m * f).coeff n = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp [x']
    | succ n => exact (coeff_succ_X_mul _ n).trans (ih _ (by omega))

private theorem dvd_x'_pow_iff (f : S prm) (m : ℕ) : x' prm ^ m ∣ f ↔ Low prm m f := by
  constructor
  · rintro ⟨g, rfl⟩ n hn
    exact coeff_x'_pow_mul_of_lt prm g m n hn
  · intro h
    refine ⟨ofCoeff (fun n => f.coeff (m + n)), ?_⟩
    apply SkewPowerSeries.ext
    intro n
    by_cases hn : n < m
    · rw [coeff_x'_pow_mul_of_lt prm _ _ _ hn, h _ hn]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
      exact (coeff_x'_pow_mul prm (ofCoeff (fun n => f.coeff (m+n))) m k).symm

private theorem dvd_y'_pow_iff (f : S prm) (m : ℕ) :
    y' prm ^ m ∣ f ↔ yA prm ^ m ∣ f.coeff 0 := by
  rw [show y' prm ^ m = C (yA prm ^ m) from by rw [← CHom_apply, map_pow]; rfl]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.coeff 0, by simp⟩
  · intro hf
    obtain ⟨g, hg⟩ := exists_mul_right prm (m := 0) (a := f)
      (b := C (yA prm ^ m)) (by simpa using pow_ne_zero m (yA_ne_zero (prm := prm)))
      (by omega) (by omega) (by simpa using hf)
    exact ⟨g, hg.symm⟩

private theorem exists_factor_of_ne_zero (f : S prm) (hf : f ≠ 0) :
    ∃ n m : ℕ, ∃ g : S prm, IsUnit g ∧ f = x' prm ^ n * y' prm ^ m * g := by
  obtain ⟨n, hn, hlow⟩ := SkewPowerSeries.exists_ord hf
  obtain ⟨b, rfl⟩ := (dvd_x'_pow_iff prm f n).mpr hlow
  have hb : b.coeff 0 ≠ 0 := by
    simpa using (coeff_x'_pow_mul prm b n 0).symm ▸ hn
  obtain ⟨m, v, hv, he⟩ := exists_unit_mul_y_pow prm hb
  obtain ⟨g, hg⟩ := (dvd_y'_pow_iff prm b m).mpr ⟨v, by rwa [mul_comm]⟩
  refine ⟨n, m, g, ?_, by rw [hg, mul_assoc]⟩
  have hcoeff : b.coeff 0 = yA prm ^ m * g.coeff 0 := by
    rw [hg, show y' prm ^ m = C (yA prm ^ m) from by rw [← CHom_apply, map_pow]; rfl]
    simp
  have hvg : v = g.coeff 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m (yA_ne_zero (prm := prm)))
    rw [mul_comm _ v, ← he, hcoeff]
  rwa [isUnit_iff_isUnit_constantCoeff, constantCoeff_apply, ← hvg]


private theorem factor_family {ι : Type*} (a : ι → S prm) (ha : ∃ i, a i ≠ 0) :
    ∃ p : S prm, p ≠ 0 ∧ ∃ b : ι → S prm, (∀ i, a i = p * b i) ∧ ∃ i, IsUnit (b i) := by
  classical
  have hn : ∃ n, ∃ i, (a i).coeff n ≠ 0 := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨n, hn⟩ := SkewPowerSeries.exists_coeff_ne_zero hi
    exact ⟨n, i, hn⟩
  let n := Nat.find hn
  have hnlow (i : ι) : Low prm n (a i) :=
    fun q hq => not_not.mp (fun h => Nat.find_min hn hq ⟨i, h⟩)
  choose c hc using fun i => (dvd_x'_pow_iff prm (a i) n).mpr (hnlow i)
  have hc0 : ∃ i, (c i).coeff 0 ≠ 0 := by
    obtain ⟨i, hi⟩ := Nat.find_spec hn
    refine ⟨i, ?_⟩
    rw [hc i] at hi
    exact (by simpa only [Nat.add_zero] using coeff_x'_pow_mul prm (c i) n 0) ▸ hi
  have hm : ∃ m, ∃ i, ∃ v : Aalg prm,
      IsUnit v ∧ (c i).coeff 0 = v * yA prm ^ m := by
    obtain ⟨i, hi⟩ := hc0
    obtain ⟨m, v, hv, he⟩ := exists_unit_mul_y_pow prm hi
    exact ⟨m, i, v, hv, he⟩
  let m := Nat.find hm
  have hdvd (i : ι) : yA prm ^ m ∣ (c i).coeff 0 := by
    by_cases hi : (c i).coeff 0 = 0
    · rw [hi]
      exact dvd_zero _
    obtain ⟨l, v, hv, he⟩ := exists_unit_mul_y_pow prm hi
    have hml : m ≤ l := Nat.find_min' hm ⟨i, v, hv, he⟩
    rw [he, mul_comm]
    exact (pow_dvd_pow _ hml).trans (dvd_mul_right _ _)
  choose b hb using fun i => (dvd_y'_pow_iff prm (c i) m).mpr (hdvd i)
  refine ⟨x' prm ^ n * y' prm ^ m, mul_ne_zero (pow_ne_zero _ (x'_ne_zero prm))
    (pow_ne_zero _ (y'_ne_zero prm)), b, fun i => by rw [hc i, hb i, mul_assoc], ?_⟩
  obtain ⟨i, v, hv, he⟩ := Nat.find_spec hm
  have hyp : y' prm ^ m = C (yA prm ^ m) := by rw [← CHom_apply, map_pow]; rfl
  have hcoeff : (c i).coeff 0 = yA prm ^ m * (b i).coeff 0 := by rw [hb i, hyp]; simp
  have hvg : v = (b i).coeff 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m (yA_ne_zero (prm := prm)))
    rw [mul_comm _ v, ← he, hcoeff]
  exact ⟨i, isUnit_iff_isUnit_constantCoeff.mpr (by simpa [constantCoeff_apply, ← hvg] using hv)⟩

private def TorsionFree (M : Type u) [AddCommGroup M] [Module (S prm) M] : Prop :=
  ∀ (a : S prm), a ≠ 0 → ∀ v : M, a • v = 0 → v = 0

private theorem free_of_finite_torsionFree (M : Type u) [AddCommGroup M] [Module (S prm) M]
    [Module.Finite (S prm) M] (hM : TorsionFree prm M) : Module.Free (S prm) M := by
  classical
  let P : ℕ → Prop := fun n => ∃ t : Finset M, t.card = n ∧
    Submodule.span (S prm) (t : Set M) = ⊤
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := S prm) (M := M)
  have hex : ∃ n, P n := ⟨t.card, t, rfl, ht⟩
  obtain ⟨s, hs, hspan⟩ := Nat.find_spec hex
  let v : ↥(s : Set M) → M := Subtype.val
  have hi : LinearIndependent (S prm) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra! hnz
    obtain ⟨p, hp, b, hab, i, hui⟩ := factor_family prm a hnz
    have hrel : ∑ j, b j • v j = 0 := by
      apply hM p hp
      simpa only [Finset.smul_sum, smul_smul, ← hab] using ha
    let N := Submodule.span (S prm) ((s.erase i.val : Finset M) : Set M)
    have hm (j : ↥(s : Set M)) (hj : j ≠ i) : v j ∈ N :=
      Submodule.subset_span (Finset.mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.property⟩)
    have hiN : v i ∈ N := by
      have hav := Finset.sum_erase_add Finset.univ (fun j => b j • v j) (Finset.mem_univ i)
      rw [hrel, add_eq_zero_iff_eq_neg] at hav
      have hsum : ∑ j ∈ Finset.univ.erase i, b j • v j ∈ N :=
        N.sum_mem fun j hj => N.smul_mem _ (hm j (Finset.mem_erase.mp hj).1)
      have hbi : b i • v i ∈ N := by
        rw [← neg_mem_iff, ← hav]
        exact hsum
      obtain ⟨c, hc⟩ := hui.exists_left_inv
      simpa only [smul_smul, hc, one_smul] using N.smul_mem c hbi
    have hN : N = ⊤ := by
      refine top_unique (hspan ▸ Submodule.span_le.mpr ?_)
      intro z hz
      by_cases hzi : z = i.val
      · exact hzi ▸ hiN
      · exact hm ⟨z, hz⟩ (fun he => hzi (congrArg Subtype.val he))
    exact Nat.find_min hex (by rw [← hs]; exact Finset.card_erase_lt_of_mem i.property)
      ⟨s.erase i.val, rfl, hN⟩
  apply Module.Free.of_basis (Module.Basis.mk hi _)
  rw [show Set.range v = (s : Set M) by exact Subtype.range_coe, hspan]


open CategoryTheory

private theorem pd_one_of_torsionFree_countablyGenerated (M : Type u) [AddCommGroup M]
    [Module (S prm) M] (hM : TorsionFree prm M) (hc : IsCountablyGenerated (S prm) M) :
    HasProjectiveDimensionLE (ModuleCat.of (S prm) M) 1 := by
  classical
  obtain ⟨s, hs, hspan⟩ := hc
  obtain ⟨f, hf⟩ := CountablyGeneratedIdeals.exists_seq_of_countable (R := S prm) hs
  let N (n : ULift.{u} ℕ) : Submodule (S prm) M := Submodule.span _ (f '' Set.Iic n.down)
  have hmono : Monotone N := fun i j hij =>
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (show i.down ≤ j.down from hij)))
  have htop : (⨆ n, N n) = ⊤ := by
    refine top_unique ?_
    rw [← hspan, ← hf, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact (le_iSup N (ULift.up n)) (Submodule.subset_span ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩)
  have hproj (n : ULift.{u} ℕ) : Module.Projective (S prm) (N n) := by
    have : Module.Finite (S prm) (N n) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span ((Set.finite_Iic n.down).image f))
    have : Module.Free (S prm) (N n) :=
      free_of_finite_torsionFree prm _ (fun a ha z hz =>
        Subtype.ext (hM a ha z.val (congrArg Subtype.val hz)))
    infer_instance
  refine hasProjectiveDimensionLE_one_of_wellOrderedChain N hmono htop hproj fun n => ?_
  rcases n with ⟨n⟩
  cases n with
  | zero =>
    have heq : (⨆ i < (ULift.up 0 : ULift.{u} ℕ), N i) = ⊥ :=
      le_antisymm (iSup₂_le fun i hi => (Nat.not_lt_zero i.down hi).elim) bot_le
    rw [heq]
    infer_instance
  | succ n =>
    have heq : (⨆ i < (ULift.up (n + 1) : ULift.{u} ℕ), N i) = N (ULift.up n) :=
      le_antisymm (iSup₂_le fun i hi => hmono (Nat.lt_succ_iff.mp hi))
        (le_iSup₂_of_le (ULift.up n) (show (ULift.up n : ULift.{u} ℕ) < ULift.up (n + 1) from Nat.lt_succ_self n) le_rfl)
    rw [heq]
    exact hproj _


private theorem x'_dvd_iff (r : S prm) : x' prm ∣ r ↔ c0 prm r = 0 := by
  rw [← pow_one (x' prm), dvd_x'_pow_iff]
  exact ⟨fun h => h 0 Nat.zero_lt_one, fun h n hn => by simpa [show n = 0 by omega] using h⟩

private theorem y'_dvd_iff (r : S prm) : y' prm ∣ r ↔ c1 prm r = 0 := by
  rw [← pow_one (y' prm), dvd_y'_pow_iff, pow_one, ← ev0_eq_zero_iff]
  rfl

private theorem x'_y'_tests (M : Type u) [AddCommGroup M] [Module (S prm) M]
    (hx : ∀ v : M, x' prm • v = 0 → v = 0) (hy : ∀ v : M, y' prm • v = 0 → v = 0) :
    TorsionFree prm M := by
  intro a ha v hv
  obtain ⟨n, m, g, hgu, rfl⟩ := exists_factor_of_ne_zero prm a ha
  rw [mul_smul, mul_smul] at hv
  have cancel (a : S prm) (h : ∀ z : M, a • z = 0 → z = 0) (j : ℕ) (z : M) :
      a ^ j • z = 0 → z = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul]
      exact fun e => ih (h _ e)
  have e := cancel _ hy _ _ (cancel _ hx _ _ hv)
  obtain ⟨g', hg'⟩ := hgu.exists_left_inv
  simpa [smul_smul, hg'] using congrArg (g' • ·) e

section Saturation

variable {R B H : Type u} [Ring R] [Ring B] [AddCommGroup H] [Module R H]

private def scalarImage (a : R) (q : R →+* B) (hq : ∀ r : R, a ∣ r ↔ q r = 0)
    (M : Submodule R H) : Submodule R H where
  carrier := {v | ∃ w ∈ M, a • w = v}
  zero_mem' := ⟨0, M.zero_mem, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, M.add_mem hx hy, smul_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    have haq : q a = 0 := (hq a).mp (dvd_refl a)
    obtain ⟨s, hs⟩ := (hq (r * a)).mpr (by simp [haq])
    exact ⟨s • x, M.smul_mem _ hx, by rw [smul_smul, smul_smul, hs]⟩

private theorem scalarImage_mono {a : R} {q : R →+* B}
    {hq : ∀ r : R, a ∣ r ↔ q r = 0} {M M' : Submodule R H} (h : M ≤ M') :
    scalarImage a q hq M ≤ scalarImage a q hq M' := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, h hw, rfl⟩

private theorem countablyGeneratedSubmodules_of_isNoetherianRing [IsNoetherianRing B]
    (M : Type u) [AddCommGroup M] [Module B M] (hM : IsCountablyGenerated B M) :
    CountablyGeneratedSubmodules B M := by
  obtain ⟨s, hs, hspan⟩ := hM
  obtain ⟨f, hf⟩ := CountablyGeneratedIdeals.exists_seq_of_countable (R := B) hs
  refine CountablyGeneratedSubmodules.of_surjective (Finsupp.linearCombination B f) ?_ ?_
  · exact LinearMap.range_eq_top.mp (by rw [Finsupp.range_linearCombination, hf, hspan])
  · apply CountablyGeneratedIdeals.countablyGeneratedSubmodules_finsupp
    intro N
    obtain ⟨t, ht, hsp⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian N)
    exact ⟨t, ht.countable, hsp⟩

private theorem saturation_step [IsNoetherianRing B] (a : R) (q : R →+* B)
    (j : B →+* R) (hqj : ∀ b, q (j b) = b) (hq : ∀ r : R, a ∣ r ↔ q r = 0)
    (ha : Function.Injective (fun v : H => a • v))
    (M : Submodule R H) (hM : IsCountablyGenerated R M) :
    ∃ M' : Submodule R H, IsCountablyGenerated R M' ∧ M ≤ M' ∧
      ∀ v : H, a • v ∈ M → v ∈ M' := by
  classical
  let K := scalarImage a q hq (⊤ : Submodule R H)
  let L := scalarImage a q hq (⊤ : Submodule R M)
  let Q := M ⧸ L
  let : Module B Q := Module.compHom Q j
  let P := (K.comap M.subtype).map L.mkQ
  have hact (r : R) (z : Q) : r • z = (q r : B) • z := by
    obtain ⟨w, rfl⟩ := L.mkQ_surjective z
    change r • L.mkQ w = j (q r) • L.mkQ w
    rw [← sub_eq_zero, ← sub_smul, ← map_smul]
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    obtain ⟨b, hb⟩ := (hq (r - j (q r))).mpr (by simp [hqj])
    exact ⟨b • w, Submodule.mem_top, by rw [smul_smul, ← hb]⟩
  have hQ : IsCountablyGenerated B Q := by
    obtain ⟨t, ht, hsp⟩ := hM.of_surjective L.mkQ L.mkQ_surjective
    refine ⟨t, ht, top_unique ?_⟩
    intro z _
    have hz : z ∈ Submodule.span R t := hsp ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih ih' => exact Submodule.add_mem _ (ih Submodule.mem_top) (ih' Submodule.mem_top)
    | smul r z _ ih => rw [hact r z]; exact Submodule.smul_mem _ _ (ih Submodule.mem_top)
  let : Module B R := Module.compHom R j
  let : IsScalarTower B R Q := ⟨fun b r z => mul_smul (j b) r z⟩
  obtain ⟨t, ht, hsp⟩ := countablyGeneratedSubmodules_of_isNoetherianRing Q hQ (P.restrictScalars B)
  have hlift (z : ↥t) : ∃ v : H, ∃ hv : a • v ∈ M, L.mkQ ⟨a • v, hv⟩ = z.val := by
    have hz : z.val ∈ P := by
      change z.val ∈ P.restrictScalars B
      rw [← hsp]
      exact Submodule.subset_span z.property
    obtain ⟨w, hw, he⟩ := hz
    obtain ⟨v, -, hv⟩ : w.val ∈ K := hw
    have hvM : a • v ∈ M := hv ▸ w.property
    exact ⟨v, hvM, (congrArg L.mkQ (Subtype.ext hv)).trans he⟩
  choose g hg hge using hlift
  let M' := M ⊔ Submodule.span R (Set.range g)
  have hMM' : M ≤ M' := le_sup_left
  refine ⟨M', ?_, hMM', ?_⟩
  · obtain ⟨s, hs, hspan⟩ := (isCountablyGenerated_submodule_iff M).mp hM
    have : Countable ↥t := ht.to_subtype
    exact (isCountablyGenerated_submodule_iff M').mpr
      ⟨s ∪ Set.range g, hs.union (Set.countable_range _), by rw [Submodule.span_union, hspan]⟩
  · intro v hv
    let P' := ((scalarImage a q hq M').comap M.subtype).map L.mkQ
    have hincl : P.restrictScalars B ≤ P'.restrictScalars B := by
      rw [← hsp, Submodule.span_le]
      intro z hz
      let z' : ↥t := ⟨z, hz⟩
      change z ∈ P'
      refine ⟨⟨a • g z', hg z'⟩, ?_, hge z'⟩
      exact ⟨g z', Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self z')), rfl⟩
    have hvP : L.mkQ ⟨a • v, hv⟩ ∈ P.restrictScalars B :=
      ⟨⟨a • v, hv⟩, ⟨v, Submodule.mem_top, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwq⟩ : L.mkQ ⟨a • v, hv⟩ ∈ P' := hincl hvP
    obtain ⟨z, hz, hzw⟩ : w.val ∈ scalarImage a q hq M' := hw
    have hd : (⟨a • v, hv⟩ : M) - w ∈ L := (Submodule.Quotient.eq L).mp hwq.symm
    obtain ⟨z', -, he⟩ := hd
    have he' : a • z'.val = a • v - w.val := congrArg Subtype.val he
    have : z'.val + z = v := ha (by change a • _ = a • _; rw [smul_add, he', hzw, sub_add_cancel])
    exact this ▸ M'.add_mem (hMM' z'.property) hz

end Saturation


section Saturated

variable {H : Type u} [AddCommGroup H] [Module (S prm) H]

private def Saturated (M : Submodule (S prm) H) : Prop :=
  (∀ v : H, x' prm • v ∈ M → v ∈ M) ∧ (∀ v : H, y' prm • v ∈ M → v ∈ M)

private theorem torsionFree_quotient_of_saturated {M : Submodule (S prm) H}
    (hM : Saturated prm M) : TorsionFree prm (H ⧸ M) := by
  refine x'_y'_tests prm _ (fun v hv => ?_) fun v hv => ?_
  all_goals
    obtain ⟨z, rfl⟩ := M.mkQ_surjective v
    rw [← map_smul] at hv
    apply (Submodule.Quotient.mk_eq_zero M).mpr
  · exact hM.1 _ ((Submodule.Quotient.mk_eq_zero M).mp hv)
  · exact hM.2 _ ((Submodule.Quotient.mk_eq_zero M).mp hv)

private theorem saturated_bot (hH : TorsionFree prm H) :
    Saturated prm (⊥ : Submodule (S prm) H) :=
  ⟨fun v hv => hH _ (x'_ne_zero prm) v hv, fun v hv => hH _ (y'_ne_zero prm) v hv⟩

private theorem saturated_comap {P : Type u} [AddCommGroup P] [Module (S prm) P]
    (f : H →ₗ[S prm] P) {M : Submodule (S prm) P} (hM : Saturated prm M) :
    Saturated prm (M.comap f) := by
  constructor <;> intro v hv
  · exact hM.1 _ (by rw [← map_smul]; exact hv)
  · exact hM.2 _ (by rw [← map_smul]; exact hv)

private theorem saturated_sSup (c : Set (Submodule (S prm) H)) (hdir : DirectedOn (· ≤ ·) c)
    (hne : c.Nonempty) (hc : ∀ M ∈ c, Saturated prm M) : Saturated prm (sSup c) := by
  have hmem {z : H} (hz : z ∈ sSup c) : ∃ M ∈ c, z ∈ M := by
    rw [sSup_eq_iSup'] at hz
    have := hne.to_subtype
    obtain ⟨M, hm⟩ := (Submodule.mem_iSup_of_directed _ hdir.directed_val).mp hz
    exact ⟨M.val, M.property, hm⟩
  constructor <;> intro v hv <;> obtain ⟨M, hM, hvM⟩ := hmem hv
  · exact le_sSup hM ((hc M hM).1 v hvM)
  · exact le_sSup hM ((hc M hM).2 v hvM)

private theorem exists_sat_countable (hH : TorsionFree prm H) (v : H) :
    ∃ M : Submodule (S prm) H, Saturated prm M ∧ IsCountablyGenerated (S prm) M ∧ v ∈ M := by
  classical
  let C₀ : Aalg prm →+* S prm := CHom
  let C₁ : F prm →+* S prm :=
    C₀.comp ((algebraMap (Polynomial (F prm)) (Aalg prm)).comp Polynomial.C)
  have H₀ : ∀ a, c0 prm (C₀ a) = a := by intro a; simp [C₀]
  have H₁ : ∀ a, c1 prm (C₁ a) = a := by
    intro a
    change ev0 prm (algebraMap _ (Aalg prm) (Polynomial.C a)) = a
    rw [ev0_algebraMap, Polynomial.coeff_C_zero]
  have : IsNoetherianRing (Aalg prm) :=
    IsLocalization.isNoetherianRing (den prm) _ inferInstance
  have hinj {a : S prm} (ha : a ≠ 0) : Function.Injective (fun z : H => a • z) := by
    intro z w hw
    exact sub_eq_zero.mp (hH a ha (z - w) (by rw [smul_sub, sub_eq_zero.mpr hw]))
  have hstep (M : Submodule (S prm) H) (hM : IsCountablyGenerated (S prm) M) :
      ∃ N : Submodule (S prm) H, IsCountablyGenerated (S prm) N ∧ M ≤ N ∧
        (∀ z : H, x' prm • z ∈ M → z ∈ N) ∧ (∀ z : H, y' prm • z ∈ M → z ∈ N) := by
    obtain ⟨M', hM', hMM', hx⟩ :=
      saturation_step (R := S prm) (B := Aalg prm) (H := H) (x' prm) (c0 prm) C₀ H₀ (x'_dvd_iff prm) (hinj (x'_ne_zero prm)) M hM
    obtain ⟨N, hN, hM'N, hy⟩ :=
      saturation_step (R := S prm) (B := F prm) (H := H) (y' prm) (c1 prm) C₁ H₁ (y'_dvd_iff prm) (hinj (y'_ne_zero prm)) M' hM'
    exact ⟨N, hN, hMM'.trans hM'N, fun z hz => hM'N (hx z hz), fun z hz => hy z (hMM' hz)⟩
  choose N hN hle hx hy using hstep
  let first : {M : Submodule (S prm) H // IsCountablyGenerated (S prm) M} :=
    ⟨Submodule.span _ {v}, (isCountablyGenerated_submodule_iff _).mpr
        ⟨{v}, Set.countable_singleton _, rfl⟩⟩
  let seq : ℕ → {M : Submodule (S prm) H // IsCountablyGenerated (S prm) M} :=
    Nat.rec first (fun _ M => ⟨N M.val M.property, hN M.val M.property⟩)
  let M (n : ℕ) := (seq n).val
  have hm : Monotone M := monotone_nat_of_le_succ fun n => hle (seq n).val (seq n).property
  refine ⟨⨆ n, M n, ?_, ?_, (le_iSup M 0) (Submodule.subset_span (Set.mem_singleton v))⟩
  · constructor
    · intro z hz
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp hz
      exact (le_iSup M (n + 1)) (hx (seq n).val (seq n).property z hn)
    · intro z hz
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp hz
      exact (le_iSup M (n + 1)) (hy (seq n).val (seq n).property z hn)
  · choose t ht htspan using fun n => (isCountablyGenerated_submodule_iff (M n)).mp (seq n).property
    exact (isCountablyGenerated_submodule_iff _).mpr ⟨⋃ n, t n, Set.countable_iUnion ht, by
      rw [Submodule.span_iUnion]; simp_rw [htspan]⟩

end Saturated


section Lifting

variable {H : Type u} [AddCommGroup H] [Module (S prm) H]

private theorem exists_global_lift (hH : TorsionFree prm H)
    {E D : ModuleCat.{u} (S prm)} [Injective E] (g : E ⟶ D)
    (hlift : ∀ (Q : Type u) [AddCommGroup Q] [Module (S prm) Q],
      TorsionFree prm Q → IsCountablyGenerated (S prm) Q →
      ∀ f : Q →ₗ[S prm] D, ∃ l : Q →ₗ[S prm] E, g.hom.comp l = f)
    (f : H →ₗ[S prm] D) : ∃ l : H →ₗ[S prm] E, g.hom.comp l = f := by
  classical
  let fst := LinearMap.fst (S prm) H E
  let snd := LinearMap.snd (S prm) H E
  let Good : Set (Submodule (S prm) (H × E)) := {L |
    Saturated prm (L.map fst) ∧
      (∀ z ∈ L, g.hom z.2 = f z.1) ∧ (∀ z ∈ L, z.1 = 0 → z.2 = 0)}
  have hbot : (⊥ : Submodule (S prm) (H × E)) ∈ Good := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.map_bot]
      exact saturated_bot prm hH
    · intro z hz
      have hz' : z = 0 := hz
      simp [hz']
    · intro z hz _
      have hz' : z = 0 := hz
      simp [hz']
  obtain ⟨L, -, hL⟩ := zorn_le_nonempty₀ Good (fun c hc hch L₀ hL₀ => by
    have hdir := hch.directedOn
    have hne : c.Nonempty := ⟨L₀, hL₀⟩
    have hunion {z : H × E} (hz : z ∈ sSup c) : ∃ T ∈ c, z ∈ T := by
      rw [sSup_eq_iSup'] at hz
      have := hne.to_subtype
      obtain ⟨T, hT⟩ := (Submodule.mem_iSup_of_directed _ hdir.directed_val).mp hz
      exact ⟨T.val, T.property, hT⟩
    refine ⟨sSup c, ⟨?_, ?_, ?_⟩, fun _ hT => le_sSup hT⟩
    · rw [(Submodule.gc_map_comap fst).l_sSup_eq_sSup_image]
      refine saturated_sSup prm _ (DirectedOn.mono_comp
        (fun _ _ h => Submodule.map_mono (f := fst) h) hdir) (hne.image _) ?_
      rintro _ ⟨T, hT, rfl⟩
      exact (hc hT).1
    · intro z hz
      obtain ⟨T, hT, hzT⟩ := hunion hz
      exact (hc hT).2.1 _ hzT
    · intro z hz e
      obtain ⟨T, hT, hzT⟩ := hunion hz
      exact (hc hT).2.2 _ hzT e) ⊥ hbot
  let M := L.map fst
  let fstL := fst.comp L.subtype
  let sndL := snd.comp L.subtype
  have hfsti : Function.Injective fstL := by
    intro x y he
    apply sub_eq_zero.mp
    apply Subtype.ext
    refine Prod.ext (sub_eq_zero.mpr he) (hL.1.2.2 _ (x - y).property (sub_eq_zero.mpr he))
  let fstM : L →ₗ[S prm] M := fstL.codRestrict M (fun z => ⟨z.val, z.property, rfl⟩)
  have hfstM : Function.Surjective fstM := by
    rintro ⟨x, ⟨z, hz, rfl⟩⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hM : M = ⊤ := by
    by_contra hMtop
    obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hMtop)
    have htf := torsionFree_quotient_of_saturated prm hL.1.1
    obtain ⟨Q, hQsat, hQcg, hvQ⟩ := exists_sat_countable prm htf (M.mkQ v)
    let N := Q.comap M.mkQ
    have hvN : v ∈ N := hvQ
    let qN : N →ₗ[S prm] Q := (M.mkQ.comp N.subtype).codRestrict Q (fun z => z.property)
    have hqN : Function.Surjective qN := by
      rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := M.mkQ_surjective w
      exact ⟨⟨z, hw⟩, rfl⟩
    have hmono : Mono (ModuleCat.ofHom fstL) := (ModuleCat.mono_iff_injective _).mpr hfsti
    let e : H →ₗ[S prm] E :=
      (Injective.factorThru (ModuleCat.ofHom sndL) (ModuleCat.ofHom fstL)).hom
    have he (z : L) : e z.val.1 = z.val.2 :=
      congrArg (fun h : ModuleCat.of (S prm) L ⟶ E => h z)
        (Injective.comp_factorThru (ModuleCat.ofHom sndL) (ModuleCat.ofHom fstL))
    let δ := (f - g.hom.comp e).comp N.subtype
    have hδ : LinearMap.ker qN ≤ LinearMap.ker δ := by
      intro z hz
      have hzM : z.val ∈ M :=
        (Submodule.Quotient.mk_eq_zero M).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hz))
      obtain ⟨l, hl⟩ := hfstM ⟨z.val, hzM⟩
      have heq : l.val.1 = z.val := congrArg Subtype.val hl
      apply LinearMap.mem_ker.mpr
      change f z.val - g.hom (e z.val) = 0
      rw [← heq, he, hL.1.2.1 _ l.property, sub_self]
    let d : Q →ₗ[S prm] D :=
      ((LinearMap.ker qN).liftQ δ hδ).comp (qN.quotKerEquivOfSurjective hqN).symm.toLinearMap
    have hd : d.comp qN = δ := by
      ext z
      change (LinearMap.ker qN).liftQ δ hδ ((qN.quotKerEquivOfSurjective hqN).symm (qN z)) = δ z
      have hz : (qN.quotKerEquivOfSurjective hqN).symm (qN z) = (LinearMap.ker qN).mkQ z := by
        apply (qN.quotKerEquivOfSurjective hqN).injective
        simp
      rw [hz]
      rfl
    have hQtf : TorsionFree prm Q := fun a ha z hz =>
      Subtype.ext (htf a ha z.val (congrArg Subtype.val hz))
    obtain ⟨k, hk⟩ := hlift Q hQtf hQcg d
    let e' := e.comp N.subtype + k.comp qN
    let L' := LinearMap.range (N.subtype.prod e')
    have hmap : L'.map fst = N := by
      change Submodule.map fst (LinearMap.range (N.subtype.prod e')) = N
      rw [← LinearMap.range_comp, show fst.comp (N.subtype.prod e') = N.subtype by rfl,
        N.range_subtype]
    have hL' : L' ∈ Good := by
      refine ⟨hmap ▸ ?_, ?_, ?_⟩
      · exact saturated_comap prm M.mkQ hQsat
      · rintro _ ⟨z, rfl⟩
        have hkd := LinearMap.congr_fun hk (qN z)
        have hdz := LinearMap.congr_fun hd z
        change g.hom (e z.val + k (qN z)) = f z.val
        rw [map_add, show g.hom (k (qN z)) = d (qN z) from hkd,
          show d (qN z) = δ z from hdz]
        change g.hom (e z.val) + (f z.val - g.hom (e z.val)) = f z.val
        abel
      · rintro _ ⟨z, rfl⟩ hz
        have hz' : z = 0 := Subtype.ext hz
        change e' z = 0
        rw [hz', map_zero]
    have hLL' : L ≤ L' := by
      intro z hz
      have hzM : z.1 ∈ M := ⟨z, hz, rfl⟩
      have hzq : M.mkQ z.1 = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hzM
      let z' : N := ⟨z.1, by change M.mkQ z.1 ∈ Q; rw [hzq]; exact Q.zero_mem⟩
      have hz' : qN z' = 0 := Subtype.ext hzq
      refine ⟨z', Prod.ext rfl ?_⟩
      change e z.1 + k (qN z') = z.2
      rw [hz', map_zero, add_zero]
      exact he ⟨z, hz⟩
    have hel := hL.2 hL' hLL'
    have hNM : N ≤ M := hmap ▸ Submodule.map_mono hel
    exact hv (hNM hvN)
  have hfst : Function.Surjective fstL := by
    intro z
    have hz : z ∈ M := hM ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := hfstM ⟨z, hz⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  let e := LinearEquiv.ofBijective fstL ⟨hfsti, hfst⟩
  refine ⟨sndL.comp e.symm.toLinearMap, ?_⟩
  ext z
  have hz : (e.symm z).val.1 = z := e.apply_symm_apply z
  exact (hL.1.2.1 _ (e.symm z).property).trans (congrArg f hz)

end Lifting


open CategoryTheory.Abelian CategoryTheory.Limits

/-- A second dimension shift reduces the projective dimension bound to lifting homomorphisms
through the cokernel of an embedding into an injective module. -/
private theorem pd_one_of_torsionFree (H : Type u) [AddCommGroup H] [Module (S prm) H]
    (hH : TorsionFree prm H) : HasProjectiveDimensionLE (ModuleCat.of (S prm) H) 1 := by
  let X := ModuleCat.of (S prm) H
  apply hasProjectiveDimensionLT_of_enoughInjectives X 2
  intro Y
  let ⟨p⟩ := EnoughInjectives.presentation Y
  let ⟨q⟩ := EnoughInjectives.presentation (cokernel p.f)
  have hp : (ShortComplex.mk _ _ (cokernel.condition p.f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel p.f }
  have hq : (ShortComplex.mk _ _ (cokernel.condition q.f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel q.f }
  refine ⟨fun α β => ?_⟩
  suffices ∀ e : Ext X Y 2, e = 0 from (this α).trans (this β).symm
  intro e
  obtain ⟨e₁, rfl⟩ := Ext.covariant_sequence_exact₁ X hp e (Ext.eq_zero_of_injective _) (n₀ := 1) rfl
  obtain ⟨e₀, rfl⟩ := Ext.covariant_sequence_exact₁ X hq e₁ (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
  let f := Ext.homEquiv₀ e₀
  have he₀ : Ext.mk₀ f = e₀ := Ext.homEquiv₀.symm_apply_apply e₀
  have hlift (Q : Type u) [AddCommGroup Q] [Module (S prm) Q]
      (htf : TorsionFree prm Q) (hcg : IsCountablyGenerated (S prm) Q)
      (k : Q →ₗ[S prm] ↥(cokernel q.f)) :
      ∃ l : Q →ₗ[S prm] q.J, (cokernel.π q.f).hom.comp l = k := by
    have : HasProjectiveDimensionLE (ModuleCat.of (S prm) Q) 1 :=
      pd_one_of_torsionFree_countablyGenerated prm Q htf hcg
    obtain ⟨e', he'⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of (S prm) Q) hq
      (Ext.mk₀ (ModuleCat.ofHom k)) (n₁ := 1) rfl (by
        let c := (Ext.mk₀ (ModuleCat.ofHom k)).comp hq.extClass (show 0 + 1 = 1 from rfl)
        have hc := Ext.covariant_sequence_exact₃ (ModuleCat.of (S prm) Q) hp c
          (n₁ := 2) rfl (Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl)
        obtain ⟨c', hc'⟩ := hc
        change c = 0
        rw [← hc', Ext.eq_zero_of_injective c', Ext.zero_comp])
    refine ⟨(Ext.homEquiv₀ e').hom, ?_⟩
    have he'' : Ext.mk₀ (Ext.homEquiv₀ e') = e' := Ext.homEquiv₀.symm_apply_apply e'
    rw [← he'', Ext.mk₀_comp_mk₀] at he'
    exact congrArg ModuleCat.Hom.hom (Ext.homEquiv₀.symm.injective he')
  obtain ⟨l, hl⟩ := exists_global_lift prm hH (cokernel.π q.f) hlift f.hom
  have hcomp : ModuleCat.ofHom l ≫ cokernel.π q.f = f := by
    ext z
    exact LinearMap.congr_fun hl z
  have hzero : e₀.comp hq.extClass (show 0 + 1 = 1 from rfl) = 0 := by
    rw [← he₀, ← hcomp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc, hq.comp_extClass, Ext.comp_zero] <;> rfl
  rw [hzero, Ext.zero_comp]

end DartLean.R_111

namespace DartLean

/-- **`2 ≤ r.gl.dim R_111`**: `R_111` is not right hereditary. -/
theorem two_le_globalDimension_R_111_op (prm : R_111.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_111 prm)ᵐᵒᵖ := by
  have h23 : P_23 (R_111 prm) :=
    (T_71.mp ((T_425 (R := R_111 prm)).mpr (P_154_left_R_111 prm)).2).1
  exact two_le_of_not_le_one fun h =>
    not_P_88_right_R_111 prm (T_100363 ⟨h23, T_100310 ((globalDimension_le_one_iff _).mp h)⟩)

/-- The right global dimension of `RING_000111` is `2` (`DIM_000004`). -/
@[dart_ring_fact]
theorem R_111_globalDimension_op_eq (prm : R_111.Param.{u}) :
    globalDimension.{u} (R_111 prm)ᵐᵒᵖ = 2 := by
  refine le_antisymm ?_ (two_le_globalDimension_R_111_op prm)
  have h : globalDimension.{u} (R_111.S prm) ≤ 2 :=
    globalDimension_le_succ_of_forall_ideal (R_111.S prm) 1 (fun I =>
      R_111.pd_one_of_torsionFree prm I fun a ha z hz =>
        Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val hz)).resolve_left ha))
  let e : (R_111 prm)ᵐᵒᵖ ≃+* R_111.S prm := (RingEquiv.opOp (R_111Op prm)).symm
  rwa [globalDimension_eq_of_ringEquiv e]

end DartLean
