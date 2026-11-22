module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.RankReduction.Abhyankar
public import DartLean.Slop.Valuation.Gauss
public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.Valuation.PruferIntegralClosure
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section

/-!
# Rank reduction for `V(x)` N-2

A residually surjective subfield of bounded value group (helpers), then the reduction of
`isN2_gaussLoc_one` to rank one.
-/

/-!
## Helpers: a residually surjective subfield of bounded value group

For a valuation domain `V` with algebraically closed fraction field `K`, we construct (Zorn) a
subfield `F₀ ⊆ K` all of whose nonzero elements are `π^k · unit` (`π = p` in mixed
characteristic, `π = 1` otherwise) and whose residues exhaust the residue field of `V`.  Any
valuation subring `V₁ = V ∩ K₁` with `F₀ ⊆ K₁` then has the same residue field as `V`, and when
`K₁` is algebraic over a finitely generated extension of `F₀` it has finite Krull dimension
(`krullDimLE_of_trdeg_le`).  This replaces the tensor-product reducedness argument of the plan.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section ResidueLift

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] {K : Type u} [Field K]
  [Algebra V K] [IsFractionRing V K]

/-- `c = π^k · u` for some `k ∈ ℤ` and a unit `u` of `V`. -/
def PiForm (π : V) (c : K) : Prop :=
  ∃ (k : ℤ) (u : V), IsUnit u ∧ c = algebraMap V K π ^ k * algebraMap V K u

/-- Every nonzero element of the subfield `F` is of the form `π^k · unit`. -/
def IsPiField (π : V) (F : Subfield K) : Prop :=
  ∀ c ∈ F, c ≠ 0 → PiForm π c

omit [IsDomain V] [ValuationRing V] in
theorem PiForm.mul {π : V} {c c' : K} (h : PiForm π c) (h' : PiForm π c') (hπ : π ≠ 0) :
    PiForm π (c * c') := by
  obtain ⟨k, u, hu, rfl⟩ := h
  obtain ⟨k', u', hu', rfl⟩ := h'
  have hπ' : algebraMap V K π ≠ 0 := by
    rwa [map_ne_zero_iff _ (IsFractionRing.injective V K)]
  refine ⟨k + k', u * u', hu.mul hu', ?_⟩
  rw [zpow_add₀ hπ', map_mul]
  ring

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
theorem PiForm.inv {π : V} {c : K} (h : PiForm π c) : PiForm π c⁻¹ := by
  obtain ⟨k, u, hu, rfl⟩ := h
  refine ⟨-k, ↑(hu.unit⁻¹), Units.isUnit _, ?_⟩
  rw [map_units_inv (algebraMap V K) hu.unit, mul_inv, zpow_neg]
  rfl

omit [IsDomain V] [ValuationRing V] in
theorem PiForm.div {π : V} {c c' : K} (h : PiForm π c) (h' : PiForm π c') (hπ : π ≠ 0) :
    PiForm π (c / c') := by
  rw [div_eq_mul_inv]
  exact h.mul h'.inv hπ

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
theorem PiForm.mul_unit {π : V} {c : K} (h : PiForm π c) {w : V} (hw : IsUnit w) :
    PiForm π (c * algebraMap V K w) := by
  obtain ⟨k, u, hu, rfl⟩ := h
  exact ⟨k, u * w, hu.mul hw, by rw [map_mul]; ring⟩

/-- **Key estimate.**  A polynomial `h` with coefficients in a `π`-field `F₀`, evaluated at
`t ∈ V`, is `π^k · unit` provided every "primitive" `V`-polynomial with `F₀`-coefficients of
degree `≤ deg h` takes a unit value at `t`. -/
theorem piForm_eval {π : V} {F₀ : Subfield K} (hF : IsPiField π F₀) (t : V) (h : K[X])
    (h0 : h ≠ 0) (hcoeff : ∀ i, h.coeff i ∈ F₀)
    (hgood : ∀ q : V[X], (∀ i, algebraMap V K (q.coeff i) ∈ F₀) → (∃ i, IsUnit (q.coeff i)) →
      q.natDegree ≤ h.natDegree → IsUnit (q.eval t)) :
    PiForm π (h.eval (algebraMap V K t)) := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors V)
    (h.support.image h.coeff)
  have hn : ∀ i ∈ h.support, ∃ n : V, algebraMap V K n = (d : V) • h.coeff i := fun i hi =>
    hd _ (Finset.mem_image_of_mem _ hi)
  choose! n hn using hn
  have hsupp : h.support.Nonempty := Polynomial.support_nonempty.2 h0
  obtain ⟨j, hj, hdvd⟩ := exists_dvd_forall_finset V h.support hsupp n
  have hd0 : algebraMap V K (d : V) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective V K)]
    exact nonZeroDivisors.coe_ne_zero d
  have hcj : h.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  set c := h.coeff j with hc
  have hnj : algebraMap V K (n j) = algebraMap V K d * c := by
    rw [hn j hj, Algebra.smul_def]
  have hnj0 : algebraMap V K (n j) ≠ 0 := by rw [hnj]; exact mul_ne_zero hd0 hcj
  let q' : K[X] := C c⁻¹ * h
  have hq'coeff : ∀ i, q'.coeff i = c⁻¹ * h.coeff i := fun i => Polynomial.coeff_C_mul _
  have hlift : q' ∈ Polynomial.lifts (algebraMap V K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [hq'coeff]
    by_cases hi : i ∈ h.support
    · obtain ⟨w, hw⟩ := hdvd i hi
      refine ⟨w, ?_⟩
      have h1 : algebraMap V K (n i) = algebraMap V K (n j) * algebraMap V K w := by
        rw [hw, map_mul]
      rw [hn i hi, Algebra.smul_def, hnj] at h1
      have h2 : h.coeff i = c * algebraMap V K w := mul_left_cancel₀ hd0 (by rw [h1]; ring)
      rw [h2, ← mul_assoc, inv_mul_cancel₀ hcj, one_mul]
    · rw [Polynomial.notMem_support_iff.1 hi, mul_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hq⟩ := hlift
  replace hq : q.map (algebraMap V K) = q' := hq
  have hinj := IsFractionRing.injective V K
  have hqc : ∀ i, algebraMap V K (q.coeff i) = c⁻¹ * h.coeff i := fun i => by
    rw [← Polynomial.coeff_map, hq, hq'coeff]
  have hunit : IsUnit (q.eval t) := by
    refine hgood q (fun i => ?_) ⟨j, ?_⟩ ?_
    · rw [hqc]
      exact F₀.mul_mem (F₀.inv_mem (hcoeff j)) (hcoeff i)
    · have : q.coeff j = 1 := hinj (by rw [hqc, map_one, ← hc, inv_mul_cancel₀ hcj])
      rw [this]; exact isUnit_one
    · rw [← Polynomial.natDegree_map_eq_of_injective hinj q, hq]
      exact Polynomial.natDegree_C_mul_le _ _
  have heval : h.eval (algebraMap V K t) = c * algebraMap V K (q.eval t) := by
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hq]
    simp only [q', Polynomial.eval_mul, Polynomial.eval_C]
    rw [← mul_assoc, mul_inv_cancel₀ hcj, one_mul]
  rw [heval]
  exact (hF c (hcoeff j) hcj).mul_unit hunit

/-- **Adjoining a "good" element preserves the `π`-property.** -/
theorem isPiField_adjoin {π : V} (hπ : π ≠ 0) {F₀ : Subfield K} (hF : IsPiField π F₀) (t : V)
    (hred : ∀ r : F₀[X], ∃ r' : F₀[X], aeval (algebraMap V K t) r' = aeval (algebraMap V K t) r ∧
      ∀ q : V[X], (∀ i, algebraMap V K (q.coeff i) ∈ F₀) → (∃ i, IsUnit (q.coeff i)) →
        q.natDegree ≤ r'.natDegree → IsUnit (q.eval t)) :
    IsPiField π (IntermediateField.adjoin F₀ {algebraMap V K t}).toSubfield := by
  have key : ∀ r : F₀[X], aeval (algebraMap V K t) r ≠ 0 →
      PiForm π (aeval (algebraMap V K t) r) := by
    intro r hr
    obtain ⟨r', he, hg⟩ := hred r
    rw [← he] at hr ⊢
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hr ⊢
    refine piForm_eval hF t _ (fun h => hr (by rw [h, Polynomial.eval_zero])) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact (r'.coeff i).property
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F₀ K).injective]
      exact hg
  intro x hx hx0
  rw [IntermediateField.mem_toSubfield, IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  have hr : aeval (algebraMap V K t) r ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hs : aeval (algebraMap V K t) s ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  exact (key r hr).div (key s hs) hπ

variable (V) in
/-- The uniformizer-like element: the residue characteristic `p` if `p ≠ 0` in `V` (mixed
characteristic), and `1` otherwise. -/
noncomputable def piElt : V := by
  classical exact
  if ((ringChar (ResidueField V) : ℕ) : V) = 0 then 1 else (ringChar (ResidueField V) : V)

theorem piElt_ne_zero : piElt V ≠ 0 := by
  unfold piElt
  split_ifs with h
  · exact one_ne_zero
  · exact h

omit [IsFractionRing V K] in
theorem piForm_intCast (m : ℤ) (hm : (m : V) ≠ 0) : PiForm (piElt V) (m : K) := by
  by_cases hu : IsUnit (m : V)
  · exact ⟨0, m, hu, by simp⟩
  set p := ringChar (ResidueField V) with hp
  have hres : ((m : ℤ) : ResidueField V) = 0 := by
    rw [← map_intCast (residue V), residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact hu
  have hpm : (p : ℤ) ∣ m := (CharP.intCast_eq_zero_iff (ResidueField V) p m).1 hres
  obtain ⟨m'', hm''⟩ := hpm
  have hpV : (p : V) ≠ 0 := fun h => hm (by rw [hm'', Int.cast_mul, Int.cast_natCast, h, zero_mul])
  have hpi : piElt V = (p : V) := by
    unfold piElt
    split_ifs with h
    · exact absurd h hpV
    · rfl
  have hm0 : m ≠ 0 := fun h => hm (by rw [h, Int.cast_zero])
  obtain ⟨e, n', hn', hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hm0) p
    CharP.ringChar_ne_one
  have hn'u : IsUnit (n' : V) := by
    by_contra hnu
    have : ((n' : ℕ) : ResidueField V) = 0 := by
      rw [← map_natCast (residue V), residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      exact hnu
    exact hn' ((CharP.cast_eq_zero_iff (ResidueField V) p n').1 this)
  have hsign : ∃ s : V, IsUnit s ∧ (m : V) = s * (m.natAbs : V) := by
    rcases Int.natAbs_eq m with h | h
    · refine ⟨1, isUnit_one, ?_⟩
      rw [one_mul]
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      rw [neg_one_mul]
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
  obtain ⟨s, hs, hsm⟩ := hsign
  refine ⟨e, s * n', hs.mul hn'u, ?_⟩
  rw [hpi, ← map_intCast (algebraMap V K), hsm, hn]
  push_cast
  simp only [zpow_natCast]
  ring

theorem isPiField_bot : IsPiField (piElt V) (⊥ : Subfield K) := by
  intro x hx hx0
  rw [← Subfield.closure_empty, Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [Subring.closure_empty, Subring.mem_bot] at hy hz
  obtain ⟨m, rfl⟩ := hy
  obtain ⟨n, rfl⟩ := hz
  have hcast : ∀ m : ℤ, (m : K) ≠ 0 → (m : V) ≠ 0 := fun m h h' =>
    h (by rw [← map_intCast (algebraMap V K), h', map_zero])
  have hm : (m : K) ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hn : (n : K) ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  exact (piForm_intCast m (hcast m hm)).div (piForm_intCast n (hcast n hn)) piElt_ne_zero

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
/-- Zorn: a maximal `π`-subfield. -/
theorem exists_maximal_isPiField {π : V} (hbot : IsPiField π (⊥ : Subfield K)) :
    ∃ F₀ : Subfield K, IsPiField π F₀ ∧ ∀ F : Subfield K, IsPiField π F → F₀ ≤ F → F ≤ F₀ := by
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {F : Subfield K | IsPiField π F} (fun c hc hch y hy => by
    refine ⟨sSup c, fun x hx hx0 => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨F, hF, hxF⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact hc hF x hxF hx0) ⊥ hbot
  exact ⟨m, hm.prop, fun F hF hle => hm.le_of_ge hF hle⟩

/-- **A maximal `π`-subfield is residually surjective.**  If `b̄ ∉ k₀` (the residues of
`F₀ ∩ V`), adjoin `b` (if `b̄` is transcendental over `k₀`) or a root in `V` of a monic lift of
the minimal polynomial of `b̄` (if algebraic): the `π`-property survives, contradicting
maximality. -/
theorem exists_residue_lift_of_maximal [IsAlgClosed K] {π : V} (hπ : π ≠ 0) {F₀ : Subfield K}
    (hF : IsPiField π F₀) (hmax : ∀ F : Subfield K, IsPiField π F → F₀ ≤ F → F ≤ F₀) (b : V) :
    ∃ a : V, algebraMap V K a ∈ F₀ ∧ b - a ∈ maximalIdeal V := by
  classical
  by_contra hb
  push Not at hb
  let R : Subring V := F₀.toSubring.comap (algebraMap V K)
  let ρ : R →+* ResidueField V := (residue V).comp R.subtype
  let k₀ : Subfield (ResidueField V) :=
    { toSubring := ρ.range
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        by_cases ha : IsUnit (a : V)
        · refine ⟨⟨↑(ha.unit⁻¹), ?_⟩, ?_⟩
          · change algebraMap V K _ ∈ F₀
            rw [map_units_inv]
            exact F₀.inv_mem (by exact a.property)
          · change residue V (↑ha.unit⁻¹ : V) = (residue V a)⁻¹
            rw [map_units_inv]
            rfl
        · have : ρ a = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 ha)
          rw [this, inv_zero]
          exact ρ.range.zero_mem }
  have hmemk₀ : ∀ a : V, algebraMap V K a ∈ F₀ → residue V a ∈ k₀ := fun a ha =>
    ⟨⟨a, ha⟩, rfl⟩
  have hbk : residue V b ∉ k₀ := by
    rintro ⟨a, ha⟩
    refine hb a a.property ((residue_eq_zero_iff _).1 ?_)
    rw [map_sub]
    exact sub_eq_zero.2 ha.symm
  have hbar : ∀ q : V[X], (∀ i, algebraMap V K (q.coeff i) ∈ F₀) →
      ∃ qb : k₀[X], qb.map (algebraMap k₀ (ResidueField V)) = q.map (residue V) := by
    intro q hq
    have : q.map (residue V) ∈ Polynomial.lifts (algebraMap k₀ (ResidueField V)) := by
      rw [lifts_iff_coeff_lifts]
      intro i
      rw [coeff_map]
      exact ⟨⟨_, hmemk₀ _ (hq i)⟩, rfl⟩
    exact (mem_lifts _).1 this
  have hbar_eval : ∀ (q : V[X]) (qb : k₀[X]),
      qb.map (algebraMap k₀ (ResidueField V)) = q.map (residue V) →
      ∀ t : V, aeval (residue V t) qb = residue V (q.eval t) := by
    intro q qb h t
    rw [aeval_def, eval₂_eq_eval_map, h, eval_map, eval₂_at_apply]
  have hbar_ne : ∀ (q : V[X]) (qb : k₀[X]),
      qb.map (algebraMap k₀ (ResidueField V)) = q.map (residue V) →
      (∃ i, IsUnit (q.coeff i)) → qb ≠ 0 ∧ qb.natDegree ≤ q.natDegree := by
    rintro q qb h ⟨i, hi⟩
    have hinj := (algebraMap k₀ (ResidueField V)).injective
    refine ⟨fun h0 => ?_, ?_⟩
    · have := congrArg (·.coeff i) h
      simp only [h0, Polynomial.map_zero, coeff_zero, coeff_map] at this
      exact (residue_ne_zero_iff_isUnit _).2 hi this.symm
    · rw [← natDegree_map_eq_of_injective hinj, h]
      exact natDegree_map_le
  have hcontra : ∀ t : V, residue V t ∉ k₀ →
      (∀ r : F₀[X], ∃ r' : F₀[X],
        aeval (algebraMap V K t) r' = aeval (algebraMap V K t) r ∧
        ∀ q : V[X], (∀ i, algebraMap V K (q.coeff i) ∈ F₀) → (∃ i, IsUnit (q.coeff i)) →
          q.natDegree ≤ r'.natDegree → IsUnit (q.eval t)) → False := by
    intro t ht hred
    have hP := isPiField_adjoin hπ hF t hred
    have hle : F₀ ≤ (IntermediateField.adjoin F₀ {algebraMap V K t}).toSubfield := fun x hx =>
      (IntermediateField.adjoin F₀ {algebraMap V K t}).algebraMap_mem ⟨x, hx⟩
    have hmem : algebraMap V K t ∈ (IntermediateField.adjoin F₀ {algebraMap V K t}).toSubfield :=
      IntermediateField.subset_adjoin F₀ _ rfl
    exact ht (hmemk₀ t (hmax _ hP hle hmem))
  by_cases halg : IsIntegral k₀ (residue V b)
  · set μb := minpoly k₀ (residue V b) with hμb
    have hd2 : 2 ≤ μb.natDegree := (minpoly.two_le_natDegree_iff halg).2 (by
      rintro ⟨c, hc⟩
      exact hbk (hc ▸ c.property))
    let ρ' : R →+* k₀ := ρ.codRestrict k₀ (fun a => ⟨a, rfl⟩)
    have hρ' : Function.Surjective ρ' := by
      rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩
    obtain ⟨μR, hμR, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic
      ((mem_lifts _).2 (map_surjective ρ' hρ' μb)) (minpoly.monic halg)
    let μV : V[X] := μR.map R.subtype
    let φF : R →+* F₀ := ((algebraMap V K).comp R.subtype).codRestrict F₀ (fun a => a.property)
    have hφF : Function.Injective φF := fun a a' h =>
      Subtype.ext (IsFractionRing.injective V K (congrArg Subtype.val h))
    let μF : F₀[X] := μR.map φF
    have hμmap : μF.map (algebraMap F₀ K) = μV.map (algebraMap V K) := by
      simp only [μF, μV, Polynomial.map_map]
      rfl
    have hμVmon : μV.Monic := hmon.map _
    have hμVdeg : μV.natDegree = μb.natDegree := by
      rw [natDegree_map_eq_of_injective R.subtype_injective, hdeg]
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root (μV.map (algebraMap V K)) (by
      rw [hμVmon.degree_map, degree_eq_natDegree hμVmon.ne_zero, hμVdeg]
      exact_mod_cast (by omega : μb.natDegree ≠ 0))
    have hint : IsIntegral V t₀ := ⟨μV, hμVmon, by rwa [IsRoot, eval_map] at ht₀⟩
    obtain ⟨t, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    have hevt : μV.eval t = 0 := IsFractionRing.injective V K (by
      rw [map_zero, ← eval₂_at_apply, ← eval_map]
      exact ht₀)
    have hμbar : μb.map (algebraMap k₀ (ResidueField V)) = μV.map (residue V) := by
      rw [← hμR, Polynomial.map_map, Polynomial.map_map]
      rfl
    have haevt : aeval (residue V t) μb = 0 := by
      rw [hbar_eval μV μb hμbar t, hevt, map_zero]
    have hmin : μb = minpoly k₀ (residue V t) :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible halg) haevt (minpoly.monic halg)
    refine hcontra t (fun htk => ?_) (fun r => ?_)
    · have h1 := (minpoly.natDegree_eq_one_iff (A := k₀) (x := residue V t)).2
        ⟨⟨_, htk⟩, rfl⟩
      rw [← hmin] at h1
      omega
    · have hμF : μF.Monic := hmon.map _
      have hμFdeg : μF.natDegree = μb.natDegree := by
        rw [natDegree_map_eq_of_injective hφF, hdeg]
      have hroot : aeval (algebraMap V K t) μF = 0 := by
        rw [aeval_def, eval₂_eq_eval_map, hμmap, eval_map, eval₂_at_apply, hevt, map_zero]
      refine ⟨r %ₘ μF, aeval_modByMonic_eq_self_of_root hroot, ?_⟩
      intro q hq hu hdq
      have hlt : (r %ₘ μF).natDegree < μb.natDegree := hμFdeg ▸
        natDegree_modByMonic_lt r hμF (fun h => by rw [h, natDegree_one] at hμFdeg; omega)
      obtain ⟨qb, hqb⟩ := hbar q hq
      obtain ⟨hqb0, hqbd⟩ := hbar_ne q qb hqb hu
      rw [← residue_ne_zero_iff_isUnit, ← hbar_eval q qb hqb t]
      intro h0
      have hdvd : μb ∣ qb := hmin ▸ minpoly.dvd k₀ (residue V t) h0
      have := natDegree_le_of_dvd hdvd hqb0
      omega
  · refine hcontra b hbk (fun r => ⟨r, rfl, fun q hq hu _ => ?_⟩)
    obtain ⟨qb, hqb⟩ := hbar q hq
    obtain ⟨hqb0, -⟩ := hbar_ne q qb hqb hu
    rw [← residue_ne_zero_iff_isUnit, ← hbar_eval q qb hqb b]
    intro h0
    exact halg (IsAlgebraic.isIntegral ⟨qb, hqb0, h0⟩)

/-- **The residually surjective `π`-subfield.**  For a valuation domain `V` with algebraically
closed fraction field `K` there is a subfield `F₀ ⊆ K` containing `π = piElt V`, all of whose
nonzero elements are `π^k · unit`, such that every element of `V` is congruent modulo `𝔪` to an
element of `F₀ ∩ V`. -/
theorem exists_residue_subfield [IsAlgClosed K] :
    ∃ F₀ : Subfield K, algebraMap V K (piElt V) ∈ F₀ ∧ IsPiField (piElt V) F₀ ∧
      ∀ b : V, ∃ a : V, algebraMap V K a ∈ F₀ ∧ b - a ∈ maximalIdeal V := by
  obtain ⟨F₀, hF, hmax⟩ := exists_maximal_isPiField (isPiField_bot (V := V) (K := K))
  refine ⟨F₀, ?_, hF, exists_residue_lift_of_maximal piElt_ne_zero hF hmax⟩
  have hbot : algebraMap V K (piElt V) ∈ (⊥ : Subfield K) := by
    unfold piElt
    split_ifs
    · rw [map_one]; exact one_mem _
    · rw [map_natCast]; exact natCast_mem _ _
  by_contra h
  have hle : (⊥ : Subfield K) ≤ F₀ := bot_le
  exact h (hle hbot)

end ResidueLift

section SubValuation

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] {K : Type u} [Field K]
  [Algebra V K] [IsFractionRing V K] {E : Type u} [Field E] [Algebra E K]

variable (V) in
/-- The valuation subring `V ∩ K₁` of a subfield `K₁ ⊆ K`, as a subring of `V`. -/
def subV (K₁ : IntermediateField E K) : Subring V :=
  K₁.toSubfield.toSubring.comap (algebraMap V K)

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
theorem mem_subV {K₁ : IntermediateField E K} {v : V} : v ∈ subV V K₁ ↔ algebraMap V K v ∈ K₁ :=
  Iff.rfl

noncomputable instance algebraSubV (K₁ : IntermediateField E K) : Algebra (subV V K₁) K₁ :=
  (((algebraMap V K).comp (subV V K₁).subtype).codRestrict K₁ (fun w => w.property)).toAlgebra

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
theorem coe_algebraMap_subV {K₁ : IntermediateField E K} (w : subV V K₁) :
    ((algebraMap (subV V K₁) K₁ w : K₁) : K) = algebraMap V K w := rfl

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] in
theorem isUnit_subV_iff {K₁ : IntermediateField E K} (w : subV V K₁) :
    IsUnit w ↔ IsUnit (w : V) := by
  refine ⟨fun h => h.map (subV V K₁).subtype, fun h => ?_⟩
  have hmem : (↑(h.unit⁻¹) : V) ∈ subV V K₁ := by
    rw [mem_subV, map_units_inv]
    exact K₁.inv_mem w.property
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext h.mul_val_inv⟩

instance valuationRing_subV (K₁ : IntermediateField E K) : ValuationRing (subV V K₁) where
  cond' a b := by
    by_cases ha : (a : V) = 0
    · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
    by_cases hb : (b : V) = 0
    · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
    have hinj := IsFractionRing.injective V K
    have ha' : algebraMap V K a ≠ 0 := by rwa [map_ne_zero_iff _ hinj]
    have hb' : algebraMap V K b ≠ 0 := by rwa [map_ne_zero_iff _ hinj]
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (a : V) (b : V)
    · have hcK : algebraMap V K c = algebraMap V K b / algebraMap V K a := by
        rw [← hc, map_mul]; field_simp
      have hcm : c ∈ subV V K₁ := by
        rw [mem_subV, hcK]; exact K₁.div_mem (b.property : _) (a.property : _)
      exact ⟨⟨c, hcm⟩, Or.inl (Subtype.ext hc)⟩
    · have hcK : algebraMap V K c = algebraMap V K a / algebraMap V K b := by
        rw [← hc, map_mul]; field_simp
      have hcm : c ∈ subV V K₁ := by
        rw [mem_subV, hcK]; exact K₁.div_mem (a.property : _) (b.property : _)
      exact ⟨⟨c, hcm⟩, Or.inr (Subtype.ext hc)⟩

instance isFractionRing_subV (K₁ : IntermediateField E K) : IsFractionRing (subV V K₁) K₁ := by
  have : FaithfulSMul (subV V K₁) K₁ := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b h => Subtype.ext (IsFractionRing.injective V K (congrArg Subtype.val h))
  refine IsFractionRing.of_field _ _ fun z => ?_
  rcases ValuationRing.isInteger_or_isInteger V (z : K) with ⟨v, hv⟩ | ⟨v, hv⟩
  · have hvm : v ∈ subV V K₁ := by rw [mem_subV, hv]; exact z.property
    refine ⟨⟨v, hvm⟩, 1, Subtype.ext ?_⟩
    rw [map_one, div_one, coe_algebraMap_subV, hv]
  · have hvm : v ∈ subV V K₁ := by rw [mem_subV, hv]; exact K₁.inv_mem z.property
    refine ⟨1, ⟨v, hvm⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, map_one, IntermediateField.coe_one, coe_algebraMap_subV, hv,
      one_div, inv_inv]

end SubValuation

section GaussMap

variable {V : Type u} [CommRing V] [IsLocalRing V] (W : Subring V) [IsLocalRing W]

theorem gaussIdeal_eq_comap (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V)) :
    gaussIdeal (Fin 1) (maximalIdeal W) = (gaussIdeal (Fin 1) (maximalIdeal V)).comap
      (MvPolynomial.map W.subtype) := by
  ext p
  rw [Ideal.mem_comap, mem_gaussIdeal_iff, mem_gaussIdeal_iff]
  refine forall_congr' fun m => ?_
  rw [MvPolynomial.coeff_map, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, hW]
  rfl

/-- The induced map `W(x) → V(x)`. -/
noncomputable def gaussMap (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V)) :
    GaussLoc W 1 →+* GaussLoc V 1 :=
  Localization.localRingHom _ _ (MvPolynomial.map W.subtype) (gaussIdeal_eq_comap W hW)

variable {W}

theorem map_mem_primeCompl (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V))
    (s : (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl) :
    MvPolynomial.map W.subtype (s : MvPolynomial (Fin 1) W) ∈
      (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl :=
  fun h => s.property ((gaussIdeal_eq_comap W hW).ge h)

theorem gaussMap_mk' (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V)) (p : MvPolynomial (Fin 1) W)
    (s : (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl) :
    gaussMap W hW (IsLocalization.mk' _ p s) = IsLocalization.mk' (GaussLoc V 1)
      (MvPolynomial.map W.subtype p) ⟨_, map_mem_primeCompl hW s⟩ :=
  Localization.localRingHom_mk' _ _ _ _ _ _

theorem gaussMap_injective [IsDomain V] (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V)) :
    Function.Injective (gaussMap W hW) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl a
  dsimp only
  rw [gaussMap_mk', IsLocalization.mk'_eq_zero_iff] at ha
  obtain ⟨m, hm⟩ := ha
  have hm0 : (m : MvPolynomial (Fin 1) V) ≠ 0 := fun h => m.property (by rw [h]; exact Ideal.zero_mem _)
  have hp : MvPolynomial.map W.subtype p = 0 := (mul_eq_zero.1 hm).resolve_left hm0
  have : p = 0 := MvPolynomial.map_injective _ W.subtype_injective (by rw [hp, map_zero])
  rw [this, IsLocalization.mk'_zero]

theorem gaussMap_mem_maximalIdeal_iff (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V))
    (a : GaussLoc W 1) : gaussMap W hW a ∈ maximalIdeal (GaussLoc V 1) ↔
      a ∈ maximalIdeal (GaussLoc W 1) := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl a
  dsimp only
  rw [gaussMap_mk', IsLocalization.AtPrime.mk'_mem_maximal_iff (GaussLoc V 1)
      (gaussIdeal (Fin 1) (maximalIdeal V)),
    IsLocalization.AtPrime.mk'_mem_maximal_iff (GaussLoc W 1)
      (gaussIdeal (Fin 1) (maximalIdeal W)), gaussIdeal_eq_comap W hW,
    Ideal.mem_comap]

/-- Coefficientwise lift of a polynomial along `g : V → W`. -/
noncomputable def liftPoly (g : V → W) (p : MvPolynomial (Fin 1) V) : MvPolynomial (Fin 1) W :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (g (p.coeff m))

omit [IsLocalRing V] [IsLocalRing W] in
theorem coeff_map_liftPoly (g : V → W) (p : MvPolynomial (Fin 1) V) (m : Fin 1 →₀ ℕ) :
    (MvPolynomial.map W.subtype (liftPoly g p)).coeff m =
      if m ∈ p.support then (g (p.coeff m) : V) else 0 := by
  classical
  rw [MvPolynomial.coeff_map, liftPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp

omit [IsLocalRing W] in
theorem sub_map_liftPoly_mem (g : V → W) (hg : ∀ v, v - g v ∈ maximalIdeal V)
    (p : MvPolynomial (Fin 1) V) :
    p - MvPolynomial.map W.subtype (liftPoly g p) ∈ gaussIdeal (Fin 1) (maximalIdeal V) := by
  rw [mem_gaussIdeal_iff]
  intro m
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_map_liftPoly]
  split_ifs with hm
  · exact hg _
  · rw [MvPolynomial.notMem_support_iff.1 hm, sub_zero]; exact Ideal.zero_mem _

omit [IsLocalRing V] [IsLocalRing W] in
theorem map_liftPoly_eq (g : V → W) (hg : ∀ v (h : v ∈ W), g v = ⟨v, h⟩)
    (p : MvPolynomial (Fin 1) V) (hp : ∀ m, p.coeff m ∈ W) :
    MvPolynomial.map W.subtype (liftPoly g p) = p := by
  ext m
  rw [coeff_map_liftPoly]
  split_ifs with hm
  · rw [hg _ (hp m)]
  · exact (MvPolynomial.notMem_support_iff.1 hm).symm

/-- **Residual surjectivity of `W(x) → V(x)`** when `W → V` is residually surjective. -/
theorem exists_sub_gaussMap_mem (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V))
    (hres : ∀ v : V, ∃ w : W, v - w ∈ maximalIdeal V) (b : GaussLoc V 1) :
    ∃ a : GaussLoc W 1, b - gaussMap W hW a ∈ maximalIdeal (GaussLoc V 1) := by
  choose g hg using hres
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl b
  dsimp only
  have hs₁ : liftPoly g s ∈ (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl := by
    intro h
    have h' : liftPoly g s ∈ gaussIdeal (Fin 1) (maximalIdeal W) := h
    rw [gaussIdeal_eq_comap W hW, Ideal.mem_comap] at h'
    exact s.property (by
      rw [← sub_add_cancel (s : MvPolynomial (Fin 1) V) (MvPolynomial.map W.subtype _)]
      exact Ideal.add_mem _ (sub_map_liftPoly_mem g hg s) h')
  refine ⟨IsLocalization.mk' _ (liftPoly g p) ⟨_, hs₁⟩, ?_⟩
  rw [gaussMap_mk', ← IsLocalization.mk'_sub,
    IsLocalization.AtPrime.mk'_mem_maximal_iff (GaussLoc V 1)
      (gaussIdeal (Fin 1) (maximalIdeal V))]
  have e : p * MvPolynomial.map W.subtype (liftPoly g s) -
      MvPolynomial.map W.subtype (liftPoly g p) * s =
      (p - MvPolynomial.map W.subtype (liftPoly g p)) * MvPolynomial.map W.subtype (liftPoly g s) -
        MvPolynomial.map W.subtype (liftPoly g p) *
          (s - MvPolynomial.map W.subtype (liftPoly g s)) := by ring
  simp only
  rw [e]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (sub_map_liftPoly_mem g hg p))
    (Ideal.mul_mem_left _ _ (sub_map_liftPoly_mem g hg s))

/-- Elements of `V(x)` whose numerator and denominator have coefficients in `W` come from `W(x)`. -/
theorem exists_gaussMap_eq (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V)) (p : MvPolynomial (Fin 1) V)
    (s : (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl) (hp : ∀ m, p.coeff m ∈ W)
    (hs : ∀ m, (s : MvPolynomial (Fin 1) V).coeff m ∈ W) :
    ∃ a : GaussLoc W 1, gaussMap W hW a = IsLocalization.mk' _ p s := by
  classical
  let g : V → W := fun v => if h : v ∈ W then ⟨v, h⟩ else 0
  have hg : ∀ v (h : v ∈ W), g v = ⟨v, h⟩ := fun v h => by simp [g, h]
  have hs₁ : liftPoly g s ∈ (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl := by
    intro h
    have h' : liftPoly g s ∈ gaussIdeal (Fin 1) (maximalIdeal W) := h
    rw [gaussIdeal_eq_comap W hW, Ideal.mem_comap, map_liftPoly_eq g hg _ hs] at h'
    exact s.property h'
  refine ⟨IsLocalization.mk' _ (liftPoly g p) ⟨_, hs₁⟩, ?_⟩
  rw [gaussMap_mk']
  congr 1
  · exact map_liftPoly_eq g hg p hp
  · exact Subtype.ext (map_liftPoly_eq g hg _ hs)

end GaussMap

section StructureConstants

variable {O₁ O : Type u} [CommRing O₁] [IsDomain O₁] [ValuationRing O₁] [CommRing O] [IsDomain O]
  [ValuationRing O] [Algebra O₁ O]

/-- **Rank reduction core, structure-constant form.**  As `finite_integralClosure_of_descent`, with
the
descended extension built from an `F`-basis of `L` whose structure constants (and the
coordinates of `1`) lie in the image of `F₁ = Frac O₁`. -/
theorem finite_integralClosure_of_structureConstants
    (hinj : Function.Injective (algebraMap O₁ O))
    (hloc : ∀ a : O₁, algebraMap O₁ O a ∈ maximalIdeal O ↔ a ∈ maximalIdeal O₁)
    (hres : ∀ b : O, ∃ a : O₁, b - algebraMap O₁ O a ∈ maximalIdeal O)
    (hN2 : IsN2 O₁) (hm : IsIdempotentElem (maximalIdeal O₁))
    {F : Type u} [Field F] [Algebra O F] [IsFractionRing O F]
    {L : Type u} [Field L] [Algebra O L] [Algebra F L] [IsScalarTower O F L]
    [FiniteDimensional F L] [Algebra O₁ L] [IsScalarTower O₁ O L]
    {F₁ : Type u} [Field F₁] [Algebra O₁ F₁] [IsFractionRing O₁ F₁]
    (j : F₁ →+* F) (hj : ∀ a, j (algebraMap O₁ F₁ a) = algebraMap O F (algebraMap O₁ O a))
    {ι : Type} [Finite ι] (e : Module.Basis ι F L)
    (hconst : ∀ i i' k, e.repr (e i * e i') k ∈ j.range) (hone : ∀ k, e.repr 1 k ∈ j.range) :
    Module.Finite O (integralClosure O L) := by
  classical
  have := Fintype.ofFinite ι
  let : Algebra F₁ F := j.toAlgebra
  let : Algebra F₁ L := ((algebraMap F L).comp j).toAlgebra
  have : IsScalarTower F₁ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O₁ F₁ L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap O₁ L a = algebraMap F L (j (algebraMap O₁ F₁ a))
    rw [hj, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hmem : ∀ x : L, (∀ k, e.repr x k ∈ j.range) → x ∈ Submodule.span F₁ (Set.range e) := by
    intro x hx
    choose c hc using hx
    rw [← e.sum_repr x]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← hc k]
    have : j (c k) • e k = c k • e k := algebraMap_smul F (c k) (e k)
    rw [this]
    exact Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, rfl⟩)
  have h1 : (1 : L) ∈ Submodule.span F₁ (Set.range e) := hmem 1 hone
  have hmul : ∀ x y : L, x ∈ Submodule.span F₁ (Set.range e) →
      y ∈ Submodule.span F₁ (Set.range e) → x * y ∈ Submodule.span F₁ (Set.range e) := by
    intro x y hx hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine (Submodule.span_le.2 fun z hz => ?_) hxy
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, rfl⟩ := Set.mem_mul.1 hz
    exact hmem _ (hconst i i')
  let S₁ : Subalgebra F₁ L := Submodule.toSubalgebra _ h1 hmul
  have hfin : Module.Finite F₁ S₁ :=
    FiniteDimensional.span_of_finite F₁ (Set.finite_range e)
  have hfield : IsField S₁ := isField_of_isIntegral_of_isField' (R := F₁) (Field.toIsField F₁)
  let L₁ : IntermediateField F₁ L := S₁.toIntermediateField' hfield
  have : FiniteDimensional F₁ L₁ := hfin
  have hinjF : Function.Injective fun r : F₁ => r • (1 : F) := by
    intro a b h
    simp only [Algebra.smul_def, mul_one] at h
    exact j.injective h
  have hli : LinearIndependent F₁ e := e.linearIndependent.restrict_scalars hinjF
  have hdim : Module.finrank F₁ L₁ = Module.finrank F L := by
    rw [Module.finrank_eq_card_basis e, ← finrank_span_eq_card hli]
    rfl
  let ψ : L₁ →ₐ[O₁] L := (IntermediateField.val L₁).restrictScalars O₁
  have hspan : Submodule.span F (Set.range ψ) = ⊤ := by
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨e k, Submodule.subset_span ⟨k, rfl⟩⟩, rfl⟩
  exact finite_integralClosure_of_descent hinj hloc hres hN2 hm ψ hdim hspan

end StructureConstants

section Assembly

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

/-- `z ∈ Frac V(x)` is a quotient of two elements of `V(x)` whose numerators and denominators
have all coefficients in `W`. -/
def IsSubConst (W : Subring V) {F : Type u} [Field F] [Algebra (GaussLoc V 1) F] (z : F) :
    Prop :=
  ∃ (p₁ : MvPolynomial (Fin 1) V) (s₁ : (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl)
    (p₂ : MvPolynomial (Fin 1) V) (s₂ : (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl),
    (∀ m, p₁.coeff m ∈ W) ∧ (∀ m, (s₁ : MvPolynomial (Fin 1) V).coeff m ∈ W) ∧
    (∀ m, p₂.coeff m ∈ W) ∧ (∀ m, (s₂ : MvPolynomial (Fin 1) V).coeff m ∈ W) ∧
    z = algebraMap (GaussLoc V 1) F (IsLocalization.mk' _ p₁ s₁) /
      algebraMap (GaussLoc V 1) F (IsLocalization.mk' _ p₂ s₂)

/-- **Rank reduction over a residually surjective valuation subring.** -/
theorem finite_integralClosure_of_subring (W : Subring V) [ValuationRing W]
    (hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V)) (hN2 : IsN2 (GaussLoc W 1))
    (hm : IsIdempotentElem (maximalIdeal (GaussLoc W 1)))
    (hresV : ∀ v : V, ∃ w : W, v - w ∈ maximalIdeal V)
    {F : Type u} [Field F] [Algebra (GaussLoc V 1) F] [IsFractionRing (GaussLoc V 1) F]
    {L : Type u} [Field L] [Algebra (GaussLoc V 1) L] [Algebra F L]
    [IsScalarTower (GaussLoc V 1) F L] [FiniteDimensional F L]
    {ι : Type} [Finite ι] (e : Module.Basis ι F L)
    (hconst : ∀ i i' k, IsSubConst W (e.repr (e i * e i') k))
    (hone : ∀ k, IsSubConst W (e.repr 1 k)) :
    Module.Finite (GaussLoc V 1) (integralClosure (GaussLoc V 1) L) := by
  -- avoid Mathlib's `Algebra (Localization.AtPrime _) (FractionRing _)` instance, which fires on
  -- `GaussLoc W 1` (itself a `Localization.AtPrime`)
  let : Algebra (GaussLoc W 1) (FractionRing (GaussLoc W 1)) := OreLocalization.instAlgebra
  have : IsFractionRing (GaussLoc W 1) (FractionRing (GaussLoc W 1)) :=
    Localization.isLocalization
  let φ := gaussMap W hW
  let : Algebra (GaussLoc W 1) (GaussLoc V 1) := φ.toAlgebra
  let : Algebra (GaussLoc W 1) L := ((algebraMap (GaussLoc V 1) L).comp φ).toAlgebra
  have : IsScalarTower (GaussLoc W 1) (GaussLoc V 1) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hφinj : Function.Injective ((algebraMap (GaussLoc V 1) F).comp φ) :=
    (IsFractionRing.injective (GaussLoc V 1) F).comp (gaussMap_injective hW)
  let j : FractionRing (GaussLoc W 1) →+* F := IsFractionRing.lift hφinj
  have hj : ∀ a, j (algebraMap (GaussLoc W 1) (FractionRing (GaussLoc W 1)) a) =
      algebraMap (GaussLoc V 1) F (algebraMap (GaussLoc W 1) (GaussLoc V 1) a) := fun a =>
    IsFractionRing.lift_algebraMap (K := FractionRing (GaussLoc W 1)) hφinj a
  have hrange : ∀ z : F, IsSubConst W z → z ∈ j.range := by
    rintro z ⟨p₁, s₁, p₂, s₂, hp₁, hs₁, hp₂, hs₂, rfl⟩
    obtain ⟨a₁, ha₁⟩ := exists_gaussMap_eq hW p₁ s₁ hp₁ hs₁
    obtain ⟨a₂, ha₂⟩ := exists_gaussMap_eq hW p₂ s₂ hp₂ hs₂
    refine ⟨algebraMap _ _ a₁ / algebraMap _ _ a₂, ?_⟩
    rw [map_div₀, hj, hj]
    change algebraMap (GaussLoc V 1) F (φ a₁) / algebraMap (GaussLoc V 1) F (φ a₂) = _
    rw [ha₁, ha₂]
  exact finite_integralClosure_of_structureConstants (gaussMap_injective hW)
    (gaussMap_mem_maximalIdeal_iff hW) (exists_sub_gaussMap_mem hW hresV) hN2 hm j hj e
    (fun i i' k => hrange _ (hconst i i' k)) (fun k => hrange _ (hone k))

/-- Every element of `Frac V(x)` is a quotient of two `mk' p s`. -/
theorem exists_rep_gaussLoc {F : Type u} [Field F] [Algebra (GaussLoc V 1) F]
    [IsFractionRing (GaussLoc V 1) F] (z : F) :
    ∃ (p₁ : MvPolynomial (Fin 1) V) (s₁ : (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl)
      (p₂ : MvPolynomial (Fin 1) V) (s₂ : (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl),
      z = algebraMap (GaussLoc V 1) F (IsLocalization.mk' _ p₁ s₁) /
        algebraMap (GaussLoc V 1) F (IsLocalization.mk' _ p₂ s₂) := by
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := GaussLoc V 1) z
  obtain ⟨⟨p₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl x
  obtain ⟨⟨p₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective
    (gaussIdeal (Fin 1) (maximalIdeal V)).primeCompl y
  exact ⟨p₁, s₁, p₂, s₂, rfl⟩

/-- A finite set of coefficients covering finitely many elements of `Frac V(x)`. -/
theorem exists_finset_isSubConst {F : Type u} [Field F] [Algebra (GaussLoc V 1) F]
    [IsFractionRing (GaussLoc V 1) F] (T : Finset F) :
    ∃ C : Finset V, ∀ W : Subring V, (∀ c ∈ C, c ∈ W) → ∀ z ∈ T, IsSubConst W z := by
  classical
  choose p₁ s₁ p₂ s₂ hz using exists_rep_gaussLoc (V := V) (F := F)
  let polys : F → Finset (MvPolynomial (Fin 1) V) := fun z =>
    {p₁ z, (s₁ z : MvPolynomial (Fin 1) V), p₂ z, (s₂ z : MvPolynomial (Fin 1) V)}
  refine ⟨T.biUnion fun z => (polys z).biUnion fun q => q.support.image q.coeff, ?_⟩
  intro W hW z hzT
  have hc : ∀ q ∈ polys z, ∀ m, q.coeff m ∈ W := by
    intro q hq m
    by_cases hm : m ∈ q.support
    · exact hW _ (Finset.mem_biUnion.2 ⟨z, hzT, Finset.mem_biUnion.2 ⟨q, hq,
        Finset.mem_image_of_mem _ hm⟩⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact W.zero_mem
  exact ⟨p₁ z, s₁ z, p₂ z, s₂ z, hc _ (by simp [polys]), hc _ (by simp [polys]),
    hc _ (by simp [polys]), hc _ (by simp [polys]), hz z⟩

end Assembly

section Approximation

/-- The algebraic closure, inside an algebraically closed `K`, of a finitely generated extension
of `E`: algebraically closed, of finite transcendence degree over `E`. -/
theorem exists_algClosed_finTrdeg {E K : Type u} [Field E] [Field K] [Algebra E K]
    [IsAlgClosed K] (C : Finset K) :
    ∃ (M : IntermediateField E K) (K₁ : IntermediateField M K), (∀ x ∈ C, x ∈ K₁) ∧
      (∀ x : E, algebraMap E K x ∈ K₁) ∧ IsAlgClosed K₁ ∧ ∃ n : ℕ, Algebra.trdeg E K₁ ≤ n := by
  let M : IntermediateField E K := IntermediateField.adjoin E (C : Set K)
  let K₁ : IntermediateField M K := algebraicClosure M K
  have : Algebra.EssFiniteType E M :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite C.finite_toSet)
  have : Algebra.IsAlgebraic M K₁ := algebraicClosure.isAlgebraic M K
  have : FinTrdeg M K₁ := inferInstance
  have : FinTrdeg E K₁ := FinTrdeg.trans E M K₁
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 E K₁)
  refine ⟨M, K₁, fun x hx => mem_algebraicClosure_iff.2
    (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin E _ hx⟩ : M)),
    fun x => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (algebraMap E M x)),
    IsAlgClosure.isAlgClosed M, n, hn.le⟩

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] {K : Type u} [Field K]
  [Algebra V K] [IsFractionRing V K]

/-- **Finite rank of the approximating valuation ring.** -/
theorem krullDimLE_subV {E M : Type u} [Field E] [Field M] [Algebra E M] [Algebra M K]
    [Algebra E K] [IsScalarTower E M K] (K₁ : IntermediateField M K) {π : V} (hπ : π ≠ 0)
    (hπK : algebraMap V K π ∈ K₁) (hEK : ∀ x : E, algebraMap E K x ∈ K₁)
    (hE : ∀ c : E, c ≠ 0 → PiForm π (algebraMap E K c)) (n : ℕ)
    (htr : Algebra.trdeg E K₁ ≤ n) : Ring.KrullDimLE (n + 1) (subV V K₁) := by
  have hπ0 : algebraMap V K π ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective V K)]; exact hπ
  refine krullDimLE_of_trdeg_le (K₁ := K₁) (F' := E) ⟨π, hπK⟩
    (fun h => hπ (congrArg Subtype.val h)) (fun c hc => ?_) n htr
  have hc' : algebraMap E K c ≠ 0 := by
    rwa [map_ne_zero_iff _ (algebraMap E K).injective]
  obtain ⟨k, u, hu, hcu⟩ := hE c hc
  have huW : u ∈ subV V K₁ := by
    rw [mem_subV]
    have : algebraMap V K u = algebraMap E K c * (algebraMap V K π ^ k)⁻¹ := by
      rw [hcu]; field_simp
    rw [this]
    exact K₁.mul_mem (hEK c) (K₁.inv_mem (zpow_mem hπK k))
  refine ⟨k, ⟨u, huW⟩, (isUnit_subV_iff _).2 hu, Subtype.ext ?_⟩
  change algebraMap E K c = _
  rw [hcu]
  change _ = K₁.val (_ * _)
  rw [map_mul, map_zpow₀]
  rfl

end Approximation

/-!
## Rank reduction for the valuation leaf

Two reductions: finite rank → rank one, via composite valuations, and arbitrary rank → finite
rank, via approximation by algebraic closures of finitely generated subfields.

The statement being reduced is `isN2_gaussLoc_one`: for a valuation ring `V` with algebraically
closed
fraction field, `V(x)` is N-2.  Both reductions are commutative algebra on valuation rings and use
only the criteria of `Slop/Valuation/IntegralClosure.lean` (no henselization):

* `isN2_gaussLoc_one_of_krullDimLE`: for `𝔭` the height-one prime of `V` (dim `V = d+1`),
  `V = V_𝔭 ∘ V/𝔭`; the integral closure `S_𝔭` of `V_𝔭(x)` in `L` is finite free with reduced
  fibre `∏ Lⱼ`, the integral closures `Tⱼ` of `(V/𝔭)(x)` in `Lⱼ` are finite free with reduced
  fibre, and the preimage of `∏ Tⱼ` in `S_𝔭` is finite free over `V(x)` with reduced fibre, hence
  (`integralClosure_le_of_isReduced`) is the integral closure.
* `isN2_gaussLoc_one_of_finite_rank`: choose (Zorn) a subfield `F₀ ⊆ K` whose nonzero
  elements are `π^k · unit` (`π = p` in mixed characteristic, else `1`) and whose residues exhaust
  `k` (`exists_residue_subfield`).  For a finite `L/K(x)` with basis `e`, the structure constants
  of `e` involve finitely many coefficients `C ⊆ V`; let `K₁` be the algebraic closure of
  `F₀(C)` in `K` and `V₁ = V ∩ K₁`.  Then `dim V₁ ≤ trdeg(K₁/F₀) + 1 < ∞` (Kuhlmann 2010,
  Lemma 2.5, elementary half of Abhyankar: `krullDimLE_of_trdeg_le`), `V₁ → V` is residually
  bijective, `L` descends to `L₁/K₁(x)`, and `V(x) ⊗ S₁` is the integral closure by the
  reduced-fibre criterion (`finite_integralClosure_of_descent`).  No tensor-product
  reducedness over a perfect field is needed.
-/

/-- The maximal ideal of `V(x₁,…,xₙ)` is `𝔪V(x₁,…,xₙ)`. -/
theorem maximalIdeal_gaussLoc (V : Type u) [CommRing V] [IsLocalRing V] (n : ℕ) :
    maximalIdeal (GaussLoc V n) = (maximalIdeal V).map (algebraMap V (GaussLoc V n)) := by
  rw [← map_gaussIdeal_eq_map V (maximalIdeal V) n]
  exact Localization.AtPrime.map_eq_maximalIdeal.symm

/-- **Finite rank → rank one.** If `V(x)` is N-2 for all valuation rings of Krull dimension
`≤ 1` with algebraically closed fraction field, it holds for those of finite Krull dimension. -/
theorem isN2_gaussLoc_one_of_krullDimLE
    (h1 : ∀ (W : Type u) [CommRing W] [IsDomain W] [ValuationRing W]
      [IsAlgClosed (FractionRing W)] [Ring.KrullDimLE 1 W], IsN2 (GaussLoc W 1))
    (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)]
    (d : ℕ) [Ring.KrullDimLE d V] : IsN2 (GaussLoc V 1) := by
  induction d generalizing V with
  | zero =>
    have : Ring.KrullDimLE 1 V :=
      Ring.krullDimLE_iff.2 ((Ring.krullDimLE_iff.1 ‹_›).trans (by norm_num))
    exact h1 V
  | succ d ih =>
    by_cases hV : Ring.KrullDimLE 1 V
    · exact h1 V
    -- a prime `𝔭` with `0 < 𝔭 < 𝔪`
    obtain ⟨𝔭, h𝔭, hbot, hmax⟩ : ∃ 𝔭 : Ideal V, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭 ≠ maximalIdeal V := by
      rw [Ring.krullDimLE_iff, not_le] at hV
      unfold ringKrullDim Order.krullDim at hV
      obtain ⟨p, hp⟩ := lt_iSup_iff.1 hV
      have hlen : 1 < p.length := by exact_mod_cast hp
      have h01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.strictMono (by simp [Fin.lt_def])
      have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.strictMono (by simp [Fin.lt_def])
      refine ⟨(p ⟨1, by omega⟩).asIdeal, inferInstance, fun h => ?_, fun h => ?_⟩
      · have : (p ⟨0, by omega⟩).asIdeal < (p ⟨1, by omega⟩).asIdeal := h01
        rw [h] at this
        exact not_lt_bot this
      · have : (p ⟨1, by omega⟩).asIdeal < (p ⟨2, by omega⟩).asIdeal := h12
        rw [h] at this
        exact (le_maximalIdeal (Ideal.IsPrime.ne_top (p ⟨2, by omega⟩).isPrime)).not_gt this
    -- `V_𝔭` and `V/𝔭` satisfy the induction hypothesis
    let W₁ := Localization.AtPrime 𝔭
    have : Ring.KrullDimLE d W₁ := krullDimLE_localization_of_ne_maximalIdeal 𝔭 hmax d
    have : IsAlgClosed (FractionRing W₁) :=
      isAlgClosed_fractionRing_localization 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
    have hW₁ := ih W₁
    let W₂ := V ⧸ 𝔭
    have : ValuationRing W₂ := Function.Surjective.valuationRing _ Ideal.Quotient.mk_surjective
    have : Ring.KrullDimLE d W₂ := krullDimLE_quotient_of_ne_bot 𝔭 hbot d
    have : IsAlgClosed 𝔭.ResidueField := isAlgClosed_residueField (V := W₁)
    have : IsAlgClosed (FractionRing W₂) := IsAlgClosed.of_ringEquiv 𝔭.ResidueField _
      (IsLocalization.algEquiv (nonZeroDivisors W₂) 𝔭.ResidueField (FractionRing W₂)).toRingEquiv
    have hW₂ := ih W₂
    -- the composite `V(x) = V_𝔭(x) ∘ (V/𝔭)(x)`
    obtain ⟨e₁⟩ := nonempty_ringEquiv_localization_map_gaussLoc V 𝔭 1
    obtain ⟨e₂⟩ := nonempty_ringEquiv_quotient_map_gaussLoc V 𝔭 1
    refine isN2_of_isN2_localization_of_isN2_quotient (𝔭.map (algebraMap V (GaussLoc V 1)))
      (hW₁.of_ringEquiv e₁.symm) (hW₂.of_ringEquiv e₂.symm) ?_ ?_
    · unfold IsIdempotentElem
      rw [← Ideal.map_mul, (isIdempotentElem_of_isAlgClosed 𝔭).eq]
    · unfold IsIdempotentElem
      rw [maximalIdeal_gaussLoc, ← Ideal.map_mul,
        (isIdempotentElem_of_isAlgClosed (maximalIdeal V)).eq]

/-- **Arbitrary rank → finite rank.** If `V(x)` is N-2 for all valuation rings of finite Krull
dimension with algebraically closed fraction field, it holds for all of them. -/
theorem isN2_gaussLoc_one_of_finite_rank
    (hfin : ∀ (W : Type u) [CommRing W] [IsDomain W] [ValuationRing W]
      [IsAlgClosed (FractionRing W)] (d : ℕ) [Ring.KrullDimLE d W], IsN2 (GaussLoc W 1))
    (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [IsAlgClosed (FractionRing V)] :
    IsN2 (GaussLoc V 1) := by
  classical
  obtain ⟨F₀, hπF, hF, hlift⟩ := exists_residue_subfield (V := V) (K := FractionRing V)
  intro F _ _ _ L _ _ _ _ hLfin
  obtain ⟨e⟩ : Nonempty (Module.Basis (Fin (Module.finrank F L)) F L) :=
    ⟨Module.finBasis F L⟩
  let T : Finset F := (Finset.univ.image fun x : _ × _ × _ => e.repr (e x.1 * e x.2.1) x.2.2) ∪
    Finset.univ.image fun k => e.repr 1 k
  obtain ⟨C, hC⟩ := exists_finset_isSubConst (V := V) T
  obtain ⟨M, K₁, hCK₁, hF₀K₁, hK₁, n, hn⟩ :=
    exists_algClosed_finTrdeg (E := F₀) (C.image (algebraMap V (FractionRing V)))
  let W := subV V K₁
  have hW : ∀ w : W, IsUnit w ↔ IsUnit (w : V) := isUnit_subV_iff
  have : IsAlgClosed (FractionRing W) := IsAlgClosed.of_ringEquiv K₁ _
    (IsLocalization.algEquiv (nonZeroDivisors W) K₁ (FractionRing W)).toRingEquiv
  have hdim : Ring.KrullDimLE (n + 1) W := krullDimLE_subV K₁ piElt_ne_zero
    (hF₀K₁ ⟨_, hπF⟩) hF₀K₁ (fun c hc => hF c c.property fun h => hc (Subtype.ext h)) n hn
  have hm : IsIdempotentElem (maximalIdeal (GaussLoc W 1)) := by
    unfold IsIdempotentElem
    rw [maximalIdeal_gaussLoc, ← Ideal.map_mul,
      (isIdempotentElem_of_isAlgClosed (V := W) (maximalIdeal W)).eq]
  have hsub : ∀ z ∈ T, IsSubConst W z := hC W fun c hc =>
    hCK₁ _ (Finset.mem_image_of_mem _ hc)
  have hN2 : IsN2 (GaussLoc W 1) := hfin W (n + 1)
  have hres : ∀ v : V, ∃ w : W, v - w ∈ maximalIdeal V := fun v => by
    obtain ⟨a, ha, hva⟩ := hlift v
    exact ⟨⟨a, hF₀K₁ ⟨_, ha⟩⟩, hva⟩
  have hconst : ∀ i i' k, IsSubConst W (e.repr (e i * e i') k) := fun i i' k =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, i', k))))
  have hone : ∀ k, IsSubConst W (e.repr 1 k) := fun k =>
    hsub _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  exact finite_integralClosure_of_subring (F := F) (L := L) W hW hN2 hm hres e hconst hone

end DartLean
