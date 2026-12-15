module

public import DartLean.Slop.BaerStar.Cardinality
public import DartLean.Slop.BaerStar.HatRank
public import DartLean.Slop.Rings.R_162.RankCompletion
public import DartLean.Slop.Regular.CentralRankPacking
public import DartLean.Slop.Socle.MaxRingCyclicBlocks
public import DartLean.Slop.LinearAlgebra.EventuallyIndependentRows
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Analysis.SpecificLimits.Basic
public import DartLean.Slop.Regular.RankSeparatedColumns

/-! # R_162 fails the Max condition on both sides

Projection cuts and partial inverses supply matrix blocks in the rank completion.
Dyadic blocks give exact extraction below the cardinal cutoff. At larger
cardinalities, rank-separated columns give extraction modulo the ideal of
rapidly decreasing row errors. The involution transfers the result between sides.
-/

/-! ## Projection cuts and corner packing -/

@[expose] public section

namespace DartLean

open BaerStar
open scoped BigOperators

namespace R_162.Param

variable (prm : R_162.Param)

/-- A subprojection of any prescribed dimension between zero and the dimension of a projection. -/
theorem exists_projection_cut {e : prm.S} (he : IsStarProjection e) {t : ℝ}
    (ht : 0 ≤ t) (hte : t ≤ prm.dim.D e) :
    ∃ f : prm.S, IsStarProjection f ∧ f ≤ₚ e ∧ prm.dim.D f = t := by
  classical
  let A := prm.dimensionAxioms
  let d := prm.dim
  have step (n : ℕ) (p : prm.S) (hp : IsStarProjection p) (hpe : p ≤ₚ e)
      (hpt : d.D p ≤ t) (hgap : t - d.D p ≤ (1 : ℝ) / 2^n) :
      ∃ q : prm.S, IsStarProjection q ∧ p ≤ₚ q ∧ q ≤ₚ e ∧ d.D q ≤ t ∧
        t - d.D q ≤ (1 : ℝ) / 2^(n + 1) := by
    by_cases h : t - d.D p ≤ (1 : ℝ) / 2^(n + 1)
    · exact ⟨p, hp, ple_refl hp, hpe, hpt, h⟩
    let r := (A.scale (n + 1)).s 1
    have hr : IsStarProjection r := (A.scale _).proj _
    have hrd : d.D r = 1 / 2^(n + 1) := A.D_scale_one _
    have hsub := isStarProjection_sub hp he hpe
    obtain ⟨s, hs, hse, hrs⟩ := (d.sle_iff r (e - p) hr hsub).mpr (by
      rw [hrd, d.sub hp he hpe]
      linarith)
    have horth : p * s = 0 := hse.mul_eq_zero' (mul_sub_self_eq_zero hp he hpe)
    have hsp : s ≤ₚ e := hse.trans (sub_ple he hpe)
    have hps : p ≤ₚ p + s := by
      unfold PLE
      rw [add_mul, proj_mul_self hp, (mul_eq_zero_comm hp hs).mp horth, add_zero]
    refine ⟨p + s, hp.add hs horth, hps, add_ple hpe hsp, ?_, ?_⟩ <;>
      rw [d.add _ _ hp hs horth, ← d.sequiv _ _ hr hrs, hrd]
    · linarith
    · rw [pow_succ, ← div_div]
      linarith
  let C (n : ℕ) := {p : prm.S // IsStarProjection p ∧ p ≤ₚ e ∧ d.D p ≤ t ∧
    t - d.D p ≤ (1 : ℝ) / 2^n}
  let next (n : ℕ) (p : C n) :=
    step n p p.property.1 p.property.2.1 p.property.2.2.1 p.property.2.2.2
  let F : (n : ℕ) → C n := Nat.rec
    ⟨0, IsStarProjection.zero _, zero_ple _, by rw [d.map_zero]; exact ht, by
      simpa [d.map_zero] using hte.trans (d.le_one e he)⟩
    (fun n p => ⟨(next n p).choose, (next n p).choose_spec.1,
      (next n p).choose_spec.2.2⟩)
  let p (n : ℕ) := (F n).val
  have hp (n : ℕ) : IsStarProjection (p n) := (F n).property.1
  have hpstep (n : ℕ) : p n ≤ₚ p (n + 1) := (next n (F n)).choose_spec.2.1
  let g (n : ℕ) := p (n + 1) - p n
  have hg (n : ℕ) : IsStarProjection (g n) := isStarProjection_sub (hp n) (hp _) (hpstep n)
  obtain ⟨f, hf⟩ := A.baer.exists_isPSup (Set.range g) (by rintro _ ⟨n, rfl⟩; exact hg n)
  refine ⟨f, hf.1, hf.2.2 e he ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (sub_ple (hp _) (hpstep n)).trans (F (n + 1)).property.2.1
  have hsum := (d.hasSum g f hg (fun _ _ h => chain_orth hp hpstep h) hf).tendsto_sum_nat
  have htel (n : ℕ) : ∑ i ∈ Finset.range n, d.D (g i) = d.D (p n) := by
    induction n with
    | zero => exact d.map_zero.symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, d.sub (hp n) (hp _) (hpstep n)]
      ring
  simp only [htel] at hsum
  have hl : Filter.Tendsto (fun n : ℕ => t - (1 : ℝ) / 2^n)
      Filter.atTop (nhds t) := by
    simpa [one_div] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 < 1 by norm_num))
  exact tendsto_nhds_unique hsum (tendsto_of_tendsto_of_tendsto_of_le_of_le
    hl tendsto_const_nhds (fun n => by linarith [(F n).property.2.2.2])
    (fun n => (F n).property.2.2.1))


/-- A monotone sequence of ranks, bounded by the rank of a projection, is realized by a chain
of its subprojections. -/
theorem exists_projection_chain {e : prm.S} (he : IsStarProjection e)
    (r : ℕ → ℝ) (hr₀ : r 0 = 0) (hr : Monotone r) (hre : ∀ n, r n ≤ prm.dim.D e) :
    ∃ p : ℕ → prm.S, p 0 = 0 ∧ (∀ n, IsStarProjection (p n)) ∧ (∀ n, p n ≤ₚ p (n + 1)) ∧
      (∀ n, p n ≤ₚ e) ∧ (∀ n, prm.dim.D (p n) = r n) := by
  classical
  let d := prm.dim
  let C (n : ℕ) := {p : prm.S // IsStarProjection p ∧ p ≤ₚ e ∧ d.D p = r n}
  have step (n : ℕ) (p : C n) : ∃ q : C (n + 1), (p : prm.S) ≤ₚ (q : prm.S) := by
    obtain ⟨hp, hpe, hpr⟩ := p.property
    obtain ⟨a, ha, hap, har⟩ := prm.exists_projection_cut (isStarProjection_sub hp he hpe)
      (sub_nonneg.mpr (hr (Nat.le_succ n)) : 0 ≤ r (n + 1) - r n)
      (by rw [d.sub hp he hpe, hpr]; exact sub_le_sub_right (hre (n + 1)) _)
    have hpa : (p : prm.S) * a = 0 := hap.mul_eq_zero' (mul_sub_self_eq_zero hp he hpe)
    refine ⟨⟨p + a, hp.add ha hpa, add_ple hpe (hap.trans (sub_ple he hpe)), ?_⟩, ?_⟩
    · rw [d.add _ _ hp ha hpa, hpr, har]
      ring
    · unfold PLE
      rw [add_mul, proj_mul_self hp, (mul_eq_zero_comm hp ha).mp hpa, add_zero]
  let F : ∀ n, C n := Nat.rec
    ⟨0, IsStarProjection.zero _, zero_ple _, d.map_zero.trans hr₀.symm⟩
    (fun n p => (step n p).choose)
  exact ⟨fun n => (F n).val, rfl, fun n => (F n).property.1, fun n => (step n (F n)).choose_spec,
    fun n => (F n).property.2.1, fun n => (F n).property.2.2⟩

local notation "H" => prm.baerDimData

/-- An idempotent and a source projection generating the same principal right ideal. -/
theorem exists_projection_same_rightIdeal {e : (H).Hat} (he : IsIdempotentElem e) :
    ∃ p : prm.S, IsStarProjection p ∧ e * (H).toHat p = (H).toHat p ∧ (H).toHat p * e = e ∧
      (H).hatRank e = prm.dim.D p := by
  obtain ⟨b, _, u, _, hu⟩ := (H).exists_fraction e
  obtain ⟨z, hz⟩ := (H).exists_toHat_lp_eq_mul b
  let p := (H).lp b
  have hp := ((H).isLP_lp b).1
  have hm : (H).toHat p * (H).toHat b = (H).toHat b := by
    rw [← map_mul, ((H).isLP_lp b).mul_eq]
  have hep : e * (H).toHat p = (H).toHat p := by
    rw [hz, ← hu, ← mul_assoc, ← mul_assoc, he.eq]
  have hpe : (H).toHat p * e = e := by
    have hu' : (H).toHat b * ↑u⁻¹ = e := by rw [← hu, mul_assoc, u.mul_inv, mul_one]
    rw [← hu', ← mul_assoc, hm]
  refine ⟨p, hp, hep, hpe, ?_⟩
  change (H).hatRank e = (H).dim.D ((H).lp b)
  rw [← (H).rank_proj hp, ← (H).hatRank_toHat]
  change (H).hatRank e = (H).hatRank ((H).toHat p)
  exact le_antisymm (hpe ▸ (H).hatRank_mul_le_left ((H).toHat p) e)
    (hep ▸ (H).hatRank_mul_le_left e ((H).toHat p))

/-- Rank comparison gives partial inverses supported in the corresponding idempotents. -/
theorem exists_partialInverse_of_rank_le {e f : (H).Hat} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hle : (H).hatRank e ≤ (H).hatRank f) :
    ∃ a b : (H).Hat, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e := by
  obtain ⟨p, hp, hep, hpe, hpr⟩ := prm.exists_projection_same_rightIdeal he
  obtain ⟨q, hq, hfq, _, hqr⟩ := prm.exists_projection_same_rightIdeal hf
  obtain ⟨g, hg, hgq, w, hw₁, hw₂⟩ := (prm.dim.sle_iff p q hp hq).mpr (hpr ▸ hqr ▸ hle)
  have hew : p * w = w * g := by rw [← hw₁, ← hw₂, mul_assoc]
  let a := (H).toHat (w * g)
  let b := (H).toHat (g * star w)
  have hqb : (H).toHat q * b = b := by rw [← map_mul, ← mul_assoc, hgq]
  have hab : a * b = (H).toHat p := by
    rw [← map_mul, show w * g * (g * star w) = w * (g * g) * star w by noncomm_ring,
      proj_mul_self hg, ← hew, mul_assoc, hw₁, proj_mul_self hp]
  refine ⟨e * a * f, f * b * e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, he.eq]
  · rw [mul_assoc, hf.eq]
  · rw [← mul_assoc, ← mul_assoc, hf.eq]
  · rw [mul_assoc, he.eq]
  · have hfb : f * b = b := by
      conv_lhs => rw [← hqb, ← mul_assoc, hfq, hqb]
    calc
      e * a * f * (f * b * e) = e * (a * (f * b)) * e := by
        rw [show e * a * f * (f * b * e) = e * (a * ((f * f) * b)) * e by noncomm_ring, hf.eq]
      _ = e := by rw [hfb, hab, hep, hpe]

/-- Every idempotent in the completion admits an algebraic cut of any smaller nonnegative rank. -/
theorem exists_idempotent_cut {e : (H).Hat} (he : IsIdempotentElem e) {t : ℝ} (ht : 0 ≤ t)
    (hle : t ≤ (H).hatRank e) :
    ∃ f : (H).Hat, IsIdempotentElem f ∧ e * f = f ∧ f * e = f ∧ (H).hatRank f = t := by
  obtain ⟨g, hg, _, hgr⟩ := prm.exists_projection_cut (IsStarProjection.one prm.S) ht
    (by
      rw [prm.dim.map_one, ← (H).hatRank_one]
      simpa only [one_mul] using hle.trans (by simpa only [one_mul] using (H).hatRank_mul_le_left 1 e))
  have hg' : IsIdempotentElem ((H).toHat g) := hg.isIdempotentElem.map (H).toHat
  have hgr' : (H).hatRank ((H).toHat g) = t := by
    rw [(H).hatRank_toHat, (H).rank_proj hg]
    exact hgr
  obtain ⟨a, b, hga, hae, heb, hbg, hab⟩ :=
    prm.exists_partialInverse_of_rank_le hg' he (hgr'.symm ▸ hle)
  refine ⟨b * a, ?_, by rw [← mul_assoc, heb], by rw [mul_assoc, hae], ?_⟩
  · change b * a * (b * a) = b * a
    rw [show b * a * (b * a) = b * (a * b) * a by noncomm_ring, hab, hbg]
  · rw [← hgr']
    exact le_antisymm (((H).hatRank_mul_le_left b a).trans (hbg ▸ (H).hatRank_mul_le_right b ((H).toHat g)))
      (by
        calc
          (H).hatRank ((H).toHat g) = (H).hatRank (a * (b * a) * b) := by
            rw [show a * (b * a) * b = (a * b) * (a * b) by noncomm_ring, hab, hg'.eq]
          _ ≤ (H).hatRank (b * a) := ((H).hatRank_mul_le_left _ _).trans ((H).hatRank_mul_le_right _ _))

/-- Matrix-unit legs for disjoint rank-sized copies of an idempotent inside a source
projection in the completion. -/
theorem exists_block_legs {e : prm.S} (he : IsStarProjection e)
    {h : (H).Hat} (hh : IsIdempotentElem h) (m : ℕ)
    (hle : (m : ℝ) * (H).hatRank h ≤ prm.dim.D e) :
    ∃ a b : Fin m → (H).Hat, (∀ i, (H).toHat e * a i = a i ∧ a i * h = a i ∧
      h * b i = b i ∧ b i * (H).toHat e = b i) ∧
      ∀ i j, b i * a j = if i = j then h else 0 := by
  classical
  let r (n : ℕ) := ((min n m : ℕ) : ℝ) * (H).hatRank h
  have hr₀ : r 0 = 0 := by simp [r]
  have hr : Monotone r := fun n k hnk => mul_le_mul_of_nonneg_right
    (by exact_mod_cast min_le_min_right m hnk) ((H).hatRank_nonneg h)
  have hre (n : ℕ) : r n ≤ prm.dim.D e := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast min_le_right n m) ((H).hatRank_nonneg h)).trans hle
  obtain ⟨p, _, hp, hmono, hpe, hpr⟩ := prm.exists_projection_chain he r hr₀ hr hre
  let q (i : Fin m) := p (i.val + 1) - p i.val
  have hq (i : Fin m) : IsStarProjection (q i) := isStarProjection_sub (hp _) (hp _) (hmono _)
  have hqe (i : Fin m) : q i ≤ₚ e := (sub_ple (hp _) (hmono _)).trans (hpe _)
  have hqr (i : Fin m) : (H).hatRank ((H).toHat (q i)) = (H).hatRank h := by
    rw [(H).hatRank_toHat, (H).rank_proj (hq i)]
    change prm.dim.D (p (i.val + 1) - p i.val) = _
    rw [prm.dim.sub (hp _) (hp _) (hmono _), hpr, hpr]
    simp only [r, min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt), Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left]
  have hex (i : Fin m) := prm.exists_partialInverse_of_rank_le hh
    ((hq i).isIdempotentElem.map (H).toHat) (hqr i).ge
  choose b a hb hbq hqa ha hba using hex
  refine ⟨a, b, fun i => ⟨?_, ha i, hb i, ?_⟩, fun i j => ?_⟩
  · rw [← hqa i, ← mul_assoc, ← map_mul, hqe i, hqa i]
  · rw [← hbq i, mul_assoc, ← map_mul, (hqe i).mul_left (hq i) he, hbq i]
  · split_ifs with hij
    · subst j
      exact hba i
    · have hqij : q i * q j = 0 := chain_orth hp hmono (fun h => hij (Fin.ext h))
      calc
        b i * a j = b i * ((H).toHat (q i) * (H).toHat (q j)) * a j := by
          rw [show b i * ((H).toHat (q i) * (H).toHat (q j)) * a j =
            (b i * (H).toHat (q i)) * ((H).toHat (q j) * a j) by noncomm_ring, hbq i, hqa j]
        _ = 0 := by rw [← map_mul, hqij, map_zero, mul_zero, zero_mul]

/-- Maps from the whole corner into an idempotent cut, with partial inverses that jointly
recover the identity. The image of each individual map is allowed to overlap the others. -/
theorem exists_corner_bundle {h : (H).Hat} (hh : IsIdempotentElem h)
    (hN : 0 < (H).hatRankFunction h) {e : hh.Corner} (he : IsIdempotentElem e)
    {s : ℕ} (hs : 0 < s) (hsize : 1 / (s : ℝ) ≤ ((H).hatRankFunction.corner hh hN) e) :
    ∃ w d : Fin s → hh.Corner, (∀ i, e * w i = w i) ∧ ∑ i, d i * w i = 1 := by
  classical
  let N := (H).hatRankFunction
  have he' : IsIdempotentElem e.val := congrArg Subtype.val he.eq
  obtain ⟨q, hq, hhq, hqh, hqr⟩ := prm.exists_projection_same_rightIdeal hh
  have hhq' (i : (H).Hat) (hi : (H).toHat q * i = i) : h * i = i := by
    rw [← hi, ← mul_assoc, hhq]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsize' : N h / s ≤ N e.val := by
    rw [PseudoRankFunction.corner_apply] at hsize
    rw [div_le_iff₀ hsR]
    rw [le_div_iff₀ hN, one_div_mul_eq_div, div_le_iff₀ hsR] at hsize
    exact hsize
  obtain ⟨g, hg, -, -, hgr⟩ :=
    prm.exists_idempotent_cut he' (div_nonneg hN.le hsR.le) hsize'
  have hscale : (s : ℝ) * N g = N h := by
    change (s : ℝ) * (H).hatRank g = (H).hatRank h
    rw [hgr, mul_comm, div_mul_cancel₀ _ hsR.ne']
    rfl
  have hbudget : (s : ℝ) * (H).hatRank g = prm.dim.D q := hscale.trans hqr
  obtain ⟨a, b, hab, hba⟩ := prm.exists_block_legs hq hg s hbudget.le
  let f (i : Fin s) := a i * b i
  have hfg (i : Fin s) : a i * g = a i := (hab i).2.1
  have hgf (i : Fin s) : g * b i = b i := (hab i).2.2.1
  have hfi (i : Fin s) : IsIdempotentElem (f i) := by
    change a i * b i * (a i * b i) = a i * b i
    rw [show a i * b i * (a i * b i) = a i * (b i * a i) * b i by noncomm_ring,
      hba, ite_eq_left rfl, hfg]
  have hfo (i j : Fin s) (hij : i ≠ j) : f i * f j = 0 := by
    dsimp [f]
    rw [show a i * b i * (a j * b j) = a i * (b i * a j) * b j by noncomm_ring,
      hba, ite_eq_right hij, mul_zero, zero_mul]
  have hfr (i : Fin s) : N (f i) = N g := by
    have hw : b i * f i * a i = g := by
      dsimp [f]
      rw [show b i * (a i * b i) * a i = (b i * a i) * (b i * a i) by noncomm_ring,
        hba, ite_eq_left rfl, hg.eq]
    exact le_antisymm ((N.mul_le_left _ _).trans (hfg i ▸ N.mul_le_right (a i) g))
      (hw ▸ (N.mul_le_left (b i * f i) (a i)).trans (N.mul_le_right (b i) (f i)))
  obtain ⟨hid, hsum⟩ := N.rank_sum_orthogonal Finset.univ f
    (fun i _ => hfi i) (fun i _ j _ => hfo i j)
  have hr₁ : N (∑ i, f i) = N h := by
    rw [hsum]
    simp only [hfr, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hscale]
  have hqr' : N ((H).toHat q) = N h := by
    change (H).hatRank ((H).toHat q) = (H).hatRank h
    rw [(H).hatRank_toHat, (H).rank_proj hq, hqr]
    rfl
  have hsum' : ∑ i, f i = (H).toHat q := by
    have hl : (H).toHat q * (∑ i, f i) = ∑ i, f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [f]; rw [← mul_assoc, (hab i).1]
    have hr : (∑ i, f i) * (H).toHat q = ∑ i, f i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by dsimp [f]; rw [mul_assoc, (hab i).2.2.2]
    have hz : N ((H).toHat q - ∑ i, f i) = 0 := by
      rw [N.sub_of_le hid (hq.isIdempotentElem.map (H).toHat) hr hl, hqr', hr₁, sub_self]
    exact (sub_eq_zero.mp ((H).isRankFunction_hatRankFunction _ hz)).symm
  obtain ⟨u, v, _, hue, hev, _, huv⟩ :=
    prm.exists_partialInverse_of_rank_le hg he' (by rw [hgr]; exact hsize')
  have hhv : h * v = v := by
    rw [← hev, ← mul_assoc, Corner.mul_val]
  have huh : u * h = u := by
    rw [← hue, mul_assoc, Corner.val_mul]
  let w (i : Fin s) : hh.Corner :=
    ⟨v * b i * h, (Subsemigroup.mem_corner_iff hh).mpr
      ⟨by rw [← mul_assoc, ← mul_assoc, hhv], by rw [mul_assoc, hh.eq]⟩⟩
  let d (i : Fin s) : hh.Corner :=
    ⟨a i * u, (Subsemigroup.mem_corner_iff hh).mpr
      ⟨by rw [← mul_assoc, hhq' _ (hab i).1], by rw [mul_assoc, huh]⟩⟩
  refine ⟨w, d, fun i => Subtype.ext ?_, Subtype.ext ?_⟩
  · change e.val * (v * b i * h) = v * b i * h
    rw [← mul_assoc, ← mul_assoc, hev]
  · have hsumval (F : Fin s → hh.Corner) :
        (∑ i, F i).val = ∑ i, (F i).val := by
      exact map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : hh.Corner →+ (H).Hat) F _
    rw [hsumval]
    change (∑ i, (a i * u) * (v * b i * h)) = h
    calc
      _ = ∑ i, f i * h := Finset.sum_congr rfl fun i _ => by
        dsimp [f]
        rw [show a i * u * (v * b i * h) = a i * (u * v) * b i * h by noncomm_ring,
          huv, hfg]
      _ = h := by rw [← Finset.sum_mul, hsum', hqh]

/-- The central complex scalars define an algebra structure on each completion corner. -/
@[instance_reducible]
noncomputable def cornerAlgebra {h : (H).Hat} (hh : IsIdempotentElem h) :
    Algebra ℂ hh.Corner := by
  let σ : ℂ →+* (H).Hat := (H).toHat.comp (algebraMap ℂ prm.S)
  have hc (t : ℂ) (x : (H).Hat) : Commute (σ t) x := (H).commute_toHat_algebraMap t x
  let f : ℂ →+* hh.Corner :=
    { toFun := fun t => ⟨h * σ t, (Subsemigroup.mem_corner_iff hh).mpr ⟨
          by rw [← mul_assoc, hh.eq], by rw [mul_assoc, (hc t h).eq, ← mul_assoc, hh.eq]⟩⟩
      map_zero' := Subtype.ext (by change h * σ 0 = 0; rw [map_zero, mul_zero])
      map_one' := Subtype.ext (by change h * σ 1 = h; rw [map_one, mul_one])
      map_add' := fun a b => Subtype.ext (by
        change h * σ (a + b) = h * σ a + h * σ b
        rw [map_add, mul_add])
      map_mul' := fun a b => Subtype.ext (by
        change h * σ (a * b) = h * σ a * (h * σ b)
        rw [map_mul, show h * σ a * (h * σ b) = h * (σ a * h) * σ b by noncomm_ring,
          (hc a h).eq, ← mul_assoc h h, hh.eq, mul_assoc]) }
  exact f.toAlgebra' (fun c x => Subtype.ext (by
    change h * σ c * x.val = x.val * (h * σ c)
    rw [mul_assoc, (hc c x.val).eq, ← mul_assoc, Corner.mul_val, ← mul_assoc, Corner.val_mul]))

open Cardinal in
/-- A rank packing in the completion transfers to any nonzero corner with at most
a factor of sixteen loss in normalized separation. -/
theorem exists_packing_in_corner {h : (H).Hat} (hh : IsIdempotentElem h)
    (hN : 0 < (H).hatRankFunction h) (E : Set (H).Hat) {r : ℝ} (hr : 0 < r)
    (hE : E.Pairwise (fun x y => r ≤ (H).hatRankFunction (x - y))) (hcard : ℵ₀ ≤ #E) :
    ∃ Q : Set hh.Corner,
      Q.Pairwise (fun x y => r / 16 ≤ ((H).hatRankFunction.corner hh hN) (x - y)) ∧ #Q = #E := by
  classical
  let N := (H).hatRankFunction
  let u := N h
  let m := ⌈1 / u⌉₊
  have hu : 0 < u := hN
  have hm₀ : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hm₁ : 1 / (m : ℝ) ≤ u := by
    refine (div_le_iff₀ hmr).mpr ?_
    have := (div_le_iff₀ hu).mp (Nat.le_ceil (1 / u))
    rwa [mul_comm] at this
  have hm₂ : (m : ℝ) * u ≤ 2 := by
    have hu₁ : u ≤ 1 := N.le_one h
    have hlt : (m : ℝ) < 1 / u + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := mul_lt_mul_of_pos_right hlt hu
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h
    linarith
  obtain ⟨g, hg, hhg, hgh, hgr⟩ := prm.exists_idempotent_cut hh (by positivity) hm₁
  have hgr' : N g = 1 / (m : ℝ) := hgr
  have hg₀ : 0 < N g := hgr'.symm ▸ (by positivity)
  have hgm : (m : ℝ) * N g = 1 := by rw [hgr', mul_one_div_cancel hmr.ne']
  have hbudget : (m : ℝ) * (H).hatRank g ≤ prm.dim.D (1 : prm.S) := by
    rw [prm.dim.map_one]
    exact hgm.le
  obtain ⟨a, b, hab, hba⟩ := prm.exists_block_legs (IsStarProjection.one prm.S) hg m hbudget
  let f (i : Fin m) := a i * b i
  have hb (i : Fin m) : b i * a i = g := by simpa using hba i i
  have hfg (i : Fin m) : a i * g = a i := (hab i).2.1
  have hgf (i : Fin m) : g * b i = b i := (hab i).2.2.1
  have hfi (i : Fin m) : IsIdempotentElem (f i) := by
    change a i * b i * (a i * b i) = a i * b i
    rw [show a i * b i * (a i * b i) = a i * (b i * a i) * b i by noncomm_ring, hb, hfg]
  have hfo (i j : Fin m) (hij : i ≠ j) : f i * f j = 0 := by
    dsimp [f]
    rw [show a i * b i * (a j * b j) = a i * (b i * a j) * b j by noncomm_ring,
      hba, ite_eq_right hij, mul_zero, zero_mul]
  have hfr (i : Fin m) : N (f i) = N g := by
    have hw : b i * f i * a i = g := by
      dsimp [f]
      rw [show b i * (a i * b i) * a i = (b i * a i) * (b i * a i) by noncomm_ring, hb, hg.eq]
    exact le_antisymm ((N.mul_le_left _ _).trans (hfg i ▸ N.mul_le_right (a i) g))
      (hw ▸ (N.mul_le_left (b i * f i) (a i)).trans (N.mul_le_right (b i) (f i)))
  obtain ⟨hid, hsum⟩ := N.rank_sum_orthogonal Finset.univ f (fun i _ => hfi i) (fun i _ j _ => hfo i j)
  have hr₁ : N (∑ i, f i) = 1 := by
    rw [hsum]
    simp only [hfr, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hgm]
  have hunit : ∑ i, f i = 1 := by
    have hzero : N (1 - ∑ i, f i) = 0 := by
      rw [N.sub_of_le hid IsIdempotentElem.one (mul_one _) (one_mul _), N.map_one, hr₁, sub_self]
    exact (sub_eq_zero.mp ((H).isRankFunction_hatRankFunction _ hzero)).symm
  let : Algebra ℂ hg.Corner := prm.cornerAlgebra hg
  obtain ⟨Q, hQ, hQcard⟩ := N.exists_packing_in_matrix_base hg hg₀ prm.isVonNeumannRegular_hat
    (K := ℂ) a b hfg hgf hunit hgm E hr hE hcard
  let F (x : hg.Corner) : hh.Corner :=
    ⟨x.val, (Subsemigroup.mem_corner_iff hh).mpr
      ⟨by rw [← Corner.mul_val hg x, ← mul_assoc, hhg, Corner.mul_val],
       by rw [← Corner.val_mul hg x, mul_assoc, hgh, Corner.val_mul]⟩⟩
  have hF : Function.Injective F := fun _ _ h => Subtype.ext (congrArg (fun y : hh.Corner => y.val) h)
  refine ⟨F '' Q, ?_, (Cardinal.mk_image_eq hF).trans hQcard⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hlow := hQ hx hy (fun h => hxy (congrArg F h))
  change r / 8 ≤ N (x.val - y.val) / N g at hlow
  change r / 16 ≤ N (x.val - y.val) / u
  have hhalf : u ≤ 2 * N g := by
    rw [hgr', mul_one_div]
    exact (le_div_iff₀ hmr).mpr (by rwa [mul_comm u])
  apply (le_div_iff₀ hu).mpr
  have hxyr := (le_div_iff₀ hg₀).mp hlow
  nlinarith [mul_le_mul_of_nonneg_left hhalf hr.le]

end R_162.Param
end DartLean

end

/-! ## Exact extraction from dyadic blocks -/

@[expose] public section

namespace DartLean

open BaerStar Cardinal
open scoped BigOperators

namespace R_162.Param

variable (prm : R_162.Param)

local notation "HD" => prm.baerDimData

/-- An increasing chain of source projections with limiting rank one. -/
structure FullProjectionChain where
  p : ℕ → prm.S
  zero : p 0 = 0
  proj : ∀ n, IsStarProjection (p n)
  mono : ∀ n, p n ≤ₚ p (n + 1)
  tending : Filter.Tendsto (fun n => prm.dim.D (p n)) Filter.atTop (nhds 1)

namespace FullProjectionChain

variable {prm} (C : FullProjectionChain prm)

abbrev delta (a b : ℕ) := C.p b - C.p a

theorem delta_proj {a b : ℕ} (hab : a ≤ b) : IsStarProjection (C.delta a b) :=
  isStarProjection_sub (C.proj a) (C.proj b) (BaerStar.chain_le C.proj C.mono hab)

theorem delta_le {a b : ℕ} (hab : a ≤ b) : C.delta a b ≤ₚ C.p b :=
  sub_ple (C.proj b) (BaerStar.chain_le C.proj C.mono hab)

theorem delta_mul_delta {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hbc : b ≤ c) :
    C.delta a b * C.delta c d = 0 := by
  have ha := (BaerStar.chain_le C.proj C.mono (hab.trans hbc)).mul_left (C.proj a) (C.proj c)
  have ha' := (BaerStar.chain_le C.proj C.mono (hab.trans (hbc.trans hcd))).mul_left (C.proj a) (C.proj d)
  have hb := (BaerStar.chain_le C.proj C.mono hbc).mul_left (C.proj b) (C.proj c)
  have hb' := (BaerStar.chain_le C.proj C.mono (hbc.trans hcd)).mul_left (C.proj b) (C.proj d)
  unfold delta
  rw [sub_mul, mul_sub, mul_sub, ha, ha', hb, hb', sub_self, sub_self, sub_self]

theorem delta_mul_containing {a b c d : ℕ} (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) : C.delta a b * C.delta c d = C.delta a b := by
  have ha := BaerStar.chain_le C.proj C.mono hca
  have hb := BaerStar.chain_le C.proj C.mono (hca.trans hab)
  have ha' := (BaerStar.chain_le C.proj C.mono (hab.trans hbd)).mul_left (C.proj a) (C.proj d)
  have hb' := (BaerStar.chain_le C.proj C.mono hbd).mul_left (C.proj b) (C.proj d)
  unfold delta
  rw [sub_mul, mul_sub, mul_sub, ha, ha', hb, hb']
  abel

/-- The completion idempotents corresponding to adjacent differences along a subsequence. -/
noncomputable def blocks (b : ℕ → ℕ) (n : ℕ) : (HD).Hat :=
  (HD).toHat (C.delta (b n) (b (n + 1)))

theorem blocks_orthogonal {b : ℕ → ℕ} (hb : StrictMono b) :
    OrthogonalIdempotents (C.blocks b) where
  idem n := (C.delta_proj (hb.monotone (Nat.le_succ n))).isIdempotentElem.map (HD).toHat
  ortho {i j} hij := by
    change (HD).toHat (C.delta (b i) (b (i + 1))) * (HD).toHat (C.delta (b j) (b (j + 1))) = 0
    rw [← map_mul, ← map_zero (HD).toHat]
    apply congrArg (HD).toHat
    rcases lt_or_gt_of_ne hij with h | h
    · exact C.delta_mul_delta (hb.monotone (Nat.le_succ i)) (hb.monotone (Nat.le_succ j))
        (hb.monotone h)
    · exact (mul_eq_zero_comm (C.delta_proj (hb.monotone (Nat.le_succ i)))
        (C.delta_proj (hb.monotone (Nat.le_succ j)))).mpr
        (C.delta_mul_delta (hb.monotone (Nat.le_succ j)) (hb.monotone (Nat.le_succ i))
          (hb.monotone h))

theorem sum_blocks (b : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, C.blocks b i = (HD).toHat (C.p (b n) - C.p (b 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, blocks, ← map_add]
    congr 1
    unfold delta
    abel

theorem eq_zero_of_blocks_mul_eq_zero {b : ℕ → ℕ} (hb₀ : b 0 = 0) (hb : StrictMono b)
    {z : (HD).Hat} (hz : ∀ n, C.blocks b n * z = 0) : z = 0 := by
  have h (n : ℕ) : (HD).toHat (C.p (b n)) * z = 0 := by
    rw [← sub_zero (C.p (b n)), ← C.zero, ← hb₀, ← C.sum_blocks, Finset.sum_mul]
    exact Finset.sum_eq_zero (fun i _ => hz i)
  apply ((HD).hatRank_eq_zero_iff z).mp
  have hbound (n : ℕ) : (HD).hatRank z ≤ 1 - prm.dim.D (C.p (b n)) := by
    have hle := (HD).hatRank_mul_le_left ((HD).toHat (1 - C.p (b n))) z
    have hz1 : (HD).toHat (1 - C.p (b n)) * z = z := by
      rw [map_sub, map_one, sub_mul, one_mul, h, sub_zero]
    rw [hz1, (HD).hatRank_toHat, (HD).rank_proj (C.proj (b n)).one_sub] at hle
    exact hle.trans_eq (prm.dim.one_sub (C.proj (b n)))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (C.tending.comp (hb.tendsto_atTop))) hbound)
    ((HD).hatRank_nonneg z)

theorem delta_rank (a b : ℕ) (hab : a ≤ b) :
    prm.dim.D (C.delta a b) = prm.dim.D (C.p b) - prm.dim.D (C.p a) :=
  prm.dim.sub (C.proj a) (C.proj b) (BaerStar.chain_le C.proj C.mono hab)

private theorem delta_mul_tail (a b k : ℕ) (hab : a ≤ b)
    (hk : k ≤ a ∨ b ≤ k) :
    C.delta a b * (1 - C.p k) = if k ≤ a then C.delta a b else 0 := by
  by_cases h : k ≤ a
  · have ha : C.p k * C.p a = C.p k := (BaerStar.chain_le C.proj C.mono h).mul_left
      (C.proj k) (C.proj a)
    have hb : C.p k * C.p b = C.p k := (BaerStar.chain_le C.proj C.mono (h.trans hab)).mul_left
      (C.proj k) (C.proj b)
    have hz : C.delta a b * C.p k = 0 := (mul_eq_zero_comm (C.delta_proj hab) (C.proj k)).mpr
      (by unfold delta; rw [mul_sub, ha, hb, sub_self])
    rw [ite_eq_left h, mul_sub, mul_one, hz, sub_zero]
  · have hbk := hk.resolve_left h
    have hz := ((C.delta_le hab).trans (BaerStar.chain_le C.proj C.mono hbk)).mul_left
      (C.delta_proj hab) (C.proj k)
    rw [ite_eq_right h, mul_sub, mul_one, hz, sub_self]

end FullProjectionChain

private noncomputable def dyadicRank (n : ℕ) : ℝ := 1 - (1 / 2)^n

private theorem exists_dyadicChain :
    ∃ C : FullProjectionChain prm, ∀ n, prm.dim.D (C.p n) = dyadicRank n := by
  obtain ⟨p, hp₀, hp, hm, _, hr⟩ :=
    prm.exists_projection_chain (IsStarProjection.one prm.S) dyadicRank
      (by norm_num [dyadicRank]) (fun n k h => by
        unfold dyadicRank
        exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) _)
      (fun n => by rw [prm.dim.map_one]; exact sub_le_self _ (by positivity))
  refine ⟨⟨p, hp₀, hp, hm, ?_⟩, hr⟩
  simp only [hr, dyadicRank]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 < 1 by norm_num))

private def pairs (n : ℕ) : ℕ := 2 * n

private theorem pairs_mono : StrictMono pairs := by intro a b h; unfold pairs; omega

private theorem face_rank (C : FullProjectionChain prm) (hC : ∀ n, prm.dim.D (C.p n) = dyadicRank n)
    (n : ℕ) : prm.dim.D (C.delta n (n + 1)) = (1/2 : ℝ)^(n + 1) := by
  rw [C.delta_rank _ _ (Nat.le_succ n), hC, hC]
  unfold dyadicRank
  rw [pow_succ]
  ring

private theorem pair_rank_bound (C : FullProjectionChain prm)
    (hC : ∀ n, prm.dim.D (C.p n) = dyadicRank n) (n : ℕ) :
    ((2 ^ (n + 1) : ℕ) : ℝ) * (HD).hatRank (C.blocks pairs (n + 1)) ≤
      prm.dim.D (C.delta n (n + 1)) := by
  have hp : pairs (n + 1) ≤ pairs (n + 1 + 1) := pairs_mono.monotone (Nat.le_succ _)
  rw [FullProjectionChain.blocks, (HD).hatRank_toHat, (HD).rank_proj (C.delta_proj hp)]
  change ((2 ^ (n + 1) : ℕ) : ℝ) * prm.dim.D (C.delta (pairs (n + 1)) (pairs (n + 1 + 1))) ≤ _
  rw [C.delta_rank _ _ hp, hC, hC, prm.face_rank C hC]
  unfold dyadicRank pairs
  have hp₀ : (0 : ℝ) ≤ (1/2)^(2 * (n + 1 + 1)) := by positivity
  have hh : (2 : ℝ)^(n + 1) * (1/2)^(2 * (n + 1)) = (1/2)^(n + 1) := by
    rw [two_mul, pow_add (1/2 : ℝ), ← mul_assoc, ← mul_pow]
    norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2^(n + 1) by positivity) hp₀]

private theorem dyadic_frame :
    ∃ B : MaxRingIND.BlockFrame (HD).Hat ℂ, B.w = fun n => 2^(n + 1) := by
  classical
  obtain ⟨C, hC⟩ := prm.exists_dyadicChain
  have he (n : ℕ) : IsStarProjection (C.delta n (n + 1)) := C.delta_proj (Nat.le_succ n)
  have he' := C.blocks_orthogonal strictMono_id
  have hH := C.blocks_orthogonal pairs_mono
  have hlegs (n : ℕ) := prm.exists_block_legs (he n) (hH.idem (n + 1)) (2^(n + 1))
    (prm.pair_rank_bound C hC n)
  choose a d hsupport hda using hlegs
  refine ⟨{
    e := C.blocks id
    H := C.blocks pairs
    w := fun n => 2^(n + 1)
    p := fun n => (HD).toHat (1 - C.p (pairs (n + 1)))
    σ := (HD).toHat.comp (algebraMap ℂ prm.S)
    a := a
    d := d
    eOrth := he'
    HOrth := hH
    eNonzero := ?_
    eUnique := fun _ hz => C.eq_zero_of_blocks_mul_eq_zero rfl strictMono_id hz
    HUnique := fun _ hz => C.eq_zero_of_blocks_mul_eq_zero rfl pairs_mono hz
    eCovered := ?_
    Hmem := ?_
    tailMem := ?_
    H₀tail := ?_
    Htail := ?_
    aLeft := fun n i => (hsupport n i).1
    aRight := fun n i => (hsupport n i).2.1
    dLeft := fun n i => (hsupport n i).2.2.1
    dRight := fun n i => (hsupport n i).2.2.2
    da := hda
    aComm := fun n i c => (HD).commute_toHat_algebraMap c (a n i)
    dComm := fun n i c => (HD).commute_toHat_algebraMap c (d n i)
    HComm := fun n c => (HD).commute_toHat_algebraMap c (C.blocks pairs n)
  }, rfl⟩
  · intro n hn
    have hh := congrArg (HD).hatRank hn
    change (HD).hatRank ((HD).toHat (C.delta n (n + 1))) = (HD).hatRank 0 at hh
    rw [(HD).hatRank_toHat, (HD).rank_proj (he n), (HD).hatRank_zero] at hh
    change prm.dim.D (C.delta n (n + 1)) = 0 at hh
    rw [prm.face_rank C hC] at hh
    exact (by positivity : 0 < (1/2 : ℝ)^(n + 1)).ne' hh
  · intro n
    refine ⟨n/2, ?_⟩
    simp only [FullProjectionChain.blocks, id_eq, ← map_mul]
    exact congrArg (HD).toHat (C.delta_mul_containing (by unfold pairs; omega) (by omega)
      (by unfold pairs; omega))
  · intro n
    have hsplit : C.blocks pairs n = C.blocks id (2 * n) + C.blocks id (2 * n + 1) := by
      simp only [FullProjectionChain.blocks, FullProjectionChain.delta, pairs, id_eq, ← map_add]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      congr 1
      abel
    rw [hsplit]
    exact add_mem (SelfInjOrth.self_mem_orthSpan _) (SelfInjOrth.self_mem_orthSpan _)
  · intro n
    have hsum := C.sum_blocks id (pairs (n + 1))
    rw [id_eq, id_eq, C.zero, sub_zero] at hsum
    rw [map_sub, map_one, sub_sub_cancel, ← hsum]
    exact Submodule.sum_mem _ (fun i _ => SelfInjOrth.self_mem_orthSpan i)
  · intro n
    rw [FullProjectionChain.blocks, ← map_mul, C.delta_mul_tail _ _ _ (by unfold pairs; omega)
      (Or.inr (by unfold pairs; omega)), ite_eq_right (by unfold pairs; omega), map_zero]
  · intro n N
    rw [FullProjectionChain.blocks, ← map_mul, C.delta_mul_tail _ _ _ (by unfold pairs; omega)
      (by unfold pairs; omega)]
    simp [pairs, apply_ite (HD).toHat]

/-- The left Max condition fails below the exact-block cardinal cutoff. -/
theorem not_P_148_left_of_card_lt (hcard : #(R_162 prm) < 2 ^ 𝔠) :
    ¬ P_148.left (R_162 prm) := by
  classical
  obtain ⟨B, hw⟩ := prm.dyadic_frame
  obtain ⟨c, hc⟩ := exists_binary_coefficient_rows (D := ℂ)
  have hb : Cardinal.lift.{0} #((HD).Hat) < 2 ^ Cardinal.lift #(ℕ → Bool) := by
    simpa [mk_congr prm.hatEquiv.toEquiv, mk_arrow, mk_nat, mk_bool, two_power_aleph0] using hcard
  have hl : ¬ P_148.left (HD).Hat := by
    refine B.not_P_148_left_of_lt_power (HD).injective_hat hb
      (fun x => cast (congrArg (fun w => ∀ n : ℕ, Fin (w n) → ℂ) hw.symm) (c x)) ?_
    generalize B.w = w at hw ⊢
    subst w
    exact hc
  exact fun h => hl (P_148.well_defined prm.hatEquiv.symm h)

/-- The right Max condition fails below the exact-block cardinal cutoff. -/
theorem not_P_148_right_of_card_lt (hcard : #(R_162 prm) < 2 ^ 𝔠) :
    ¬ P_148.right (R_162 prm) := by
  intro h
  have hhat : P_148.left (HD).Hatᵐᵒᵖ := P_148.well_defined prm.hatEquiv.op.symm h
  exact prm.not_P_148_left_of_card_lt hcard
    (P_148.well_defined (starRingEquiv (R := (HD).Hat)).symm hhat |> P_148.well_defined prm.hatEquiv)

end R_162.Param
end DartLean

end

/-! ## Polynomial projection schedule

The individual blocks have ranks proportional to the reciprocal of a
quadratic polynomial. Grouping the indices between successive sixth
powers gives smaller corners that each fit into an individual block in
enough copies for the fourth-power matrix width.
-/

@[expose] public section

namespace DartLean.R_162.Param

open BaerStar Filter Topology

variable {prm : R_162.Param}

local notation "HD" => prm.baerDimData

/-- An increasing chain whose remaining rank is the reciprocal of its index plus one. -/
structure PolynomialProjectionSchedule (prm : R_162.Param) where
  chain : FullProjectionChain prm
  rank : ∀ n, prm.dim.D (chain.p n) = 1 - 1 / ((n : ℝ) + 1)

namespace PolynomialProjectionSchedule

/-- Realize the specified ranks by nested projections. -/
theorem exists_schedule (prm : R_162.Param) : Nonempty (PolynomialProjectionSchedule prm) := by
  let r (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  obtain ⟨p, hp₀, hp, hm, -, hr⟩ :=
    prm.exists_projection_chain (IsStarProjection.one prm.S) r (by norm_num [r])
      (fun a b hab => by
        dsimp [r]
        have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
        exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hab') _)
      (fun n => by rw [prm.dim.map_one]; exact sub_le_self _ (by positivity))
  refine ⟨⟨⟨p, hp₀, hp, hm, ?_⟩, hr⟩⟩
  simp only [hr, r]
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr
      (fun n => by simp [Nat.cast_add])
  simpa only [one_div, sub_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h)

variable (C : PolynomialProjectionSchedule prm)

/-- The individual block at index n. -/
noncomputable def e (n : ℕ) : (HD).Hat := C.chain.blocks id n

/-- The block covering the indices from n⁶ to (n + 1)⁶. -/
noncomputable def h (n : ℕ) : (HD).Hat := C.chain.blocks (fun n => n ^ 6) n

theorem group_mono : StrictMono (fun n : ℕ => n ^ 6) :=
  fun _ _ hab => Nat.pow_lt_pow_left hab (by decide)

theorem e_orthogonal : OrthogonalIdempotents C.e :=
  C.chain.blocks_orthogonal strictMono_id

theorem h_orthogonal : OrthogonalIdempotents C.h :=
  C.chain.blocks_orthogonal group_mono

theorem e_unique {z : (HD).Hat} (hz : ∀ n, C.e n * z = 0) : z = 0 :=
  C.chain.eq_zero_of_blocks_mul_eq_zero rfl strictMono_id hz

theorem h_unique {z : (HD).Hat} (hz : ∀ n, C.h n * z = 0) : z = 0 :=
  C.chain.eq_zero_of_blocks_mul_eq_zero rfl group_mono hz

theorem e_source_rank (n : ℕ) :
    (HD).hatRank (C.e n) = prm.dim.D (C.chain.delta n (n + 1)) := by
  unfold e
  change (HD).hatRank ((HD).toHat (C.chain.delta n (n + 1))) = _
  rw [(HD).hatRank_toHat, (HD).rank_proj (C.chain.delta_proj (Nat.le_succ n))]
  rfl

theorem e_rank (n : ℕ) : (HD).hatRank (C.e n) =
    1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [C.e_source_rank, C.chain.delta_rank _ _ (Nat.le_succ n), C.rank, C.rank, Nat.cast_succ]
  have ha : (n : ℝ) + 1 ≠ 0 := by positivity
  have hb : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hc : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem h_rank (n : ℕ) : (HD).hatRank (C.h n) =
    1 / ((n : ℝ) ^ 6 + 1) - 1 / (((n : ℝ) + 1) ^ 6 + 1) := by
  have hp := group_mono.monotone (Nat.le_succ n)
  rw [h, FullProjectionChain.blocks, (HD).hatRank_toHat,
    (HD).rank_proj (C.chain.delta_proj hp)]
  change prm.dim.D (C.chain.delta (n ^ 6) ((n + 1) ^ 6)) = _
  rw [C.chain.delta_rank _ _ hp, C.rank, C.rank]
  push_cast
  ring

theorem e_rank_pos (n : ℕ) : 0 < (HD).hatRank (C.e n) := by
  rw [C.e_rank]
  positivity

theorem h_rank_pos (n : ℕ) : 0 < (HD).hatRank (C.h n) := by
  rw [C.h_rank, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (pow_lt_pow_left₀ (by linarith : (n : ℝ) < (n : ℝ) + 1)
      (by positivity) (by decide : 6 ≠ 0)) 1)

theorem e_mul_h {j n : ℕ} (hj : n ^ 6 ≤ j) (hj' : j < (n + 1) ^ 6) :
    C.e j * C.h n = C.e j := by
  simp only [e, h, FullProjectionChain.blocks, id_eq, ← map_mul]
  exact congrArg (HD).toHat (C.chain.delta_mul_containing hj (Nat.le_succ _) hj')

theorem h_eq_sum_e (n : ℕ) : C.h n = ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), C.e j := by
  have hn := group_mono.monotone (Nat.le_succ n)
  rw [Finset.sum_Ico_eq_sub _ hn]
  change C.h n = (∑ j ∈ Finset.range ((n + 1) ^ 6), C.chain.blocks id j) -
    ∑ j ∈ Finset.range (n ^ 6), C.chain.blocks id j
  rw [C.chain.sum_blocks id, C.chain.sum_blocks id]
  simp only [h, FullProjectionChain.blocks, id_eq, ← map_sub]
  congr 1
  abel_nf

theorem h_rank_eq_sum_e (n : ℕ) :
    (HD).hatRank (C.h n) = ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), (HD).hatRank (C.e j) := by
  rw [C.h_eq_sum_e]
  exact ((HD).hatRankFunction.rank_sum_orthogonal _ _
    (fun i _ => C.e_orthogonal.idem i) (fun _ _ _ _ hij => C.e_orthogonal.ortho hij)).2

/-- Every individual block belongs to a unique group. -/
def groupIndex (j : ℕ) : ℕ := Nat.findGreatest (fun n => n ^ 6 ≤ j) j

theorem groupIndex_le (j : ℕ) : groupIndex j ^ 6 ≤ j :=
  Nat.findGreatest_spec (P := fun n => n ^ 6 ≤ j) (Nat.zero_le j) (by simp)

theorem groupIndex_lt (j : ℕ) : j < (groupIndex j + 1) ^ 6 := by
  by_contra! h
  by_cases hj : groupIndex j + 1 ≤ j
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (groupIndex j)) hj h
  · have hh : groupIndex j + 1 ≤ (groupIndex j + 1) ^ 6 :=
      Nat.le_pow (by decide : 0 < 6)
    exact hj (hh.trans h)

theorem groupIndex_tendsto : Tendsto groupIndex atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop ((k + 1) ^ 6)] with j hj
  by_contra! hk
  exact ((groupIndex_lt j).trans_le (group_mono.monotone (by omega))).not_ge hj

/-- The ambient block has room for n⁴ disjoint copies of its coefficient corner. -/
theorem width_rank_le (n : ℕ) (hn : 378 ≤ n) :
    (n : ℝ) ^ 4 * (HD).hatRank (C.h n) ≤ (HD).hatRank (C.e n) := by
  rw [C.h_rank, C.e_rank]
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n by omega)
  have hn' : 378 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hxpos : 0 < x := by linarith
  change x ^ 4 * (1 / (x ^ 6 + 1) - 1 / ((x + 1) ^ 6 + 1)) ≤ 1 / ((x + 1) * (x + 2))
  have hgrow (k : ℕ) : x ^ k ≤ x ^ (k + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hx
  have h1 := hgrow 0
  have h2 := hgrow 1
  have h3 := hgrow 2
  have h4 := hgrow 3
  have h5 := hgrow 4
  norm_num at h1 h2 h3 h4 h5
  have hdiff : (x + 1) ^ 6 - x ^ 6 ≤ 63 * x ^ 5 := by
    nlinarith only [h1, h2, h3, h4, h5]
  have hden : x ^ 12 ≤ (x ^ 6 + 1) * ((x + 1) ^ 6 + 1) := by
    rw [show (12 : ℕ) = 6 + 6 by decide, pow_add]
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ x) (by linarith : x ≤ x + 1) 6]
  have hupper : 1 / (x ^ 6 + 1) - 1 / ((x + 1) ^ 6 + 1) ≤ 63 / x ^ 7 := by
    have ha : (0 : ℝ) < x ^ 6 + 1 := by positivity
    have hb : (0 : ℝ) < (x + 1) ^ 6 + 1 := by positivity
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, add_sub_add_right_eq_sub]
    calc
      _ ≤ (63 * x ^ 5) / ((x ^ 6 + 1) * ((x + 1) ^ 6 + 1)) :=
        div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ (63 * x ^ 5) / x ^ 12 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 63 / x ^ 7 := by field_simp
  calc
    _ ≤ x ^ 4 * (63 / x ^ 7) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = 63 / x ^ 3 := by field_simp
    _ ≤ 1 / ((x + 1) * (x + 2)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hquad : (x + 1) * (x + 2) ≤ 6 * x ^ 2 := by
        nlinarith only [h1, h2]
      have hcube : 378 * x ^ 2 ≤ x ^ 3 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0 ≤ x ^ 2)]
      nlinarith only [hquad, hcube]

/-- Matrix legs supported in the individual block for all sufficiently late groups. -/
theorem exists_legs {n : ℕ} (hn : 378 ≤ n) :
    ∃ L : MatrixBlockLegs (C.h_orthogonal.idem n) (Fin (n ^ 4)),
      (∀ i, C.e n * L.left i = L.left i) ∧ (∀ i, L.right i * C.e n = L.right i) := by
  have he := C.chain.delta_proj (Nat.le_succ n)
  obtain ⟨a, d, hs, hd⟩ := prm.exists_block_legs he (C.h_orthogonal.idem n) (n ^ 4)
    (by simpa only [Nat.cast_pow, C.e_source_rank] using C.width_rank_le n hn)
  exact ⟨⟨a, d, fun i => (hs i).2.1, fun i => (hs i).2.2.1, hd⟩,
    fun i => (hs i).1, fun i => (hs i).2.2.2⟩

end PolynomialProjectionSchedule
end DartLean.R_162.Param

end

/-! ## The quotient by rapidly decreasing row errors

The rank of a row error is required to decay faster than every reciprocal
power of the row index. Multipliers supported between individual rows
and groups preserve this condition. The cyclic quotient then turns
rapidly vanishing extraction defects into exact identities.
-/

@[expose] public section

namespace DartLean.R_162.Param.PolynomialProjectionSchedule

open Filter Topology Cardinal

variable {prm : R_162.Param} (C : PolynomialProjectionSchedule prm)

local notation "HD" => prm.baerDimData

/-- A sequence is rapid if it vanishes after multiplication by any fixed power. -/
def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ p * f n) atTop (𝓝 0)

private theorem rapid_zero : Rapid (fun _ => 0) := by
  intro p
  simpa only [mul_zero] using tendsto_const_nhds

private theorem rapid_of_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hfg : ∀ᶠ n in atTop, f n ≤ g n) (hg : Rapid g) : Rapid f := by
  intro p
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hf n)) ?_ (hg p)
  filter_upwards [hfg] with n hn
  exact mul_le_mul_of_nonneg_left hn (by positivity)

private theorem rapid_add {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) :
    Rapid (fun n => f n + g n) := by
  intro p
  simpa only [← mul_add, add_zero] using (hf p).add (hg p)

private theorem rank_nonneg (z : (HD).Hat) : 0 ≤ (HD).hatRank z := (HD).hatRank_nonneg z

private theorem e_recip_le (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) ^ 2 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h := mul_le_mul (show (n : ℝ) + 1 ≤ 2 * n by linarith)
    (show (n : ℝ) + 2 ≤ 3 * n by linarith) (by positivity) (by positivity)
  nlinarith only [h]

private theorem rapid_div_e_rank {f : ℕ → ℝ} (hf : Rapid f) (hf₀ : ∀ n, 0 ≤ f n) :
    Rapid (fun n => f n / (HD).hatRank (C.e n)) := by
  intro p
  have ht := (hf (p + 2)).const_mul 6
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => by
    exact mul_nonneg (by positivity) (div_nonneg (hf₀ n) (C.e_rank_pos n).le)) ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [C.e_rank, div_div_eq_mul_div, div_one]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (e_recip_le n hn) (hf₀ n)) (by positivity : 0 ≤ (n : ℝ) ^ p)
  refine h.trans_eq ?_
  rw [pow_add]
  ring

private theorem rapid_groupIndex {f : ℕ → ℝ} (hf : Rapid f) (hf₀ : ∀ n, 0 ≤ f n) :
    Rapid (fun j => f (groupIndex j)) := by
  intro p
  have ht := ((hf (6 * p)).comp groupIndex_tendsto).const_mul ((64 : ℝ) ^ p)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (by positivity) (hf₀ _)) ?_ ht
  filter_upwards [groupIndex_tendsto.eventually (eventually_ge_atTop (1 : ℕ))] with j hj
  let n := groupIndex j
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hj
  have hj' : (j : ℝ) ≤ ((n : ℝ) + 1) ^ 6 := by exact_mod_cast (groupIndex_lt j).le
  have hj'' : (j : ℝ) ≤ 64 * (n : ℝ) ^ 6 := hj'.trans (by
    calc
      _ ≤ (2 * (n : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring)
  change (j : ℝ) ^ p * f n ≤ (64 : ℝ) ^ p * ((n : ℝ) ^ (6 * p) * f n)
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj'' p) (hf₀ n)
  refine he.trans_eq ?_
  rw [mul_pow, pow_mul]
  ring

/-- A proper left ideal of the opposite ring, checked on the individual ranks. -/
private def rapidIdeal : Ideal ((HD).Hat)ᵐᵒᵖ where
  carrier := {z | Rapid (fun n => (HD).hatRank (C.e n * z.unop))}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, MulOpposite.unop_zero, mul_zero, (HD).hatRank_zero] using rapid_zero
  add_mem' {x y} hx hy := by
    change Rapid (fun n => (HD).hatRank (C.e n * (x.unop + y.unop)))
    apply rapid_of_le (fun _ => rank_nonneg _)
      (g := fun n => (HD).hatRank (C.e n * x.unop) + (HD).hatRank (C.e n * y.unop)) _ (rapid_add hx hy)
    exact Eventually.of_forall fun n => by
      rw [mul_add]
      exact (HD).hatRank_add_le _ _
  smul_mem' a x hx := by
    change Rapid (fun n => (HD).hatRank (C.e n * (x.unop * a.unop)))
    apply rapid_of_le (fun _ => rank_nonneg _) _ hx
    exact Eventually.of_forall fun n => by
      rw [← mul_assoc]
      exact (HD).hatRank_mul_le_left _ _

private theorem one_notMem_rapidIdeal : (1 : ((HD).Hat)ᵐᵒᵖ) ∉ C.rapidIdeal := by
  intro h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (HD).hatRank (C.e n)) atTop (𝓝 0) := by
    simpa only [MulOpposite.unop_one, mul_one] using h 2
  obtain ⟨n, hn₁, hn₂⟩ := (show ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (n : ℝ) ^ 2 * (HD).hatRank (C.e n) < 1 / 6 from
    (eventually_ge_atTop 1).and ((tendsto_order.1 ht).2 _ (by norm_num))).exists
  have hle : (1 : ℝ) / 6 ≤ (n : ℝ) ^ 2 * (HD).hatRank (C.e n) := by
    rw [C.e_rank, mul_one_div]
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    rw [one_mul, mul_comm ((n : ℝ) ^ 2)]
    exact e_recip_le n hn₁
  exact hn₂.not_ge hle

private theorem rapid_mul_group_to_single {v z : (HD).Hat}
    (hv : ∀ n, C.e n * v = (C.e n * v) * C.h n)
    (hz : Rapid (fun n => (HD).hatRank (C.e n * z))) :
    Rapid (fun n => (HD).hatRank (C.e n * (v * z))) := by
  have hrel := C.rapid_div_e_rank hz (fun _ => rank_nonneg _)
  intro p
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (mul_nonneg (by positivity)
    (rank_nonneg _)), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 (hrel p)).2 _ (half_pos hb))
  filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hkn : k ≤ n := (le_max_right _ _).trans hn
  have hrank : (HD).hatRank (C.e n * (v * z)) ≤ (HD).hatRank (C.h n * z) := by
    rw [← mul_assoc, hv n, mul_assoc]
    exact (HD).hatRank_mul_le_right _ _
  have hs : (HD).hatRank (C.h n * z) ≤ ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), (HD).hatRank (C.e j * z) := by
    rw [C.h_eq_sum_e, Finset.sum_mul]
    exact (HD).hatRankFunction.rank_sum_le _ _
  calc
    _ ≤ (n : ℝ) ^ p * (HD).hatRank (C.h n * z) := mul_le_mul_of_nonneg_left hrank (by positivity)
    _ ≤ (n : ℝ) ^ p * ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), (HD).hatRank (C.e j * z) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (b / 2) * ∑ j ∈ Finset.Ico (n ^ 6) ((n + 1) ^ 6), (HD).hatRank (C.e j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hnj := (Nat.le_pow (by decide : 0 < 6)).trans (Finset.mem_Ico.1 hj).1
      have hkj := hk j (hkn.trans hnj)
      have hbound := le_of_lt hkj
      rw [← mul_div_assoc, div_le_iff₀ (C.e_rank_pos j)] at hbound
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnj) _) (rank_nonneg _)).trans hbound
    _ = (b / 2) * (HD).hatRank (C.h n) := by rw [C.h_rank_eq_sum_e]
    _ ≤ b / 2 := mul_le_of_le_one_right (half_pos hb).le ((HD).hatRankFunction.le_one _)
    _ < b := half_lt_self hb

private theorem rapid_mul_single_to_group {y z : (HD).Hat}
    (hy : ∀ n, C.h n * y = (C.h n * y) * C.e n)
    (hz : Rapid (fun n => (HD).hatRank (C.e n * z))) :
    Rapid (fun j => (HD).hatRank (C.e j * (y * z))) := by
  apply rapid_of_le (fun _ => rank_nonneg _) _ (rapid_groupIndex hz (fun _ => rank_nonneg _))
  apply Eventually.of_forall
  intro j
  let n := groupIndex j
  have h := C.e_mul_h (groupIndex_le j) (groupIndex_lt j)
  calc
    _ = (HD).hatRank (C.e j * ((C.h n * y) * (C.e n * z))) := by
      congr 1
      have he : (C.h n * y) * (C.e n * z) = C.h n * (y * z) := by
        rw [← mul_assoc, ← hy n, mul_assoc]
      rw [he, ← mul_assoc (C.e j) (C.h n), h]
    _ ≤ (HD).hatRank ((C.h n * y) * (C.e n * z)) := (HD).hatRank_mul_le_right _ _
    _ ≤ (HD).hatRank (C.e n * z) := (HD).hatRank_mul_le_right _ _

/-- Rapid block extraction gives a cyclic module with too many independent copies. -/
theorem not_P_148_right_of_rapid_blocks [DecidableEq (HD).Hat]
    (V : (HD).Hat → ℕ → (HD).Hat) (hVl : ∀ x n, C.e n * V x n = V x n)
    (hVr : ∀ x n, V x n * C.h n = V x n)
    (hY : ∀ (s : Finset (HD).Hat) (l : (HD).Hat), l ∈ s → ∃ Y : ℕ → (HD).Hat,
      (∀ n, C.h n * Y n = Y n) ∧ (∀ n, Y n * C.e n = Y n) ∧
      ∀ x ∈ s, Rapid (fun n => (HD).hatRank (Y n * V x n - (if x = l then C.h n else 0)) / (HD).hatRank (C.h n))) :
    ¬ P_148.right (HD).Hat := by
  classical
  have hv (x : (HD).Hat) : ∃ v : (HD).Hat, ∀ n, C.e n * v = V x n := by
    simpa only [hVl] using SelfInjOrth.exists_interpolate (HD).injective_hat C.e_orthogonal (V x)
  choose v hv using hv
  change ¬ P_148.left ((HD).Hat)ᵐᵒᵖ
  have hcard : #(((HD).Hat)ᵐᵒᵖ) ≤ #((HD).Hat) :=
    (mk_congr (MulOpposite.opEquiv : (HD).Hat ≃ ((HD).Hat)ᵐᵒᵖ).symm).le
  refine MaxRingIND.not_P_148_left_of_exact_extraction
    (ι := (HD).Hat) (by simpa only [lift_id] using hcard) C.rapidIdeal
    C.one_notMem_rapidIdeal (fun x => MulOpposite.op (v x)) ?_ ?_
  · intro x z hz
    change Rapid (fun n => (HD).hatRank (C.e n * (v x * z.unop)))
    exact C.rapid_mul_group_to_single (fun n => by rw [hv, hVr]) hz
  · intro s l hl
    obtain ⟨Y, hYl, hYr, hD⟩ := hY s l hl
    obtain ⟨y, hy⟩ := SelfInjOrth.exists_interpolate (HD).injective_hat C.h_orthogonal Y
    simp only [hYl] at hy
    refine ⟨MulOpposite.op y, ?_, ?_⟩
    · intro z hz
      change Rapid (fun n => (HD).hatRank (C.e n * (y * z.unop)))
      exact C.rapid_mul_single_to_group (fun n => by rw [hy, hYr]) hz
    · intro x hx
      let g (n : ℕ) := (HD).hatRank (Y n * V x n - (if x = l then C.h n else 0))
      have hD' : Rapid g := by
        apply rapid_of_le (fun _ => rank_nonneg _) _ (hD x hx)
        exact Eventually.of_forall fun n =>
          le_div_self (rank_nonneg _) (C.h_rank_pos n) ((HD).hatRankFunction.le_one _)
      have hproj (n : ℕ) :
          C.h n * (y * v x - (if x = l then 1 else 0)) =
            Y n * V x n - (if x = l then C.h n else 0) := by
        have hp : C.h n * (y * v x) = Y n * V x n := by
          calc
            _ = Y n * v x := by rw [← mul_assoc, hy]
            _ = (Y n * C.e n) * v x := by rw [hYr]
            _ = _ := by rw [mul_assoc, hv]
        rw [mul_sub, hp]
        simp only [mul_ite, mul_one, mul_zero]
      have hterm : Rapid (fun j => (HD).hatRank (C.e j * (y * v x - (if x = l then 1 else 0)))) := by
        apply rapid_of_le (fun _ => rank_nonneg _) _ (rapid_groupIndex hD' (fun _ => rank_nonneg _))
        apply Eventually.of_forall
        intro j
        let n := groupIndex j
        have h := C.e_mul_h (groupIndex_le j) (groupIndex_lt j)
        calc
          _ = (HD).hatRank (C.e j * (C.h n * (y * v x - (if x = l then 1 else 0)))) := by
            rw [← mul_assoc, h]
          _ ≤ (HD).hatRank (C.h n * (y * v x - (if x = l then 1 else 0))) := (HD).hatRank_mul_le_right _ _
          _ = g n := congrArg (HD).hatRank (hproj n)
      change Rapid (fun j => (HD).hatRank (C.e j *
        MulOpposite.unop (MulOpposite.op (v x) * MulOpposite.op y - (if x = l then 1 else 0))))
      simpa only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
        apply_ite MulOpposite.unop, MulOpposite.unop_zero, MulOpposite.unop_one] using hterm

end DartLean.R_162.Param.PolynomialProjectionSchedule

end

/-! ## Rank-separated blocks at large cardinalities -/

@[expose] public section

namespace DartLean.R_162.Param

open Cardinal Filter Topology

variable (prm : R_162.Param)

local notation "HD" => prm.baerDimData
local notation "N" => BaerStar.BaerDimData.hatRankFunction (prm.baerDimData)

private def bundleWidth (n : ℕ) := 64 * n
private noncomputable def cutBound (n : ℕ) : ℝ := 1 / (bundleWidth n : ℝ)
private noncomputable def contraction (n : ℕ) : ℝ := cutBound n / (bundleWidth n : ℝ)
private noncomputable def defectAllowance (n : ℕ) : ℝ := (bundleWidth n : ℝ) * Real.exp (-(n : ℝ))

private theorem exists_height_bundles (C : PolynomialProjectionSchedule prm)
    {n : ℕ} (hn : 0 < n) (E : Set (HD).Hat) (hEcard : ℵ₀ < #E)
    (hE : E.Pairwise (fun x y => 1 / (n : ℝ) ≤ N (x - y))) :
    let B := (C.h_orthogonal.idem n).Corner
    let ι := (#E).ord.ToType
    ∃ U : ι → ℕ → Fin (bundleWidth n) → B, ∀ a i, ∃ A : Subring B,
      (∀ b k j, b < a ∨ (b = a ∧ k < i) → U b k j ∈ A) ∧
      (∀ X : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, X i j ∈ A) →
        ∃ V : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, V i j ∈ A) ∧ X * V * X = X) ∧
      ∀ f ∈ A, ∀ b : Fin (bundleWidth n) → B, (∀ j, b j ∈ A) →
        ∃ j, contraction n * (N f.val - defectAllowance n * N (C.h n)) ≤
          N (((U a i j - b j) * f).val) := by
  let hh := C.h_orthogonal.idem n
  let B := hh.Corner
  let u := N (C.h n)
  have hu : 0 < u := C.h_rank_pos n
  let ρ := (N).corner hh hu
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Q, hQ, hQc⟩ := prm.exists_packing_in_corner hh hu E (by positivity) hE hEcard.le
  let P (S : Set B) (U : Fin (bundleWidth n) → B) : Prop :=
    ∃ A : Subring B, S ⊆ A ∧
      (∀ X : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, X i j ∈ A) →
        ∃ V : Matrix (Fin (n ^ 4)) (Fin (n ^ 4)) B, (∀ i j, V i j ∈ A) ∧ X * V * X = X) ∧
      ∀ f ∈ A, ∀ b : Fin (bundleWidth n) → B, (∀ j, b j ∈ A) →
        ∃ j, contraction n * (N f.val - defectAllowance n * u) ≤ N (((U j - b j) * f).val)
  have hex (S : Set B) (hS : max #S ℵ₀ < #E) : ∃ U, P S U := by
    have hc : 0 ≤ cutBound n := by unfold cutBound bundleWidth; positivity
    have hpos : 0 < bundleWidth n := by unfold bundleWidth; omega
    have hsep : Q.Pairwise (fun x y => 4 * cutBound n ≤ ρ (x - y)) := by
      intro x hx y hy hxy
      have hh := hQ hx hy hxy
      convert hh using 1
      unfold cutBound bundleWidth
      push_cast
      field_simp
      ring
    obtain ⟨A, U, hSA, _, hmat, hU⟩ := ρ.exists_separated_bundle
      (Corner.isVonNeumannRegular hh prm.isVonNeumannRegular_hat)
      S Q (hQc ▸ hS) hpos hc (Real.exp_pos (-(n : ℝ))) le_rfl hsep
      (fun e he hr => prm.exists_corner_bundle hh hu he hpos hr)
    refine ⟨U, A, hSA, hmat _, fun f hf b hb => ?_⟩
    obtain ⟨j, hj⟩ := hU f hf b hb
    refine ⟨j, ?_⟩
    change contraction n * (N f.val / u - defectAllowance n) ≤
      N (((U j - b j) * f).val) / u at hj
    have hmul := (le_div_iff₀ hu).mp hj
    have heq : contraction n * (N f.val - defectAllowance n * u) =
        contraction n * (N f.val / u - defectAllowance n) * u := by field_simp
    rwa [heq]
  obtain ⟨U, hU⟩ := exists_column_bundles hEcard P hex
  refine ⟨U, fun a i => ?_⟩
  obtain ⟨A, hSA, hmat, hsep⟩ := hU a i
  exact ⟨A, fun b k j h => hSA ⟨b, k, j, h, rfl⟩, hmat, hsep⟩

private noncomputable def packingScale (n : ℕ) : ℝ := 1 / ((max 1 n : ℕ) : ℝ)

private theorem packingScale_pos (n : ℕ) : 0 < packingScale n := by
  have hn : 0 < max 1 n := (by decide : 0 < 1).trans_le (le_max_left _ _)
  unfold packingScale
  positivity

private theorem packingScale_anti : Antitone packingScale := by
  intro i j hij
  apply one_div_le_one_div_of_le
  · have hi : 0 < max 1 i := (by decide : 0 < 1).trans_le (le_max_left _ _)
    positivity
  · exact_mod_cast max_le_max_left 1 hij

private theorem packingScale_tendsto : Tendsto packingScale atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp [packingScale, max_eq_right hn, one_div]

/-- At each sufficiently late height, code labels by separated columns. Each finite set of
labels has blockwise left inverses whose normalized rank errors are rapidly decreasing. -/
theorem exists_rapid_max_blocks (C : PolynomialProjectionSchedule prm)
    (hlarge : 𝔠 < #((HD).Hat)) :
    letI : DecidableEq (HD).Hat := Classical.decEq _
    ∃ V : (HD).Hat → ℕ → (HD).Hat,
      (∀ x n, C.e n * V x n = V x n) ∧ (∀ x n, V x n * C.h n = V x n) ∧
      ∀ (S : Finset (HD).Hat) l, l ∈ S → ∃ Y : ℕ → (HD).Hat,
        (∀ n, C.h n * Y n = Y n) ∧ (∀ n, Y n * C.e n = Y n) ∧
        ∀ x ∈ S, ∀ p : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ p *
          (N (Y n * V x n - (if x = l then C.h n else 0)) / N (C.h n))) atTop (𝓝 0) := by
  classical
  obtain ⟨E, hEmono, hEsep, lab, _, hlab, hsmall⟩ := (N).exists_nested_rank_packings
    (HD).isRankFunction_hatRankFunction packingScale packingScale_pos packingScale_anti packingScale_tendsto
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ℵ₀ < #(E n₀) := by
    by_contra! h
    exact hlarge.not_ge (hsmall h)
  let good (n : ℕ) := 378 ≤ n ∧ ℵ₀ < #(E n)
  have hevgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [eventually_ge_atTop (max 378 n₀)] with n hn
    exact ⟨(le_max_left _ _).trans hn, hn₀.trans_le (mk_le_mk_of_subset (hEmono ((le_max_right _ _).trans hn)))⟩
  have hnpos (n : ℕ) (hn : good n) : 0 < n := (by decide : 0 < 378).trans_le hn.1
  have hwpos (n : ℕ) (hn : good n) : 0 < bundleWidth n := Nat.mul_pos (by decide) (hnpos n hn)
  have hleg (n : ℕ) (hn : good n) :
      ∃ L : MatrixBlockLegs (C.h_orthogonal.idem n) (Fin (n ^ 4)),
        (∀ i, C.e n * L.left i = L.left i) ∧ (∀ i, L.right i * C.e n = L.right i) :=
    C.exists_legs hn.1
  choose L hLleft hLright using hleg
  have hUex (n : ℕ) (hn : good n) := prm.exists_height_bundles C (hnpos n hn) (E n) hn.2
    (by simpa only [packingScale, max_eq_right (show 1 ≤ n from hnpos n hn)] using hEsep n)
  choose U hU using hUex
  let code (n : ℕ) : E n ≃ (#(E n)).ord.ToType := (Cardinal.eq.mp (mk_ord_toType _).symm).some
  let label (n : ℕ) (x : (HD).Hat) := code n (lab n x)
  let col (n : ℕ) (hn : good n) (b : (#(E n)).ord.ToType) (i : Fin (n ^ 4)) :=
    bundleColumn (hwpos n hn) (n ^ 4 / bundleWidth n) (U n hn b) i.val
  let V (x : (HD).Hat) (n : ℕ) : (HD).Hat :=
    if hn : good n then (L n hn).column (col n hn (label n x)) else 0
  refine ⟨V, ?_, ?_, fun S l hl => ?_⟩
  · intro x n
    by_cases hn : good n
    · simpa only [V, dite_eq_left hn] using ((L n hn).column_support _ _ (hLleft n hn)).1
    · simp [V, hn]
  · intro x n
    by_cases hn : good n
    · simpa only [V, dite_eq_left hn] using ((L n hn).column_support _ _ (hLleft n hn)).2
    · simp [V, hn]
  let r := S.card
  have hr : 0 < r := Finset.card_pos.mpr ⟨l, hl⟩
  have hevinj : ∀ᶠ n in atTop, Set.InjOn (label n) (S : Set (HD).Hat) := by
    have h := (Filter.eventually_all_finite S.finite_toSet (l := atTop) (p := fun x n =>
      ∀ y ∈ (S : Set (HD).Hat), label n x = label n y → x = y)).mpr (by
        intro x hx
        refine (Filter.eventually_all_finite S.finite_toSet (l := atTop)).mpr ?_
        intro y hy
        by_cases hxy : x = y
        · exact Filter.Eventually.of_forall fun _ _ => hxy
        · filter_upwards [hlab x y hxy] with n hn he
          exact (hn ((code n).injective he)).elim)
    exact h
  let usable (n : ℕ) := good n ∧ Set.InjOn (label n) (S : Set (HD).Hat) ∧ r ≤ n ^ 4
  have hevusable : ∀ᶠ n in atTop, usable n := by
    filter_upwards [hevgood, hevinj, eventually_ge_atTop r] with n hn hi hrn
    exact ⟨hn, hi, hrn.trans (Nat.le_self_pow (by decide) _)⟩
  let bound (n : ℕ) : ℝ := (r : ℝ) * defectAllowance n +
    (r : ℝ) ^ 2 * Real.exp (-(contraction n * ((n ^ 4 / bundleWidth n / r : ℕ) : ℝ)))
  have extract (n : ℕ) (hn : usable n) :
      ∃ y : (HD).Hat, C.h n * y = y ∧ y * C.e n = y ∧
        ∀ x ∈ S, N (y * V x n - (if x = l then C.h n else 0)) / N (C.h n) ≤ bound n := by
    let T := S.image (label n)
    have hT : T.card = r := Finset.card_image_of_injOn hn.2.1
    let a := T.orderIsoOfFin hT
    have ht : (n ^ 4 / bundleWidth n) * bundleWidth n ≤ n ^ 4 := Nat.div_mul_le_self _ _
    have hγ : 0 ≤ contraction n := by unfold contraction cutBound bundleWidth; positivity
    have hγ₁ : contraction n ≤ 1 := by
      have hs : (1 : ℝ) ≤ bundleWidth n := by exact_mod_cast hwpos n hn.1
      have hspos : (0 : ℝ) < bundleWidth n := lt_of_lt_of_le zero_lt_one hs
      unfold contraction cutBound
      rw [div_le_iff₀ hspos, one_mul]
      exact (one_div_le_one_div_of_le zero_lt_one hs).trans (by simpa using hs)
    have hε : 0 ≤ defectAllowance n := by unfold defectAllowance; positivity
    obtain ⟨Z, hZ⟩ := exists_column_leftInverse N (L n hn.1) prm.isVonNeumannRegular_hat
      (C.h_rank_pos n) (hwpos n hn.1) hr hn.2.2 ht (U n hn.1)
      (fun j => (a j).val) (fun _ _ h => a.strictMono h)
      (contraction n) (defectAllowance n) hγ hγ₁ hε (hU n hn.1)
    let idx (x : (HD).Hat) (hx : x ∈ S) : Fin r :=
      a.symm ⟨label n x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hlab' (x : (HD).Hat) (hx : x ∈ S) : (a (idx x hx)).val = label n x :=
      congrArg Subtype.val (a.apply_symm_apply _)
    let y := (L n hn.1).row (Z (idx l hl))
    have hys := (L n hn.1).row_support (Z (idx l hl)) _ (hLright n hn.1)
    refine ⟨y, hys.1, hys.2, fun x hx => ?_⟩
    have hZx := hZ (idx l hl) (idx x hx)
    rw [hlab' x hx] at hZx
    have hdiag : idx l hl = idx x hx ↔ x = l := by
      constructor
      · intro he
        exact (hn.2.1 hl hx (by
          rw [← hlab' l hl, ← hlab' x hx, he])).symm
      · rintro rfl
        rfl
    have hprod : y * V x n =
        (∑ i, Z (idx l hl) i * col n hn.1 (label n x) i).val := by
      simp only [V, dite_eq_left hn.1]
      exact (L n hn.1).row_mul_column _ _
    rw [hprod]
    have hsub (x y : (C.h_orthogonal.idem n).Corner) : (x - y).val = x.val - y.val := rfl
    have hone : (1 : (C.h_orthogonal.idem n).Corner).val = C.h n := rfl
    have hzero : (0 : (C.h_orthogonal.idem n).Corner).val = 0 := rfl
    by_cases hxl : x = l
    · simpa only [hdiag, hxl, ite_true, col, bound, hsub, hone] using hZx
    · simpa only [hdiag, hxl, ite_false, col, bound, hsub, hzero] using hZx
  let Y (n : ℕ) := if hn : usable n then (extract n hn).choose else 0
  refine ⟨Y, ?_, ?_, fun x hx p => ?_⟩
  · intro n
    by_cases hn : usable n
    · simpa only [Y, dite_eq_left hn] using (extract n hn).choose_spec.1
    · simp [Y, hn]
  · intro n
    by_cases hn : usable n
    · simpa only [Y, dite_eq_left hn] using (extract n hn).choose_spec.2.1
    · simp [Y, hn]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ p * bound n) atTop (𝓝 0) := by
    simpa only [bound, contraction, defectAllowance, cutBound, bundleWidth, Nat.cast_mul,
      Nat.cast_ofNat] using tendsto_pow_mul_rankDefect_bound p r hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity)
      (div_nonneg ((N).nonneg _) (C.h_rank_pos n).le)
  · filter_upwards [hevusable] with n hn
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Y, dite_eq_left hn] using (extract n hn).choose_spec.2.2 x hx

end DartLean.R_162.Param

end

/-! ## Max refutations -/

@[expose] public section

namespace DartLean

open Cardinal

/-- The right Max condition fails for every parameter of RING_162. -/
@[dart_ring_property]
theorem not_P_148_right_R_162 (prm : R_162.Param) : ¬ P_148.right (R_162 prm) := by
  classical
  by_cases hc : #(R_162 prm) ≤ 𝔠
  · exact prm.not_P_148_right_of_card_lt (hc.trans_lt (Cardinal.cantor _))
  have hlarge : 𝔠 < #(prm.baerDimData.Hat) := by
    rwa [mk_congr prm.hatEquiv.toEquiv, ← not_le]
  obtain ⟨C⟩ := R_162.Param.PolynomialProjectionSchedule.exists_schedule prm
  obtain ⟨V, hVl, hVr, hY⟩ := prm.exists_rapid_max_blocks C hlarge
  intro h
  exact C.not_P_148_right_of_rapid_blocks V hVl hVr hY
    (P_148.well_defined prm.hatEquiv.op.symm h)

/-- The left Max condition fails for every parameter of RING_162. -/
@[dart_ring_property]
theorem not_P_148_left_R_162 (prm : R_162.Param) : ¬ P_148.left (R_162 prm) := by
  intro h
  apply not_P_148_right_R_162 prm
  let e := prm.hatEquiv.symm.trans
    ((starRingEquiv (R := prm.baerDimData.Hat)).trans prm.hatEquiv.op)
  exact P_148.well_defined e h

end DartLean

end
