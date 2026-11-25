module

public import DartLean.Slop.Rings.R_192.P_93
public import DartLean.Slop.RingTheorems.T_100146
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.Dimension.AuslanderFiltration
public import DartLean.Slop.Dimension.CountablyGeneratedIdealsGlobalDim
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

@[expose] public section

/-! # The global dimensions of the Magnus algebra

First-letter deletion gives countably generated stable extensions of submodules. When the
first-letter map on a module is injective, the stable quotients retain that injectivity, and
their finite submodules are free. This bounds the projective dimensions of left ideals.
-/

namespace DartLean.R_192

open scoped BigOperators

private noncomputable abbrev letter (i : Fin 2) : R_192 := ofFree (FA.gen i)

private theorem mkQuot_del_eq (i : Fin 2) {n : ℕ} {p q : R_192Free}
    (h : mkQuot (n + 1) p = mkQuot (n + 1) q) :
    mkQuot n (FA.del i p) = mkQuot n (FA.del i q) := by
  simp only [mkQuot_apply, Ideal.Quotient.eq] at h ⊢
  rw [← map_sub, R_192I]
  apply FA.mem_augIdeal_pow_of_lowDeg
  exact FA.lowDeg_del i (FA.lowDeg_of_mem_augIdeal_pow h)

private noncomputable def delete (i : Fin 2) (r : R_192) : R_192 :=
  (⟨fun n => mkQuot n (FA.del i (rep r (n + 1))), fun n => by
    rw [proj_mkQuot]
    apply mkQuot_del_eq
    rw [mkQuot_rep]
    exact (coeff_eq_mk_succ (f := r) (by rw [mkQuot_rep])).symm⟩ : R_192Sub)

private theorem coeff_delete (i : Fin 2) {r : R_192} {n : ℕ} {p : R_192Free}
    (h : coeff r (n + 1) = mkQuot (n + 1) p) :
    coeff (delete i r) n = mkQuot n (FA.del i p) := by
  change mkQuot n (FA.del i (rep r (n + 1))) = _
  exact mkQuot_del_eq i ((mkQuot_rep _ _).trans h)

private theorem wc_delete (i : Fin 2) (r : R_192) (w : FreeMonoid (Fin 2)) :
    wc w (delete i r) = wc (FreeMonoid.of i * w) r := by
  let n := w.toList.length + 1
  rw [wc_spec (n := n) (Nat.lt_succ_self _) (coeff_delete i (mkQuot_rep r (n + 1)).symm),
    FA.coeff_del]
  symm
  apply wc_spec (n := n + 1) _ (mkQuot_rep r (n + 1)).symm
  simp [n]

private theorem wc_one (r : R_192) : wc 1 r = R_192Aug r := by
  rw [R_192Aug_eq_eps (n := 1) le_rfl (mkQuot_rep r 1).symm, FA.eps_apply]
  rfl

private theorem eq_zero_of_wc {r : R_192}
    (h : ∀ w, wc w r = 0) : r = 0 := by
  apply ext_coeff
  intro n
  rw [← mkQuot_rep r n, coeff_zero, mkQuot_apply, Ideal.Quotient.eq_zero_iff_mem, R_192I]
  apply FA.mem_augIdeal_pow_of_lowDeg
  intro w hw
  by_contra! hn
  exact Finsupp.mem_support_iff.mp hw ((wc_spec hn (mkQuot_rep r n).symm).symm.trans (h w))

private theorem reconstruct (r : R_192) :
    r = algebraMap ℚ R_192 (R_192Aug r) + letter 0 * delete 0 r + letter 1 * delete 1 r := by
  apply ext_coeff
  intro n
  let p := rep r (n + 1)
  have hr : coeff r (n + 1) = mkQuot (n + 1) p := (mkQuot_rep r (n + 1)).symm
  rw [R_192Aug_eq_eps (Nat.succ_le_succ (Nat.zero_le n)) hr,
    coeff_eq_mk_succ hr, coeff_add, coeff_add, coeff_mul, coeff_mul, coeff_ofFree, coeff_ofFree,
    coeff_delete 0 hr, coeff_delete 1 hr]
  change mkQuot n p =
    algebraMap ℚ (R_192Quot n) (FA.eps p) +
      mkQuot n (FA.gen 0) * mkQuot n (FA.del 0 p) +
      mkQuot n (FA.gen 1) * mkQuot n (FA.del 1 p)
  rw [← (mkQuot n).commutes, ← map_mul, ← map_mul, ← map_add, ← map_add]
  congr 1
  simpa [Fin.sum_univ_two, add_assoc] using FA.recon p

private theorem delete_pair (i : Fin 2) (r s : R_192) :
    delete i (letter 0 * r + letter 1 * s) = if i = 0 then r else s := by
  have h (j : Fin 2) (p : R_192Free) :
      FA.del i (FA.gen j * p) = if i = j then p else 0 := by
    split_ifs with he
    · subst j
      exact FA.del_gen_mul _ _
    · exact FA.del_gen_mul_of_ne (Ne.symm he) _
  apply ext_coeff
  intro n
  rw [coeff_delete i (p := FA.gen 0 * rep r (n+1) + FA.gen 1 * rep s (n+1)) (by
    rw [coeff_add, coeff_mul, coeff_mul, coeff_ofFree, coeff_ofFree, map_add, map_mul,
      map_mul, mkQuot_rep, mkQuot_rep]), map_add, h, h]
  fin_cases i <;> simp [coeff_eq_mk_succ (mkQuot_rep r (n+1)).symm,
    coeff_eq_mk_succ (mkQuot_rep s (n+1)).symm]

private theorem aug_ne_zero_isUnit {r : R_192} (h : R_192Aug r ≠ 0) : IsUnit r := by
  apply isUnit_of_coeff_one_ne_zero
  intro hz
  exact h (by unfold R_192Aug; simp [hz])

private def FirstLetterInjective (M : Type) [AddCommGroup M] [Module R_192 M] : Prop :=
  ∀ x y : M, letter 0 • x + letter 1 • y = 0 → x = 0 ∧ y = 0

section Finite

variable {M : Type} [AddCommGroup M] [Module R_192 M]

private theorem firstLetterInjective_submodule (h : FirstLetterInjective M)
    (N : Submodule R_192 M) : FirstLetterInjective N := by
  intro x y hxy
  have hz := h x.val y.val (congrArg Subtype.val hxy)
  exact ⟨Subtype.ext hz.1, Subtype.ext hz.2⟩

private theorem free_of_finite_firstLetterInjective [Module.Finite R_192 M]
    (hM : FirstLetterInjective M) : Module.Free R_192 M := by
  classical
  let P : ℕ → Prop := fun n => ∃ t : Finset M, t.card = n ∧
    Submodule.span R_192 (t : Set M) = ⊤
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R_192) (M := M)
  have hex : ∃ n, P n := ⟨t.card, t, rfl, ht⟩
  obtain ⟨s, hs, hspan⟩ := Nat.find_spec hex
  let v : ↥(s : Set M) → M := Subtype.val
  have haug (a : ↥(s : Set M) → R_192) (ha : ∑ j, a j • v j = 0) (i : ↥(s : Set M)) :
      R_192Aug (a i) = 0 := by
    by_contra hne
    let N := Submodule.span R_192 ((s.erase i.val : Finset M) : Set M)
    have hm (j : ↥(s : Set M)) (hj : j ≠ i) : v j ∈ N :=
      Submodule.subset_span (Finset.mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.property⟩)
    have hiN : v i ∈ N := by
      have hav := Finset.sum_erase_add Finset.univ (fun j => a j • v j) (Finset.mem_univ i)
      rw [ha, add_eq_zero_iff_eq_neg] at hav
      have hsum : ∑ j ∈ Finset.univ.erase i, a j • v j ∈ N :=
        N.sum_mem fun j hj => N.smul_mem _ (hm j (Finset.mem_erase.mp hj).1)
      have hai : a i • v i ∈ N := by rw [← neg_mem_iff, ← hav]; exact hsum
      obtain ⟨c, hc⟩ := (aug_ne_zero_isUnit hne).exists_left_inv
      simpa only [smul_smul, hc, one_smul] using N.smul_mem c hai
    have hN : N = ⊤ := by
      refine top_unique (hspan ▸ Submodule.span_le.mpr ?_)
      intro z hz
      by_cases hzi : z = i.val
      · exact hzi ▸ hiN
      · exact hm ⟨z, hz⟩ (fun he => hzi (congrArg Subtype.val he))
    exact Nat.find_min hex (by rw [← hs]; exact Finset.card_erase_lt_of_mem i.property)
      ⟨s.erase i.val, rfl, hN⟩
  have hrel (a : ↥(s : Set M) → R_192) (ha : ∑ j, a j • v j = 0) (i : Fin 2) :
      ∑ j, delete i (a j) • v j = 0 := by
    have ha' (j : ↥(s : Set M)) : a j = letter 0 * delete 0 (a j) + letter 1 * delete 1 (a j) := by
      simpa only [haug a ha j, map_zero, zero_add] using reconstruct (a j)
    have hsum : letter 0 • (∑ j, delete 0 (a j) • v j) +
        letter 1 • (∑ j, delete 1 (a j) • v j) = 0 := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      simpa only [smul_smul, ← add_smul, ← ha'] using ha
    have hz := hM _ _ hsum
    fin_cases i
    · exact hz.1
    · exact hz.2
  have hw (w : FreeMonoid (Fin 2)) :
      ∀ (a : ↥(s : Set M) → R_192), (∑ j, a j • v j = 0) → ∀ i, wc w (a i) = 0 := by
    induction w using FreeMonoid.mulRecOn with
    | one => intro a ha i; rw [wc_one]; exact haug a ha i
    | of_mul g w ih =>
      intro a ha i
      rw [← wc_delete]
      exact ih (fun j => delete g (a j)) (hrel a ha g) i
  have hi : LinearIndependent R_192 v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    exact eq_zero_of_wc (fun w => hw w a ha i)
  apply Module.Free.of_basis (Module.Basis.mk hi _)
  rw [show Set.range v = (s : Set M) by exact Subtype.range_coe, hspan]

open CategoryTheory

private theorem pd_one_of_countablyGenerated (hM : FirstLetterInjective M)
    (hc : IsCountablyGenerated R_192 M) :
    HasProjectiveDimensionLE (ModuleCat.of R_192 M) 1 := by
  classical
  obtain ⟨s, hs, hspan⟩ := hc
  obtain ⟨f, hf⟩ := CountablyGeneratedIdeals.exists_seq_of_countable (R := R_192) hs
  let N (n : ℕ) : Submodule R_192 M := Submodule.span _ (f '' Set.Iic n)
  have hmono : Monotone N := fun i j h =>
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))
  have htop : (⨆ n, N n) = ⊤ := by
    refine top_unique ?_
    rw [← hspan, ← hf, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact (le_iSup N n) (Submodule.subset_span ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩)
  have hproj (n : ℕ) : Module.Projective R_192 (N n) := by
    have : Module.Finite R_192 (N n) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span ((Set.finite_Iic n).image f))
    have := free_of_finite_firstLetterInjective (firstLetterInjective_submodule hM (N n))
    infer_instance
  refine hasProjectiveDimensionLE_one_of_wellOrderedChain N hmono htop hproj fun n => ?_
  cases n with
  | zero =>
    rw [show (⨆ i < 0, N i) = ⊥ from
      le_antisymm (iSup₂_le fun _ hi => (Nat.not_lt_zero _ hi).elim) bot_le]
    infer_instance
  | succ n =>
    rw [show (⨆ i < n + 1, N i) = N n from
      le_antisymm (iSup₂_le fun _ hi => hmono (Nat.lt_succ_iff.mp hi))
        (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)]
    exact hproj n

end Finite

section Saturation

variable {M : Type} [AddCommGroup M] [Module R_192 M]

private def Saturated (N : Submodule R_192 M) : Prop :=
  ∀ x y : M, letter 0 • x + letter 1 • y ∈ N → x ∈ N ∧ y ∈ N

private theorem saturated_bot (hM : FirstLetterInjective M) :
    Saturated (⊥ : Submodule R_192 M) := fun x y h => hM x y h

private theorem saturated_comap {Q : Type} [AddCommGroup Q] [Module R_192 Q]
    (f : M →ₗ[R_192] Q) {N : Submodule R_192 Q} (h : Saturated N) :
    Saturated (N.comap f) := by
  intro x y hxy
  change f (letter 0 • x + letter 1 • y) ∈ N at hxy
  exact h (f x) (f y) (by simpa only [map_smul, map_add] using hxy)

private theorem firstLetterInjective_quotient {N : Submodule R_192 M} (h : Saturated N) :
    FirstLetterInjective (M ⧸ N) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := N.mkQ_surjective x
  obtain ⟨y, rfl⟩ := N.mkQ_surjective y
  simp only [← map_smul, ← map_add] at hxy
  have hz := h x y ((Submodule.Quotient.mk_eq_zero N).mp hxy)
  exact ⟨(Submodule.Quotient.mk_eq_zero N).mpr hz.1, (Submodule.Quotient.mk_eq_zero N).mpr hz.2⟩

private theorem exists_sat_countable (hM : FirstLetterInjective M) (v : M) :
    ∃ N : Submodule R_192 M, Saturated N ∧ IsCountablyGenerated R_192 N ∧ v ∈ N := by
  classical
  let : Module ℚ M := Module.compHom M (algebraMap ℚ R_192)
  have hcomm (c : ℚ) (r : R_192) (m : M) : r • (c • m) = c • (r • m) := by
    change r • (algebraMap ℚ R_192 c • m) = algebraMap ℚ R_192 c • (r • m)
    rw [smul_smul, smul_smul, Algebra.commutes]
  let s : M × M →ₗ[ℚ] M :=
    { toFun := fun z => letter 0 • z.1 + letter 1 • z.2
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
      map_smul' := by intro c z; simp only [Prod.smul_fst, Prod.smul_snd, hcomm, smul_add, RingHom.id_apply] }
  have hs : Function.Injective s := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h := hM z.1 z.2 (LinearMap.mem_ker.mp hz)
    exact Prod.ext h.1 h.2
  obtain ⟨d, hd⟩ := s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hs)
  have hds (x y : M) : d (letter 0 • x + letter 1 • y) = (x, y) :=
    LinearMap.congr_fun hd (x, y)
  let D (i : Fin 2) (z : M) : M := if i = 0 then (d z).1 else (d z).2
  have hD (i : Fin 2) (r : R_192) (z : M) :
      D i (r • z) = R_192Aug r • D i z + delete i r • z := by
    have he : d (r • z) = R_192Aug r • d z + (delete 0 r • z, delete 1 r • z) := calc
      d (r • z) = d (R_192Aug r • z +
          (letter 0 • (delete 0 r • z) + letter 1 • (delete 1 r • z))) := by
        congr 1
        change r • z = algebraMap ℚ R_192 (R_192Aug r) • z + _
        rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
        exact congrArg (fun a : R_192 => a • z) (by simpa only [add_assoc] using reconstruct r)
      _ = _ := by rw [map_add, map_smul, hds]
    fin_cases i
    · simpa [D] using congrArg Prod.fst he
    · simpa [D] using congrArg Prod.snd he
  let gen (w : List (Fin 2)) : M := w.foldr D v
  let N := Submodule.span R_192 (Set.range gen)
  have hstable (i : Fin 2) (z : M) (hz : z ∈ N) : D i z ∈ N := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      exact Submodule.subset_span ⟨i :: w, rfl⟩
    | zero => simp [D]
    | add x y _ _ hx hy =>
      have he : D i (x + y) = D i x + D i y := by fin_cases i <;> simp [D]
      rw [he]
      exact N.add_mem hx hy
    | smul r z hz ih =>
      rw [hD]
      exact N.add_mem (N.smul_mem (algebraMap ℚ R_192 (R_192Aug r)) ih) (N.smul_mem _ hz)
  refine ⟨N, ?_, (isCountablyGenerated_submodule_iff N).mpr
    ⟨Set.range gen, Set.countable_range gen, rfl⟩, Submodule.subset_span ⟨[], rfl⟩⟩
  intro x y hxy
  exact ⟨by simpa [D, hds] using hstable 0 _ hxy,
    by simpa [D, hds] using hstable 1 _ hxy⟩

end Saturation

private theorem saturated_sSup {M : Type} [AddCommGroup M] [Module R_192 M]
    (c : Set (Submodule R_192 M)) (hdir : DirectedOn (· ≤ ·) c) (hne : c.Nonempty)
    (hs : ∀ N ∈ c, Saturated N) : Saturated (sSup c) := by
  intro x y hxy
  rw [sSup_eq_iSup'] at hxy
  have := hne.to_subtype
  obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed _ hdir.directed_val).mp hxy
  have h := hs N.val N.property x y hN
  exact ⟨le_sSup N.property h.1, le_sSup N.property h.2⟩

open CategoryTheory

section Lifting

variable {H : Type} [AddCommGroup H] [Module R_192 H]

private theorem exists_global_lift (hH : FirstLetterInjective H)
    {E D : ModuleCat.{0} R_192} [Injective E] (g : E ⟶ D)
    (hlift : ∀ (Q : Type) [AddCommGroup Q] [Module R_192 Q],
      FirstLetterInjective Q → IsCountablyGenerated R_192 Q →
      ∀ f : Q →ₗ[R_192] D, ∃ l : Q →ₗ[R_192] E, g.hom.comp l = f)
    (f : H →ₗ[R_192] D) : ∃ l : H →ₗ[R_192] E, g.hom.comp l = f := by
  classical
  let fst := LinearMap.fst R_192 H E
  let snd := LinearMap.snd R_192 H E
  let Good : Set (Submodule R_192 (H × E)) := {L |
    Saturated (L.map fst) ∧
      (∀ z ∈ L, g.hom z.2 = f z.1) ∧ (∀ z ∈ L, z.1 = 0 → z.2 = 0)}
  have hbot : (⊥ : Submodule R_192 (H × E)) ∈ Good := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Submodule.map_bot]
      exact saturated_bot hH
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
      refine saturated_sSup _ (DirectedOn.mono_comp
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
  let fstM : L →ₗ[R_192] M := fstL.codRestrict M (fun z => ⟨z.val, z.property, rfl⟩)
  have hfstM : Function.Surjective fstM := by
    rintro ⟨x, ⟨z, hz, rfl⟩⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hM : M = ⊤ := by
    by_contra hMtop
    obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hMtop)
    have htf := firstLetterInjective_quotient hL.1.1
    obtain ⟨Q, hQsat, hQcg, hvQ⟩ := exists_sat_countable htf (M.mkQ v)
    let N := Q.comap M.mkQ
    have hvN : v ∈ N := hvQ
    let qN : N →ₗ[R_192] Q := (M.mkQ.comp N.subtype).codRestrict Q (fun z => z.property)
    have hqN : Function.Surjective qN := by
      rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := M.mkQ_surjective w
      exact ⟨⟨z, hw⟩, rfl⟩
    have hmono : Mono (ModuleCat.ofHom fstL) := (ModuleCat.mono_iff_injective _).mpr hfsti
    let e : H →ₗ[R_192] E :=
      (Injective.factorThru (ModuleCat.ofHom sndL) (ModuleCat.ofHom fstL)).hom
    have he (z : L) : e z.val.1 = z.val.2 :=
      congrArg (fun h : ModuleCat.of R_192 L ⟶ E => h z)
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
    let d : Q →ₗ[R_192] D :=
      ((LinearMap.ker qN).liftQ δ hδ).comp (qN.quotKerEquivOfSurjective hqN).symm.toLinearMap
    have hd : d.comp qN = δ := by
      ext z
      change (LinearMap.ker qN).liftQ δ hδ ((qN.quotKerEquivOfSurjective hqN).symm (qN z)) = δ z
      have hz : (qN.quotKerEquivOfSurjective hqN).symm (qN z) = (LinearMap.ker qN).mkQ z := by
        apply (qN.quotKerEquivOfSurjective hqN).injective
        simp
      rw [hz]
      rfl
    have hQtf : FirstLetterInjective Q := firstLetterInjective_submodule htf Q
    obtain ⟨k, hk⟩ := hlift Q hQtf hQcg d
    let e' := e.comp N.subtype + k.comp qN
    let L' := LinearMap.range (N.subtype.prod e')
    have hmap : L'.map fst = N := by
      change Submodule.map fst (LinearMap.range (N.subtype.prod e')) = N
      rw [← LinearMap.range_comp, show fst.comp (N.subtype.prod e') = N.subtype by rfl,
        N.range_subtype]
    have hL' : L' ∈ Good := by
      refine ⟨hmap ▸ ?_, ?_, ?_⟩
      · exact saturated_comap M.mkQ hQsat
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
private theorem pd_one_of_firstLetterInjective (H : Type) [AddCommGroup H] [Module R_192 H]
    (hH : FirstLetterInjective H) : HasProjectiveDimensionLE (ModuleCat.of R_192 H) 1 := by
  let X := ModuleCat.of R_192 H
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
  have hlift (Q : Type) [AddCommGroup Q] [Module R_192 Q]
      (htf : FirstLetterInjective Q) (hcg : IsCountablyGenerated R_192 Q)
      (k : Q →ₗ[R_192] ↥(cokernel q.f)) :
      ∃ l : Q →ₗ[R_192] q.J, (cokernel.π q.f).hom.comp l = k := by
    have : HasProjectiveDimensionLE (ModuleCat.of R_192 Q) 1 :=
      pd_one_of_countablyGenerated htf hcg
    obtain ⟨e', he'⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R_192 Q) hq
      (Ext.mk₀ (ModuleCat.ofHom k)) (n₁ := 1) rfl (by
        let c := (Ext.mk₀ (ModuleCat.ofHom k)).comp hq.extClass (show 0 + 1 = 1 from rfl)
        have hc := Ext.covariant_sequence_exact₃ (ModuleCat.of R_192 Q) hp c
          (n₁ := 2) rfl (Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl)
        obtain ⟨c', hc'⟩ := hc
        change c = 0
        rw [← hc', Ext.eq_zero_of_injective c', Ext.zero_comp])
    refine ⟨(Ext.homEquiv₀ e').hom, ?_⟩
    have he'' : Ext.mk₀ (Ext.homEquiv₀ e') = e' := Ext.homEquiv₀.symm_apply_apply e'
    rw [← he'', Ext.mk₀_comp_mk₀] at he'
    exact congrArg ModuleCat.Hom.hom (Ext.homEquiv₀.symm.injective he')
  obtain ⟨l, hl⟩ := exists_global_lift hH (cokernel.π q.f) hlift f.hom
  have hcomp : ModuleCat.ofHom l ≫ cokernel.π q.f = f := by
    ext z
    exact LinearMap.congr_fun hl z
  have hzero : e₀.comp hq.extClass (show 0 + 1 = 1 from rfl) = 0 := by
    rw [← he₀, ← hcomp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc, hq.comp_extClass, Ext.comp_zero] <;> rfl
  rw [hzero, Ext.zero_comp]

end DartLean.R_192

namespace DartLean

/-- The left global dimension of the Magnus algebra is 2 (DIM_000004). -/
@[dart_ring_fact]
theorem R_192_globalDimension_eq : globalDimension.{0} R_192 = 2 := by
  refine le_antisymm ?_ (two_le_globalDimension_of_not_projective_ideal R_192 (I := R_192L) ?_)
  · apply globalDimension_le_succ_of_forall_ideal R_192 1
    intro I
    apply R_192.pd_one_of_firstLetterInjective I
    intro x y h
    have hxy : R_192.letter 0 * x.val + R_192.letter 1 * y.val = 0 := congrArg Subtype.val h
    have hx := R_192.delete_pair 0 x.val y.val
    have hy := R_192.delete_pair 1 x.val y.val
    rw [hxy] at hx hy
    have hz (i : Fin 2) : R_192.delete i 0 = 0 := by
      simpa only [mul_zero, add_zero, ite_self] using R_192.delete_pair i 0 0
    exact ⟨Subtype.ext (by simpa [hz] using hx.symm), Subtype.ext (by simpa [hz] using hy.symm)⟩
  · intro h
    let : Module.Projective R_192 ↥R_192L := h
    exact R_192.R_192L_not_free
      (SemifirProjectiveFree.free_of_projective_of_fg_free P_15_R_192.1 _)

/-- The right global dimension of the Magnus algebra is 2 (DIM_000004). -/
@[dart_ring_fact]
theorem R_192_globalDimension_op_eq : globalDimension.{0} R_192ᵐᵒᵖ = 2 := by
  let e : R_192 ≃+* R_192ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (R_192.starFun a)
      invFun := fun a => R_192.starFun a.unop
      left_inv := R_192.starRing.star_involutive
      right_inv := fun a => congrArg MulOpposite.op (R_192.starRing.star_involutive a.unop)
      map_mul' := fun a b => congrArg MulOpposite.op (R_192.starRing.star_mul a b)
      map_add' := fun a b => congrArg MulOpposite.op (R_192.starRing.star_add a b) }
  rw [← globalDimension_eq_of_ringEquiv e, R_192_globalDimension_eq]

end DartLean
