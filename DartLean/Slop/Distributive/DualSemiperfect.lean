module

public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy
public import DartLean.Slop.Distributive.DistributiveQuasiDuo
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Distributive.DistributiveUniform
public import DartLean.Slop.Injectivity.Dieudonne
public import DartLean.Slop.QuasiFrobenius.CountablePerfectHelpers
public import DartLean.Slop.RingTheorems.T_100665
public import DartLean.Slop.RingTheorems.T_101013
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingTheorems.T_121

/-! # The simple summands of a distributive dual ring

Each maximal left ideal is the annihilator of a simple left ideal. The largest left ideal
disjoint from that simple ideal is two-sided and lies in exactly one maximal left ideal.
An element of its right annihilator outside that maximal ideal splits off the corresponding
factor.
-/

namespace DartLean.DistributiveDual

open CountablePerfect (exists_maximal_avoid real_of_dual)
open DistributiveUniform (exists_mul_eq_zero_of_disjoint)

variable {R : Type*} [Ring R]

abbrev ann (x : R) : Ideal R := LinearMap.ker (LinearMap.mulRight R x)

@[simp] theorem mem_ann {a x : R} : a ∈ ann x ↔ a * x = 0 := Iff.rfl

abbrev Maximal (R : Type*) [Ring R] := {M : Ideal R // M.IsMaximal}

private abbrev SplitsDisjoint (R : Type*) [Ring R] : Prop :=
  ∀ {x y : R}, Disjoint (Ideal.span {x}) (Ideal.span {y}) →
    ∃ d : R, d * x = 0 ∧ (1 - d) * y = 0

private theorem span_disjoint_of_disjoint {I K : Ideal R}
    (h : Disjoint I K) {x y : R} (hx : x ∈ I) (hy : y ∈ K) :
    Disjoint (Ideal.span {x}) (Ideal.span {y}) :=
  h.mono ((Ideal.span_singleton_le_iff_mem I).mpr hx)
    ((Ideal.span_singleton_le_iff_mem K).mpr hy)

private theorem ann_maximal_iff_span_atom {x : R} :
    (ann (x)).IsMaximal ↔ IsAtom (Ideal.span {x}) := by
  let f := LinearMap.mulRight R x
  have hr : LinearMap.range f = Ideal.span {x} := by
    ext z
    exact Ideal.mem_span_singleton'.symm
  change Ideal.IsMaximal (LinearMap.ker f) ↔ _
  rw [← hr, Ideal.isMaximal_def, ← isSimpleModule_iff_isCoatom, ← isSimpleModule_iff_isAtom]
  exact f.quotKerEquivRange.isSimpleModule_iff

private theorem eq_span_of_mem_atom {T : Ideal R} (hT : IsAtom T) {x : R} (hx : x ∈ T)
    (hx0 : x ≠ 0) : Ideal.span {x} = T := by
  refine ((Ideal.span_singleton_le_iff_mem T).mpr hx).eq_of_not_lt fun h => ?_
  exact hx0 (by simpa [hT.2 _ h] using Ideal.mem_span_singleton_self x)

private theorem mul_mem_atom_of_split (hsplit : SplitsDisjoint R) {T : Ideal R} (hT : IsAtom T)
    {x : R} (hx : x ∈ T) (y : R) : x * y ∈ T := by
  by_contra hn
  have hx0 : x ≠ 0 := fun h => hn (by simp [h])
  have hy0 : x * y ≠ 0 := fun h => hn (by simp [h])
  have hxann : (ann (x)).IsMaximal :=
    ann_maximal_iff_span_atom.mpr ((eq_span_of_mem_atom hT hx hx0).symm ▸ hT)
  have hne : ann (x * y) ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr (by simpa using hy0)
  have he : ann x = ann (x * y) := hxann.eq_of_le hne
    (fun a ha => by rw [mem_ann, ← mul_assoc, mem_ann.mp ha, zero_mul])
  have hyann : (ann (x * y)).IsMaximal := he ▸ hxann
  have hatom := ann_maximal_iff_span_atom.mp hyann
  have hdis : Disjoint T (Ideal.span {x * y}) := by
    rw [disjoint_iff_inf_le]
    refine (hatom.2 _ (lt_of_le_of_ne inf_le_right fun he => hn ?_)).le
    exact (show x * y ∈ T ⊓ Ideal.span {x * y} from he.symm ▸ Ideal.mem_span_singleton_self _).1
  obtain ⟨a, ha, hay⟩ := hsplit
    (span_disjoint_of_disjoint hdis hx (Ideal.mem_span_singleton_self (x * y)))
  exact hy0 (by simpa [sub_mul, ← mul_assoc, ha] using hay)

private theorem mul_mem_atom (hd : P_104.left R) {T : Ideal R} (hT : IsAtom T)
    {x : R} (hx : x ∈ T) (y : R) : x * y ∈ T :=
  mul_mem_atom_of_split (exists_mul_eq_zero_of_disjoint hd) hT hx y

structure Factor (M : Maximal R) where
  t : R
  t_ne : t ≠ 0
  ann_t : ann (t) = M.val
  C : Ideal R
  t_notMem : t ∉ C
  maximal_avoid : ∀ L : Ideal R, C < L → t ∈ L

theorem exists_factor (hdual : P_91.left R) (M : Maximal R) : Nonempty (Factor M) := by
  obtain ⟨t, ht, hM⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch (T_121 hdual) M.property
  obtain ⟨C, -, htC, hC⟩ := exists_maximal_avoid (H₀ := (⊥ : Ideal R)) (by simpa using ht)
  have heq : ann (t) = M.val := by
    symm
    refine M.property.eq_of_le ((Ideal.ne_top_iff_one _).mpr ?_) (fun x hx => mem_ann.mpr (hM x hx))
    simpa [mem_ann] using ht
  exact ⟨⟨t, ht, heq, C, htC, hC⟩⟩

namespace Factor

variable {M N : Maximal R}

abbrev T (F : Factor M) : Ideal R := Ideal.span {F.t}

theorem atom (F : Factor M) : IsAtom F.T :=
  ann_maximal_iff_span_atom.mp (F.ann_t ▸ M.property)

theorem disjoint (F : Factor M) : Disjoint F.C F.T := by
  rw [disjoint_iff_inf_le]
  exact (F.atom.2 _ (lt_of_le_of_ne inf_le_right fun h =>
    F.t_notMem ((show F.t ∈ F.C ⊓ F.T from h.symm ▸
      (Ideal.mem_span_singleton_self F.t : F.t ∈ F.T)).1))).le

private theorem le_C_of_split (F : Factor M) (hsplit : SplitsDisjoint R)
    {I : Ideal R} (hI : Disjoint I F.T) : I ≤ F.C := by
  by_contra h
  have hlt : F.C < F.C ⊔ I := lt_of_le_of_ne le_sup_left fun heq =>
    h (heq ▸ (le_sup_right : I ≤ F.C ⊔ I))
  obtain ⟨c, hc, i, hi, hci⟩ := Submodule.mem_sup.mp (F.maximal_avoid _ hlt)
  obtain ⟨d, hdi, hdt⟩ := hsplit
    (span_disjoint_of_disjoint hI hi (Ideal.mem_span_singleton_self F.t))
  have hdc : d * c = F.t := by
    rw [sub_mul, one_mul, sub_eq_zero] at hdt
    rw [hdt, ← hci, mul_add, hdi, add_zero]
  exact F.t_notMem (hdc ▸ F.C.mul_mem_left d hc)

theorem le_C (F : Factor M) (hd : P_104.left R) {I : Ideal R} (hI : Disjoint I F.T) : I ≤ F.C :=
  F.le_C_of_split (exists_mul_eq_zero_of_disjoint hd) hI

private theorem twoSided_of_split (F : Factor M) (hsplit : SplitsDisjoint R) : F.C.IsTwoSided := by
  constructor
  intro x r hx
  let f := LinearMap.mulRight R r
  have hj : Disjoint (Submodule.map f F.C) F.T := by
    rw [Submodule.disjoint_def]
    rintro z ⟨x, hx, rfl⟩ hz
    obtain ⟨a, ha, hz'⟩ := hsplit
      (span_disjoint_of_disjoint F.disjoint hx hz)
    change (1 - a) * (x * r) = 0 at hz'
    change x * r = 0
    simpa [sub_mul, ← mul_assoc, ha] using hz'
  exact F.le_C_of_split hsplit hj ⟨x, hx, rfl⟩

theorem twoSided (F : Factor M) (hd : P_104.left R) : F.C.IsTwoSided :=
  F.twoSided_of_split (exists_mul_eq_zero_of_disjoint hd)

theorem complement (F : Factor M) (hdual : P_91.left R) :
    ∃ y : R, ∀ x, x * y = 0 ↔ x ∈ F.C :=
  real_of_dual hdual F.t_notMem F.maximal_avoid

private theorem le_maximal_of_split (F : Factor M) (hsplit : SplitsDisjoint R) : F.C ≤ M.val := by
  let := F.twoSided_of_split hsplit
  intro x hx
  have hxt : x * F.t = 0 := Submodule.disjoint_def.mp F.disjoint _ (F.C.mul_mem_right _ hx)
    (F.T.mul_mem_left _ (Ideal.mem_span_singleton_self _))
  rw [← F.ann_t]
  simpa [mem_ann] using hxt

theorem le_maximal (F : Factor M) (hd : P_104.left R) : F.C ≤ M.val :=
  F.le_maximal_of_split (exists_mul_eq_zero_of_disjoint hd)

private theorem disjoint_of_ne_of_quasiDuo (F : Factor M) (G : Factor N) (hqd : P_96.left R)
    (h : M ≠ N) : Disjoint F.T G.T := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  by_contra hx0
  have he : F.T = G.T := (eq_span_of_mem_atom F.atom hx hx0).symm.trans
    (eq_span_of_mem_atom G.atom hx' hx0)
  have ht : F.t ∈ G.T := he ▸ (Ideal.mem_span_singleton_self _ : F.t ∈ F.T)
  have hs : G.t ∈ F.T := he.symm ▸ (Ideal.mem_span_singleton_self _ : G.t ∈ G.T)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp ht
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hs
  apply h
  apply Subtype.ext
  apply le_antisymm
  · intro c hc
    have hc' : c * b * F.t = 0 := by
      have hh := hqd _ M.property c hc b
      rw [← F.ann_t] at hh
      exact mem_ann.mp hh
    rw [← G.ann_t]
    simpa [mem_ann, ← hb, ← mul_assoc] using hc'
  · intro c hc
    have hc' : c * a * G.t = 0 := by
      have hh := hqd _ N.property c hc a
      rw [← G.ann_t] at hh
      exact mem_ann.mp hh
    rw [← F.ann_t]
    simpa [mem_ann, ← ha, ← mul_assoc] using hc'

theorem disjoint_of_ne (F : Factor M) (G : Factor N) (hd : P_104.left R)
    (h : M ≠ N) : Disjoint F.T G.T :=
  F.disjoint_of_ne_of_quasiDuo G (DistributiveQuasiDuo.P_96_left_of_P_104_left hd) h

/-- If multiplication by `y` has kernel `C`, its image is an essential extension of `T`. -/
private theorem disjoint_span_of_disjoint_of_split (F : Factor M) (hsplit : SplitsDisjoint R)
    {I : Ideal R} {y : R} (hI : Disjoint I F.T)
    (hy : ∀ x, x * y = 0 ↔ x ∈ F.C) : Disjoint I (Ideal.span {y}) := by
  let L : Ideal R := Submodule.comap (LinearMap.mulRight R y) I
  have htL : F.t ∉ L := by
    intro ht
    have hty0 : F.t * y ≠ 0 := fun h => F.t_notMem ((hy _).mp h)
    exact hty0 (Submodule.disjoint_def.mp hI _
      (show F.t * y ∈ I from ht)
      (mul_mem_atom_of_split hsplit F.atom (Ideal.mem_span_singleton_self _) y))
  have hCL : F.C ≤ L := fun x hx => by
    change x * y ∈ I
    rw [(hy _).mpr hx]
    exact I.zero_mem
  rw [Submodule.disjoint_def]
  intro z hz hzy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hzy
  exact (hy c).mpr ((hCL.eq_of_not_lt fun h => htL (F.maximal_avoid L h)).symm ▸
    (show c ∈ L from hz))

theorem disjoint_span_of_disjoint (F : Factor M) (hd : P_104.left R)
    {I : Ideal R} {y : R} (hI : Disjoint I F.T) (hy : ∀ x, x * y = 0 ↔ x ∈ F.C) :
    Disjoint I (Ideal.span {y}) :=
  F.disjoint_span_of_disjoint_of_split (exists_mul_eq_zero_of_disjoint hd) hI hy

private theorem eq_of_le_of_split (F : Factor M) (G : Factor N) (hsplit : SplitsDisjoint R)
    (hqd : P_96.left R) (hdual : P_91.left R)
    (hC : F.C ≤ N.val) : M = N := by
  by_contra hne
  obtain ⟨y, hy⟩ := F.complement hdual
  have hdis := F.disjoint_span_of_disjoint_of_split hsplit
    (F.disjoint_of_ne_of_quasiDuo G hqd hne).symm hy
  obtain ⟨a, ha, hay⟩ := hsplit hdis
  have haN : a ∈ N.val := by rw [← G.ann_t]; exact mem_ann.mpr ha
  have hayN : 1 - a ∈ N.val := hC ((hy _).mp hay)
  exact N.property.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using N.val.add_mem hayN haN))

/-- The selected maximal left ideal is the only one containing `C`. -/
theorem eq_of_le (F : Factor M) (G : Factor N) (hd : P_104.left R) (hdual : P_91.left R)
    (hC : F.C ≤ N.val) : M = N :=
  F.eq_of_le_of_split G (exists_mul_eq_zero_of_disjoint hd)
    (DistributiveQuasiDuo.P_96_left_of_P_104_left hd) hdual hC

/-- The left ideal of right annihilators of `C`. -/
def rightAnn (F : Factor M) (hd : P_104.left R) : Ideal R where
  carrier := {y | ∀ c ∈ F.C, c * y = 0}
  zero_mem' := by simp
  add_mem' ha hb c hc := by rw [mul_add, ha c hc, hb c hc, add_zero]
  smul_mem' r y hy c hc := by
    let := F.twoSided hd
    change c * (r * y) = 0
    rw [← mul_assoc, hy _ (F.C.mul_mem_right r hc)]

theorem rightAnn_twoSided (F : Factor M) (hd : P_104.left R) : (F.rightAnn hd).IsTwoSided := by
  constructor
  intro y r hy c hc
  rw [← mul_assoc, show c * y = 0 from hy c hc, zero_mul]

theorem disjoint_rightAnn (F : Factor M) (hd : P_104.left R) (hdual : P_91.left R) :
    Disjoint F.C (F.rightAnn hd) := by
  obtain ⟨y, hy⟩ := F.complement hdual
  have hdis := F.disjoint_span_of_disjoint hd F.disjoint hy
  rw [Submodule.disjoint_def]
  intro x hx hann
  obtain ⟨a, ha, hy0⟩ := exists_mul_eq_zero_of_disjoint hd
    (span_disjoint_of_disjoint hdis hx (Ideal.mem_span_singleton_self y))
  have hax : (1 - a) * x = 0 := hann _ ((hy _).mp hy0)
  rw [sub_mul, one_mul, ha, sub_zero] at hax
  exact hax

theorem rightAnn_le_of_ne (F : Factor M) (G : Factor N) (hd : P_104.left R)
    (hdual : P_91.left R) (hne : M ≠ N) : F.rightAnn hd ≤ G.C := by
  have hle : G.T ≤ F.C := F.le_C hd (F.disjoint_of_ne G hd hne).symm
  exact G.le_C hd ((F.disjoint_rightAnn hd hdual).symm.mono_right hle)

theorem exists_idempotent (F : Factor M) (hd : P_104.left R) (hdual : P_91.left R)
    (h : ¬ F.rightAnn hd ≤ M.val) :
    ∃ e : R, IsIdempotentElem e ∧ e ∈ F.rightAnn hd ∧ 1 - e ∈ F.C := by
  have htop : F.C ⊔ F.rightAnn hd = ⊤ := by
    by_contra hn
    obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal _ hn
    let n : Maximal R := ⟨N, hN⟩
    obtain ⟨G⟩ := exists_factor hdual n
    have he := F.eq_of_le G hd hdual ((le_sup_left : F.C ≤ F.C ⊔ F.rightAnn hd).trans hle)
    exact h (he ▸ (le_sup_right.trans hle : F.rightAnn hd ≤ n.val))
  obtain ⟨c, hc, e, he, hce⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
  have hce0 : c * e = 0 := he _ hc
  exact ⟨e, by
    change e * e = e
    calc
      e * e = (c + e) * e := by rw [add_mul, hce0, zero_add]
      _ = e := by rw [hce, one_mul], he,
    by simpa [← hce] using hc⟩

end Factor

noncomputable def factor (hdual : P_91.left R) (M : Maximal R) : Factor M :=
  Classical.choice (exists_factor hdual M)

private theorem finite_of_rightAnn (hd : P_104.left R) (hdual : P_91.left R)
    (hs : ∀ M : Maximal R, ¬ (factor hdual M).rightAnn hd ≤ M.val) :
    Finite (Maximal R) := by
  classical
  let A (M : Maximal R) := (factor hdual M).rightAnn hd
  have htop : (⨆ M, A M) = ⊤ := by
    by_contra hn
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hn
    exact hs ⟨M, hM⟩ ((le_iSup A ⟨M, hM⟩).trans hle)
  obtain ⟨S, hS⟩ := Submodule.mem_iSup_iff_exists_finset.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
  have hall (M : Maximal R) : M ∈ S := by
    by_contra hn
    have hle : (⨆ N ∈ S, A N) ≤ M.val := by
      refine iSup₂_le fun N hN => ?_
      exact ((factor hdual N).rightAnn_le_of_ne (factor hdual M) hd hdual
        (fun h => hn (h ▸ hN))).trans ((factor hdual M).le_maximal hd)
    exact M.property.ne_top ((Ideal.eq_top_iff_one _).mpr (hle hS))
  exact Finite.of_injective (fun M => (⟨M, hall M⟩ : {M // M ∈ S})) fun _ _ h =>
    congrArg Subtype.val h

private theorem eq_zero_of_forall_mem_C (hsplit : SplitsDisjoint R) (hdual : P_91.left R)
    {x : R} (hx : ∀ M : Maximal R, x ∈ (factor hdual M).C) : x = 0 := by
  by_contra hx0
  have hn : ann x ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr (by simpa using hx0)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hn
  let F := factor hdual ⟨M, hM⟩
  obtain ⟨d, hdx, hdt⟩ := hsplit
    (span_disjoint_of_disjoint F.disjoint (hx ⟨M, hM⟩) (Ideal.mem_span_singleton_self F.t))
  have hd : d ∈ M := hle (mem_ann.mpr hdx)
  have hc : 1 - d ∈ (⟨M, hM⟩ : Maximal R).val :=
    F.ann_t ▸ (mem_ann.mpr hdt : 1 - d ∈ ann F.t)
  exact (Ideal.ne_top_iff_one _).mp hM.ne_top (by simpa using M.add_mem hc hd)

/-- The kernels of the local factors separate points. For distinct maximal left ideals
`M, N`, some element outside `M` vanishes in every factor whose maximal ideal avoids a
fixed element outside `N`. -/
public theorem exists_separating_local_kernels (hqd : P_96.left R)
    (hdual : P_91.left R)
    (hsplit : ∀ {x y : R}, Disjoint (Ideal.span {x}) (Ideal.span {y}) →
      ∃ d : R, d * x = 0 ∧ (1 - d) * y = 0) :
    ∃ C : {M : Ideal R // M.IsMaximal} → Ideal R,
      (∀ M, (C M).IsTwoSided) ∧ (∀ M, C M ≤ M.val) ∧
      (∀ x, (∀ M, x ∈ C M) → x = 0) ∧
      ∀ M N : {M : Ideal R // M.IsMaximal}, M ≠ N →
        ∃ d ∉ N.val, ∃ c ∉ M.val, ∀ P, d ∉ P.val → c ∈ C P := by
  let F := factor hdual
  refine ⟨fun M => (F M).C, fun M => (F M).twoSided_of_split hsplit,
    fun M => (F M).le_maximal_of_split hsplit, fun _ hx => eq_zero_of_forall_mem_C hsplit hdual hx,
    ?_⟩
  intro M N hMN
  have hNM : ¬ (F N).C ≤ M.val := fun h =>
    hMN ((F N).eq_of_le_of_split (F M) hsplit hqd hdual h).symm
  obtain ⟨c, hc, hcM⟩ := not_le_iff_exists_mem_notMem.mp hNM
  obtain ⟨y, hy⟩ := (F N).complement hdual
  have hdis := (F N).disjoint_span_of_disjoint_of_split hsplit (F N).disjoint hy
  obtain ⟨d, hdc, hdy⟩ := hsplit
    (hdis.mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hc))
  have hdN : d ∉ N.val := fun h =>
    N.property.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa using N.val.add_mem h ((F N).le_maximal_of_split hsplit ((hy _).mp hdy))))
  refine ⟨d, hdN, c, hcM, fun P hdP => ?_⟩
  have htop : (F P).C ⊔ Ideal.span {d} = ⊤ := by
    by_contra hn
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hn
    have he := (F P).eq_of_le_of_split (F ⟨Q, hQ⟩) hsplit hqd hdual (le_sup_left.trans hle)
    exact hdP (he.symm ▸ (show d ∈ (⟨Q, hQ⟩ : Maximal R).val from
      hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self d))))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (htop ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  let := (F P).twoSided_of_split hsplit
  have he : u * c = c := calc
    u * c = (u + r * d) * c := by rw [add_mul, mul_assoc, hdc, mul_zero, add_zero]
    _ = c := by rw [huv, one_mul]
  exact he ▸ (F P).C.mul_mem_right c hu

private theorem finite_of_uniformDim (hd : P_104.left R) (hdual : P_91.left R)
    (h85 : P_85.left R) : Finite (Maximal R) := by
  by_contra hn
  let : Infinite (Maximal R) := not_finite_iff_infinite.mp hn
  let m := Infinite.natEmbedding (Maximal R)
  let F (i : ℕ) := factor hdual (m i)
  apply h85
  refine ⟨fun i => (F i).T, fun i => (F i).atom.ne_bot, fun i => ?_⟩
  refine (F i).disjoint.symm.mono_right (iSup₂_le fun j hji => ?_)
  exact (F i).le_C hd ((F i).disjoint_of_ne (F j) hd
    (fun h => hji (m.injective h).symm)).symm

private theorem finite_of_rightUniformDim (hd : P_104.left R) (hdual : P_91.left R)
    (h85 : P_85.right R) : Finite (Maximal R) := by
  by_contra hn
  let : Infinite (Maximal R) := not_finite_iff_infinite.mp hn
  let m := Infinite.natEmbedding (Maximal R)
  let F (i : ℕ) := factor hdual (m i)
  let A (i : ℕ) : Ideal Rᵐᵒᵖ := Dieudonne.opOfTwoSided ((F i).rightAnn hd) fun x hx r => by
    let := (F i).rightAnn_twoSided hd
    exact Ideal.mul_mem_right r _ hx
  let C (i : ℕ) : Ideal Rᵐᵒᵖ := Dieudonne.opOfTwoSided (F i).C fun x hx r => by
    let := (F i).twoSided hd
    exact Ideal.mul_mem_right r _ hx
  have hA (i : ℕ) : A i ≠ ⊥ := by
    obtain ⟨y, hy⟩ := (F i).complement hdual
    have hm : MulOpposite.op y ∈ A i := fun c hc => (hy c).mpr hc
    intro he
    have hy0 : y = 0 := MulOpposite.op_injective (by simpa [he] using hm)
    exact (F i).t_notMem ((hy _).mp (by simp [hy0]))
  apply h85
  refine ⟨A, hA, fun i => ?_⟩
  have hdis : Disjoint (A i) (C i) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    exact MulOpposite.unop_injective ((Submodule.disjoint_def.mp
      ((F i).disjoint_rightAnn hd hdual).symm) x.unop hx hx')
  refine hdis.mono_right (iSup₂_le fun j hji x hx => ?_)
  exact (F j).rightAnn_le_of_ne (F i) hd hdual (fun h => hji (m.injective h)) hx

private theorem rightAnn_of_finite (hd : P_104.left R) (hdual : P_91.left R)
    [Finite (Maximal R)] (M : Maximal R) : ¬ (factor hdual M).rightAnn hd ≤ M.val := by
  classical
  let F := factor hdual M
  have hsep (N : Maximal R) (hNM : N ≠ M) : ∃ a : R, a ∈ (factor hdual N).C ∧ 1 - a ∈ M.val := by
    have htop : (factor hdual N).C ⊔ M.val = ⊤ := by
      by_contra hn
      have he := M.property.eq_of_le hn le_sup_right
      exact hNM ((factor hdual N).eq_of_le F hd hdual (he ▸ le_sup_left))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
    exact ⟨a, ha, by simpa [← hab] using hb⟩
  let := Fintype.ofFinite (Maximal R)
  let S := (Finset.univ : Finset (Maximal R)).erase M
  choose a ha ha1 using fun N : {N // N ∈ S} => hsep N (Finset.ne_of_mem_erase N.property)
  let L : List R := S.attach.toList.map a
  let y := L.prod
  have hy1 : 1 - y ∈ M.val := QuasiDuoKaschACCP.one_sub_prod_mem _ fun v hv => by
    obtain ⟨N, -, rfl⟩ := List.mem_map.mp hv
    exact ha1 N
  have hyN (N : Maximal R) (hNM : N ≠ M) : y ∈ (factor hdual N).C := by
    let := (factor hdual N).twoSided hd
    let n : {N // N ∈ S} := ⟨N, by simp [S, hNM]⟩
    exact QuasiDuoKaschACCP.prod_mem (fun _ hx r => Ideal.mul_mem_right r _ hx) _
      ⟨a n, List.mem_map.mpr ⟨n, by simp, rfl⟩, ha n⟩
  intro hle
  have hy : y ∈ F.rightAnn hd := by
    intro c hc
    exact eq_zero_of_forall_mem_C (exists_mul_eq_zero_of_disjoint hd) hdual fun N => by
      by_cases h : N = M
      · subst N
        let := F.twoSided hd
        exact F.C.mul_mem_right y hc
      · exact (factor hdual N).C.mul_mem_left c (hyN N h)
  exact M.property.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using M.val.add_mem hy1 (hle hy)))

private theorem semiperfect_of_rightAnn (hd : P_104.left R) (hdual : P_91.left R)
    (hs : ∀ M : Maximal R, ¬ (factor hdual M).rightAnn hd ≤ M.val) : P_25 R := by
  classical
  let := finite_of_rightAnn hd hdual hs
  let := Fintype.ofFinite (Maximal R)
  have hj : ∀ x : R, (∀ M : Maximal R, x ∈ M.val) → x ∈ Ring.jacobson R := by
    intro x hx
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact Submodule.mem_sInf.mpr fun M hM => hx ⟨M, hM⟩
  refine ⟨KaschPInjSocle.P_24_of_finite_maximal' Subtype.val Subtype.property hj, ?_⟩
  refine P25.liftRad_iff.mpr fun x hx => ?_
  choose e he heA heC using fun M : Maximal R => (factor hdual M).exists_idempotent hd hdual (hs M)
  let S := (Finset.univ : Finset (Maximal R)).filter fun M => x ∉ M.val
  have heCN {M N : Maximal R} (hne : M ≠ N) : e M ∈ (factor hdual N).C :=
    (factor hdual M).rightAnn_le_of_ne (factor hdual N) hd hdual hne (heA M)
  have horth {M N : Maximal R} (hne : M ≠ N) : e M * e N = 0 := heA N _ (heCN hne)
  refine ⟨∑ M ∈ S, e M, ?_, hj _ fun M => ?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single M]
    · exact (he M).eq
    · exact fun N _ hNM => horth (Ne.symm hNM)
    · exact fun h => (h hM).elim
  · let Q := M.val
    have hsum : ∑ N ∈ S.erase M, e N ∈ Q :=
      Q.sum_mem fun N hN => (factor hdual M).le_maximal hd (heCN (Finset.ne_of_mem_erase hN))
    by_cases hM : x ∈ Q
    · have hnot : M ∉ S := by simpa [S, Q] using hM
      rw [Finset.erase_eq_of_notMem hnot] at hsum
      exact Q.sub_mem hsum hM
    · have hmem : M ∈ S := by simpa [S, Q] using hM
      let : Q.IsTwoSided := ⟨fun {z} r hz =>
        DistributiveQuasiDuo.P_96_left_of_P_104_left hd Q M.property _ hz _⟩
      have hmax : Q.IsMaximal := M.property
      have htop : Q ⊔ Ideal.span {x} = ⊤ :=
        hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hM
          (h.symm ▸ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x) : x ∈ Q ⊔ Ideal.span {x})))
      obtain ⟨q, hq, z, hz, heq⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hqmul := Q.mul_mem_right (x - 1) hq
      have hxmul := Q.mul_mem_left a (show x * x - x ∈ Q from
        Submodule.mem_sInf.mp (Ring.jacobson_eq_sInf_isMaximal (R := R) ▸ hx) Q M.property)
      have hxsub : x - 1 ∈ Q := by
        have h := Q.add_mem hqmul hxmul
        have he' : q * (x - 1) + a * (x * x - x) = x - 1 := by
          calc
            _ = (q + a * x) * (x - 1) := by noncomm_ring
            _ = x - 1 := by rw [heq, one_mul]
        rwa [he'] at h
      have he1 : 1 - e M ∈ Q := (factor hdual M).le_maximal hd (heC M)
      have hex : e M - x ∈ Q := by
        convert Q.neg_mem (Q.add_mem he1 hxsub) using 1; abel
      rw [← Finset.sum_erase_add _ _ hmem, add_sub_assoc]
      exact Q.add_mem hsum hex

/-- Finite left uniform dimension makes the right annihilators of the complementary ideals cover
all maximal ideals. -/
public theorem semiperfect_of_uniformDim (hd : P_104.left R) (hdual : P_91.left R)
    (h85 : P_85.left R ∨ P_85.right R) : P_25 R := by
  let : Finite (Maximal R) := h85.elim (finite_of_uniformDim hd hdual)
    (finite_of_rightUniformDim hd hdual)
  exact semiperfect_of_rightAnn hd hdual (rightAnn_of_finite hd hdual)

/-- It suffices that the radical annihilate the simple left ideals on the right. -/
theorem semiperfect_of_radical_annihilating_atoms (hd : P_104.left R) (hdual : P_91.left R)
    (hJ : ∀ (T : Ideal R), IsAtom T → ∀ t ∈ T, ∀ y ∈ Ring.jacobson R, t * y = 0) : P_25 R := by
  refine semiperfect_of_rightAnn hd hdual fun M hle => ?_
  let F := factor hdual M
  obtain ⟨y, hy⟩ := F.complement hdual
  have hyA : y ∈ F.rightAnn hd := fun c hc => (hy c).mpr hc
  have hyJ : y ∈ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine Submodule.mem_sInf.mpr fun N hN => ?_
    let n : Maximal R := ⟨N, hN⟩
    by_cases h : M = n
    · change y ∈ n.val
      rw [← h]
      exact hle hyA
    · exact (factor hdual n).le_maximal hd (F.rightAnn_le_of_ne (factor hdual n) hd hdual h hyA)
  exact F.t_notMem ((hy _).mp (hJ F.T F.atom F.t (Ideal.mem_span_singleton_self _) y hyJ))

private def atomMulRight (hd : P_104.left R) {T : Ideal R} (hT : IsAtom T) (y : R) : T →ₗ[R] T :=
  LinearMap.codRestrict T ((LinearMap.mulRight R y).comp T.subtype) fun t =>
    mul_mem_atom hd hT t.property y

/-- A nilpotent operator on a simple left ideal cannot be right multiplication by a
nonzero action of a ring element. -/
public theorem semiperfect_of_nil_radical (hd : P_104.left R) (hdual : P_91.left R)
    (hnil : P_22 R) : P_25 R := by
  refine semiperfect_of_radical_annihilating_atoms hd hdual fun T hT t ht y hy => ?_
  let : IsSimpleModule R T := isSimpleModule_iff_isAtom.mpr hT
  let f := atomMulRight hd hT y
  by_contra ht0
  have hf : f ≠ 0 := by
    intro h
    apply ht0
    have H := congrArg Subtype.val (DFunLike.congr_fun h (⟨t, ht⟩ : T))
    change t * y = 0 at H
    exact H
  have hi := LinearMap.injective_of_ne_zero hf
  have hpow (n : ℕ) (u : T) : (u : R) * y ^ n = 0 → u = 0 := by
    induction n generalizing u with
    | zero => intro h; exact Subtype.ext (by simpa using h)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc]
      intro h
      exact hi (show f u = f 0 from (ih (f u) h).trans (map_zero f).symm)
  obtain ⟨n, hn⟩ := hnil y hy
  have ht' : (⟨t, ht⟩ : T) = 0 := hpow n _ (by simp [hn])
  exact ht0 (by simp [show t = 0 from congrArg Subtype.val ht'])

/-- If a radical element acted nontrivially on a simple left ideal, the inverse action would
extend by simple-injectivity. Then right multiplication by an element of the form `1 - y * c`,
which is a unit, would kill that ideal. -/
public theorem semiperfect_of_simpleInjective (hd : P_104.left R) (hdual : P_91.left R)
    (hsi : P_107.left R) : P_25 R := by
  refine semiperfect_of_radical_annihilating_atoms hd hdual fun T hT t ht y hy => ?_
  let : IsSimpleModule R T := isSimpleModule_iff_isAtom.mpr hT
  let f := atomMulRight hd hT y
  by_contra ht0
  have hf : f ≠ 0 := by
    intro h
    apply ht0
    have H := congrArg Subtype.val (DFunLike.congr_fun h (⟨t, ht⟩ : T))
    change t * y = 0 at H
    exact H
  let e := LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)
  let g : T →ₗ[R] R := T.subtype ∘ₗ e.symm.toLinearMap
  have hg : IsSimpleModule R (LinearMap.range g) := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top,
      Submodule.range_subtype]
    infer_instance
  obtain ⟨q, hq⟩ := hsi T g hg
  have hqmul (z : R) : q z = z * q 1 := by
    simpa [smul_eq_mul] using q.map_smul z (1 : R)
  have he : e ⟨t, ht⟩ = ⟨t * y, mul_mem_atom hd hT ht y⟩ := rfl
  have hqt : (t * y) * q 1 = t := by
    rw [← hqmul, hq _ (mul_mem_atom hd hT ht y)]
    change (↑(e.symm ⟨t * y, mul_mem_atom hd hT ht y⟩) : R) = t
    rw [← he, LinearEquiv.symm_apply_apply]
  have hu : IsUnit (1 - y * q 1) := by
    have hu := (mem_jacobson_iff_isUnit.mp hy) (-1) (q 1)
    simpa [sub_eq_add_neg] using hu
  have hz : t * (1 - y * q 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hqt, sub_self]
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hz
  have ht' : t = 0 := by
    simpa [mul_assoc] using congrArg (fun z : R => z * (↑(u⁻¹) : R)) hz
  exact ht0 (by simp [ht'])

end DartLean.DistributiveDual

namespace DartLean.DistributiveDual

/-- A minimal left ideal of a left distributive ring is two-sided. -/
public theorem atom_isTwoSided {R : Type*} [Ring R] (hd : P_104.left R) {T : Ideal R} (hT : IsAtom T) :
    T.IsTwoSided :=
  ⟨fun _ hx => mul_mem_atom hd hT hx _⟩

/-- A chosen nonzero generator of a minimal left ideal can serve as the simple generator of a
factor. -/
private theorem exists_factor_of_generator {R : Type*} [Ring R] {s : R}
    (hs : IsAtom (Ideal.span {s} : Ideal R)) :
    ∃ (M : Maximal R) (F : Factor M), F.t = s := by
  have hs0 : s ≠ 0 := fun h => hs.ne_bot (Ideal.span_singleton_eq_bot.mpr h)
  let M : Maximal R := ⟨ann s, ann_maximal_iff_span_atom.mpr hs⟩
  obtain ⟨C, -, hsC, hC⟩ := CountablePerfect.exists_maximal_avoid
    (H₀ := (⊥ : Ideal R)) (by simpa using hs0)
  exact ⟨M, ⟨s, hs0, rfl, C, hsC, hC⟩, rfl⟩

/-- The radical-annihilation criterion for semiperfectness. -/
public theorem semiperfect_of_jacobson_kills_atoms {R : Type*} [Ring R]
    (hd : P_104.left R) (hdual : P_91.left R)
    (hJ : ∀ (T : Ideal R), IsAtom T → ∀ t ∈ T, ∀ y ∈ Ring.jacobson R, t * y = 0) : P_25 R :=
  semiperfect_of_radical_annihilating_atoms hd hdual hJ

/-- A generator of a minimal left ideal lying in the right socle is fixed by the central
idempotent of a local factor. Elements with equal quotient images have equal products with
that idempotent. -/
public theorem exists_local_projection {R : Type u} [Ring R]
    (hd : P_104.left R) (hdual : P_91.left R) {s : R}
    (hs : IsAtom (Ideal.span {s} : Ideal R)) (hsoc : MulOpposite.op s ∈ Ring.socle Rᵐᵒᵖ) :
    ∃ (e : R) (B : Type u) (_ : Ring B) (_ : IsLocalRing B) (π : R →+* B),
      IsIdempotentElem e ∧ e ∈ Set.center R ∧ e * s = s ∧ Function.Surjective π ∧
        ∀ x y, π x = π y → e * x = e * y := by
  obtain ⟨M, F, hFs⟩ := exists_factor_of_generator hs
  have hn : ¬ F.rightAnn hd ≤ M.val := by
    intro hle
    obtain ⟨y, hy⟩ := F.complement hdual
    have hyA : y ∈ F.rightAnn hd := fun c hc => (hy c).mpr hc
    have hyJ : y ∈ Ring.jacobson R := by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      refine Submodule.mem_sInf.mpr fun N hN => ?_
      let n : Maximal R := ⟨N, hN⟩
      by_cases h : M = n
      · change y ∈ n.val
        rw [← h]
        exact hle hyA
      · exact (factor hdual n).le_maximal hd (F.rightAnn_le_of_ne (factor hdual n) hd hdual h hyA)
    have hsy : s * y = 0 :=
      MulOpposite.op_injective (jacobson_mul_socle_eq_zero
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hyJ) hsoc)
    exact F.t_notMem ((hy _).mp (hFs.symm ▸ hsy))
  obtain ⟨e, he, heA, heC⟩ := F.exists_idempotent hd hdual hn
  let : F.C.IsTwoSided := F.twoSided hd
  let : (F.rightAnn hd).IsTwoSided := F.rightAnn_twoSided hd
  have orth (x y : R) (hx : x ∈ F.C) (hy : y ∈ F.rightAnn hd) : y * x = 0 :=
    (F.disjoint_rightAnn hd hdual).le_bot ⟨F.C.mul_mem_left y hx, (F.rightAnn hd).mul_mem_right x hy⟩
  have hc : e ∈ Set.center R := Semigroup.mem_center_iff.mpr fun a => by
    have h1 := heA ((1 - e) * a) (F.C.mul_mem_right a heC)
    have h2 := orth (1 - e) (e * a) heC ((F.rightAnn hd).mul_mem_right a heA)
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h1
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact h1.trans h2.symm
  have hes : e * s = s := by
    have hsU : s ∈ F.T := hFs ▸ Ideal.mem_span_singleton_self F.t
    have hz : (1 - e) * s = 0 :=
      F.disjoint.le_bot ⟨F.C.mul_mem_right s heC, F.T.mul_mem_left _ hsU⟩
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hz
  let B := R ⧸ F.C
  let π := Ideal.Quotient.mk F.C
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let N := M.val.map π
  have : M.val.IsMaximal := M.property
  have : N.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ
    (by rw [Ideal.mk_ker]; exact F.le_maximal hd)
  have hnM : N.comap π = M.val := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (F.le_maximal hd)]
  have huniq (P : Ideal B) (hP : P.IsMaximal) : P = N := by
    have hmax := Ideal.comap_isMaximal_of_surjective (f := π) hπ (K := P)
    let p : Maximal R := ⟨P.comap π, hmax⟩
    have hle : F.C ≤ p.val := fun x hx => by
      change π x ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.zero_mem
    have heq : p.val = M.val := congrArg Subtype.val
      (F.eq_of_le (factor hdual p) hd hdual hle).symm
    exact Ideal.comap_injective_of_surjective π hπ (heq.trans hnM.symm)
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
    (fun h => M.property.ne_top (top_le_iff.mp (h ▸ F.le_maximal hd)))
  have : IsLocalRing B :=
    LocalQuasiDuoMcCoy.isLocalRing_of_forall_isMaximal_eq N (fun x hx y => by
      obtain ⟨a, rfl⟩ := hπ x
      obtain ⟨b, rfl⟩ := hπ y
      rw [← map_mul]
      change a * b ∈ N.comap π
      rw [hnM]
      have ha : a ∈ N.comap π := hx
      rw [hnM] at ha
      exact DistributiveQuasiDuo.P_96_left_of_P_104_left hd M.val M.property a ha b) huniq
  refine ⟨e, B, inferInstance, inferInstance, π, he, hc, hes, hπ, fun x y h => ?_⟩
  have hz : e * (x - y) = 0 := orth (x - y) e (Ideal.Quotient.eq.mp h) heA
  rwa [mul_sub, sub_eq_zero] at hz

end DartLean.DistributiveDual
