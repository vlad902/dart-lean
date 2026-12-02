module

public import DartLean.Slop.RingTheorems.T_101386.RankOne
public import DartLean.Slop.RingTheorems.T_100168
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Distributive.SerialRightACCP
public import DartLean.Slop.QuasiFrobenius.PFRing
public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.Socle.VRingRightNonsingularHelpers

@[expose] public section

namespace DartLean

/-! # Semiperfectness and opposite-side Kasch under duality and ACCP

In a left dual ring the kernels of the rank-one maps on the left socle are realized by right
multiplication. If a simple type occurs in no simple idempotent column of the socle, each kernel
of that type is realized by a radical element: a nonradical Peirce block is an isomorphism between
local summands and would exhibit the required column. The descending series of rank-one images
then has a stable nonzero term, giving a strictly ascending chain of principal right ideals.

Thus every simple type occurs as an entire column. Counting the finitely many local idempotent
types shows that each column is simple, so the Kasch–ACCP criterion applies. Conversely, left
duality and right Kasch imply semiperfectness.

This equivalence strengthens the forward implication. No published source for the
forward proof is known; the proof is this project's own.
-/

namespace DualACCP

open MulOpposite ContKasch

variable {R : Type*} [Ring R]

local notation "S" => Ring.socle R
local notation "J" => Ring.jacobson R

private abbrev mulR (t : R) : R →ₗ[R] R := LinearMap.toSpanSingleton R R t

private abbrev column (t : R) : Ideal R := ((mulR t).comp (S).subtype).range

private theorem col_mem {x t : R} : x ∈ column t ↔ ∃ y ∈ S, y * t = x := by
  exact ⟨fun ⟨y, hy⟩ => ⟨y.val, y.property, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

private theorem socle_mul_mem {x : R} (hx : x ∈ S) (y : R) : x * y ∈ S :=
  map_socle_le (mulR y) ⟨x, hx, rfl⟩

private def socleAction (t : R) : Module.End R S :=
  LinearMap.codRestrict S ((mulR t).comp (S).subtype) fun x => socle_mul_mem x.property t

private theorem col_map (a b : R) : Submodule.map (mulR b) (column a) = column (a * b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := col_mem.mp hy
    exact col_mem.mpr ⟨z, hz, (mul_assoc z a b).symm⟩
  · intro hx
    obtain ⟨z, hz, rfl⟩ := col_mem.mp hx
    exact ⟨z * a, col_mem.mpr ⟨z, hz, rfl⟩, mul_assoc z a b⟩

private theorem col_mul_le {e t : R} :
    column (e * t) ≤ column t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := col_mem.mp hx
  exact col_mem.mpr ⟨y * e, socle_mul_mem hy e, mul_assoc y e t⟩

private noncomputable def col_eqv_of_inverse {e a b : R} (hab : a * b = e) (hea : e * a = a) :
    column e ≃ₗ[R] column a := by
  let f : column e →ₗ[R] R := (mulR a).comp (column e).subtype
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hh := congrArg (· * b) h
    change x.val * a * b = y.val * a * b at hh
    rw [mul_assoc, mul_assoc, hab] at hh
    have he : IsIdempotentElem e := by
      change e * e = e
      calc e * e = (e * a) * b := by rw [mul_assoc, hab]
        _ = e := by rw [hea, hab]
    have hfix : ∀ x ∈ column e, x * e = x := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := col_mem.mp hz
      rw [mul_assoc, he.eq]
    rwa [hfix _ x.property, hfix _ y.property] at hh
  have hr : f.range = column a := by
    rw [show f.range = Submodule.map (mulR a) (column e) by
      rw [LinearMap.range_comp, Submodule.range_subtype]]
    rw [col_map, hea]
  exact (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)

private theorem col_eqv_of_nonradical {e f t : R} (he : IsLocalIdempotent e)
    (hf : IsLocalIdempotent f) (ht : e * t * f ∉ J) :
    Nonempty (column e ≃ₗ[R] column (e * t * f)) := by
  let b := e * t * f
  have heb : e * b = b := by simp only [b, ← mul_assoc, he.isIdempotentElem.eq]
  have hbf : b * f = b := by simp only [b, mul_assoc, hf.isIdempotentElem.eq]
  obtain ⟨s, hs⟩ := exists_sub_mem_of_not_mem hf ht
  let w := f * s * b
  have hfw : f * w = w := by simp only [w, ← mul_assoc, hf.isIdempotentElem.eq]
  have hwf : w * f = w := by simp only [w, mul_assoc, hbf]
  have hwJ : w ∉ J := by
    have h := Ideal.mul_mem_left J f hs
    change f * (f - s * b) ∈ J at h
    rw [mul_sub, hf.isIdempotentElem.eq, ← mul_assoc] at h
    intro hw
    exact hf.not_mem_jacobson (by simpa [w] using Ideal.add_mem J h hw)
  obtain ⟨d, hfd, hdf, -, hd⟩ :=
    (hf.mem_jacobson_or_isUnit w hfw hwf).resolve_left hwJ
  let a := d * (f * s * e)
  have hfa : f * a = a := by dsimp [a]; rw [← mul_assoc, hfd]
  have hae : a * e = a := by simp only [a, mul_assoc, he.isIdempotentElem.eq]
  have hab : a * b = f := by
    calc a * b = d * (f * s * b) := by simp only [a, mul_assoc, heb]
      _ = f := hd
  exact ⟨col_eqv_of_inverse (mul_eq_of_retract he hfa hae heb hbf hab hf.ne_zero) heb⟩

private theorem col_eqv_of_typ_eq {e f : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f)
    (h : typ e = typ f) : Nonempty (column e ≃ₗ[R] column f) := by
  obtain ⟨t, ht⟩ := exists_not_mem_of_typ_eq he hf h
  obtain ⟨a, b, hfa, hae, heb, hbf, hab⟩ := exists_retract hf he.isIdempotentElem ht
  have hba := mul_eq_of_retract he hfa hae heb hbf hab hf.ne_zero
  have hcol : column a = column e := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := col_mem.mp hx
      exact col_mem.mpr ⟨z * a, socle_mul_mem hz a, by rw [mul_assoc, hae]⟩
    · intro hx
      obtain ⟨z, hz, rfl⟩ := col_mem.mp hx
      exact col_mem.mpr ⟨z * b, socle_mul_mem hz b, by rw [mul_assoc, hba]⟩
  exact ⟨((col_eqv_of_inverse hab hfa).trans (LinearEquiv.ofEq _ _ hcol)).symm⟩

private theorem exists_action_ker {T : Type*} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    (hdual : P_91.left R) (f : S →ₗ[R] T) (hf : f ≠ 0) :
    ∃ t : R, (socleAction t).ker = f.ker ∧ Nonempty (column t ≃ₗ[R] T) := by
  let H : Ideal R := f.ker.map (S).subtype
  have hex : ∃ x : S, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hex
  have hxH : x.val ∉ H := by
    rintro ⟨y, hy, h⟩
    exact hx ((Subtype.ext h : y = x) ▸ hy)
  have ht : ∃ t : R, (∀ y ∈ H, y * t = 0) ∧ x.val * t ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hxH
    rw [← SetLike.mem_coe, ← hdual H]
    exact hn
  obtain ⟨t, ht, hxt⟩ := ht
  have hker : f.ker ≤ (socleAction t).ker := by
    intro y hy
    exact Subtype.ext (ht _ ⟨y, hy, rfl⟩)
  have hf_surj : Function.Surjective f := LinearMap.surjective_of_ne_zero hf
  have hfmax : IsCoatom f.ker := LinearMap.isCoatom_ker_of_surjective hf_surj
  have heq : f.ker = (socleAction t).ker := by
    by_contra hn
    have heq := hfmax.2 _ (lt_of_le_of_ne hker hn)
    have hxker : x ∈ (socleAction t).ker := heq.symm ▸ Submodule.mem_top
    exact hxt (congrArg Subtype.val (show socleAction t x = 0 from hxker))
  have hker' : ((mulR t).comp (S).subtype).ker = f.ker := by
    rw [heq]
    ext y
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let k : S →ₗ[R] R := (mulR t).comp (S).subtype
  have hqt : (S ⧸ k.ker) ≃ₗ[R] T :=
    (Submodule.quotEquivOfEq _ _ hker').trans (f.quotKerEquivOfSurjective hf_surj)
  exact ⟨t, heq.symm, ⟨k.quotKerEquivRange.symm.trans hqt⟩⟩

private theorem nonempty_equiv_map_of_ne_bot {U : Ideal R} (hU : IsAtom U) (r : R)
    (hne : Submodule.map (mulR r) U ≠ ⊥) :
    Nonempty (Submodule.map (mulR r) U ≃ₗ[R] U) := by
  let f : U →ₗ[R] R := (mulR r).comp U.subtype
  have hf : f.range = Submodule.map (mulR r) U := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have : IsSimpleModule R U := isSimpleModule_iff_isAtom.mpr hU
  have hn : f ≠ 0 := fun hz => hne (by simpa [hz] using hf.symm)
  exact ⟨((LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hn)).trans
    (LinearEquiv.ofEq _ _ hf)).symm⟩

private theorem exists_radical_action_ker {n : ℕ} (e : Fin n → R)
    (hsum : ∑ i, e i = 1) (hloc : ∀ i, IsLocalIdempotent (e i))
    {T : Type*} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    (hno : ∀ i, ¬Nonempty (column (e i) ≃ₗ[R] T))
    (hdual : P_91.left R) (f : S →ₗ[R] T) (hf : f ≠ 0) :
    ∃ t ∈ J, (socleAction t).ker = f.ker := by
  classical
  obtain ⟨t, hker, ⟨et⟩⟩ := exists_action_ker hdual f hf
  let block := fun i j => e i * t * e j
  have hat : IsAtom (column t) := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr et)
  have hrad : ∀ i j, column (block i j) ≠ ⊥ → block i j ∈ J := by
    intro i j hb
    by_contra hn
    obtain ⟨eb⟩ := col_eqv_of_nonradical (hloc i) (hloc j) hn
    have hle : column (block i j) ≤ Submodule.map (mulR (e j)) (column t) := by
      rw [show column (block i j) = Submodule.map (mulR (e j)) (column (e i * t))
        from (col_map _ _).symm]
      exact Submodule.map_mono col_mul_le
    obtain ⟨em⟩ := nonempty_equiv_map_of_ne_bot hat (e j)
      (fun h => hb (le_bot_iff.mp (h ▸ hle)))
    have hm : IsAtom (Submodule.map (mulR (e j)) (column t)) :=
      isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (em.trans et))
    have hbc := (hm.le_iff.mp hle).resolve_left hb
    exact hno i ⟨eb.trans ((LinearEquiv.ofEq _ _ hbc).trans (em.trans et))⟩
  let b := fun i j => if column (block i j) = ⊥ then 0 else block i j
  have hbJ : ∀ i j, b i j ∈ J := fun i j => by
    by_cases h : column (block i j) = ⊥
    · simp [b, h]
    · simpa [b, h] using hrad i j h
  let w := ∑ i, ∑ j, b i j
  have hwJ : w ∈ J := Ideal.sum_mem J fun i _ => Ideal.sum_mem J fun j _ => hbJ i j
  refine ⟨w, hwJ, ?_⟩
  have hact : socleAction w = socleAction t := by
    ext x
    change x.val * w = x.val * t
    have hb : ∀ i j, x.val * b i j = x.val * block i j := by
      intro i j
      by_cases h : column (block i j) = ⊥
      · have hzero : x.val * block i j = 0 :=
          (Submodule.mem_bot R).mp (h ▸ col_mem.mpr ⟨x.val, x.property, rfl⟩)
        simp [b, h, hzero]
      · simp [b, h]
    calc x.val * w = ∑ i, ∑ j, x.val * block i j := by simp [w, Finset.mul_sum, hb]
      _ = x.val * t := by
        simp only [block, ← Finset.mul_sum, ← Finset.sum_mul, hsum, mul_one,
          ← mul_assoc]
  rw [hact, hker]

private theorem exists_simple_column {n : ℕ} (e : Fin n → R) (hsum : ∑ i, e i = 1)
    (hloc : ∀ i, IsLocalIdempotent (e i))
    (hdual : P_91.left R) (hacc : P_88.right R)
    (T : Submodule R S) [IsSimpleModule R T] :
    ∃ i, Nonempty (column (e i) ≃ₗ[R] T) := by
  classical
  by_contra hn
  push Not at hn
  let M := isotypicComponent R S T
  have hTM : T ≤ M := Submodule.le_isotypicComponent T
  have : Nontrivial M := M.nontrivial_iff_ne_bot.mpr fun heq =>
    (isSimpleModule_iff_isAtom.mp (show IsSimpleModule R T from inferInstance)).ne_bot
      (le_bot_iff.mp (heq ▸ hTM))
  let action (t : R) : Module.End R M :=
    LinearMap.codRestrict M ((socleAction t).comp M.subtype) fun x =>
      Submodule.IsFullyInvariant.isotypicComponent R S T (socleAction t) x.property
  let G : Set (Module.End R M) :=
    {g | ∃ t ∈ J, action t = g ∧ IsAtom g.range}
  have hker : ∀ f : M →ₗ[R] T, f ≠ 0 → ∃ g ∈ G, g.ker = f.ker ∧ IsAtom g.range := by
    intro f hf
    obtain ⟨F, hF⟩ := LinearMap.surjective_comp_subtype_of_isComplemented
      (exists_isCompl M) f
    have hF0 : F ≠ 0 := fun h => hf (by simpa [h] using hF.symm)
    obtain ⟨t, htJ, htker⟩ := exists_radical_action_ker e hsum hloc
      (fun i h => (hn i).false h.some) hdual F hF0
    have hK : (action t).ker = f.ker := by
      ext x
      have hFx : F x.val = f x := LinearMap.congr_fun hF x
      change action t x = 0 ↔ f x = 0
      rw [← hFx]
      exact ⟨fun h => show x.val ∈ F.ker by
        rw [← htker]; exact congrArg Subtype.val h, fun h => Subtype.ext (show x.val ∈
          (socleAction t).ker by rw [htker]; exact h)⟩
    have hat : IsAtom (action t).range := isSimpleModule_iff_isAtom.mp
      (IsSimpleModule.congr ((action t).quotKerEquivRange.symm.trans
        ((Submodule.quotEquivOfEq _ _ hK).trans
          (f.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hf)))))
    exact ⟨action t, ⟨t, htJ, rfl, hat⟩, hK, hat⟩
  obtain ⟨K, hK, hfix⟩ := exists_nonzero_stable_images
    (IsIsotypicOfType.isotypicComponent R S T) G hker
  let outputs : Set R := {r | ∃ (g : G) (x : M), x ∈ K ∧ (g.val x).val.val = r}
  have hpre : ∀ a ∈ outputs, a ≠ 0 → ∃ b ∈ outputs, ∃ c ∈ J, a = b * c := by
    rintro a ⟨g, x, hx, rfl⟩ ha
    obtain ⟨t, htJ, ht, hgt⟩ := g.property
    have hxg : x ∉ g.val.ker := fun h => ha (by simpa using congrArg (fun z : M => z.val.val) h)
    obtain ⟨q, y, hy, hgy⟩ : ∃ (q : G) (y : M), y ∈ K ∧ g.val (q.val y) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hxg
      refine (le_trans hfix.ge (iSup_le fun q => ?_)) hx
      rintro _ ⟨y, hy, rfl⟩
      exact hno q y hy
    have hgle : Submodule.span R {g.val (q.val y)} ≤ g.val.range :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨q.val y, rfl⟩
    have hgl : Submodule.span R {g.val (q.val y)} = g.val.range :=
      (hgt.le_iff.mp hgle).resolve_left fun h =>
        hgy ((Submodule.mem_bot R).mp (h ▸ Submodule.mem_span_singleton_self _))
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hgl.symm ▸
      (show g.val x ∈ g.val.range from ⟨x, rfl⟩))
    refine ⟨(q.val (d • y)).val.val, ⟨q, d • y, K.smul_mem d hy, rfl⟩, t, htJ, ?_⟩
    have hmul (z : M) : (g.val z).val.val = z.val.val * t := by
      rw [← ht]
      rfl
    rw [← hmul, map_smul, map_smul, hd]
  have hu : ∀ (g : G) (x : M), x ∈ K → (g.val x).val.val = 0 := fun g x hx =>
    SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson hacc hpre ⟨g, x, hx, rfl⟩
  apply hK
  apply le_bot_iff.mp
  refine le_trans hfix.ge (iSup_le fun g => ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (Submodule.mem_bot R).mpr (Subtype.ext (Subtype.ext (hu g x hx)))

private theorem typ_eq_of_equiv_min {g g' x y : R}
    (hg : IsLocalIdempotent g) (hg' : IsLocalIdempotent g')
    (hx : x ≠ 0) (hyS : y ∈ S) (hy : g' * y = y) (hgx : g * x = x)
    (e : (Ideal.span {x} : Ideal R) ≃ₗ[R] (Ideal.span {y} : Ideal R)) :
    typ g = typ g' := by
  let X : (Ideal.span {x} : Ideal R) := ⟨x, Ideal.mem_span_singleton_self x⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (e X).property
  have hX : X ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hne : g * r * g' ∉ J := by
    intro hJ
    apply hX
    apply e.injective
    have hgX : g • X = X := Subtype.ext hgx
    have hgY : g * (e X).val = (e X).val := by
      have := congrArg Subtype.val (e.map_smul g X)
      rw [hgX] at this
      exact this.symm
    have h := jacobson_mul_socle_eq_zero hJ hyS
    have heX : (e X).val = 0 := by
      simpa only [mul_assoc, hy, hr, hgY] using h
    exact Subtype.ext (by simpa using heX)
  exact typ_eq_of_not_mem hg hg' hne

private theorem uniqueAtom_of_rank_one (h25 : P_25 R) (hdual : P_91.left R)
    (hacc : P_88.right R) : KaschACCP.UniqueAtom R := by
  classical
  let hsp := isSemiperfectRing_of_P_25 h25
  have h39 := T_117 (Or.inr hacc)
  obtain ⟨n, e, hdecomp, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent h39
  have hloc : ∀ i, IsLocalIdempotent (e i) := fun i =>
    isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_p25 h25) (hprim i)
  have hsource (g : {e : R // IsLocalIdempotent e}) :
      ∃ k : R, IsMinElt k ∧ g.val * k = k := by
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _
      (span_one_sub_ne_top g.property.isIdempotentElem g.property.ne_zero)
    obtain ⟨k, hk, hkm⟩ := MinInjKasch.exists_kasch_elem (T_121 hdual) hm
    refine ⟨k, isMinElt_of_isAtom hk (Ideal.mem_span_singleton_self k)
      (KaschACCP.ne_zero_of_isAtom hk), ?_⟩
    have h := (hkm (1 - g.val)).2 (hm' (Ideal.mem_span_singleton_self _))
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  choose k hk hgk using hsource
  have htype : ∀ g, ∃ i, Nonempty (column (e i) ≃ₗ[R] (Ideal.span {k g} : Ideal R)) := by
    intro g
    let N : Ideal R := Ideal.span {k g}
    have hNS : N ≤ S := le_socle_of_isAtom (hk g).isAtom
    let T : Submodule R S := Submodule.comap (S).subtype N
    have : IsSimpleModule R N := isSimpleModule_iff_isAtom.mpr (hk g).isAtom
    let eqv : T ≃ₗ[R] N := Submodule.comapSubtypeEquivOfLe hNS
    have : IsSimpleModule R T := IsSimpleModule.congr eqv
    obtain ⟨i, ⟨equiv⟩⟩ := exists_simple_column e hdecomp.complete hloc hdual hacc T
    exact ⟨i, ⟨equiv.trans eqv⟩⟩
  choose i hi using htype
  let σ : {e : R // IsLocalIdempotent e} → {e : R // IsLocalIdempotent e} :=
    fun g => ⟨e (i g), hloc (i g)⟩
  have hinj : ∀ g g', typ (σ g).val = typ (σ g').val → typ g.val = typ g'.val := by
    intro g g' h
    obtain ⟨ec⟩ := col_eqv_of_typ_eq (σ g).property (σ g').property h
    exact typ_eq_of_equiv_min g.property g'.property (hk g).1 (hk g').mem_socle (hgk g') (hgk g)
      ((hi g).some.symm.trans (ec.trans (hi g').some))
  intro f hf x y hxf hyf hx hy
  have hfloc := isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_p25 h25) hf
  obtain ⟨g, hg⟩ := pigeon_local hsp σ hinj ⟨f, hfloc⟩
  obtain ⟨ec⟩ := col_eqv_of_typ_eq (σ g).property hfloc hg
  have : IsSimpleModule R (Ideal.span ({k g} : Set R)) := isSimpleModule_iff_isAtom.mpr (hk g).isAtom
  have hat : IsAtom (column f) :=
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (ec.symm.trans (hi g).some))
  have hxF : x ∈ column f := col_mem.mpr
    ⟨x, le_socle_of_isAtom hx (Ideal.mem_span_singleton_self _), hxf⟩
  have hyF : y ∈ column f := col_mem.mpr
    ⟨y, le_socle_of_isAtom hy (Ideal.mem_span_singleton_self _), hyf⟩
  have hy' : Ideal.span {y} ≤ column f := (Ideal.span_singleton_le_iff_mem _).mpr hyF
  rw [(hat.le_iff.mp hy').resolve_left hy.ne_bot]
  exact hxF

private theorem p81_right (h25 : P_25 R) (hdual : P_91.left R)
    (hacc : P_88.right R) : P_81.right R := by
  have hchain : ∀ f : ℕ → R, (∀ m, ∃ c, f m = f (m + 1) * c) →
      ∃ m c, f (m + 1) = f m * c := by
    intro f hf
    obtain ⟨m, c, hc⟩ := VRingRightNonsingular.acc_op_of_P_88_left (R := Rᵐᵒᵖ) hacc
      (fun n => op (op (f n))) (fun n => by
        obtain ⟨c, hc⟩ := hf n
        exact ⟨op (op c), congrArg (fun r => op (op r)) hc⟩)
    exact ⟨m, c.unop.unop, congrArg (fun r => r.unop.unop) hc⟩
  exact (KaschACCP.isSemiperfectRing_and_P_81_right (T_121 hdual) hchain
    (T_117 (Or.inr hacc)) (uniqueAtom_of_rank_one h25 hdual hacc)).2

end DualACCP

open MulOpposite

variable {R : Type*} [Ring R]

/-- In a left dual ring with right ACCP, semiperfectness is equivalent to right Kasch. -/
@[dart_ring_theorem]
theorem T_101386 : P_91.left R ∧ P_88.right R ∧ P_25 R ↔
    P_91.left R ∧ P_88.right R ∧ P_81.right R := by
  constructor
  · rintro ⟨hdual, hacc, h25⟩
    exact ⟨hdual, hacc, DualACCP.p81_right h25 hdual hacc⟩
  · rintro ⟨hdual, hacc, hkasch⟩
    exact ⟨hdual, hacc, (P_25.symmetric_iff R).mpr
      (T_100168 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hdual, hkasch⟩).1⟩

/-- The opposite-ring equivalence. -/
theorem T_101386_mirror : P_91.right R ∧ P_88.left R ∧ P_25 R ↔
    P_91.right R ∧ P_88.left R ∧ P_81.left R := by
  rw [RingProperty.right_iff_left_op R (P := P_91), RingProperty.left_iff_right_op R (P := P_88),
    RingProperty.left_iff_right_op R (P := P_81),
    show P_25 R ↔ P_25 Rᵐᵒᵖ from P_25.symmetric_iff R]
  exact T_101386

end DartLean
