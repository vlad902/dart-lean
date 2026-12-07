module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.RingTheorems.T_38
public import DartLean.Slop.RingTheorems.T_108
public import DartLean.Slop.Regular.Vaserstein
public import DartLean.Slop.Regular.OreIBN

@[expose] public section

universe u

namespace DartLean

/-! # A left quasi-continuous ring without IBN is left self-injective

Let `R` be left quasi-continuous.  By the square-free / quasi-injective decomposition
(`QCTypes.exists_decomp`, Mohamed–Müller 2.35/2.37) `R = D ⊕ P` as left modules, with `D` square
free, `P` quasi-injective and `D`, `P` orthogonal.

* If `D = 0` then `R = P` is quasi-injective, i.e. left self-injective (Baer).
* If `D ≠ 0`, let `E` be an injective hull of `D` and `Q = End_R(E)`.  The endomorphisms with
  essential kernel form a two-sided ideal `Δ` of `Q`, and `Q ⧸ Δ` is von Neumann regular (Lam,
  *Lectures on Modules and Rings*, Thm 13.1, the easy half) and reduced (square-freeness of `D`
  passes to `E`: an endomorphism `q` with `q² ∈ Δ` and `X ∩ ker q = 0` moves `X ∩ ker q²` to a
  disjoint isomorphic copy).  So `Q ⧸ Δ` is strongly regular, hence unit-regular, stably finite
  and (being nonzero) IBN.  Finally `r ↦ [extension of x ↦ π_D(x r)]` is a ring homomorphism
  `R → (Q ⧸ Δ)ᵐᵒᵖ`: the defect `x ↦ π_D(π_P(x r) r')` factors through the map `x ↦ π_P(x r)` from
  `D` to `P`, whose kernel is essential by orthogonality.  IBN pulls back along ring
  homomorphisms, so `R` has IBN.

Hence a left quasi-continuous ring without IBN is left self-injective.  This avoids
Goodearl's type theory (*von Neumann Regular Rings*, 10.21, 9.17, 10.16): only the square-free part
needs to be killed, and there `Q ⧸ Δ` is reduced.
-/

namespace QCNonIBN

open QuasiContIC QCTypes

section Hull

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

variable (R E) in
/-- The endomorphisms of `E` with essential kernel. -/
def singularIdeal : Ideal (Module.End R E) where
  carrier := {q | IsEssential (LinearMap.ker q)}
  add_mem' {a b} ha hb := (essential_inf ha hb).mono fun x hx => by
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
    simp [hx.1, hx.2]
  zero_mem' := by
    change IsEssential (LinearMap.ker (0 : Module.End R E))
    rw [LinearMap.ker_zero]
    exact isEssential_top
  smul_mem' c q hq := hq.mono fun x hx => by
    simp only [LinearMap.mem_ker] at hx ⊢
    simp [smul_eq_mul, mul_apply_eq_comp, hx]

theorem mem_singularIdeal {q : Module.End R E} :
    q ∈ singularIdeal R E ↔ IsEssential (LinearMap.ker q) := Iff.rfl

instance : (singularIdeal R E).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    rw [mem_singularIdeal] at ha ⊢
    have : LinearMap.ker (a * b) = (LinearMap.ker a).comap b := by
      ext x; simp [mul_apply_eq_comp]
    rw [this]
    exact essential_comap b ha

/-- **Lam 13.1 (regularity half).**  Over an injective `E`, every `q` has `h` with
`q - q h q ∈ Δ`. -/
theorem exists_sub_mem (hE : Module.Injective R E) (q : Module.End R E) :
    ∃ h : Module.End R E, q - q * h * q ∈ singularIdeal R E := by
  obtain ⟨L, hL⟩ := exists_maximal_disjoint (LinearMap.ker q)
  have hess := isEssential_sup_of_maximal_disjoint hL
  have hinj : Function.Injective (q.domRestrict L) := by
    intro a b hab
    have h1 : ((a : E) - b) ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
    have h2 : ((a : E) - b) ∈ L := sub_mem a.property b.property
    have := hL.1.le_bot ⟨h1, h2⟩
    exact Subtype.ext (sub_eq_zero.mp this)
  let e := LinearEquiv.ofInjective _ hinj
  obtain ⟨h, hh⟩ := hE.out (LinearMap.range (q.domRestrict L)).subtype Subtype.val_injective
    (L.subtype ∘ₗ e.symm.toLinearMap)
  refine ⟨h, hess.mono ?_⟩
  intro x hx
  obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hx
  have hqk : q k = 0 := hk
  have hhl : h (q l) = l := by
    have hy : q l ∈ LinearMap.range (q.domRestrict L) := ⟨⟨l, hl⟩, rfl⟩
    have := hh ⟨q l, hy⟩
    rw [Submodule.subtype_apply] at this
    rw [this]
    have he : e.symm ⟨q l, hy⟩ = ⟨l, hl⟩ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [he]
  simp [LinearMap.mem_ker, mul_apply_eq_comp, hqk, hhl]

/-- An endomorphism agreeing on an essential `ι(A)` with `ι ∘ ρ`, `ker ρ` essential, lies in
`Δ`. -/
theorem mem_singularIdeal_of_comp {A : Type u} [AddCommGroup A] [Module R A] {ι : A →ₗ[R] E}
    (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι)) {q : Module.End R E}
    {ρ : Module.End R A} (hq : ∀ x, q (ι x) = ι (ρ x)) (hρ : IsEssential (LinearMap.ker ρ)) :
    q ∈ singularIdeal R E := by
  intro K hK hcon
  obtain ⟨y, ⟨⟨a, rfl⟩, hyK⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hess K hK)
  have ha : (Submodule.comap ι K) ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨a, hyK, fun h => hy0 (by simp [h])⟩
  obtain ⟨b, ⟨hb, hbK⟩, hb0⟩ := (Submodule.ne_bot_iff _).mp (hρ _ ha)
  have hb' : ρ b = 0 := hb
  have hmem : ι b ∈ LinearMap.ker q ⊓ K := ⟨by
    change q (ι b) = 0
    rw [hq, hb', map_zero], hbK⟩
  rw [hcon, Submodule.mem_bot] at hmem
  exact hb0 (hι (by rw [hmem, map_zero]))

theorem mem_singularIdeal_of_comp_zero {A : Type u} [AddCommGroup A] [Module R A]
    {ι : A →ₗ[R] E} (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι))
    {q : Module.End R E} (hq : ∀ x, q (ι x) = 0) : q ∈ singularIdeal R E :=
  mem_singularIdeal_of_comp hι hess (ρ := 0) (fun x => by simp [hq])
    (by rw [LinearMap.ker_zero]; exact isEssential_top)

/-- `E` has no submodule `X` moved by an endomorphism injectively onto a disjoint copy. -/
def NoShift (R E : Type u) [Ring R] [AddCommGroup E] [Module R E] : Prop :=
  ∀ (X : Submodule R E) (f : Module.End R E), Disjoint X (LinearMap.ker f) →
    Disjoint X (X.map f) → X = ⊥

/-- Over a `NoShift` module, `Δ` is semiprime: `q² ∈ Δ ⟹ q ∈ Δ`. -/
theorem mem_of_mul_self_mem (hns : NoShift R E) {q : Module.End R E}
    (hq : q * q ∈ singularIdeal R E) : q ∈ singularIdeal R E := by
  intro K hK hcon
  set X := K ⊓ LinearMap.ker (q * q)
  have hX : X = ⊥ := by
    refine hns X q ?_ ?_
    · rw [disjoint_iff, eq_bot_iff, ← hcon]
      exact fun x hx => ⟨hx.2, hx.1.1⟩
    · rw [disjoint_iff, eq_bot_iff, ← hcon]
      rintro _ ⟨hx, ⟨y, hy, rfl⟩⟩
      refine ⟨?_, hx.1⟩
      have : (q * q) y = 0 := hy.2
      simpa [mul_apply_eq_comp] using this
  exact hq K hK (by rw [inf_comm]; exact hX)

/-- **`Q ⧸ Δ` is strongly regular** for an injective `NoShift` module. -/
theorem P_12_quot (hE : Module.Injective R E) (hns : NoShift R E) :
    P_12 (Module.End R E ⧸ singularIdeal R E) := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨h, hh⟩ := exists_sub_mem hE q
    exact ⟨Ideal.Quotient.mk _ h, by rw [← map_mul, ← map_mul, Ideal.Quotient.eq]; exact hh⟩
  · refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [pow_two, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_of_mul_self_mem hns hx)

/-- A nonzero `E` gives a nontrivial `Q ⧸ Δ`. -/
theorem nontrivial_quot [Nontrivial E] : Nontrivial (Module.End R E ⧸ singularIdeal R E) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop => ?_
  have h1 : (1 : Module.End R E) ∈ singularIdeal R E := htop ▸ Submodule.mem_top
  have := h1 ⊤ top_ne_bot
  rw [LinearMap.ker_eq_bot.mpr (fun _ _ h => h), bot_inf_eq] at this
  exact this rfl

/-- `Q ⧸ Δ` has IBN for a nonzero injective `NoShift` module. -/
theorem invariantBasisNumber_quot [Nontrivial E] (hE : Module.Injective R E)
    (hns : NoShift R E) : InvariantBasisNumber (Module.End R E ⧸ singularIdeal R E) := by
  have := nontrivial_quot (R := R) (E := E)
  exact T_108 (P_42_of_P_13 (T_38 (P_12_quot hE hns)))

end Hull

section Ring

variable {R : Type u} [Ring R] {D P : Submodule R R}

theorem eq_bot_of_equiv' {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {U : Submodule R M} {V : Submodule R N} (e : U ≃ₗ[R] V) (hV : V = ⊥) :
    U = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : (e ⟨x, hx⟩ : N) = 0 := by
    simpa [hV] using (e ⟨x, hx⟩).property
  have : (⟨x, hx⟩ : U) = 0 := e.injective (by rw [map_zero]; exact Subtype.ext h1)
  exact (Submodule.mem_bot R).mpr (congrArg Subtype.val this)

/-- Square-freeness, pulled back along an embedding: disjoint isomorphic submodules inside
`ι(D)` vanish. -/
theorem eq_bot_of_pullback (hsq : SqFree D) {E : Type u} [AddCommGroup E] [Module R E]
    {ι : D →ₗ[R] E} (hι : Function.Injective ι) {X Y : Submodule R E}
    (hX : X ≤ LinearMap.range ι) (hY : Y ≤ LinearMap.range ι) (hXY : Disjoint X Y)
    (e : X ≃ₗ[R] Y) : X = ⊥ := by
  let eX : X.comap ι ≃ₗ[R] X := (Submodule.equivMapOfInjective ι hι _).trans
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_le hX))
  let eY : Y.comap ι ≃ₗ[R] Y := (Submodule.equivMapOfInjective ι hι _).trans
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_le hY))
  let uX := Submodule.equivMapOfInjective D.subtype D.injective_subtype (X.comap ι)
  let uY := Submodule.equivMapOfInjective D.subtype D.injective_subtype (Y.comap ι)
  have hdisj : Disjoint (X.comap ι) (Y.comap ι) := by
    rw [disjoint_iff, ← Submodule.comap_inf, hXY.eq_bot, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr hι]
  have h0 := hsq _ _ (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _)
    (Submodule.disjoint_map D.injective_subtype hdisj)
    ⟨uX.symm.trans (eX.trans (e.trans (eY.symm.trans uY)))⟩
  exact eq_bot_of_equiv' eX.symm (eq_bot_of_equiv' uX h0)

/-- The injective hull of a square-free `D` is `NoShift`. -/
theorem noShift_of_hull (hsq : SqFree D) {E : Type u} [AddCommGroup E] [Module R E]
    {ι : D →ₗ[R] E} (hι : IsInjectiveHull ι) : NoShift R E := by
  intro X f hXk hXf
  by_contra hX
  set X₀ := X ⊓ (LinearMap.range ι ⊓ (LinearMap.range ι).comap f)
  have hess : IsEssential (LinearMap.range ι ⊓ (LinearMap.range ι).comap f) :=
    essential_inf hι.essential_range (essential_comap f hι.essential_range)
  have hX₀ : X₀ ≠ ⊥ := by
    have := hess X hX
    rwa [inf_comm] at this
  have hinj : Function.Injective (f.domRestrict X₀) := by
    intro a b hab
    have h1 : ((a : E) - b) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
    have h2 : ((a : E) - b) ∈ X := sub_mem a.property.1 b.property.1
    exact Subtype.ext (sub_eq_zero.mp (hXk.le_bot ⟨h2, h1⟩))
  let e : X₀ ≃ₗ[R] X₀.map f := (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  refine hX₀ (eq_bot_of_pullback hsq hι.injective_map (fun x hx => hx.2.1) ?_ ?_ e)
  · rintro _ ⟨x, hx, rfl⟩; exact hx.2.2
  · exact hXf.mono inf_le_left (Submodule.map_mono inf_le_left)

variable (hc : IsCompl D P)

/-- `x ↦ π_D(x r)` on `D`. -/
noncomputable def g (r : R) : Module.End R D :=
  Submodule.projectionOnto D P hc ∘ₗ LinearMap.toSpanSingleton R R r ∘ₗ D.subtype

/-- `x ↦ π_P(x r)` from `D` to `P`. -/
noncomputable def α (r : R) : D →ₗ[R] P :=
  Submodule.projectionOnto P D hc.symm ∘ₗ LinearMap.toSpanSingleton R R r ∘ₗ D.subtype

theorem isEssential_ker_α (horth : Orth D P) (r : R) : IsEssential (LinearMap.ker (α hc r)) := by
  intro K hK hcon
  have hinj : Function.Injective ((α hc r).domRestrict K) := by
    intro a b hab
    have h1 : ((a : D) - b) ∈ LinearMap.ker (α hc r) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
    have h2 : ((a : D) - b) ∈ K := sub_mem a.property b.property
    have := hcon.le ⟨h1, h2⟩
    exact Subtype.ext (sub_eq_zero.mp this)
  let e : K ≃ₗ[R] K.map (α hc r) := (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  let uK := Submodule.equivMapOfInjective D.subtype D.injective_subtype K
  let uV := Submodule.equivMapOfInjective P.subtype P.injective_subtype (K.map (α hc r))
  have h0 := horth _ _ (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _)
    ⟨uK.symm.trans (e.trans uV)⟩
  exact hK (eq_bot_of_equiv' uK h0)

theorem g_mul_sub (r r' : R) (x : D) :
    g hc (r * r') x - g hc r' (g hc r x) =
      Submodule.projectionOnto D P hc ((α hc r x : R) * r') := by
  have hsplit : (Submodule.projectionOnto D P hc ((x : R) * r) : R) +
      (Submodule.projectionOnto P D hc.symm ((x : R) * r) : R) = (x : R) * r := by
    rw [Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply]
    exact Submodule.projection_add_projection_eq_self hc _
  simp only [g, α, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [← mul_assoc, show (x : R) * r * r' =
      ((Submodule.projectionOnto D P hc ((x : R) * r) : R) +
        (Submodule.projectionOnto P D hc.symm ((x : R) * r) : R)) * r' by rw [hsplit],
    add_mul, map_add]
  abel


theorem ker_α_le (r r' : R) :
    LinearMap.ker (α hc r) ≤ LinearMap.ker (g hc (r * r') - g hc r' * g hc r) := by
  intro x hx
  have hx' : α hc r x = 0 := hx
  change g hc (r * r') x - g hc r' (g hc r x) = 0
  rw [g_mul_sub, hx']
  simp

theorem g_one (x : D) : g hc 1 x = x := by
  simp [g, Submodule.projectionOnto_apply_left]

theorem g_zero (x : D) : g hc 0 x = 0 := by
  simp [g]

theorem g_add (r r' : R) (x : D) : g hc (r + r') x = g hc r x + g hc r' x := by
  simp [g, mul_add]

variable {E : Type u} [AddCommGroup E] [Module R E] {ι : D →ₗ[R] E} (hι : IsInjectiveHull ι)

/-- A chosen extension of an endomorphism of `D` to its injective hull. -/
noncomputable def ext (σ : Module.End R D) : Module.End R E :=
  Classical.choose (hι.injective_module.out ι hι.injective_map (ι ∘ₗ σ))

theorem ext_apply (σ : Module.End R D) (x : D) : ext hι σ (ι x) = ι (σ x) :=
  Classical.choose_spec (hι.injective_module.out ι hι.injective_map (ι ∘ₗ σ)) x

/-- **The ring homomorphism `R → (Q ⧸ Δ)ᵐᵒᵖ`**, `r ↦ [extension of x ↦ π_D(x r)]`. -/
noncomputable def ψ (horth : Orth D P) : R →+* (Module.End R E ⧸ singularIdeal R E)ᵐᵒᵖ where
  toFun r := MulOpposite.op (Ideal.Quotient.mk _ (ext hι (g hc r)))
  map_one' := by
    congr 1
    rw [← map_one (Ideal.Quotient.mk (singularIdeal R E)), Ideal.Quotient.eq]
    refine mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => ?_
    simp [ext_apply, g_one]
  map_mul' r r' := by
    rw [← MulOpposite.op_mul, ← map_mul]
    congr 1
    rw [Ideal.Quotient.eq]
    refine mem_singularIdeal_of_comp hι.injective_map hι.essential_range
      (ρ := g hc (r * r') - g hc r' * g hc r) (fun x => ?_)
      ((isEssential_ker_α hc horth r).mono (ker_α_le hc r r'))
    simp [ext_apply, mul_apply_eq_comp]
  map_zero' := by
    rw [← MulOpposite.op_zero]
    congr 1
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => ?_
    simp [ext_apply, g_zero]
  map_add' r r' := by
    rw [← MulOpposite.op_add, ← map_add]
    congr 1
    rw [Ideal.Quotient.eq]
    refine mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => ?_
    simp [ext_apply, g_add]

end Ring

section Main

variable {R : Type u} [Ring R]

/-- A quasi-injective `R` (as a left module over itself) is left self-injective (Baer). -/
theorem injective_of_relInj_top {P : Submodule R R} (hP : P = ⊤) (hqi : RelInj P P) :
    Module.Injective R R := by
  subst hP
  refine Module.Baer.injective fun I f => ?_
  let eP : (⊤ : Submodule R R) ≃ₗ[R] R := LinearEquiv.ofTop _ rfl
  obtain ⟨g', hg'⟩ := hqi I le_top (eP.symm.toLinearMap ∘ₗ f)
  refine ⟨eP.toLinearMap ∘ₗ g' ∘ₗ eP.symm.toLinearMap, fun x hx => ?_⟩
  have := hg' ⟨x, hx⟩
  have h2 : eP.symm x = Submodule.inclusion le_top ⟨x, hx⟩ := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h2, this, LinearEquiv.apply_symm_apply]

/-- **A left quasi-continuous ring without IBN is left self-injective.** -/
theorem injective_of_P_109_of_not_ibn (h : P_109.toPred R) (hibn : ¬ InvariantBasisNumber R) :
    Module.Injective R R := by
  obtain ⟨D, P, hd⟩ := exists_decomp (isQC_of_P_109 h)
  by_cases hD : D = ⊥
  · subst hD
    exact injective_of_relInj_top (eq_top_of_isCompl_bot hd.compl.symm) hd.qi
  · exfalso
    apply hibn
    obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) D
    obtain ⟨d₀, hd₀, hd0'⟩ := (Submodule.ne_bot_iff D).mp hD
    let d : D := ⟨d₀, hd₀⟩
    have hd0 : d ≠ 0 := fun h => hd0' (congrArg Subtype.val h)
    have : Nontrivial E := ⟨⟨ι d, 0, fun h0 => hd0 (hι.injective_map (by rw [h0, map_zero]))⟩⟩
    have := invariantBasisNumber_quot hι.injective_module (noShift_of_hull hd.sqFree hι)
    have : InvariantBasisNumber (Module.End R E ⧸ singularIdeal R E)ᵐᵒᵖ :=
      MulOpposite.invariantBasisNumber_iff.mpr ‹_›
    exact invariantBasisNumber_of_ringHom (ψ hd.compl hι hd.orth)

end Main

end QCNonIBN

end DartLean
