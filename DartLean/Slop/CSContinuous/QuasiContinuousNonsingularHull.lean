module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.RingTheorems.T_369

@[expose] public section

universe u

namespace DartLean

/-! # A left nonsingular, left quasi-continuous ring is compressible

Let `R` be left nonsingular and left quasi-continuous, `ι : R → E` an injective hull of `_R R`,
`H = End_R(E)` and `Q = Hᵐᵒᵖ` (the maximal left quotient ring of `R`, Johnson–Utumi).

* `E` is nonsingular, so the singular ideal `Δ` of `H` vanishes and `H` (hence `Q`) is von
  Neumann regular (Lam, *Lectures on Modules and Rings*, Thm 13.1; `QCNonIBN.exists_sub_mem`).
* Every `q ∈ H` is determined by `q (ι 1)`; `ρ r` = the extension of `x ↦ x r` gives an injective
  ring homomorphism `ρ : R →+* Q`.
* Quasi-continuity (Mohamed–Müller 2.8, `QuasiContIC.isCompl_comap_of_isCompl`) puts every
  idempotent of `Q` into `ρ(R)`.
* `Q` is left CS (right ideals of `H` are essential in summands; in the nonsingular `E` the
  intersection of two summands is a summand).
* By `T_369`'s machinery (Goodearl `VNRR` 13.14–13.16 for regular left CS rings, without the
  maximal quotient ring), `Q` has a central idempotent `u` with `uQ` abelian and
  `1 - u = ∑ aᵢ tᵢ bᵢ`, `tᵢ² = 0`.  In a regular ring a subring containing all idempotents
  contains `a t b` for every square-zero `t` (`mul_mem_of_sq_eq_zero`), so `Q (1 - u) ⊆ ρ(R)`.
* Hence `R = hR × (1 - h)R` with `ρ h = u`: `hR` abelian, `(1 - h)R ≅ (1 - u)Q` compressible
  (`T_369_left`), and `P_144_of_central_split` finishes.

This is Goodearl `VNRR` Thm 13.17's argument with "regular right continuous" replaced by "right
nonsingular right quasi-continuous" (Birkenmeier–Park–Rizvi, *Extensions of Rings and Modules*,
2013, remark before Thm 2.3.29).
-/

namespace QCNonsingular

open QCNonIBN QuasiContIC

section Hull

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]
  {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (hns : IsLeftNonsingular R)

include hι hns in
/-- `E` is nonsingular: an element with essential annihilator is zero. -/
theorem eq_zero_of_isEssential_ann {z : E}
    (hz : IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R E z))) : z = 0 := by
  by_contra hz0
  have hK : (Submodule.span R {z}) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact hz0
  obtain ⟨y, ⟨⟨a, rfl⟩, hyz⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hK)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hyz
  have ha : a = 0 := by
    refine hns a (IsEssential.mono ?_ (essential_comap (LinearMap.mulRight R s) hz))
    intro r hr
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mulRight_apply,
      LinearMap.toSpanSingleton_apply] at hr
    rw [mem_leftAnnihilator_singleton]
    apply hι.injective_map
    rw [map_zero, ← smul_eq_mul, map_smul, ← hs, smul_smul, hr]
  exact hy0 (by rw [ha, map_zero])

include hι hns in
/-- An endomorphism of `E` with essential kernel is zero. -/
theorem eq_zero_of_isEssential_ker {q : Module.End R E} (hq : IsEssential (LinearMap.ker q)) :
    q = 0 := by
  ext z
  refine eq_zero_of_isEssential_ann hι hns (IsEssential.mono ?_
    (essential_comap (LinearMap.toSpanSingleton R E z) hq))
  intro r hr
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr ⊢
  rw [← map_smul, hr]

include hι hns in
/-- An endomorphism of `E` is determined by its value at `ι 1`. -/
theorem ext_of_apply_one {q₁ q₂ : Module.End R E} (h : q₁ (ι 1) = q₂ (ι 1)) : q₁ = q₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_isEssential_ker hι hns (hι.essential_range.mono ?_)
  rintro _ ⟨x, rfl⟩
  have : ι x = x • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  simp [this, h]

include hι hns in
/-- `End_R(E)` is von Neumann regular (Lam 13.1 with `Δ = 0`). -/
theorem isVonNeumannRegular_end : IsVonNeumannRegular (Module.End R E) := by
  intro q
  obtain ⟨h, hh⟩ := exists_sub_mem hι.injective_module q
  have := eq_zero_of_isEssential_ker hι hns hh
  exact ⟨h, (sub_eq_zero.mp this)⟩

include hι hns in
/-- `Q = End_R(E)ᵐᵒᵖ` is von Neumann regular. -/
theorem isVonNeumannRegular_Q : IsVonNeumannRegular (Module.End R E)ᵐᵒᵖ := by
  intro x
  obtain ⟨y, hy⟩ := isVonNeumannRegular_end hι hns x.unop
  refine ⟨MulOpposite.op y, ?_⟩
  apply MulOpposite.unop_injective
  simpa [mul_assoc] using hy

include hι in
/-- Every right multiplication `x ↦ x c` extends to an endomorphism of `E`. -/
theorem exists_ext (c : R) : ∃ q : Module.End R E, q (ι 1) = ι c := by
  obtain ⟨q, hq⟩ := hι.injective_module.out ι hι.injective_map (ι ∘ₗ LinearMap.mulRight R c)
  exact ⟨q, by simpa using hq 1⟩

/-- The extension of `x ↦ x c` to `E`. -/
noncomputable def ext (c : R) : Module.End R E := Classical.choose (exists_ext hι c)

theorem ext_apply_one (c : R) : ext hι c (ι 1) = ι c := Classical.choose_spec (exists_ext hι c)

theorem apply_ι (q : Module.End R E) (x : R) : q (ι x) = x • q (ι 1) := by
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]

include hns in
theorem eq_ext_iff {q : Module.End R E} {c : R} : q = ext hι c ↔ q (ι 1) = ι c :=
  ⟨fun h => h ▸ ext_apply_one hι c,
    fun h => ext_of_apply_one hι hns (by rw [h, ext_apply_one])⟩

/-- **The ring embedding** `ρ : R →+* Q = End_R(E)ᵐᵒᵖ`. -/
noncomputable def ρ : R →+* (Module.End R E)ᵐᵒᵖ where
  toFun c := MulOpposite.op (ext hι c)
  map_one' := by
    congr 1
    exact ((eq_ext_iff hι hns).mpr rfl).symm
  map_mul' c d := by
    rw [← MulOpposite.op_mul]
    congr 1
    refine ((eq_ext_iff hι hns).mpr ?_).symm
    change ext hι d (ext hι c (ι 1)) = ι (c * d)
    rw [ext_apply_one, apply_ι, ext_apply_one, ← map_smul, smul_eq_mul]
  map_zero' := by
    rw [← MulOpposite.op_zero]
    congr 1
    exact ((eq_ext_iff hι hns).mpr (by simp)).symm
  map_add' c d := by
    rw [← MulOpposite.op_add]
    congr 1
    refine ((eq_ext_iff hι hns).mpr ?_).symm
    simp [ext_apply_one]

theorem ρ_apply (c : R) : ρ hι hns c = MulOpposite.op (ext hι c) := rfl

theorem ρ_injective : Function.Injective (ρ hι hns) := by
  intro c d h
  have := congrArg (fun q : (Module.End R E)ᵐᵒᵖ => q.unop (ι 1)) h
  simp only [ρ_apply, MulOpposite.unop_op, ext_apply_one] at this
  exact hι.injective_map this

include hns in
/-- **Mohamed–Müller 2.8**: over a left quasi-continuous `R`, every idempotent of `Q` lies in
`ρ(R)`. -/
theorem mem_range_of_isIdempotentElem (hqc : IsQC R R) {p : (Module.End R E)ᵐᵒᵖ}
    (hp : IsIdempotentElem p) : p ∈ (ρ hι hns).range := by
  have hp' : IsIdempotentElem p.unop := by
    have := congrArg MulOpposite.unop hp.eq
    change p.unop * p.unop = p.unop
    simpa using this
  have hc := isCompl_comap_of_isCompl hqc ι hι.injective_map hι.essential_range
    (LinearMap.IsIdempotentElem.isCompl hp')
  obtain ⟨a₁, h₁, a₂, h₂, h12⟩ :=
    Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨y, hy⟩ := h₁
  have hfix : p.unop (ι a₁) = ι a₁ := by
    rw [← hy]; change (p.unop * p.unop) y = p.unop y; rw [hp'.eq]
  have hker : p.unop (ι a₂) = 0 := h₂
  refine ⟨a₁, ?_⟩
  rw [ρ_apply, ← MulOpposite.op_unop p]
  congr 1
  refine ((eq_ext_iff hι hns).mpr ?_).symm
  rw [← h12, map_add, map_add, hfix, hker, add_zero]

end Hull

section CS

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]
  {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (hns : IsLeftNonsingular R)

/-- The projection onto `A` along `B`, as an endomorphism of `E`. -/
noncomputable def proj {A B : Submodule R E} (h : IsCompl A B) : Module.End R E :=
  A.subtype ∘ₗ A.projectionOnto B h

theorem proj_mem {A B : Submodule R E} (h : IsCompl A B) (x : E) : proj h x ∈ A :=
  (A.projectionOnto B h x).property

theorem proj_of_mem {A B : Submodule R E} (h : IsCompl A B) {x : E} (hx : x ∈ A) :
    proj h x = x := by
  simp [proj, Submodule.projectionOnto_apply_left h ⟨x, hx⟩]

theorem mul_proj_of_le {A B : Submodule R E} (h : IsCompl A B) {k : Module.End R E}
    (hk : IsIdempotentElem k) (hA : A ≤ LinearMap.range k) : k * proj h = proj h := by
  ext x
  obtain ⟨y, hy⟩ := hA (proj_mem h x)
  change k (proj h x) = proj h x
  rw [← hy]
  change (k * k) y = k y
  rw [hk.eq]

include hι hns in
/-- In the nonsingular `E`, a summand `range P` contains every essential extension of its
submodules. -/
theorem le_range_of_isEssentialIn {P : Module.End R E} (hP : IsIdempotentElem P)
    {D C : Submodule R E} (hD : D ≤ LinearMap.range P) (hDC : IsEssentialIn D C) :
    C ≤ LinearMap.range P := by
  intro y hy
  have hz : y - P y = 0 := by
    refine eq_zero_of_isEssential_ann hι hns (IsEssential.mono ?_
      (isEssential_comap_of_isEssentialIn (LinearMap.toSpanSingleton R E y) hDC
        (fun r => C.smul_mem r hy)))
    intro r hr
    simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply] at hr
    obtain ⟨w, hw⟩ := hD hr
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_sub, ← map_smul, ← hw]
    change P w - (P * P) w = 0
    rw [hP.eq, sub_self]
  exact ⟨y, (sub_eq_zero.mp hz).symm⟩

include hι hns in
/-- In the nonsingular injective `E`, the intersection of two summands is a summand. -/
theorem exists_isCompl_inf_range {P₁ P₂ : Module.End R E} (h₁ : IsIdempotentElem P₁)
    (h₂ : IsIdempotentElem P₂) :
    ∃ C', IsCompl (LinearMap.range P₁ ⊓ LinearMap.range P₂) C' := by
  obtain ⟨C, hDC, -, ⟨C', hC⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective
    hι.injective_module (LinearMap.range P₁ ⊓ LinearMap.range P₂)
  have hle : C ≤ LinearMap.range P₁ ⊓ LinearMap.range P₂ :=
    le_inf (le_range_of_isEssentialIn hι hns h₁ inf_le_left hDC)
      (le_range_of_isEssentialIn hι hns h₂ inf_le_right hDC)
  rw [le_antisymm hle hDC.le] at hC
  exact ⟨C', hC⟩

include hι hns in
/-- **`Q = End_R(E)ᵐᵒᵖ` is left CS**, i.e. every right ideal of `End_R(E)` is essential in a
summand. -/
theorem isCSRing_Q : IsCSRing (Module.End R E)ᵐᵒᵖ := by
  have hregH := isVonNeumannRegular_end hι hns
  have hregQ := isVonNeumannRegular_Q hι hns
  intro N
  let T : Set (Module.End R E) := {f | MulOpposite.op f ∈ N}
  let V : Submodule R E := ⨆ f : T, LinearMap.range (f : Module.End R E)
  obtain ⟨E₁, hVE, -, ⟨E₂, h12⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective
    hι.injective_module V
  set p := proj h12 with hp_def
  have hpp : IsIdempotentElem p := by
    ext x; change p (p x) = p x; exact proj_of_mem h12 (proj_mem h12 x)
  have hpq : IsIdempotentElem (MulOpposite.op p) := by
    change MulOpposite.op p * MulOpposite.op p = MulOpposite.op p
    rw [← MulOpposite.op_mul, hpp.eq]
  refine ⟨Ideal.span {MulOpposite.op p}, ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub hpq⟩, ?_, ?_⟩
  · intro x hx
    have hf : x.unop ∈ T := hx
    have hpf : p * x.unop = x.unop := by
      ext z
      change p (x.unop z) = x.unop z
      exact proj_of_mem h12 (hVE.le ((le_iSup (fun f : T => LinearMap.range (f : Module.End R E))
        ⟨x.unop, hf⟩) ⟨z, rfl⟩))
    refine Ideal.mem_span_singleton'.mpr ⟨x, ?_⟩
    apply MulOpposite.unop_injective
    simpa using hpf
  · intro K hKD hK
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hKD hxK)
    set g := x.unop with hg
    have hgp : g = p * a.unop := by rw [hg, ← ha]; rfl
    have hg0 : g ≠ 0 := fun h => hx0 (by rw [← MulOpposite.op_unop x, ← hg, h]; rfl)
    have hrg : LinearMap.range g ≤ E₁ := by
      rintro _ ⟨z, rfl⟩; rw [hgp]; exact proj_mem h12 _
    have hrg0 : LinearMap.range g ≠ ⊥ := by
      rwa [Ne, LinearMap.range_eq_bot]
    obtain ⟨v, ⟨hvV, hvg⟩, hv0⟩ := (Submodule.ne_bot_iff _).mp (hVE.2 _ hrg hrg0)
    obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup _ hvV
    set I : Ideal (Module.End R E)ᵐᵒᵖ :=
      Ideal.span ((fun f : T => MulOpposite.op (f : Module.End R E)) '' (s : Set T)) with hI
    have hIfg : I.FG := Submodule.fg_span (s.finite_toSet.image _)
    obtain ⟨e', he', hIe'⟩ := exists_isIdempotentElem_span_eq_of_fg hregQ I hIfg
    have hIN : I ≤ N := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨f, -, rfl⟩
      exact f.property
    set k := e'.unop with hk
    have hkk : IsIdempotentElem k := by
      change e'.unop * e'.unop = e'.unop
      have := congrArg MulOpposite.unop he'.eq
      simpa using this
    have hsk : (⨆ i ∈ s, LinearMap.range (i : Module.End R E)) ≤ LinearMap.range k := by
      refine iSup₂_le fun i hi => ?_
      have : MulOpposite.op (i : Module.End R E) ∈ I :=
        Ideal.subset_span ⟨i, hi, rfl⟩
      rw [hIe'] at this
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp this
      have hib : (i : Module.End R E) = k * b.unop := by
        rw [hk, ← MulOpposite.unop_mul, hb, MulOpposite.unop_op]
      rintro _ ⟨z, rfl⟩
      rw [hib]
      exact ⟨b.unop z, rfl⟩
    obtain ⟨y, hy⟩ := hregH g
    have hP2 : IsIdempotentElem (g * y) := by
      change g * y * (g * y) = g * y
      rw [← mul_assoc, ← hy]
    have hrP2 : LinearMap.range g ≤ LinearMap.range (g * y) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨g z, by change (g * y * g) z = g z; rw [← hy]⟩
    obtain ⟨C', hC'⟩ := exists_isCompl_inf_range hι hns hkk hP2
    set p₀ := proj hC' with hp₀
    have hvD : v ∈ LinearMap.range k ⊓ LinearMap.range (g * y) := ⟨hsk hs, hrP2 hvg⟩
    have hp₀v : p₀ v = v := proj_of_mem hC' hvD
    have hp₀0 : p₀ ≠ 0 := fun h => hv0 (by rw [← hp₀v, h]; rfl)
    have hkp : k * p₀ = p₀ := mul_proj_of_le hC' hkk inf_le_left
    have hgp₀ : g * y * p₀ = p₀ := mul_proj_of_le hC' hP2 inf_le_right
    refine (Submodule.ne_bot_iff _).mpr ⟨MulOpposite.op p₀, ⟨?_, ?_⟩, ?_⟩
    · have : MulOpposite.op p₀ = MulOpposite.op p₀ * e' := by
        rw [← MulOpposite.op_unop e', ← MulOpposite.op_mul, ← hk, hkp]
      rw [this]
      exact hIN (I.smul_mem _ (hIe' ▸ Ideal.mem_span_singleton_self e'))
    · have : MulOpposite.op p₀ = MulOpposite.op (y * p₀) * x := by
        rw [← MulOpposite.op_unop x, ← MulOpposite.op_mul, ← hg, ← mul_assoc, hgp₀]
      rw [this]
      exact K.smul_mem _ hxK
    · exact fun h => hp₀0 (MulOpposite.op_injective (by rw [h]; rfl))

end CS


section SqZero

variable {Q : Type*} [Ring Q] (S : Subring Q) (hS : ∀ e : Q, IsIdempotentElem e → e ∈ S)

include hS in
/-- Off-diagonal Peirce corners `e Q (1 - e)` are differences of idempotents. -/
theorem mul_mul_one_sub_mem {e : Q} (he : IsIdempotentElem e) (z : Q) : e * z * (1 - e) ∈ S := by
  have h1 : IsIdempotentElem (e + e * z * (1 - e)) := by
    have h0 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    change (e + e * z * (1 - e)) * (e + e * z * (1 - e)) = e + e * z * (1 - e)
    calc (e + e * z * (1 - e)) * (e + e * z * (1 - e))
        = e * e + e * e * z * (1 - e) + e * z * ((1 - e) * e)
          + e * z * ((1 - e) * e) * z * (1 - e) := by noncomm_ring
      _ = e + e * z * (1 - e) := by rw [h0, he.eq]; noncomm_ring
  have := S.sub_mem (hS _ h1) (hS _ he)
  rwa [add_sub_cancel_left] at this

include hS in
theorem one_sub_mul_mul_mem {e : Q} (he : IsIdempotentElem e) (z : Q) : (1 - e) * z * e ∈ S := by
  have := mul_mul_one_sub_mem S hS he.one_sub z
  rwa [sub_sub_cancel] at this

include hS in
/-- **Generation by idempotents.**  In a von Neumann regular ring, a subring containing every
idempotent contains `a t b` for every square-zero `t`. -/
theorem mul_mem_of_sq_eq_zero (hreg : IsVonNeumannRegular Q) {t : Q} (ht : t * t = 0)
    (a b : Q) : a * t * b ∈ S := by
  obtain ⟨y, hy⟩ := hreg t
  set y' := y * t * y with hy'
  have hty : t * y' * t = t := by rw [hy']; simp only [← mul_assoc]; rw [← hy, ← hy]
  set e₁ := t * y' with he₁d
  set e₂ := y' * t with he₂d
  have he₁ : IsIdempotentElem e₁ := by
    change t * y' * (t * y') = t * y'; rw [← mul_assoc, hty]
  have he₂ : IsIdempotentElem e₂ := by
    change y' * t * (y' * t) = y' * t; rw [mul_assoc, ← mul_assoc t, hty]
  have hte₁ : t * e₁ = 0 := by rw [he₁d, ← mul_assoc, ht, zero_mul]
  have he₂e₁ : e₂ * e₁ = 0 := by
    rw [he₂d, he₁d, mul_assoc, ← mul_assoc t, ht, zero_mul, mul_zero]
  set f := (1 - e₁) * e₂ with hfd
  have hf : IsIdempotentElem f := by
    change (1 - e₁) * e₂ * ((1 - e₁) * e₂) = (1 - e₁) * e₂
    calc (1 - e₁) * e₂ * ((1 - e₁) * e₂) = (1 - e₁) * (e₂ * e₂) - (1 - e₁) * (e₂ * e₁) * e₂ := by
          noncomm_ring
      _ = (1 - e₁) * e₂ := by rw [he₂.eq, he₂e₁]; noncomm_ring
  have he₁t : e₁ * t = t := by rw [he₁d, hty]
  have htf : t * f = t := by
    calc t * f = t * e₂ - t * e₁ * e₂ := by rw [hfd]; noncomm_ring
      _ = t := by rw [hte₁, zero_mul, sub_zero, he₂d, ← mul_assoc, hty]
  have hfe₂ : f * e₂ = f := by rw [hfd, mul_assoc, he₂.eq]
  set s' := f * y' with hs'd
  have hts : t * s' = e₁ := by rw [hs'd, ← mul_assoc, htf]
  have hst : s' * t = f := by rw [hs'd, mul_assoc, ← he₂d, hfe₂]
  have hse₁ : s' * e₁ = s' := by
    rw [hs'd, he₁d, mul_assoc, ← mul_assoc y', ← he₂d, ← mul_assoc, hfe₂]
  have hfmul : f = (1 - e₁) * e₂ := hfd
  -- `s' ∈ S`
  have hs'S : s' ∈ S := by
    have : s' = (1 - e₁) * (e₂ * y') * e₁ := by
      rw [← hse₁, hs'd, hfd]; noncomm_ring
    rw [this]; exact one_sub_mul_mul_mem S hS he₁ _
  have htS : t ∈ S := by
    have : t = e₁ * t * (1 - e₁) := by rw [he₁t, mul_sub, mul_one, hte₁, sub_zero]
    rw [this]; exact mul_mul_one_sub_mem S hS he₁ _
  -- the corner `e₁ Q e₁` lies in `S`
  have hcorner : ∀ z, e₁ * z * e₁ ∈ S := by
    intro z
    have h1 : e₁ * z * e₁ * t = e₁ * (z * e₁ * t) * (1 - e₁) * e₂ := by
      have htf' : t * ((1 - e₁) * e₂) = t := htf
      calc e₁ * z * e₁ * t = e₁ * z * e₁ * (t * ((1 - e₁) * e₂)) := by rw [htf']
        _ = e₁ * (z * e₁ * t) * (1 - e₁) * e₂ := by noncomm_ring
    have h2 : e₁ * z * e₁ = e₁ * z * e₁ * t * s' := by
      rw [mul_assoc (e₁ * z * e₁), hts, mul_assoc (e₁ * z) e₁ e₁, he₁.eq]
    rw [h2, h1]
    exact S.mul_mem (S.mul_mem (mul_mul_one_sub_mem S hS he₁ _) (hS _ he₂)) hs'S
  have hqe₁ : a * e₁ ∈ S := by
    have : a * e₁ = e₁ * a * e₁ + (1 - e₁) * a * e₁ := by noncomm_ring
    rw [this]; exact S.add_mem (hcorner a) (one_sub_mul_mul_mem S hS he₁ a)
  have hfb : f * b ∈ S := by
    have hfbf : f * b * f = s' * (e₁ * (t * b * s') * e₁) * t := by
      rw [← hst]
      calc s' * t * b * (s' * t) = s' * (e₁ * t * b * (s' * e₁)) * t := by
            rw [he₁t, hse₁]; noncomm_ring
        _ = _ := by noncomm_ring
    have : f * b = f * b * f + f * b * (1 - f) := by noncomm_ring
    rw [this, hfbf]
    exact S.add_mem (S.mul_mem (S.mul_mem hs'S (hcorner _)) htS) (mul_mul_one_sub_mem S hS hf b)
  have : a * t * b = a * e₁ * t * (f * b) := by
    rw [mul_assoc a e₁, he₁t, ← mul_assoc, mul_assoc a t f, htf]
  rw [this]
  exact S.mul_mem (S.mul_mem hqe₁ htS) hfb

end SqZero

section Main

variable {R : Type u} [Ring R]

/-- **Structure + compressibility.**  A left nonsingular, left quasi-continuous ring is
compressible. -/
theorem P_144_of_isQC (hqc : IsQC R R) (hns : IsLeftNonsingular R) : P_144 R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  set Q := (Module.End R E)ᵐᵒᵖ
  have hregQ : IsVonNeumannRegular Q := isVonNeumannRegular_Q hι hns
  have hcsQ : IsCSRing Q := isCSRing_Q hι hns
  have hsemiQ := isSemiprime_of_isVonNeumannRegular hregQ
  have hnsQ := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregQ
  have hP144Q : P_144 Q :=
    T_369_left ((p92_iff_isCSRing_of_isVonNeumannRegular hregQ).mpr hcsQ) hregQ
  obtain ⟨u, hu, huc, hab, hmax⟩ := exists_isAbelianAt_central_idempotent hsemiQ hnsQ hcsQ
  have hucomm := Semigroup.mem_center_iff.mp huc
  have h1uc : (1 : Q) - u ∈ Set.center Q := one_sub_mem_center huc
  have h1ucomm := Semigroup.mem_center_iff.mp h1uc
  have hno : ∀ v : Q, IsIdempotentElem v → v ∈ Set.center Q → v * (1 - u) = v →
      IsAbelianAt v → v = 0 := by
    intro v hv hvc hvw hvab
    have h1 : v * u = v := hmax v hv hvc hvab
    calc v = v * (1 - u) := hvw.symm
      _ = v * u * (1 - u) := by rw [h1]
      _ = 0 := by rw [mul_assoc]; simp [hu.eq, mul_sub]
  obtain ⟨m, t, a, b, -, ht, hsum⟩ :=
    T_369_exists_sqZero_sum_of_no_abelian_central_summand hcsQ hregQ hu.one_sub h1uc hno
  set ρ' := ρ hι hns
  have hinj : Function.Injective ρ' := ρ_injective hι hns
  have hS : ∀ e : Q, IsIdempotentElem e → e ∈ ρ'.range :=
    fun e he => mem_range_of_isIdempotentElem hι hns hqc he
  have hQw : ∀ q : Q, q * (1 - u) ∈ ρ'.range := by
    intro q
    rw [← hsum, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_mem_of_sq_eq_zero _ hS hregQ (ht i) _ _
  obtain ⟨h, hh⟩ := hS u hu
  -- transport along the injective `ρ'`
  have hidem : ∀ f : R, IsIdempotentElem (ρ' f) → IsIdempotentElem f := fun f hf =>
    hinj (by rw [map_mul]; exact hf.eq)
  have hcent : ∀ z : R, ρ' z ∈ Set.center Q → z ∈ Set.center R := by
    intro z hz
    rw [Semigroup.mem_center_iff] at hz ⊢
    intro g
    exact hinj (by rw [map_mul, map_mul, hz])
  have hhi : IsIdempotentElem h := hidem h (hh ▸ hu)
  have hhc : h ∈ Set.center R := hcent h (hh ▸ huc)
  refine P_144_of_central_split hhi hhc ?_ ?_
  · intro f hf hfh
    refine hcent f (hab _ (hf.map ρ') ?_)
    rw [← hh, ← map_mul, hfh]
  · intro f hf hfh
    refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hf)
    rintro x ⟨⟨r, rfl⟩, hx⟩
    have hρf : ρ' f * (1 - u) = ρ' f := by rw [← hh, ← map_one ρ', ← map_sub, ← map_mul, hfh]
    have hρf' : (1 - u) * ρ' f = ρ' f := by rw [← h1ucomm, hρf]
    have hmem : ρ' (f * r * f) ∈ cornerCenter (ρ' f) := by
      refine ⟨⟨ρ' r, by simp⟩, ?_⟩
      rintro _ ⟨q, rfl⟩
      obtain ⟨s', hs'⟩ := hQw q
      have : ρ' f * q * ρ' f = ρ' (f * s' * f) := by
        rw [map_mul, map_mul, hs', mul_assoc (ρ' f) (q * (1 - u)), mul_assoc q, hρf',
          mul_assoc]
      change ρ' (f * r * f) * (ρ' f * q * ρ' f) = (ρ' f * q * ρ' f) * ρ' (f * r * f)
      rw [this, ← map_mul, ← map_mul, hx _ ⟨s', rfl⟩]
    rw [hP144Q _ (hf.map ρ')] at hmem
    obtain ⟨z, hz, hzx⟩ := hmem
    obtain ⟨z', hz'⟩ := hQw z
    have hzc := Semigroup.mem_center_iff.mp hz
    refine ⟨z', hcent z' ?_, hinj ?_⟩
    · rw [hz', Semigroup.mem_center_iff]
      intro g
      rw [← mul_assoc, hzc g, mul_assoc, h1ucomm g, ← mul_assoc]
    · change ρ' (f * z' * f) = ρ' (f * r * f)
      rw [← hzx]
      change _ = ρ' f * z * ρ' f
      rw [map_mul, map_mul, hz', mul_assoc (ρ' f) (z * (1 - u)), mul_assoc z, hρf',
        ← mul_assoc]

end Main

end QCNonsingular

end DartLean
