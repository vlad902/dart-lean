module

public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers
public import DartLean.Slop.RingProperties.P_96.Def
public import Mathlib.Order.Filter.Ultrafilter.Cardinality

@[expose] public section

universe u

namespace DartLean

/-! # A left FPF, left Kasch ring has finitely many left primitive ideals

Left-handed throughout.  `primSet R` is the set of annihilators `ann(V)` of the minimal left
ideals `V` of `R`.  Under left Kasch this is the set of all left primitive ideals
`ann(R ⧸ M)`, `M` a maximal left ideal.

* For `E ⊆ primSet R`, `H E` is the sum of the minimal left ideals `V` with `ann V ∈ E`.  It is a
  two-sided ideal (`mul_mem_H`), and `H E ∩ H F = 0` when `E ∩ F = ∅` (`eq_zero_of_mem_H`): a
  simple submodule of `H E` is isomorphic to a summand, so has its annihilator in `E`.
* **Idempotent step** (`exists_sep`).  `R ⧸ H E × R ⧸ H Eᶜ` is faithful, so left FPF makes it a
  generator; its trace lies in `r(H E) + r(H Eᶜ)`, giving `1 = p + e` with `H E p = 0` and
  `H Eᶜ e = 0`.  So right multiplication by `e` is the identity on `H E` and zero on `H Eᶜ`.
* **Ultrafilter count** (`finite_primSet`).  For an ultrafilter `U` on `primSet R`, the elements
  `g` killed on the right by every `V` with `ann V` in some member of `U` form a proper left ideal
  `G U`.  A maximal `M ⊇ G U` has `P_U = ann(R ⧸ M) ∈ primSet R` (left Kasch), and
  `e_E ∈ P_U ⟺ E ∉ U`.  So `U ↦ P_U` is injective, and `primSet R` is finite since an infinite
  type has `2 ^ 2 ^ κ > κ` ultrafilters (`Cardinal.mk_ultrafilter_of_infinite`).
* **Semilocal** (`P_24_of_finite`): if moreover each `R ⧸ ann(R ⧸ M)` is Artinian, `R ⧸ J`
  embeds in the finite product `∏_{P ∈ primSet R} R ⧸ P`.
-/

namespace FPFKaschFT

open Filter

variable {R : Type u} [Ring R]

/-- The annihilators of the minimal left ideals of `R`. -/
def primSet (R : Type u) [Ring R] : Set (Ideal R) :=
  {P | ∃ V : Ideal R, IsSimpleModule R V ∧ Module.annihilator R V = P}

/-- The minimal left ideals whose annihilator lies in `E`. -/
def SV (E : Set (Ideal R)) : Set (Ideal R) :=
  {V | IsSimpleModule R V ∧ Module.annihilator R V ∈ E}

/-- `H E`: the sum of the minimal left ideals whose annihilator lies in `E`. -/
def H (E : Set (Ideal R)) : Ideal R := sSup (SV E)

theorem le_H {E : Set (Ideal R)} {V : Ideal R} (hV : IsSimpleModule R V)
    (hE : Module.annihilator R V ∈ E) : V ≤ H E :=
  le_sSup ⟨hV, hE⟩

instance isSemisimpleModule_H (E : Set (Ideal R)) : IsSemisimpleModule R (H E) := by
  have := isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (s := SV E) (p := id)
    (fun V hV => by
      have : IsSimpleModule R V := hV.1
      change IsSemisimpleModule R V
      infer_instance)
  rw [H, sSup_eq_iSup]
  exact this

/-- A simple submodule of `H E` has its annihilator in `E`. -/
theorem ann_mem_of_le_H {E : Set (Ideal R)} (S : Ideal R) [IsSimpleModule R S] (hS : S ≤ H E) :
    Module.annihilator R S ∈ E := by
  have : ∀ m : SV E, IsSimpleModule R m := fun m => m.property.1
  obtain ⟨V, hV, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup S (SV E) hS
  rw [e.annihilator_eq]
  exact hV.2

/-- `H E ∩ H F = 0` for disjoint `E`, `F`. -/
theorem eq_zero_of_mem_H {E F : Set (Ideal R)} (hEF : Disjoint E F) {a : R} (ha : a ∈ H E)
    (hb : a ∈ H F) : a = 0 := by
  by_contra ha0
  let Z : Ideal R := Submodule.span R {a}
  have hZ1 : Z ≤ H E := (Submodule.span_singleton_le_iff_mem _ _).mpr ha
  have hZ2 : Z ≤ H F := (Submodule.span_singleton_le_iff_mem _ _).mpr hb
  have hZ : Z ≠ ⊥ := fun h0 => ha0 <| by
    have : a ∈ Z := Submodule.mem_span_singleton_self a
    rw [h0] at this
    exact (Submodule.mem_bot _).mp this
  obtain ⟨S, hSZ, hS⟩ := FPFKaschSemilocal.exists_simple_le hZ1 hZ
  exact Set.disjoint_left.mp hEF (ann_mem_of_le_H S (hSZ.trans hZ1))
    (ann_mem_of_le_H S (hSZ.trans hZ2))

/-- Right multiplication carries a minimal left ideal to `0` or to an isomorphic one. -/
theorem mul_mem_of_simple {V : Ideal R} [IsSimpleModule R V] {h : R} (hh : h ∈ V) (r : R) :
    h * r = 0 ∨ ∃ W : Ideal R, IsSimpleModule R W ∧
      Module.annihilator R W = Module.annihilator R V ∧ h * r ∈ W := by
  let f : V →ₗ[R] R := (LinearMap.toSpanSingleton R R r).comp V.subtype
  rcases LinearMap.injective_or_eq_zero f with hf | hf
  · right
    let e := LinearEquiv.ofInjective f hf
    exact ⟨LinearMap.range f, IsSimpleModule.congr e.symm, e.annihilator_eq.symm,
      ⟨⟨h, hh⟩, by simp [f]⟩⟩
  · left
    have := LinearMap.congr_fun hf ⟨h, hh⟩
    simpa [f] using this

/-- `H E` is closed under right multiplication. -/
theorem mul_mem_H {E : Set (Ideal R)} {a : R} (ha : a ∈ H E) (r : R) : a * r ∈ H E := by
  rw [H, sSup_eq_iSup'] at ha
  refine Submodule.iSup_induction (fun V : SV E => (V : Ideal R))
    (motive := fun x => x * r ∈ H E) ha ?_ ?_ ?_
  · intro V x hx
    have : IsSimpleModule R (V : Ideal R) := V.property.1
    rcases mul_mem_of_simple hx r with h0 | ⟨W, hW, hWV, hxW⟩
    · rw [h0]; exact (H E).zero_mem
    · exact le_H hW (hWV ▸ V.property.2) hxW
  · rw [zero_mul]; exact (H E).zero_mem
  · intro x y hx hy; rw [add_mul]; exact (H E).add_mem hx hy

/-- The right annihilator of `H E`, a left ideal. -/
def rAnnH (E : Set (Ideal R)) : Ideal R where
  carrier := {x | ∀ a ∈ H E, a * x = 0}
  add_mem' {x y} hx hy a ha := by rw [mul_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := mul_zero a
  smul_mem' c x hx a ha := by rw [smul_eq_mul, ← mul_assoc]; exact hx _ (mul_mem_H ha c)

/-- **Idempotent step.** Left FPF gives `e` acting on the right as the identity on `H E` and as
zero on `H Eᶜ`. -/
theorem exists_sep (hfpf : P_79.{u}.left R) (E : Set (Ideal R)) :
    ∃ e : R, (∀ a ∈ H E, a * e = a) ∧ ∀ a ∈ H Eᶜ, a * e = 0 := by
  have : FaithfulSMul R ((R ⧸ H E) × (R ⧸ H Eᶜ)) := ⟨fun {r₁ r₂} h => by
    have h1 := h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Prod.mk.injEq, Submodule.Quotient.eq] at h1
    exact sub_eq_zero.mp (eq_zero_of_mem_H disjoint_compl_right h1.1 h1.2)⟩
  have h1 := FPFKasch.one_mem_of_trace hfpf (rAnnH E ⊔ rAnnH Eᶜ)
    (FPFKasch.apply_mem_of_prod (L₁ := H E) (L₂ := H Eᶜ)
      (fun a ha => Ideal.mem_sup_left ha) (fun a ha => Ideal.mem_sup_right ha))
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp h1
  refine ⟨q, fun a ha => ?_, fun a ha => hq a ha⟩
  have hap : a * p = 0 := hp a ha
  calc a * q = a * p + a * q := by rw [hap, zero_add]
    _ = a := by rw [← mul_add, hpq, mul_one]

theorem mem_annihilator_quot_iff {M : Ideal R} {x : R} :
    x ∈ Module.annihilator R (R ⧸ M) ↔ ∀ r : R, x * r ∈ M := by
  rw [Module.mem_annihilator]
  constructor
  · intro h r
    have := h (Submodule.Quotient.mk r)
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero] at this
  · intro h m
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective M m
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact h r

theorem annihilator_quot_le (M : Ideal R) : Module.annihilator R (R ⧸ M) ≤ M := fun x hx => by
  simpa using mem_annihilator_quot_iff.mp hx 1

/-- Under left Kasch, every left primitive ideal `ann(R ⧸ M)` lies in `primSet R`. -/
theorem annihilator_mem_primSet (hK : P_81.{u}.left R) {M : Ideal R} (hM : M.IsMaximal) :
    Module.annihilator R (R ⧸ M) ∈ primSet R := by
  have : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
  obtain ⟨I, hI, ⟨e⟩⟩ := hK (R ⧸ M) this
  exact ⟨I, hI, e.annihilator_eq.symm⟩

section Ultra

variable (R)

/-- The left ideal `G U` of the ultrafilter argument. -/
def G (U : Ultrafilter (primSet R)) : Ideal R where
  carrier := {g | ∃ F ∈ U, ∀ P ∈ F, ∀ V : Ideal R, IsSimpleModule R V →
    Module.annihilator R V = P.val → ∀ h ∈ V, h * g = 0}
  add_mem' := by
    rintro x y ⟨F₁, hF₁, h₁⟩ ⟨F₂, hF₂, h₂⟩
    refine ⟨F₁ ∩ F₂, inter_mem hF₁ hF₂, fun P hP V hV hVP h hh => ?_⟩
    rw [mul_add, h₁ P hP.1 V hV hVP h hh, h₂ P hP.2 V hV hVP h hh, add_zero]
  zero_mem' := ⟨Set.univ, univ_mem, fun _ _ _ _ _ h _ => mul_zero h⟩
  smul_mem' := by
    rintro c g ⟨F, hF, hg⟩
    refine ⟨F, hF, fun P hP V hV hVP h hh => ?_⟩
    rw [smul_eq_mul, ← mul_assoc]
    rcases mul_mem_of_simple hh c with h0 | ⟨W, hW, hWV, hW'⟩
    · rw [h0, zero_mul]
    · exact hg P hP W hW (hWV.trans hVP) _ hW'

variable {R}

theorem one_notMem_G (U : Ultrafilter (primSet R)) : (1 : R) ∉ G R U := by
  rintro ⟨F, hF, h⟩
  obtain ⟨P, hP⟩ := U.nonempty_of_mem hF
  obtain ⟨V, hV, hVP⟩ := P.property
  have := IsSimpleModule.nontrivial R V
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : V)
  exact hx0 (Subtype.ext (by simpa using h P hP V hV hVP x hx))

end Ultra

/-- Over a left FPF, left Kasch ring, the set `primSet R` of annihilators of
minimal left ideals (= all left primitive ideals) is finite. -/
theorem finite_primSet (hfpf : P_79.{u}.left R) (hK : P_81.{u}.left R) :
    (primSet R).Finite := by
  classical
  -- the separating elements `e_E`
  have hsep : ∀ E : Set (primSet R), ∃ e : R,
      (∀ V : Ideal R, IsSimpleModule R V → ∀ hV : Module.annihilator R V ∈ primSet R,
        (⟨_, hV⟩ : primSet R) ∈ E → ∀ h ∈ V, h * e = h) ∧
      (∀ V : Ideal R, IsSimpleModule R V → ∀ hV : Module.annihilator R V ∈ primSet R,
        (⟨_, hV⟩ : primSet R) ∉ E → ∀ h ∈ V, h * e = 0) := by
    intro E
    obtain ⟨e, he1, he0⟩ := exists_sep hfpf (Subtype.val '' E)
    refine ⟨e, fun V hV hVp hE h hh => he1 h (le_H (E := Subtype.val '' E) hV ⟨_, hE, rfl⟩ hh),
      fun V hV hVp hE h hh => he0 h (le_H (E := (Subtype.val '' E)ᶜ) hV ?_ hh)⟩
    rintro ⟨P, hP, hPe⟩
    have : P = (⟨_, hVp⟩ : primSet R) := Subtype.ext hPe
    exact hE (this ▸ hP)
  choose e he1 he0 using hsep
  -- a maximal left ideal over `G U`
  have hM : ∀ U : Ultrafilter (primSet R), ∃ M : Ideal R, M.IsMaximal ∧ G R U ≤ M := fun U => by
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (G R U)
      ((Ideal.ne_top_iff_one _).mpr (one_notMem_G U))
    exact ⟨M, hM, hle⟩
  choose M hMmax hGM using hM
  let f : Ultrafilter (primSet R) → primSet R := fun U =>
    ⟨Module.annihilator R (R ⧸ M U), annihilator_mem_primSet hK (hMmax U)⟩
  -- `e_E ∈ P_U` iff `E ∉ U`
  have hnot : ∀ U E, E ∉ U → e E ∈ Module.annihilator R (R ⧸ M U) := fun U E hE =>
    mem_annihilator_quot_iff.mpr fun r => hGM U
      ⟨Eᶜ, Ultrafilter.compl_mem_iff_notMem.mpr hE, fun P hP V hV hVP h hh => by
        obtain ⟨P, hPp⟩ := P
        subst hVP
        rw [← mul_assoc, he0 E V hV hPp hP h hh, zero_mul]⟩
  have hin : ∀ U E, E ∈ U → e E ∉ Module.annihilator R (R ⧸ M U) := fun U E hE hmem => by
    have h1 : 1 - e E ∈ Module.annihilator R (R ⧸ M U) :=
      mem_annihilator_quot_iff.mpr fun r => hGM U
        ⟨E, hE, fun P hP V hV hVP h hh => by
          obtain ⟨P, hPp⟩ := P
          subst hVP
          rw [← mul_assoc, mul_sub, mul_one, he1 E V hV hPp hP h hh, sub_self, zero_mul]⟩
    have h2 := (Module.annihilator R (R ⧸ M U)).add_mem h1 hmem
    rw [sub_add_cancel] at h2
    exact (hMmax U).ne_top ((Ideal.eq_top_iff_one _).mpr (annihilator_quot_le _ h2))
  have hinj : Function.Injective f := by
    intro U U' hUU'
    have hval : Module.annihilator R (R ⧸ M U) = Module.annihilator R (R ⧸ M U') :=
      congrArg Subtype.val hUU'
    refine Ultrafilter.eq_of_le fun E hE => ?_
    by_contra hE'
    exact hin U' E hE (hval ▸ hnot U E hE')
  by_contra hinf
  have : Infinite (primSet R) := Set.infinite_coe_iff.mpr hinf
  have hle := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_ultrafilter_of_infinite] at hle
  exact absurd hle (not_le.mpr ((Cardinal.cantor _).trans (Cardinal.cantor _)))

/-- **Semilocal from finitely many primitive ideals.** Left FPF ∧ left Kasch, plus every left
primitive factor `R ⧸ ann(R ⧸ M)` Artinian as a left module, gives semilocal. -/
theorem P_24_of_fpf_kasch (hfpf : P_79.{u}.left R) (hK : P_81.{u}.left R)
    (hart : ∀ M : Ideal R, M.IsMaximal → IsArtinian R (R ⧸ Module.annihilator R (R ⧸ M))) :
    P_24 R := by
  have hfin := finite_primSet hfpf hK
  have : Finite (primSet R) := hfin.to_subtype
  let φ : R →ₗ[R] (∀ P : primSet R, R ⧸ (P : Ideal R)) := LinearMap.pi fun P => Submodule.mkQ _
  have hker : LinearMap.ker φ ≤ Ring.jacobson R := by
    intro x hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro M hM
    have := congrFun (LinearMap.mem_ker.mp hx) ⟨_, annihilator_mem_primSet hK hM⟩
    simp only [φ, LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero] at this
    exact annihilator_quot_le M this
  have hartP : ∀ P : primSet R, IsArtinian R (R ⧸ (P : Ideal R)) := by
    intro P
    obtain ⟨V, hV, hVP⟩ := P.property
    rw [← hVP]
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hV
    rw [e.annihilator_eq]
    exact hart I hI
  have h1 : IsArtinian R (R ⧸ LinearMap.ker φ) :=
    isArtinian_of_linearEquiv (φ.quotKerEquivRange).symm
  have h2 : IsArtinian R (R ⧸ Ring.jacobson R) :=
    isArtinian_of_surjective _ (Submodule.factor hker) (Submodule.factor_surjective hker)
  exact isArtinian_of_tower R h2

/-- **Left quasi-duo**: `ann(R ⧸ M) = M` for every maximal left ideal, so each primitive factor is
simple. -/
theorem artinian_of_P_96 (h96 : P_96.left R) (M : Ideal R) (hM : M.IsMaximal) :
    IsArtinian R (R ⧸ Module.annihilator R (R ⧸ M)) := by
  have heq : Module.annihilator R (R ⧸ M) = M :=
    le_antisymm (annihilator_quot_le M) fun x hx =>
      mem_annihilator_quot_iff.mpr fun r => h96 M hM x hx r
  rw [heq]
  have : IsSimpleModule R (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.out
  infer_instance

/-- An Artinian quotient ring `R ⧸ P` is Artinian as a left `R`-module. -/
theorem isArtinian_of_isArtinianRing_quot (P : Ideal R) [P.IsTwoSided]
    [IsArtinianRing (R ⧸ P)] : IsArtinian R (R ⧸ P) := by
  have : RingHomSurjective (Ideal.Quotient.mk P) := ⟨Ideal.Quotient.mk_surjective⟩
  let l : (R ⧸ P) →ₛₗ[Ideal.Quotient.mk P] (R ⧸ P) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        change r • Ideal.Quotient.mk P s = Ideal.Quotient.mk P r * Ideal.Quotient.mk P s
        rw [← map_mul]
        rfl }
  exact (l.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance

end FPFKaschFT

end DartLean
