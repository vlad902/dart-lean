module

public import DartLean.Slop.FPF.FPFKaschFiniteTypes

@[expose] public section

universe u

namespace DartLean

/-! # A left FPF, left Kasch ring has finitely many simple left modules up to isomorphism

The isomorphism-type form of `FPFKaschFT.finite_primSet`, by the same ultrafilter argument with
isomorphism classes of minimal left ideals in place of their annihilators.  Left-handed
throughout.

* `SType R` is the type of isomorphism classes of minimal left ideals.  Under left Kasch every
  simple left module is isomorphic to a minimal left ideal, so these are all the simple types.
* For `E : Set (SType R)`, `H E` is the sum of the minimal left ideals whose class lies in `E`.
  Right multiplication sends a minimal left ideal to `0` or to an isomorphic one, so `H E` is a
  two-sided ideal; and `H E ∩ H Eᶜ = 0`, since a simple submodule of `H E` is isomorphic to one of
  the summands.
* **Idempotent step** (`exists_sep`).  `R ⧸ H E × R ⧸ H Eᶜ` is faithful, so left FPF makes it a
  generator, which gives `e` acting on the right as the identity on `H E` and as zero on `H Eᶜ`.
* **Ultrafilter count** (`finite_sType`).  For an ultrafilter `U` on `SType R`, the elements `g`
  killed on the right by every minimal left ideal with class in some member of `U` form a proper
  left ideal `G U`.  Choose a maximal `M ⊇ G U` and send `U` to the class of `R ⧸ M` (left Kasch).
  Since `e_E` annihilates `R ⧸ M` iff `E ∉ U`, this map is injective, and an infinite type has
  more than its cardinality of ultrafilters.

This gives finitely many simple types.  The primitive-ideal form is
`FPFKaschFT.finite_primSet`.
-/

namespace FPFKaschTypes

open Filter

variable {R : Type u} [Ring R]

/-- The minimal left ideals of `R`. -/
def MinIdeal (R : Type u) [Ring R] : Type u := {V : Ideal R // IsSimpleModule R V}

/-- Isomorphism of minimal left ideals as left modules. -/
instance isoSetoid : Setoid (MinIdeal R) where
  r V W := Nonempty (V.val ≃ₗ[R] W.val)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Isomorphism classes of minimal left ideals (under left Kasch: of simple left modules). -/
def SType (R : Type u) [Ring R] : Type u := Quotient (isoSetoid (R := R))

/-- The class of a minimal left ideal. -/
def cls (V : MinIdeal R) : SType R := Quotient.mk _ V

theorem cls_eq_of_equiv {V W : MinIdeal R} (e : V.val ≃ₗ[R] W.val) : cls V = cls W :=
  Quotient.sound ⟨e⟩

/-- The minimal left ideals whose class lies in `E`. -/
def SV (E : Set (SType R)) : Set (Ideal R) :=
  {V | ∃ h : IsSimpleModule R V, cls ⟨V, h⟩ ∈ E}

/-- `H E`: the sum of the minimal left ideals whose class lies in `E`. -/
def H (E : Set (SType R)) : Ideal R := sSup (SV E)

theorem le_H {E : Set (SType R)} (V : MinIdeal R) (hE : cls V ∈ E) : V.val ≤ H E :=
  le_sSup ⟨V.property, hE⟩

instance isSemisimpleModule_H (E : Set (SType R)) : IsSemisimpleModule R (H E) := by
  have := isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (s := SV E) (p := id)
    (fun V hV => by
      obtain ⟨h, -⟩ := hV
      change IsSemisimpleModule R V
      infer_instance)
  rw [H, sSup_eq_iSup]
  exact this

/-- A simple submodule of `H E` has its class in `E`. -/
theorem cls_mem_of_le_H {E : Set (SType R)} (S : MinIdeal R) (hS : S.val ≤ H E) : cls S ∈ E := by
  have : ∀ m : SV E, IsSimpleModule R m := fun m => m.property.fst
  have := S.property
  obtain ⟨V, ⟨hV, hVE⟩, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup S.val (SV E) hS
  rwa [cls_eq_of_equiv (V := S) (W := ⟨V, hV⟩) e]

/-- `H E ∩ H F = 0` for disjoint `E`, `F`. -/
theorem eq_zero_of_mem_H {E F : Set (SType R)} (hEF : Disjoint E F) {a : R} (ha : a ∈ H E)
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
  exact Set.disjoint_left.mp hEF (cls_mem_of_le_H ⟨S, hS⟩ (hSZ.trans hZ1))
    (cls_mem_of_le_H ⟨S, hS⟩ (hSZ.trans hZ2))

/-- Right multiplication carries a minimal left ideal to `0` or to an isomorphic one. -/
theorem mul_mem_of_simple (V : MinIdeal R) {h : R} (hh : h ∈ V.val) (r : R) :
    h * r = 0 ∨ ∃ W : MinIdeal R, cls W = cls V ∧ h * r ∈ W.val := by
  have := V.property
  let f : V.val →ₗ[R] R := (LinearMap.toSpanSingleton R R r).comp V.val.subtype
  rcases LinearMap.injective_or_eq_zero f with hf | hf
  · right
    let e := LinearEquiv.ofInjective f hf
    exact ⟨⟨LinearMap.range f, IsSimpleModule.congr e.symm⟩,
      cls_eq_of_equiv (V := ⟨_, IsSimpleModule.congr e.symm⟩) (W := V) e.symm,
      ⟨⟨h, hh⟩, by simp [f]⟩⟩
  · left
    have := LinearMap.congr_fun hf ⟨h, hh⟩
    simpa [f] using this

/-- `H E` is closed under right multiplication. -/
theorem mul_mem_H {E : Set (SType R)} {a : R} (ha : a ∈ H E) (r : R) : a * r ∈ H E := by
  rw [H, sSup_eq_iSup'] at ha
  refine Submodule.iSup_induction (fun V : SV E => (V : Ideal R))
    (motive := fun x => x * r ∈ H E) ha ?_ ?_ ?_
  · intro V x hx
    obtain ⟨hV, hVE⟩ := V.property
    rcases mul_mem_of_simple ⟨V, hV⟩ hx r with h0 | ⟨W, hWV, hxW⟩
    · rw [h0]; exact (H E).zero_mem
    · exact le_H W (hWV ▸ hVE) hxW
  · rw [zero_mul]; exact (H E).zero_mem
  · intro x y hx hy; rw [add_mul]; exact (H E).add_mem hx hy

/-- The right annihilator of `H E`, a left ideal. -/
def rAnnH (E : Set (SType R)) : Ideal R where
  carrier := {x | ∀ a ∈ H E, a * x = 0}
  add_mem' {x y} hx hy a ha := by rw [mul_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := mul_zero a
  smul_mem' c x hx a ha := by rw [smul_eq_mul, ← mul_assoc]; exact hx _ (mul_mem_H ha c)

/-- **Idempotent step.** Left FPF gives `e` acting on the right as the identity on `H E` and as
zero on `H Eᶜ`. -/
theorem exists_sep (hfpf : P_79.{u}.left R) (E : Set (SType R)) :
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

section Ultra

variable (R)

/-- The left ideal `G U` of the ultrafilter argument. -/
def G (U : Ultrafilter (SType R)) : Ideal R where
  carrier := {g | ∃ F ∈ U, ∀ V : MinIdeal R, cls V ∈ F → ∀ h ∈ V.val, h * g = 0}
  add_mem' := by
    rintro x y ⟨F₁, hF₁, h₁⟩ ⟨F₂, hF₂, h₂⟩
    refine ⟨F₁ ∩ F₂, inter_mem hF₁ hF₂, fun V hV h hh => ?_⟩
    rw [mul_add, h₁ V hV.1 h hh, h₂ V hV.2 h hh, add_zero]
  zero_mem' := ⟨Set.univ, univ_mem, fun _ _ h _ => mul_zero h⟩
  smul_mem' := by
    rintro c g ⟨F, hF, hg⟩
    refine ⟨F, hF, fun V hV h hh => ?_⟩
    rw [smul_eq_mul, ← mul_assoc]
    rcases mul_mem_of_simple V hh c with h0 | ⟨W, hWV, hW'⟩
    · rw [h0, zero_mul]
    · exact hg W (hWV ▸ hV) _ hW'

variable {R}

theorem one_notMem_G (U : Ultrafilter (SType R)) : (1 : R) ∉ G R U := by
  rintro ⟨F, hF, h⟩
  obtain ⟨t, ht⟩ := U.nonempty_of_mem hF
  let V : MinIdeal R := Quotient.out t
  have hV : cls V = t := Quotient.out_eq t
  have := V.property
  have := IsSimpleModule.nontrivial R V.val
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : V.val)
  exact hx0 (Subtype.ext (by simpa using h V (hV ▸ ht) x hx))

end Ultra

/-- Over a left FPF, left Kasch ring there are only finitely
many isomorphism classes of minimal left ideals (equivalently, of simple left modules). -/
theorem finite_sType (hfpf : P_79.{u}.left R) (hK : P_81.{u}.left R) : Finite (SType R) := by
  classical
  have hsep : ∀ E : Set (SType R), ∃ e : R,
      (∀ V : MinIdeal R, cls V ∈ E → ∀ h ∈ V.val, h * e = h) ∧
      (∀ V : MinIdeal R, cls V ∉ E → ∀ h ∈ V.val, h * e = 0) := by
    intro E
    obtain ⟨e, he1, he0⟩ := exists_sep hfpf E
    exact ⟨e, fun V hE h hh => he1 h (le_H V hE hh),
      fun V hE h hh => he0 h (le_H (E := Eᶜ) V hE hh)⟩
  choose e he1 he0 using hsep
  have hM : ∀ U : Ultrafilter (SType R), ∃ M : Ideal R, M.IsMaximal ∧ G R U ≤ M := fun U => by
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (G R U)
      ((Ideal.ne_top_iff_one _).mpr (one_notMem_G U))
    exact ⟨M, hM, hle⟩
  choose M hMmax hGM using hM
  -- the simple type of `R ⧸ M U`, realized by a minimal left ideal (left Kasch)
  have hI : ∀ U : Ultrafilter (SType R), ∃ I : MinIdeal R, Nonempty ((R ⧸ M U) ≃ₗ[R] I.val) :=
    fun U => by
      have : IsSimpleModule R (R ⧸ M U) := isSimpleModule_iff_isCoatom.mpr (hMmax U).out
      obtain ⟨I, hI, he⟩ := hK (R ⧸ M U) this
      exact ⟨⟨I, hI⟩, he⟩
  choose I hIe using hI
  let f : Ultrafilter (SType R) → SType R := fun U => cls (I U)
  -- `e_E ∈ ann(R ⧸ M U)` iff `E ∉ U`
  have hnot : ∀ U E, E ∉ U → e E ∈ Module.annihilator R (R ⧸ M U) := fun U E hE =>
    FPFKaschFT.mem_annihilator_quot_iff.mpr fun r => hGM U
      ⟨Eᶜ, Ultrafilter.compl_mem_iff_notMem.mpr hE, fun V hV h hh => by
        rw [← mul_assoc, he0 E V hV h hh, zero_mul]⟩
  have hin : ∀ U E, E ∈ U → e E ∉ Module.annihilator R (R ⧸ M U) := fun U E hE hmem => by
    have h1 : 1 - e E ∈ Module.annihilator R (R ⧸ M U) :=
      FPFKaschFT.mem_annihilator_quot_iff.mpr fun r => hGM U
        ⟨E, hE, fun V hV h hh => by
          rw [← mul_assoc, mul_sub, mul_one, he1 E V hV h hh, sub_self, zero_mul]⟩
    have h2 := (Module.annihilator R (R ⧸ M U)).add_mem h1 hmem
    rw [sub_add_cancel] at h2
    exact (hMmax U).ne_top ((Ideal.eq_top_iff_one _).mpr (FPFKaschFT.annihilator_quot_le _ h2))
  have hinj : Function.Injective f := by
    intro U U' hUU'
    obtain ⟨e₁⟩ := hIe U
    obtain ⟨e₂⟩ := hIe U'
    obtain ⟨e₃⟩ : Nonempty ((I U).val ≃ₗ[R] (I U').val) := Quotient.exact hUU'
    have hval : Module.annihilator R (R ⧸ M U) = Module.annihilator R (R ⧸ M U') :=
      (e₁.trans (e₃.trans e₂.symm)).annihilator_eq
    refine Ultrafilter.eq_of_le fun E hE => ?_
    by_contra hE'
    exact hin U' E hE (hval ▸ hnot U E hE')
  by_contra hinf
  have : Infinite (SType R) := not_finite_iff_infinite.mp hinf
  have hle := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_ultrafilter_of_infinite] at hle
  exact absurd hle (not_le.mpr ((Cardinal.cantor _).trans (Cardinal.cantor _)))

/-- Under left Kasch, every simple left module is isomorphic to the chosen representative of
some class in `SType R`. -/
theorem exists_equiv_out (hK : P_81.{u}.left R) (A : Type u) [AddCommGroup A] [Module R A]
    [IsSimpleModule R A] : ∃ t : SType R, Nonempty (A ≃ₗ[R] (Quotient.out t : MinIdeal R).val) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hK A inferInstance
  refine ⟨cls ⟨I, hI⟩, ?_⟩
  obtain ⟨e'⟩ : Nonempty ((⟨I, hI⟩ : MinIdeal R).val ≃ₗ[R] (Quotient.out (cls ⟨I, hI⟩)).val) :=
    Quotient.exact (Quotient.out_eq (cls (⟨I, hI⟩ : MinIdeal R))).symm
  exact ⟨e.trans e'⟩

end FPFKaschTypes

end DartLean
