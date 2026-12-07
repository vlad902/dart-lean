module

public import DartLean.Slop.Regular.InternalCancellation
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingProperties.P_7.Def

@[expose] public section

universe u

namespace DartLean

/-!
# Quasi-continuous Dedekind-finite modules have internal cancellation

Mohamed–Müller, *Continuous and Discrete Modules* (LMS Lecture Notes 147, 1990), Theorem 2.33:
a quasi-continuous module `M` (conditions (C1) and (C3)) that is directly finite has the internal
cancellation property.  At `M = R` this is "a Dedekind-finite left quasi-continuous ring is an IC
ring" (`QuasiContIC.ic_of_P_109`).

The proof here is a streamlined version of Mohamed–Müller's, specialised to the directly finite
case (no type decomposition of injective modules is needed):

* `IsQC` packages (C1) + (C3) for an arbitrary module; `relInj_of_isSummand` is Prop. 2.10 in the
  form "a summand `B` is `A`-injective for every `A` with `A ∩ B = 0`".
* `nonempty_equiv_of_hull_equiv` (Lemma 1.13 / Cor. 1.16): relatively injective submodules with
  isomorphic injective hulls are isomorphic; `nonempty_equiv_of_essential` is the version with
  isomorphic essential submodules.
* `eq_bot_of_shift` (a quasi-continuous analogue of Prop. 1.27): a directly finite quasi-continuous
  module contains no independent sequence `P₀ ≅ P₁ ≅ ⋯` of nonzero submodules.
* `modDF_hull` (Lemma 2.28 (2), one direction): the injective hull of a directly finite
  quasi-continuous module is directly finite (via `isCompl_comap_of_isCompl`, Theorem 2.8 (1)⟹(4)).
* `icMod_of_injective` (Prop. 1.28): directly finite injective modules have internal
  cancellation — the maximal partial isomorphism of `InternalCancellation.lean` plus an iteration
  that would otherwise produce an independent sequence of isomorphic nonzero submodules.
* `icMod_of_isQC` (Theorem 2.33 for directly finite `M`): with `M = A₁ ⊕ B₁ = A₂ ⊕ B₂`,
  `A₁ ≅ A₂`, one chooses `B₂` so that `U = B₁ ∩ B₂` is a summand, writes `Bᵢ = U ⊕ Xᵢ`, cancels in
  the (directly finite) injective hull to get `E(X₁) ≅ E(X₂)`, and concludes `X₁ ≅ X₂` because
  `X₁ ∩ X₂ = 0` makes them relatively injective.  This replaces Mohamed–Müller's Theorem 2.31.
-/

namespace QuasiContIC

open InternalCancellation

section Basic

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- `S` is a direct summand. -/
def IsSummand (S : Submodule R M) : Prop := ∃ T, IsCompl S T

variable (R M) in
/-- **Quasi-continuous** module: (C1) every submodule is essential in a summand, and (C3) the sum
of two disjoint summands is a summand. -/
structure IsQC : Prop where
  c1 : ∀ X : Submodule R M, ∃ S, IsSummand S ∧ IsEssentialIn X S
  c3 : ∀ S T : Submodule R M, IsSummand S → IsSummand T → Disjoint S T → IsSummand (S ⊔ T)

variable (R M) in
/-- **Directly finite** module: not isomorphic to a proper direct summand of itself. -/
def ModDF : Prop := ∀ S : Submodule R M, IsSummand S → Nonempty (M ≃ₗ[R] S) → S = ⊤

/-- `B` is **`A`-injective**: homomorphisms from submodules of `A` to `B` extend to `A`. -/
def RelInj (A B : Submodule R M) : Prop :=
  ∀ (X : Submodule R M) (hX : X ≤ A) (f : X →ₗ[R] B),
    ∃ g : A →ₗ[R] B, ∀ x : X, g (Submodule.inclusion hX x) = f x

/-- A submodule maximal among those disjoint from `B` is a summand (by (C1)). -/
theorem isSummand_of_maximal (hQC : IsQC R M) {B T : Submodule R M}
    (hT : Maximal (fun c => Disjoint B c) T) : IsSummand T := by
  obtain ⟨S, hS, hTS⟩ := hQC.c1 T
  have hBS : Disjoint B S := by
    rw [disjoint_iff]
    by_contra hne
    refine hTS.2 (B ⊓ S) inf_le_right hne ?_
    rw [eq_bot_iff]
    calc T ⊓ (B ⊓ S) ≤ B ⊓ T := le_inf (inf_le_right.trans inf_le_left) inf_le_left
      _ = ⊥ := disjoint_iff.mp hT.1
  have : S ≤ T := hT.2 hBS hTS.le
  rw [← le_antisymm this hTS.le]; exact hS

/-- In a quasi-continuous module, anything disjoint from a summand `B` extends to a complement
of `B`. -/
theorem exists_isCompl_of_disjoint (hQC : IsQC R M) {B U : Submodule R M} (hB : IsSummand B)
    (hUB : Disjoint B U) : ∃ T, U ≤ T ∧ IsCompl T B := by
  obtain ⟨T, hUT, hT⟩ := exists_maximal_disjoint_of_le hUB
  obtain ⟨K, hK⟩ := hQC.c3 T B (isSummand_of_maximal hQC hT) hB hT.1.symm
  have hess : IsEssential (B ⊔ T) := isEssential_sup_of_maximal_disjoint hT
  have htop : T ⊔ B = ⊤ := eq_top_of_isCompl_of_isEssential hK (by rwa [sup_comm])
  exact ⟨T, hUT, ⟨hT.1.symm, codisjoint_iff.mpr htop⟩⟩

/-- **Mohamed–Müller 2.10.**  In a quasi-continuous module a summand `B` is `A`-injective for
every `A` with `A ∩ B = 0`. -/
theorem relInj_of_isSummand (hQC : IsQC R M) {A B : Submodule R M} (hB : IsSummand B)
    (hAB : Disjoint A B) : RelInj A B := by
  intro X hX f
  let γ : X →ₗ[R] M := X.subtype - B.subtype ∘ₗ f
  have hγ : ∀ x : X, γ x = (x : M) - (f x : M) := fun x => rfl
  have hdisj : Disjoint B (LinearMap.range γ) := by
    rw [disjoint_iff_inf_le]
    rintro _ ⟨hb, ⟨x, rfl⟩⟩
    have hxB : (x : M) ∈ B := by
      have : (x : M) = γ x + (f x : M) := by rw [hγ]; abel
      rw [this]; exact add_mem hb (f x).property
    have hx0 : (x : M) = 0 := by
      have := hAB.le_bot ⟨hX x.property, hxB⟩; simpa using this
    have : x = 0 := Subtype.ext hx0
    simp [this]
  obtain ⟨T, hT, hTB⟩ := exists_isCompl_of_disjoint hQC hB hdisj
  refine ⟨B.projectionOnto T hTB.symm ∘ₗ A.subtype, fun x => ?_⟩
  have hmem : γ x ∈ T := hT ⟨x, rfl⟩
  have h0 := (Submodule.projectionOnto_apply_eq_zero_iff hTB.symm).mpr hmem
  rw [hγ, map_sub, Submodule.projectionOnto_apply_left, sub_eq_zero] at h0
  exact h0

/-- **Mohamed–Müller 1.13.**  If `B` is `A`-injective, `ι : M ↪ E`, `ι B` is essential in `QB`,
then every map `A → QB` actually lands in `ι B`. -/
theorem map_mem_of_relInj {E : Type u} [AddCommGroup E] [Module R E] (ι : M →ₗ[R] E)
    (hι : Function.Injective ι) {A B : Submodule R M} (hAB : RelInj A B) {QB : Submodule R E}
    (hB : IsEssentialIn (B.map ι) QB) (γ : A →ₗ[R] E) (hγ : ∀ a, γ a ∈ QB) :
    ∀ a, γ a ∈ B.map ι := by
  let eB : B ≃ₗ[R] B.map ι := Submodule.equivMapOfInjective ι hι B
  have heB : ∀ y : B.map ι, ι (eB.symm y) = y := fun y => by
    have := Submodule.coe_equivMapOfInjective_apply ι hι B (eB.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  let X : Submodule R M := ((B.map ι).comap γ).map A.subtype
  have hX : X ≤ A := by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hXmem : ∀ x : X, γ (Submodule.inclusion hX x) ∈ B.map ι := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    have : Submodule.inclusion hX ⟨_, ⟨y, hy, rfl⟩⟩ = y := Subtype.ext rfl
    rw [this]; exact hy
  let f : X →ₗ[R] B := eB.symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (B.map ι) (γ ∘ₗ Submodule.inclusion hX) hXmem
  obtain ⟨h, hh⟩ := hAB X hX f
  have key : ∀ a : A, γ a = ι (h a) := by
    intro a
    by_contra hne
    set d := γ a - ι (h a) with hd
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    have hdQ : d ∈ QB := sub_mem (hγ a) (hB.le ⟨h a, (h a).property, rfl⟩)
    obtain ⟨r, hr0, hrB⟩ := exists_smul_mem_of_isEssentialIn hB hdQ hd0
    have hsplit : γ (r • a) = r • d + ι (h (r • a)) := by
      rw [hd, smul_sub, map_smul, map_smul, Submodule.coe_smul, map_smul]; abel
    have hra : γ (r • a) ∈ B.map ι := by
      rw [hsplit]; exact add_mem hrB ⟨h (r • a), (h (r • a)).property, rfl⟩
    have hraX : ((r • a : A) : M) ∈ X := ⟨r • a, hra, rfl⟩
    have h1 := hh ⟨_, hraX⟩
    have hinc : Submodule.inclusion hX ⟨_, hraX⟩ = r • a := Subtype.ext rfl
    rw [hinc] at h1
    have h2 : ι (h (r • a)) = γ (r • a) := by
      rw [h1]
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [heB]
      change γ (Submodule.inclusion hX ⟨_, hraX⟩) = _
      rw [hinc]
    apply hr0
    have : r • d = γ (r • a) - ι (h (r • a)) := by rw [hsplit]; abel
    rw [this, h2, sub_self]
  intro a; rw [key a]; exact ⟨h a, (h a).property, rfl⟩

/-- **Mohamed–Müller 1.16.**  Mutually relatively injective submodules with isomorphic injective
hulls are isomorphic. -/
theorem nonempty_equiv_of_hull_equiv {E : Type u} [AddCommGroup E] [Module R E]
    (ι : M →ₗ[R] E) (hι : Function.Injective ι) {A B : Submodule R M} (hAB : RelInj A B)
    (hBA : RelInj B A) {QA QB : Submodule R E} (hA : IsEssentialIn (A.map ι) QA)
    (hB : IsEssentialIn (B.map ι) QB) (G : QA ≃ₗ[R] QB) : Nonempty (A ≃ₗ[R] B) := by
  have hAm : ∀ a : A, ι a ∈ QA := fun a => hA.le ⟨a, a.property, rfl⟩
  have hBm : ∀ b : B, ι b ∈ QB := fun b => hB.le ⟨b, b.property, rfl⟩
  let jA : A →ₗ[R] QA := LinearMap.codRestrict QA (ι ∘ₗ A.subtype) hAm
  let jB : B →ₗ[R] QB := LinearMap.codRestrict QB (ι ∘ₗ B.subtype) hBm
  let γA : A →ₗ[R] E := QB.subtype ∘ₗ G.toLinearMap ∘ₗ jA
  let γB : B →ₗ[R] E := QA.subtype ∘ₗ G.symm.toLinearMap ∘ₗ jB
  have h1 := map_mem_of_relInj ι hι hAB hB γA (fun a => (G (jA a)).property)
  have h2 := map_mem_of_relInj ι hι hBA hA γB (fun b => (G.symm (jB b)).property)
  let eA : A ≃ₗ[R] A.map ι := Submodule.equivMapOfInjective ι hι A
  let eB : B ≃ₗ[R] B.map ι := Submodule.equivMapOfInjective ι hι B
  have heA : ∀ y : A.map ι, ι (eA.symm y) = y := fun y => by
    have := Submodule.coe_equivMapOfInjective_apply ι hι A (eA.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have heB : ∀ y : B.map ι, ι (eB.symm y) = y := fun y => by
    have := Submodule.coe_equivMapOfInjective_apply ι hι B (eB.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  let f : A →ₗ[R] B := eB.symm.toLinearMap ∘ₗ LinearMap.codRestrict _ γA h1
  let g : B →ₗ[R] A := eA.symm.toLinearMap ∘ₗ LinearMap.codRestrict _ γB h2
  have hf : ∀ a, jB (f a) = G (jA a) := fun a => by
    apply Subtype.ext
    change ι (eB.symm _) = _
    rw [heB]; rfl
  have hg : ∀ b, jA (g b) = G.symm (jB b) := fun b => by
    apply Subtype.ext
    change ι (eA.symm _) = _
    rw [heA]; rfl
  have hjA : Function.Injective jA := fun x y hxy =>
    Subtype.ext (hι (congrArg Subtype.val hxy))
  have hjB : Function.Injective jB := fun x y hxy =>
    Subtype.ext (hι (congrArg Subtype.val hxy))
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
  · ext b
    apply congrArg Subtype.val
    apply hjB
    change jB (f (g b)) = jB b
    rw [hf, hg, LinearEquiv.apply_symm_apply]
  · ext a
    apply congrArg Subtype.val
    apply hjA
    change jA (g (f a)) = jA a
    rw [hg, hf, LinearEquiv.symm_apply_apply]

/-- Two disjoint summands of a quasi-continuous module with isomorphic essential submodules are
isomorphic. -/
theorem nonempty_equiv_of_essential (hQC : IsQC R M) {A B A₀ B₀ : Submodule R M}
    (hA : IsSummand A) (hB : IsSummand B) (hAB : Disjoint A B) (hA₀ : IsEssentialIn A₀ A)
    (hB₀ : IsEssentialIn B₀ B) (φ : A₀ ≃ₗ[R] B₀) : Nonempty (A ≃ₗ[R] B) := by
  obtain ⟨E, _, _, ι, hι, hE⟩ := exists_injective_embedding (R := R) M
  obtain ⟨QA, hQA, -, -, hQAinj⟩ := exists_isCompl_isEssentialIn_of_injective hE (A.map ι)
  obtain ⟨QB, hQB, -, -, hQBinj⟩ := exists_isCompl_isEssentialIn_of_injective hE (B.map ι)
  have hA₀' : IsEssentialIn (A₀.map ι) QA :=
    (isEssentialIn_map_of_injective ι hι hA₀).trans hQA
  have hB₀' : IsEssentialIn (B₀.map ι) QB :=
    (isEssentialIn_map_of_injective ι hι hB₀).trans hQB
  have hh1 := isInjectiveHull_inclusion hA₀' hQAinj
  have hh2 := isInjectiveHull_inclusion hB₀' hQBinj
  have hh1' := hh1.comp_linearEquiv (Submodule.equivMapOfInjective ι hι A₀)
  have hh2' := hh2.comp_linearEquiv
    (φ.trans (Submodule.equivMapOfInjective ι hι B₀))
  obtain ⟨G, -⟩ := IsInjectiveHull.linearEquiv hh1' hh2'
  exact nonempty_equiv_of_hull_equiv ι hι (relInj_of_isSummand hQC hB hAB)
    (relInj_of_isSummand hQC hA hAB.symm) hQA hQB G

/-- Independent `ℕ`-families with termwise isomorphic members have isomorphic joins. -/
theorem nonempty_equiv_iSup {Q Q' : ℕ → Submodule R M} (hQ : iSupIndep Q) (hQ' : iSupIndep Q')
    (e : ∀ n, Q n ≃ₗ[R] Q' n) : Nonempty (↥(⨆ n, Q n) ≃ₗ[R] ↥(⨆ n, Q' n)) := by
  have e1 : (Π₀ n, Q n) ≃ₗ[R] ↥(⨆ n, Q n) :=
    (LinearEquiv.ofInjective _ hQ.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum Q).symm)
  have e2 : (Π₀ n, Q' n) ≃ₗ[R] ↥(⨆ n, Q' n) :=
    (LinearEquiv.ofInjective _ hQ'.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum Q').symm)
  exact ⟨e1.symm.trans ((DFinsupp.mapRange.linearEquiv e).trans e2)⟩

/-- If `M = (B₁ ⊕ B₂) ⊕ C` and `B₁ ⊕ B₂ ≅ B₂`, direct finiteness forces `B₁ = 0`. -/
theorem eq_bot_of_equiv_sup (hDF : ModDF R M) {B₁ B₂ C : Submodule R M} (h12 : Disjoint B₁ B₂)
    (hC : IsCompl (B₁ ⊔ B₂) C) (θ : ↥(B₁ ⊔ B₂) ≃ₗ[R] B₂) : B₁ = ⊥ := by
  have hdis : Disjoint B₂ C := hC.disjoint.mono_left le_sup_right
  obtain ⟨σ⟩ := nonempty_linearEquiv_prod_sup hdis
  let e : M ≃ₗ[R] ↥(B₂ ⊔ C) :=
    (Submodule.prodEquivOfIsCompl _ _ hC).symm.trans ((θ.prodCongr (LinearEquiv.refl R C)).trans σ)
  have hcompl : IsCompl B₁ (B₂ ⊔ C) := by
    refine ⟨h12.disjoint_sup_right_of_disjoint_sup_left hC.disjoint, ?_⟩
    rw [codisjoint_iff, ← sup_assoc]; exact hC.sup_eq_top
  have htop := hDF _ ⟨B₁, hcompl.symm⟩ ⟨e⟩
  have := hcompl.inf_eq_bot
  rwa [htop, inf_top_eq] at this

/-- **No shifts in a directly finite quasi-continuous module** (cf. Mohamed–Müller 1.27 and
Lemma 2.28): an independent sequence `P₀ ≅ P₁ ≅ ⋯` must vanish. -/
theorem eq_bot_of_shift (hQC : IsQC R M) (hDF : ModDF R M) {P : ℕ → Submodule R M}
    (hP : iSupIndep P) (ψ : ∀ n, P n ≃ₗ[R] P (n + 1)) : P 0 = ⊥ := by
  -- all members are isomorphic to `P 0`
  have hiso : ∀ n, Nonempty (P 0 ≃ₗ[R] P n) := by
    intro n
    induction n with
    | zero => exact ⟨LinearEquiv.refl R _⟩
    | succ n ih => obtain ⟨e⟩ := ih; exact ⟨e.trans (ψ n)⟩
  have hiso' : ∀ m n, Nonempty (P m ≃ₗ[R] P n) := fun m n => by
    obtain ⟨e₁⟩ := hiso m; obtain ⟨e₂⟩ := hiso n; exact ⟨e₁.symm.trans e₂⟩
  set Le := ⨆ k, P (2 * k) with hLe
  set Lo := ⨆ k, P (2 * k + 1) with hLo
  set Lo' := ⨆ k, P (2 * (k + 1) + 1) with hLo'
  have hsplit : P (2 * 0 + 1) ⊔ Lo' = Lo := sup_iSup_nat_succ (fun k => P (2 * k + 1))
  have hie : iSupIndep (fun k => P (2 * k)) :=
    hP.comp (f := fun k => 2 * k) (fun a b h => by simpa using h)
  have hio : iSupIndep (fun k => P (2 * k + 1)) :=
    hP.comp (f := fun k => 2 * k + 1) (fun a b h => by simpa using h)
  have hio' : iSupIndep (fun k => P (2 * (k + 1) + 1)) :=
    hP.comp (f := fun k => 2 * (k + 1) + 1) (fun a b h => by simpa using h)
  have hLeLo : Disjoint Le Lo := by
    have h := hP.disjoint_biSup_biSup (s := Set.range (fun k => 2 * k))
      (t := Set.range (fun k => 2 * k + 1)) (by
        rw [Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
        simp only at hb
        omega)
    refine h.mono (iSup_le fun k => ?_) (iSup_le fun k => ?_)
    · exact le_biSup (fun i => P i) (Set.mem_range_self (f := fun k => 2 * k) k)
    · exact le_biSup (fun i => P i) (Set.mem_range_self (f := fun k => 2 * k + 1) k)
  have hP1Lo' : Disjoint (P 1) Lo' := by
    have h := hP.disjoint_biSup (x := 1) (y := Set.range (fun k => 2 * (k + 1) + 1))
      (by rintro ⟨k, hk⟩; simp only at hk; omega)
    exact h.mono_right (iSup_le fun k =>
      le_biSup (fun i => P i) (Set.mem_range_self (f := fun k => 2 * (k + 1) + 1) k))
  -- closures
  obtain ⟨A, hA, hLeA⟩ := hQC.c1 Le
  obtain ⟨B₁, hB₁, hP1B₁⟩ := hQC.c1 (P 1)
  obtain ⟨B₂, hB₂, hLo'B₂⟩ := hQC.c1 Lo'
  have h12 : Disjoint B₁ B₂ := disjoint_of_isEssentialIn hP1B₁ hLo'B₂ hP1Lo'
  obtain ⟨Bc, hBc⟩ := hQC.c3 B₁ B₂ hB₁ hB₂ h12
  have hLoB : IsEssentialIn Lo (B₁ ⊔ B₂) := by
    rw [← hsplit]; exact IsEssentialIn.sup_disjoint hP1B₁ hLo'B₂ h12
  have hAB : Disjoint A (B₁ ⊔ B₂) := disjoint_of_isEssentialIn hLeA hLoB hLeLo
  have hAB₂ : Disjoint A B₂ := hAB.mono_right le_sup_right
  -- isomorphisms of the essential parts
  obtain ⟨e₁⟩ := nonempty_equiv_iSup hie hio (fun k => ψ (2 * k))
  obtain ⟨e₂⟩ := nonempty_equiv_iSup hie hio' (fun k => (hiso' (2 * k) (2 * (k + 1) + 1)).some)
  obtain ⟨θ₁⟩ := nonempty_equiv_of_essential hQC hA ⟨Bc, hBc⟩ hAB hLeA hLoB e₁
  obtain ⟨θ₂⟩ := nonempty_equiv_of_essential hQC hA hB₂ hAB₂ hLeA hLo'B₂ e₂
  have hB₁0 : B₁ = ⊥ := eq_bot_of_equiv_sup hDF h12 hBc (θ₁.symm.trans θ₂)
  have hP1 : P 1 = ⊥ := le_bot_iff.mp (hB₁0 ▸ hP1B₁.le)
  obtain ⟨e⟩ := hiso' 0 1
  let e' : P 0 ≃ₗ[R] (⊥ : Submodule R M) := e.trans (LinearEquiv.ofEq _ _ hP1)
  rw [eq_bot_iff]
  intro x hx
  have h0 : e' ⟨x, hx⟩ = e' 0 := Subsingleton.elim _ _
  have := congrArg Subtype.val (e'.injective h0)
  simpa using this

end Basic

section Chain

/-- **Independence along a descending chain.**  If `C n ≤ X n`, the `X n` decrease and `C n` is
disjoint from `X (n+1)`, then the `C n` are independent. -/
theorem iSupIndep_of_chain {α : Type*} [CompleteLattice α] [IsModularLattice α]
    [IsCompactlyGenerated α] (C X : ℕ → α) (hC : ∀ n, C n ≤ X n) (hX : ∀ n, X (n + 1) ≤ X n)
    (hd : ∀ n, Disjoint (C n) (X (n + 1))) : iSupIndep C := by
  have key : ∀ n, Disjoint ((Finset.range n).sup C) (X n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert]
      have h1 : Disjoint ((Finset.range n).sup C) (C n ⊔ X (n + 1)) :=
        ih.mono_right (sup_le (hC n) (hX n))
      have := (hd n).disjoint_sup_left_of_disjoint_sup_right h1
      rwa [sup_comm] at this
  exact iSupIndep_nat_of_disjoint_sup_range C fun n => ((key n).mono_right (hC n)).symm

end Chain

section Injective

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- A product of two injective modules is injective. -/
theorem injective_prod {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : Module.Injective R A) (hB : Module.Injective R B) : Module.Injective R (A × B) := by
  refine injective_of_isCompl_of_injective LinearMap.isCompl_range_inl_inr ?_ ?_
  · exact injective_of_linearEquiv
      (LinearEquiv.ofInjective (LinearMap.inl R A B) LinearMap.inl_injective) hA
  · exact injective_of_linearEquiv
      (LinearEquiv.ofInjective (LinearMap.inr R A B) LinearMap.inr_injective) hB

/-- **Injective modules are quasi-continuous.** -/
theorem isQC_of_injective (hE : Module.Injective R E) : IsQC R E where
  c1 X := by
    obtain ⟨S, hXS, -, hS, -⟩ := exists_isCompl_isEssentialIn_of_injective hE X
    exact ⟨S, hS, hXS⟩
  c3 S T hS hT hST := by
    obtain ⟨S', hS'⟩ := hS
    obtain ⟨T', hT'⟩ := hT
    obtain ⟨σ⟩ := nonempty_linearEquiv_prod_sup hST
    have : Module.Injective R ↥(S ⊔ T) := injective_of_linearEquiv σ
      (injective_prod (injective_of_isCompl hE hS') (injective_of_isCompl hE hT'))
    exact exists_isCompl_of_injective this

end Injective

section Hull

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {E : Type u} [AddCommGroup E] [Module R E]

/-- **Mohamed–Müller 2.8 (1)⟹(4)**, finite form.  If `M` is quasi-continuous and essential in
`E` (via `ι`), every decomposition `E = E₁ ⊕ E₂` cuts `M` into `(M ∩ E₁) ⊕ (M ∩ E₂)`. -/
theorem isCompl_comap_of_isCompl (hQC : IsQC R M) (ι : M →ₗ[R] E) (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {E₁ E₂ : Submodule R E} (h : IsCompl E₁ E₂) :
    IsCompl (E₁.comap ι) (E₂.comap ι) := by
  set A₁ := E₁.comap ι
  set A₂ := E₂.comap ι
  have hker : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.mpr hι
  have hA : Disjoint A₁ A₂ := by
    rw [disjoint_iff, ← Submodule.comap_inf, h.inf_eq_bot, Submodule.comap_bot, hker]
  obtain ⟨B₁, hAB₁, hB₁⟩ := exists_maximal_disjoint_of_le hA.symm
  obtain ⟨B₂, hAB₂, hB₂⟩ := exists_isCompl_of_disjoint hQC (isSummand_of_maximal hQC hB₁) hB₁.1.symm
  have hc : IsCompl B₁ B₂ := hB₂.symm
  let π : M →ₗ[R] B₁ := B₁.projectionOnto B₂ hc
  let f : E →ₗ[R] E₁ := E₁.projectionOnto E₂ h
  have hf : ∀ z : E, z - (f z : E) ∈ E₂ := fun z => by
    have := Submodule.projection_add_projection_eq_self h z
    have e : z - (f z : E) = E₂.projection E₁ h.symm z := by
      calc z - (f z : E) = (E₁.projection E₂ h z + E₂.projection E₁ h.symm z)
            - E₁.projection E₂ h z := by rw [this]; rfl
        _ = _ := by abel
    rw [e]; exact Submodule.projection_apply_mem _ _
  -- `δ = f ∘ ι - ι ∘ π` has range meeting `range ι` trivially, hence vanishes.
  let δ : M →ₗ[R] E := E₁.subtype ∘ₗ f ∘ₗ ι - ι ∘ₗ B₁.subtype ∘ₗ π
  have hδ : ∀ x, δ x = (f (ι x) : E) - ι (π x) := fun x => rfl
  have hdisj : LinearMap.range ι ⊓ LinearMap.range δ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨y, rfl⟩, ⟨x, hx⟩⟩
    rw [hδ] at hx
    have hfx : (f (ι x) : E) = ι (y + π x) := by rw [map_add, ← hx]; abel
    have h1 : y + (π x : M) ∈ B₁ := hAB₁ (show ι (y + π x) ∈ E₁ by rw [← hfx]; exact (f _).property)
    have h2 : x - y - (π x : M) ∈ B₂ := by
      apply hAB₂
      change ι (x - y - π x) ∈ E₂
      have : ι (x - y - π x) = ι x - (f (ι x) : E) := by rw [hfx, map_sub, map_sub, map_add]; abel
      rw [this]; exact hf _
    have e1 : π (y + π x) = ⟨y + π x, h1⟩ := Submodule.projectionOnto_apply_left hc ⟨_, h1⟩
    have e2 : π (x - y - π x) = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr h2
    have e3 : π x = π (y + π x) + π (x - y - π x) := by rw [← map_add]; congr 1; abel
    rw [e1, e2, add_zero] at e3
    have : (π x : M) = y + π x := congrArg Subtype.val e3
    have hy : y = 0 := by
      have := congrArg (· - (π x : M)) this; simpa using this.symm
    simp [hy]
  have hδ0 : LinearMap.range δ = ⊥ := by
    by_contra hne; exact hess _ hne hdisj
  have hfι : ∀ x, (f (ι x) : E) = ι (π x) := fun x => by
    have : δ x = 0 := by
      have : δ x ∈ LinearMap.range δ := ⟨x, rfl⟩
      rwa [hδ0, Submodule.mem_bot] at this
    rw [hδ] at this; exact sub_eq_zero.mp this
  refine ⟨hA, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩
  have h1 : (π x : M) ∈ A₁ := show ι (π x) ∈ E₁ by rw [← hfι]; exact (f _).property
  have h2 : x - (π x : M) ∈ A₂ := show ι (x - π x) ∈ E₂ by rw [map_sub, ← hfι]; exact hf _
  have : x = (π x : M) + (x - π x) := by abel
  rw [this]; exact Submodule.add_mem_sup h1 h2

/-- The image of `N` in an essential extension `E` is essential in `F ∩ ι M` for summands. -/
theorem isEssentialIn_map_comap (ι : M →ₗ[R] E) (hess : IsEssential (LinearMap.range ι))
    (F : Submodule R E) : IsEssentialIn ((F.comap ι).map ι) F := by
  rw [Submodule.map_comap_eq, inf_comm]
  exact IsEssentialIn.inf_of_le (isEssentialIn_top_iff.mpr hess) le_top

/-- Comap along an injective map preserves independence. -/
theorem iSupIndep_comap {ι' : Type*} (ι : M →ₗ[R] E) (hι : Function.Injective ι)
    {F : ι' → Submodule R E} (hF : iSupIndep F) : iSupIndep (fun i => (F i).comap ι) := by
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), (F j).comap ι) ≤ (⨆ j, ⨆ (_ : j ≠ i), F j).comap ι :=
    iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => F j) j hj)
  refine Disjoint.mono_right hle ?_
  rw [disjoint_iff, ← Submodule.comap_inf, (hF i).eq_bot, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr hι]

/-- **Mohamed–Müller 2.28 (2)**, the direction needed: the injective hull of a directly finite
quasi-continuous module is directly finite. -/
theorem modDF_hull (hQC : IsQC R M) (hDF : ModDF R M) (ι : M →ₗ[R] E) (hι : Function.Injective ι)
    (hE : Module.Injective R E) (hess : IsEssential (LinearMap.range ι)) : ModDF R E := by
  rintro S ⟨T, hST⟩ ⟨g⟩
  by_contra hS
  have hT : T ≠ ⊥ := by
    rintro rfl; exact hS (by simpa using hST.sup_eq_top)
  let γ : Module.End R E := S.subtype ∘ₗ g.toLinearMap
  have hγ : Function.Injective γ := S.injective_subtype.comp g.injective
  have hγn : ∀ n : ℕ, Function.Injective (γ ^ n) := fun n => by
    rw [FunLike.coe_pow_eq_iterate]; exact hγ.iterate n
  have hrange : LinearMap.range γ = S := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let F : ℕ → Submodule R E := fun n => T.map (γ ^ n)
  let X : ℕ → Submodule R E := fun n => LinearMap.range (γ ^ n)
  have hXsucc : ∀ n, X (n + 1) = S.map (γ ^ n) := fun n => by
    simp only [X]
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.range_comp, hrange]
  have hindep : iSupIndep F := by
    refine iSupIndep_of_chain F X (fun n => LinearMap.map_le_range) (fun n => ?_) (fun n => ?_)
    · simp only [X]; rw [pow_succ, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range _ _
    · rw [hXsucc, disjoint_iff, ← Submodule.map_inf _ (hγn n), hST.symm.inf_eq_bot,
        Submodule.map_bot]
  have hFsucc : ∀ n, F (n + 1) = (F n).map γ := fun n => by
    simp only [F]; rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
  have hTinj : Module.Injective R T := injective_of_isCompl hE hST.symm
  have hFsum : ∀ n, IsSummand (F n) := fun n =>
    exists_isCompl_of_injective (injective_of_linearEquiv
      (Submodule.equivMapOfInjective _ (hγn n) T) hTinj)
  let P : ℕ → Submodule R M := fun n => (F n).comap ι
  have hPsum : ∀ n, IsSummand (P n) := fun n => by
    obtain ⟨W, hW⟩ := hFsum n
    exact ⟨_, isCompl_comap_of_isCompl hQC ι hι hess hW⟩
  have hPind : iSupIndep P := iSupIndep_comap ι hι hindep
  have hψ : ∀ n, Nonempty (P n ≃ₗ[R] P (n + 1)) := fun n => by
    have hd : Disjoint (P n) (P (n + 1)) := hPind.pairwiseDisjoint (by omega)
    let G : F n ≃ₗ[R] F (n + 1) :=
      (Submodule.equivMapOfInjective γ hγ (F n)).trans (LinearEquiv.ofEq _ _ (hFsucc n).symm)
    exact nonempty_equiv_of_hull_equiv ι hι (relInj_of_isSummand hQC (hPsum _) hd)
      (relInj_of_isSummand hQC (hPsum _) hd.symm) (isEssentialIn_map_comap ι hess _)
      (isEssentialIn_map_comap ι hess _) G
  have hP0 := eq_bot_of_shift hQC hDF hPind (fun n => (hψ n).some)
  have hF0 : F 0 = T := by simp [F, Module.End.one_eq_id]
  refine hess T hT (eq_bot_iff.mpr ?_)
  rintro _ ⟨⟨x, rfl⟩, hxT⟩
  have : x ∈ P 0 := show ι x ∈ F 0 by rw [hF0]; exact hxT
  rw [hP0, Submodule.mem_bot] at this
  simp [this]

end Hull

section Orth

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]

/-- `C` and `D` are **orthogonal**: they have no nonzero isomorphic submodules. -/
def Orth (C D : Submodule R E) : Prop :=
  ∀ U V : Submodule R E, U ≤ C → V ≤ D → Nonempty (U ≃ₗ[R] V) → U = ⊥

theorem eq_bot_of_equiv_bot {U V : Submodule R E} (e : U ≃ₗ[R] V) (hV : V = ⊥) : U = ⊥ := by
  subst hV
  rw [eq_bot_iff]
  intro x hx
  have h0 : e ⟨x, hx⟩ = e 0 := Subsingleton.elim _ _
  simpa using congrArg Subtype.val (e.injective h0)

/-- Transport a submodule of `C'` along `C' ≃ C`. -/
theorem exists_le_equiv {C C' U : Submodule R E} (e : C' ≃ₗ[R] C) (hU : U ≤ C') :
    ∃ U₁ ≤ C, Nonempty (U ≃ₗ[R] U₁) := by
  let j : C' →ₗ[R] E := C.subtype ∘ₗ e.toLinearMap
  have hj : Function.Injective j := C.injective_subtype.comp e.injective
  refine ⟨(U.comap C'.subtype).map j, ?_, ⟨(Submodule.comapSubtypeEquivOfLe hU).symm.trans
    (Submodule.equivMapOfInjective j hj _)⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact (e y).property

theorem Orth.transport {C D C' D' : Submodule R E} (h : Orth C D) (eC : C' ≃ₗ[R] C)
    (eD : D' ≃ₗ[R] D) : Orth C' D' := by
  rintro U V hU hV ⟨φ⟩
  obtain ⟨U₁, hU₁, ⟨a⟩⟩ := exists_le_equiv eC hU
  obtain ⟨V₁, hV₁, ⟨b⟩⟩ := exists_le_equiv eD hV
  exact eq_bot_of_equiv_bot a (h U₁ V₁ hU₁ hV₁ ⟨a.symm.trans (φ.trans b)⟩)

/-- Two complements of the same submodule are isomorphic. -/
theorem nonempty_equiv_of_isCompl_same {P P' Z : Submodule R E} (h : IsCompl P Z)
    (h' : IsCompl P' Z) : Nonempty (P ≃ₗ[R] P') :=
  ⟨(Submodule.quotientEquivOfIsCompl Z P h.symm).symm.trans
    (Submodule.quotientEquivOfIsCompl Z P' h'.symm)⟩

/-- Pull a decomposition `K ⊕ C` across an isomorphism `K ⊕ C ≃ P`. -/
theorem exists_split_of_equiv {K C P : Submodule R E} (hKC : Disjoint K C)
    (θ : ↥(K ⊔ C) ≃ₗ[R] P) : ∃ P' C' : Submodule R E, Disjoint P' C' ∧ P' ⊔ C' = P ∧
      Nonempty (P' ≃ₗ[R] K) ∧ Nonempty (C' ≃ₗ[R] C) := by
  let j : ↥(K ⊔ C) →ₗ[R] E := P.subtype ∘ₗ θ.toLinearMap
  have hj : Function.Injective j := P.injective_subtype.comp θ.injective
  set K' := K.comap (K ⊔ C).subtype
  set C'' := C.comap (K ⊔ C).subtype
  have htop : K' ⊔ C'' = ⊤ := by
    apply Submodule.map_injective_of_injective (K ⊔ C).injective_subtype
    rw [Submodule.map_sup, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      Submodule.map_top, Submodule.range_subtype, inf_of_le_right le_sup_left,
      inf_of_le_right le_sup_right]
  have hbot : Disjoint K' C'' := by
    rw [disjoint_iff, ← Submodule.comap_inf, hKC.eq_bot, Submodule.comap_bot,
      Submodule.ker_subtype]
  refine ⟨K'.map j, C''.map j, ?_, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · rw [disjoint_iff, ← Submodule.map_inf _ hj, hbot.eq_bot, Submodule.map_bot]
  · rw [← Submodule.map_sup, htop, Submodule.map_top, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]
  · exact (Submodule.equivMapOfInjective j hj K').symm.trans
      (Submodule.comapSubtypeEquivOfLe le_sup_left)
  · exact (Submodule.equivMapOfInjective j hj C'').symm.trans
      (Submodule.comapSubtypeEquivOfLe le_sup_right)

variable (R E) in
/-- A configuration `P ⊕ C = Q ⊕ D` (complemented by `Y` in `E`) for the iteration in
Mohamed–Müller's proof of Prop. 1.28. -/
structure Cfg where
  Y : Submodule R E
  P : Submodule R E
  C : Submodule R E
  Q : Submodule R E
  D : Submodule R E

/-- Validity: `P ⊕ C = Q ⊕ D`, `P ≅ Q`, `C ⊥ D`. -/
def Cfg.Valid (c : Cfg R E) : Prop :=
  Disjoint c.P c.C ∧ IsCompl (c.P ⊔ c.C) c.Y ∧ Disjoint c.Q c.D ∧ c.Q ⊔ c.D = c.P ⊔ c.C ∧
    Nonempty (c.P ≃ₗ[R] c.Q) ∧ Orth c.C c.D

/-- One step of the iteration: inside `P` one finds a new valid configuration whose `C`-part is
isomorphic to the old one. -/
theorem Cfg.step (hE : Module.Injective R E) (c : Cfg R E) (hc : c.Valid) :
    ∃ c' : Cfg R E, c'.Valid ∧ c'.P ⊔ c'.C = c.P ∧ Nonempty (c.C ≃ₗ[R] c'.C) := by
  obtain ⟨hPC, hPCY, hQD, hQDeq, ⟨θ₀⟩, horth⟩ := hc
  have hCD : Disjoint c.C c.D :=
    disjoint_iff.mpr (horth _ _ inf_le_left inf_le_right ⟨LinearEquiv.refl R _⟩)
  have hP : IsCompl c.P (c.C ⊔ c.Y) := Disjoint.isCompl_sup_right_of_isCompl_sup_left hPC hPCY
  have hC : IsCompl c.C (c.P ⊔ c.Y) :=
    Disjoint.isCompl_sup_right_of_isCompl_sup_left hPC.symm (by rwa [sup_comm] at hPCY)
  have hQDY : IsCompl (c.Q ⊔ c.D) c.Y := by rw [hQDeq]; exact hPCY
  have hQ : IsCompl c.Q (c.D ⊔ c.Y) := Disjoint.isCompl_sup_right_of_isCompl_sup_left hQD hQDY
  have hD : IsCompl c.D (c.Q ⊔ c.Y) :=
    Disjoint.isCompl_sup_right_of_isCompl_sup_left hQD.symm (by rwa [sup_comm] at hQDY)
  obtain ⟨W, hW⟩ := (isQC_of_injective hE).c3 c.C c.D ⟨_, hC⟩ ⟨_, hD⟩ hCD
  set X := c.P ⊔ c.C with hX
  have hle : c.C ⊔ c.D ≤ X := sup_le le_sup_right (hQDeq ▸ le_sup_right)
  set K := W ⊓ X with hK
  have hKX : (c.C ⊔ c.D) ⊔ K = X := by
    rw [hK, ← sup_inf_assoc_of_le W hle, hW.sup_eq_top, top_inf_eq]
  have hKdisj : Disjoint K (c.C ⊔ c.D) := (hW.disjoint.symm).mono_left inf_le_left
  -- `P ≅ K ⊕ D` and `Q ≅ K ⊕ C`
  have h1 : Disjoint (K ⊔ c.D) c.C :=
    hCD.symm.disjoint_sup_left_of_disjoint_sup_right (by rwa [sup_comm] at hKdisj)
  have h1' : IsCompl (K ⊔ c.D) (c.C ⊔ c.Y) := by
    refine Disjoint.isCompl_sup_right_of_isCompl_sup_left h1 ?_
    have : K ⊔ c.D ⊔ c.C = X := by rw [← hKX]; ac_rfl
    rw [this]; exact hPCY
  have h2 : Disjoint (K ⊔ c.C) c.D := hCD.disjoint_sup_left_of_disjoint_sup_right hKdisj
  have h2' : IsCompl (K ⊔ c.C) (c.D ⊔ c.Y) := by
    refine Disjoint.isCompl_sup_right_of_isCompl_sup_left h2 ?_
    have : K ⊔ c.C ⊔ c.D = X := by rw [← hKX]; ac_rfl
    rw [this]; exact hPCY
  obtain ⟨eP⟩ := nonempty_equiv_of_isCompl_same hP h1'
  obtain ⟨eQ⟩ := nonempty_equiv_of_isCompl_same hQ h2'
  obtain ⟨P', C', hd1, hs1, ⟨eP'⟩, ⟨eC'⟩⟩ :=
    exists_split_of_equiv (hKdisj.mono_right le_sup_left) (eQ.symm.trans θ₀.symm)
  obtain ⟨Q', D', hd2, hs2, ⟨eQ'⟩, ⟨eD'⟩⟩ :=
    exists_split_of_equiv (hKdisj.mono_right le_sup_right) eP.symm
  refine ⟨⟨c.C ⊔ c.Y, P', C', Q', D'⟩, ⟨hd1, ?_, hd2, ?_, ⟨eP'.trans eQ'.symm⟩,
    horth.transport eC' eD'⟩, hs1, ⟨eC'.symm⟩⟩
  · change IsCompl (P' ⊔ C') (c.C ⊔ c.Y); rw [hs1]; exact hP
  · change Q' ⊔ D' = P' ⊔ C'; rw [hs1, hs2]

/-- **The orthogonal leftover vanishes** in a directly finite injective module: iterating
`Cfg.step` would produce an independent sequence `C ≅ C₁ ≅ C₂ ≅ ⋯`. -/
theorem Cfg.eq_bot (hE : Module.Injective R E) (hDF : ModDF R E) (c : Cfg R E) (hc : c.Valid) :
    c.C = ⊥ := by
  choose next hnext using fun x : {c : Cfg R E // c.Valid} => Cfg.step hE x.val x.property
  let seq : ℕ → {c : Cfg R E // c.Valid} :=
    fun n => Nat.rec ⟨c, hc⟩ (fun _ x => ⟨next x, (hnext x).1⟩) n
  have hs : ∀ n, seq (n + 1) = ⟨next (seq n), (hnext (seq n)).1⟩ := fun n => rfl
  let Cn : ℕ → Submodule R E := fun n => (seq n).val.C
  let Xn : ℕ → Submodule R E := fun n => (seq n).val.P ⊔ (seq n).val.C
  have hX : ∀ n, Xn (n + 1) = (seq n).val.P := fun n => by
    simp only [Xn, hs]; exact (hnext _).2.1
  have hind : iSupIndep Cn := by
    refine iSupIndep_of_chain Cn Xn (fun n => le_sup_right) (fun n => ?_) (fun n => ?_)
    · rw [hX]; exact le_sup_left
    · rw [hX]; exact (seq n).property.1.symm
  have hiso : ∀ n, Nonempty (Cn n ≃ₗ[R] Cn (n + 1)) := fun n => by
    simp only [Cn]; exact (hnext _).2.2
  exact eq_bot_of_shift (isQC_of_injective hE) hDF hind (fun n => (hiso n).some)

/-- **Mohamed–Müller 1.28.**  A directly finite injective module has internal cancellation. -/
theorem icMod_of_injective (hE : Module.Injective R E) (hDF : ModDF R E) : P158.ICMod R E := by
  intro A C B D hAC hBD ⟨φ⟩
  obtain ⟨G, hmax⟩ := exists_maximal_isPartialIso C D
  obtain ⟨hdinj, hcinj⟩ := injective_dom_cod_of_maximal (injective_of_isCompl hE hAC.symm)
    (injective_of_isCompl hE hBD.symm) hmax
  obtain ⟨W₁, hW₁⟩ := exists_isCompl_of_injective hdinj
  obtain ⟨W₂, hW₂⟩ := exists_isCompl_of_injective hcinj
  set C₀ := W₁ ⊓ C with hC₀
  set D₀ := W₂ ⊓ D with hD₀
  have hdomC : dom G ≤ C := hmax.1.dom_le
  have hcodD : cod G ≤ D := hmax.1.cod_le
  have hC : dom G ⊔ C₀ = C := by
    rw [hC₀, ← sup_inf_assoc_of_le W₁ hdomC, hW₁.sup_eq_top, top_inf_eq]
  have hD : cod G ⊔ D₀ = D := by
    rw [hD₀, ← sup_inf_assoc_of_le W₂ hcodD, hW₂.sup_eq_top, top_inf_eq]
  have hdC₀ : Disjoint (dom G) C₀ := hW₁.disjoint.mono_right inf_le_left
  have hcD₀ : Disjoint (cod G) D₀ := hW₂.disjoint.mono_right inf_le_left
  have horth : Orth C₀ D₀ := fun U V hU hV ⟨ψ⟩ =>
    eq_bot_of_maximal hmax (hU.trans inf_le_right) (hV.trans inf_le_right)
      (hW₁.disjoint.symm.mono_left (hU.trans inf_le_left))
      (hW₂.disjoint.symm.mono_left (hV.trans inf_le_left)) ψ
  have hPC₀ : Disjoint (A ⊔ dom G) C₀ :=
    hdC₀.disjoint_sup_left_of_disjoint_sup_right (by rw [hC]; exact hAC.disjoint)
  have hQD₀ : Disjoint (B ⊔ cod G) D₀ :=
    hcD₀.disjoint_sup_left_of_disjoint_sup_right (by rw [hD]; exact hBD.disjoint)
  have hPtop : A ⊔ dom G ⊔ C₀ = ⊤ := by rw [sup_assoc, hC, hAC.sup_eq_top]
  have hQtop : B ⊔ cod G ⊔ D₀ = ⊤ := by rw [sup_assoc, hD, hBD.sup_eq_top]
  obtain ⟨σA⟩ := nonempty_linearEquiv_prod_sup (hAC.disjoint.mono_right hdomC)
  obtain ⟨σB⟩ := nonempty_linearEquiv_prod_sup (hBD.disjoint.mono_right hcodD)
  let θ : ↥(A ⊔ dom G) ≃ₗ[R] ↥(B ⊔ cod G) :=
    σA.symm.trans ((φ.prodCongr hmax.1.equiv).trans σB)
  have hvalid : Cfg.Valid (⟨⊥, A ⊔ dom G, C₀, B ⊔ cod G, D₀⟩ : Cfg R E) :=
    ⟨hPC₀, ⟨disjoint_bot_right, codisjoint_iff.mpr (by
      change A ⊔ dom G ⊔ C₀ ⊔ ⊥ = ⊤; rw [hPtop, sup_bot_eq])⟩, hQD₀,
      (show B ⊔ cod G ⊔ D₀ = A ⊔ dom G ⊔ C₀ by rw [hPtop, hQtop]), ⟨θ⟩, horth⟩
  have hC₀0 : C₀ = ⊥ := Cfg.eq_bot hE hDF _ hvalid
  have hP : A ⊔ dom G = ⊤ := by rw [← hPtop, hC₀0, sup_bot_eq]
  let e : E ≃ₗ[R] ↥(B ⊔ cod G) :=
    (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hP.symm)).trans θ
  have hQ : B ⊔ cod G = ⊤ := hDF _ ⟨D₀, hQD₀, codisjoint_iff.mpr hQtop⟩ ⟨e⟩
  have hD₀0 : D₀ = ⊥ := top_disjoint.mp (hQ ▸ hQD₀)
  have hC' : dom G = C := by rw [← hC, hC₀0, sup_bot_eq]
  have hD' : cod G = D := by rw [← hD, hD₀0, sup_bot_eq]
  exact ⟨(LinearEquiv.ofEq _ _ hC'.symm).trans (hmax.1.equiv.trans (LinearEquiv.ofEq _ _ hD'))⟩

end Orth

section Main

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Zorn: a submodule of `B` maximal among those disjoint from `A`. -/
theorem exists_maximal_le_disjoint (B A : Submodule R M) :
    ∃ U, Maximal (fun V : Submodule R M => V ≤ B ∧ Disjoint A V) U := by
  obtain ⟨U, -, hU⟩ : ∃ U, (⊥ : Submodule R M) ≤ U ∧
      Maximal (· ∈ {V : Submodule R M | V ≤ B ∧ Disjoint A V}) U := by
    refine zorn_le_nonempty₀ _ (fun ch hchsub hchain y hy => ?_) ⊥ ⟨bot_le, disjoint_bot_right⟩
    refine ⟨sSup ch, ⟨sSup_le fun J hJ => (hchsub hJ).1, ?_⟩, fun z hz => le_sSup hz⟩
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxA, hxS⟩
    obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).1 hxS
    exact (hchsub hJc).2.le_bot ⟨hxA, hxJ⟩
  exact ⟨U, hU⟩

variable {E : Type u} [AddCommGroup E] [Module R E]

/-- Injective hulls (inside `E`) of isomorphic submodules are isomorphic. -/
theorem nonempty_hull_equiv (ι : M →ₗ[R] E) (hι : Function.Injective ι) {N N' : Submodule R M}
    (φ : N ≃ₗ[R] N') {Q Q' : Submodule R E} (hQ : IsEssentialIn (N.map ι) Q)
    (hQi : Module.Injective R Q) (hQ' : IsEssentialIn (N'.map ι) Q')
    (hQ'i : Module.Injective R Q') : Nonempty (Q ≃ₗ[R] Q') := by
  have hh1 := (isInjectiveHull_inclusion hQ hQi).comp_linearEquiv
    (Submodule.equivMapOfInjective ι hι N)
  have hh2 := (isInjectiveHull_inclusion hQ' hQ'i).comp_linearEquiv
    (φ.trans (Submodule.equivMapOfInjective ι hι N'))
  obtain ⟨G, -⟩ := IsInjectiveHull.linearEquiv hh1 hh2
  exact ⟨G⟩

/-- Hulls (summands of `E`) of complementary submodules are complementary. -/
theorem isCompl_hulls (hE : Module.Injective R E) (ι : M →ₗ[R] E) (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) {Y Z : Submodule R M} (h : IsCompl Y Z)
    {QY QZ : Submodule R E} (hY : IsEssentialIn (Y.map ι) QY) (hZ : IsEssentialIn (Z.map ι) QZ)
    (hQY : IsSummand QY) (hQZ : IsSummand QZ) : IsCompl QY QZ := by
  have hdis : Disjoint QY QZ :=
    disjoint_of_isEssentialIn hY hZ (Submodule.disjoint_map hι h.disjoint)
  obtain ⟨W, hW⟩ := (isQC_of_injective hE).c3 _ _ hQY hQZ hdis
  have hle : LinearMap.range ι ≤ QY ⊔ QZ := by
    rw [LinearMap.range_eq_map, ← h.sup_eq_top, Submodule.map_sup]
    exact sup_le_sup hY.le hZ.le
  exact ⟨hdis, codisjoint_iff.mpr (eq_top_of_isCompl_of_isEssential hW (IsEssential.mono hle hess))⟩

/-- **Mohamed–Müller 2.33 with essential submodules.**  In a directly finite quasi-continuous
module, if `M = A₁ ⊕ B₁ = A₂ ⊕ B₂` and some essential submodules `N₁ ≤ₑ A₁`, `N₂ ≤ₑ A₂` are
isomorphic, then `B₁ ≅ B₂`.  The injective hulls of `A₁`, `A₂` are identified through `N₁ ≅ N₂`;
the case `N = A` is internal cancellation (`icMod_of_isQC`). -/
theorem nonempty_equiv_compl_of_essential (hQC : IsQC R M) (hDF : ModDF R M)
    {A₁ B₁ A₂ B₂ N₁ N₂ : Submodule R M} (h₁ : IsCompl A₁ B₁) (h₂ : IsCompl A₂ B₂)
    (hN₁ : IsEssentialIn N₁ A₁) (hN₂ : IsEssentialIn N₂ A₂) (φ : N₁ ≃ₗ[R] N₂) :
    Nonempty (B₁ ≃ₗ[R] B₂) := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) M
  have hι := hhull.injective_map
  have hE := hhull.injective_module
  have hess := hhull.essential_range
  have hDFE : ModDF R E := modDF_hull hQC hDF ι hι hE hess
  -- `U ≤ B₁` maximal with `U ∩ A₂ = 0`
  obtain ⟨U, hU⟩ := exists_maximal_le_disjoint B₁ A₂
  have hUB₁ : U ≤ B₁ := hU.1.1
  have hUA₂ : Disjoint A₂ U := hU.1.2
  have hUs : IsSummand U := by
    obtain ⟨S, hS, hUS⟩ := hQC.c1 U
    have hSA₁ : Disjoint S A₁ := by
      rw [disjoint_iff]
      by_contra hne
      refine hUS.2 (S ⊓ A₁) inf_le_left hne ?_
      rw [eq_bot_iff]
      calc U ⊓ (S ⊓ A₁) ≤ A₁ ⊓ B₁ :=
            le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans hUB₁)
        _ = ⊥ := h₁.inf_eq_bot
    let π : M →ₗ[R] B₁ := B₁.projectionOnto A₁ h₁.symm
    have hπl : ∀ x ∈ B₁, (π x : M) = x := fun x hx => by
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h₁.symm ⟨x, hx⟩)
    have hπc : ∀ x, x - (π x : M) ∈ A₁ := fun x => by
      have := Submodule.projection_add_projection_eq_self h₁.symm x
      have e : x - (π x : M) = A₁.projection B₁ h₁ x := by
        calc x - (π x : M) = (B₁.projection A₁ h₁.symm x + A₁.projection B₁ h₁.symm.symm x)
              - B₁.projection A₁ h₁.symm x := by rw [this]; rfl
          _ = _ := by abel
      rw [e]; exact Submodule.projection_apply_mem _ _
    let T := S.map (B₁.subtype ∘ₗ π)
    have hT : T ≤ B₁ ∧ Disjoint A₂ T := by
      refine ⟨by rintro _ ⟨s, -, rfl⟩; exact (π s).property, ?_⟩
      rw [disjoint_iff, eq_bot_iff]
      rintro w ⟨hwA, ⟨s, hs, rfl⟩⟩
      by_contra hw0
      have hs0 : s ≠ 0 := by rintro rfl; exact hw0 (by simp)
      obtain ⟨r, hr0, hrU⟩ := exists_smul_mem_of_isEssentialIn hUS hs hs0
      have e1 : (π (r • s) : M) = r • s := hπl _ (hUB₁ hrU)
      have e2 : (π (r • s) : M) ∈ A₂ := by
        rw [map_smul, Submodule.coe_smul]; exact A₂.smul_mem r hwA
      have : r • s ∈ A₂ ⊓ U := ⟨e1 ▸ e2, hrU⟩
      rw [hUA₂.eq_bot] at this
      exact hr0 ((Submodule.mem_bot R).mp this)
    have hUT : U ≤ T := fun u hu => ⟨u, hUS.le hu, hπl u (hUB₁ hu)⟩
    have hTU : T ≤ U := hU.2 hT hUT
    have hSU : S ≤ U := by
      intro s hs
      have h1 : (π s : M) ∈ U := hTU ⟨s, hs, rfl⟩
      have h2 : s - (π s : M) ∈ S ⊓ A₁ := ⟨sub_mem hs (hUS.le h1), hπc s⟩
      rw [hSA₁.eq_bot, Submodule.mem_bot, sub_eq_zero] at h2
      rw [h2]; exact h1
    rw [le_antisymm hSU hUS.le] at hS
    exact hS
  -- a complement `T₂` of `A₂` with `B₁ ∩ T₂ = U`
  obtain ⟨T₂, hUT₂, hT₂⟩ := exists_isCompl_of_disjoint hQC ⟨B₂, h₂⟩ hUA₂
  have hB₁T₂ : B₁ ⊓ T₂ = U :=
    le_antisymm (hU.2 ⟨inf_le_left, hT₂.disjoint.symm.mono_right inf_le_right⟩
      (le_inf hUB₁ hUT₂)) (le_inf hUB₁ hUT₂)
  obtain ⟨Uc, hUc⟩ := hUs
  set X₁ := Uc ⊓ B₁ with hX₁
  set X₂ := Uc ⊓ T₂ with hX₂
  have hB₁eq : U ⊔ X₁ = B₁ := by
    rw [hX₁, ← sup_inf_assoc_of_le Uc hUB₁, hUc.sup_eq_top, top_inf_eq]
  have hT₂eq : U ⊔ X₂ = T₂ := by
    rw [hX₂, ← sup_inf_assoc_of_le Uc hUT₂, hUc.sup_eq_top, top_inf_eq]
  have hUX₁ : Disjoint U X₁ := hUc.disjoint.mono_right inf_le_left
  have hUX₂ : Disjoint U X₂ := hUc.disjoint.mono_right inf_le_left
  have hc₁ : IsCompl (A₁ ⊔ U) X₁ :=
    ⟨hUX₁.disjoint_sup_left_of_disjoint_sup_right (by rw [hB₁eq]; exact h₁.disjoint),
      codisjoint_iff.mpr (by rw [sup_assoc, hB₁eq, h₁.sup_eq_top])⟩
  have hc₂ : IsCompl (A₂ ⊔ U) X₂ :=
    ⟨hUX₂.disjoint_sup_left_of_disjoint_sup_right (by rw [hT₂eq]; exact hT₂.disjoint.symm),
      codisjoint_iff.mpr (by rw [sup_assoc, hT₂eq, hT₂.symm.sup_eq_top])⟩
  have hX₁X₂ : Disjoint X₁ X₂ := by
    rw [disjoint_iff, eq_bot_iff]
    calc X₁ ⊓ X₂ ≤ U ⊓ Uc := by
          refine le_inf ?_ (inf_le_left.trans inf_le_left)
          rw [← hB₁T₂]
          exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
      _ = ⊥ := hUc.inf_eq_bot
  -- injective hulls inside `E`
  obtain ⟨QA₁, hA₁Q, -, -, hA₁i⟩ := exists_isCompl_isEssentialIn_of_injective hE (A₁.map ι)
  obtain ⟨QA₂, hA₂Q, -, -, hA₂i⟩ := exists_isCompl_isEssentialIn_of_injective hE (A₂.map ι)
  obtain ⟨QU, hUQ, -, hUQs, -⟩ := exists_isCompl_isEssentialIn_of_injective hE (U.map ι)
  obtain ⟨QX₁, hX₁Q, -, hX₁Qs, -⟩ := exists_isCompl_isEssentialIn_of_injective hE (X₁.map ι)
  obtain ⟨QX₂, hX₂Q, -, hX₂Qs, -⟩ := exists_isCompl_isEssentialIn_of_injective hE (X₂.map ι)
  have hA₁U : Disjoint A₁ U := h₁.disjoint.mono_right hUB₁
  have hA₂U : Disjoint A₂ U := hUA₂
  have hd₁ : Disjoint QA₁ QU := disjoint_of_isEssentialIn hA₁Q hUQ (Submodule.disjoint_map hι hA₁U)
  have hd₂ : Disjoint QA₂ QU := disjoint_of_isEssentialIn hA₂Q hUQ (Submodule.disjoint_map hι hA₂U)
  have hQ₁ : IsCompl (QA₁ ⊔ QU) QX₁ := by
    refine isCompl_hulls hE ι hι hess hc₁ ?_ hX₁Q
      ((isQC_of_injective hE).c3 _ _ (exists_isCompl_of_injective hA₁i) hUQs hd₁) hX₁Qs
    rw [Submodule.map_sup]; exact IsEssentialIn.sup_disjoint hA₁Q hUQ hd₁
  have hQ₂ : IsCompl (QA₂ ⊔ QU) QX₂ := by
    refine isCompl_hulls hE ι hι hess hc₂ ?_ hX₂Q
      ((isQC_of_injective hE).c3 _ _ (exists_isCompl_of_injective hA₂i) hUQs hd₂) hX₂Qs
    rw [Submodule.map_sup]; exact IsEssentialIn.sup_disjoint hA₂Q hUQ hd₂
  obtain ⟨ΦA⟩ := nonempty_hull_equiv ι hι φ
    ((isEssentialIn_map_of_injective ι hι hN₁).trans hA₁Q) hA₁i
    ((isEssentialIn_map_of_injective ι hι hN₂).trans hA₂Q) hA₂i
  obtain ⟨σ₁⟩ := nonempty_linearEquiv_prod_sup hd₁
  obtain ⟨σ₂⟩ := nonempty_linearEquiv_prod_sup hd₂
  obtain ⟨G⟩ := icMod_of_injective hE hDFE _ _ _ _ hQ₁ hQ₂
    ⟨σ₁.symm.trans ((ΦA.prodCongr (LinearEquiv.refl R QU)).trans σ₂)⟩
  have hX₁s : IsSummand X₁ := ⟨_, hc₁.symm⟩
  have hX₂s : IsSummand X₂ := ⟨_, hc₂.symm⟩
  obtain ⟨ξ⟩ := nonempty_equiv_of_hull_equiv ι hι (relInj_of_isSummand hQC hX₂s hX₁X₂)
    (relInj_of_isSummand hQC hX₁s hX₁X₂.symm) hX₁Q hX₂Q G
  obtain ⟨τ₁⟩ := nonempty_linearEquiv_prod_sup hUX₁
  obtain ⟨τ₂⟩ := nonempty_linearEquiv_prod_sup hUX₂
  obtain ⟨κ⟩ := nonempty_equiv_of_isCompl_same hT₂ h₂.symm
  exact ⟨(LinearEquiv.ofEq _ _ hB₁eq.symm).trans (τ₁.symm.trans
    (((LinearEquiv.refl R U).prodCongr ξ).trans (τ₂.trans
      ((LinearEquiv.ofEq _ _ hT₂eq).trans κ))))⟩

/-- **Mohamed–Müller 2.33** (directly finite case): a directly finite quasi-continuous module has
internal cancellation. -/
theorem icMod_of_isQC (hQC : IsQC R M) (hDF : ModDF R M) : P158.ICMod R M :=
  fun _ _ _ _ h₁ h₂ ⟨φ⟩ => nonempty_equiv_compl_of_essential hQC hDF h₁ h₂
    ⟨le_rfl, fun _ hK h0 => by rwa [inf_eq_right.mpr hK]⟩
    ⟨le_rfl, fun _ hK h0 => by rwa [inf_eq_right.mpr hK]⟩ φ

end Main

section Ring

variable {R : Type u} [Ring R]

/-- `P_109` (left quasi-continuous) gives (C1) + (C3) for `R` as a left module. -/
theorem isQC_of_P_109 (h : P_109.toPred R) : IsQC R R where
  c1 X := by
    obtain ⟨D, hD, hXD⟩ := h.1 X
    exact ⟨D, hD, hXD⟩
  c3 S T hS hT hST := by
    obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span S).mp hS
    obtain ⟨f, hf, rfl⟩ := (P7.isCompl_iff_eq_span T).mp hT
    exact h.2 e f he hf hST.eq_bot

/-- A Dedekind-finite ring is directly finite as a left module over itself. -/
theorem modDF_of_isDedekindFiniteMonoid (h : IsDedekindFiniteMonoid R) : ModDF R R := by
  rintro S hS ⟨g⟩
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span S).mp hS
  let φ : (Ideal.span {(1 : R)} : Ideal R) ≃ₗ[R] (Ideal.span {e} : Ideal R) :=
    (LinearEquiv.ofEq _ _ Ideal.span_singleton_one).trans (Submodule.topEquiv.trans g)
  obtain ⟨a, b, hab, hba⟩ := exists_mul_eq_of_linearEquiv IsIdempotentElem.one he φ
  have : b * a = 1 := h.mul_eq_one_symm hab
  rw [← hba, this]
  exact Ideal.span_singleton_one

/-- **Mohamed–Müller 2.33 at `M = R`**: a Dedekind-finite left quasi-continuous ring is an IC
ring. -/
theorem ic_of_P_109 (h : P_109.toPred R) (hdf : IsDedekindFiniteMonoid R) : P158.IC R :=
  icMod_of_isQC (isQC_of_P_109 h) (modDF_of_isDedekindFiniteMonoid hdf)

end Ring

end QuasiContIC

end DartLean
