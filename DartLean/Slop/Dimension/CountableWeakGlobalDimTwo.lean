module

public import DartLean.Slop.Dimension.CountablyPresentedFlat
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Jensen at weak dimension `2`: a countable ring with `w.gl.dim ≤ 2` has `l.gl.dim ≤ 3`

C. U. Jensen, *On homological dimensions of rings with countably generated ideals*, Math. Scand.
**18** (1966) 97–105, **Theorem 1**: if every left ideal is countably generated then
`l.gl.dim R ≤ w.gl.dim R + 1`.  `CountablyPresentedFlat.lean` has the case `w.gl.dim ≤ 1`; this
file does the case `w.gl.dim ≤ 2` for a countable ring.

* `IsFlat.of_extension` — an extension of flat modules is flat (equational criterion).
* `isFlat_ker_of_isFlat_ker` — flat Schanuel: if `F ↠ M` has a flat kernel (`F` flat), so does
  every flat cover `F' ↠ M` (pullback `F ×_M F'`).
* `hasFlatDimensionLT_two_ideal` — `w.gl.dim ≤ 2` makes every left ideal `I` of flat dimension
  `≤ 1`: with `F₀ ↠ R ⧸ I` (kernel `K₀`, `fd K₀ ≤ 1`) and a lift `f₀` of `1`,
  `0 → I → K₀ × R → F₀ → 0` is exact, and the kernel of the composite `F₁ × R ↠ K₀ × R ↠ F₀`
  is a flat cover of `I` with kernel `ker (F₁ ↠ K₀)`.
* `globalDimension_le_three_of_countable_of_weakGlobalDim_le_two` — a countable cover
  `(ℕ →₀ R) ↠ I` then has a countable flat kernel, of `pd ≤ 1` by Jensen's Lemma 2. -/

namespace CountableWeakGlobalDimTwo

variable {R : Type u} [Ring R]

/-- **An extension of flat modules is flat** (any ring): if `0 → A → P → F → 0` is exact with
`A` and `F` flat, then `P` is flat. -/
theorem IsFlat.of_extension {A P F : Type*} [AddCommGroup A] [Module R A] [AddCommGroup P]
    [Module R P] [AddCommGroup F] [Module R F] (hA : IsFlat R A) (hF : IsFlat R F)
    (g : A →ₗ[R] P) (f : P →ₗ[R] F) (hg : Function.Injective g) (hf : Function.Surjective f)
    (H : Function.Exact g f) : IsFlat R P := by
  intro l c x hx
  have hfx : ∑ i, c i • f (x i) = 0 := by
    simpa [map_sum] using congrArg f hx
  obtain ⟨k, B, y, hyB, hB⟩ := hF hfx
  choose z hz using fun j ↦ hf (y j)
  have hmem : ∀ i, ∃ a, g a = x i - ∑ j, B i j • z j := by
    intro i
    apply (H _).mp
    simp [map_sum, hz, ← hyB i]
  choose a ha using hmem
  have hsplit : ∑ i, c i • ∑ j, B i j • z j = 0 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hB, zero_smul, Finset.sum_const_zero]
  have hsum : ∑ i, c i • a i = 0 := by
    apply hg
    simp only [map_sum, map_smul, ha, smul_sub, Finset.sum_sub_distrib, hx, hsplit, sub_zero,
      map_zero]
  obtain ⟨k', C, w, hwC, hC⟩ := hA hsum
  refine isTrivialRelation_of_fintype (κ := Fin k ⊕ Fin k')
    (fun i ↦ Sum.elim (B i) (C i)) (Sum.elim z fun m ↦ g (w m)) (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have := ha i
    rw [hwC i, map_sum] at this
    simp only [map_smul] at this
    rw [this, add_sub_cancel]
  · cases j with
    | inl j => exact hB j
    | inr j => exact hC j

/-- **Flat Schanuel**: if `π : F ↠ M` has a flat kernel and `F`, `F'` are flat, then every
surjection `π' : F' ↠ M` has a flat kernel. -/
theorem isFlat_ker_of_isFlat_ker {M F F' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup F]
    [Module R F] [AddCommGroup F'] [Module R F'] (hF : IsFlat R F) (hF' : IsFlat R F')
    (π : F →ₗ[R] M) (π' : F' →ₗ[R] M) (hπ : Function.Surjective π)
    (hπ' : Function.Surjective π') (hK : IsFlat R (LinearMap.ker π)) :
    IsFlat R (LinearMap.ker π') := by
  set P : Submodule R (F × F') := LinearMap.ker (π.coprod (-π'))
  have memP : ∀ v : F × F', v ∈ P ↔ π v.1 = π' v.2 := fun v ↦ by
    simp [P, LinearMap.coprod_apply, ← sub_eq_add_neg, sub_eq_zero]
  -- `0 → ker π → P → F' → 0`
  let g₁ : LinearMap.ker π →ₗ[R] P :=
    LinearMap.codRestrict P ((LinearMap.inl R F F').comp (LinearMap.ker π).subtype)
      fun k ↦ (memP _).mpr (by simp)
  let f₁ : P →ₗ[R] F' := (LinearMap.snd R F F').comp P.subtype
  have hP : IsFlat R P := by
    refine IsFlat.of_extension hK hF' g₁ f₁ (fun a b h ↦ ?_) (fun x' ↦ ?_) (fun p ↦ ?_)
    · exact Subtype.ext (congrArg (fun p : P ↦ (p : F × F').1) h)
    · obtain ⟨x, hx⟩ := hπ (π' x')
      exact ⟨⟨(x, x'), (memP _).mpr hx⟩, rfl⟩
    · constructor
      · intro h0
        have h0' : (p : F × F').2 = 0 := h0
        have h1 : π (p : F × F').1 = 0 := by rw [(memP _).mp p.property, h0', map_zero]
        refine ⟨⟨(p : F × F').1, h1⟩, Subtype.ext (Prod.ext rfl h0'.symm)⟩
      · rintro ⟨k, rfl⟩
        rfl
  -- `0 → ker π' → P → F → 0`
  let g₂ : LinearMap.ker π' →ₗ[R] P :=
    LinearMap.codRestrict P ((LinearMap.inr R F F').comp (LinearMap.ker π').subtype)
      fun k ↦ (memP _).mpr (by simp)
  let f₂ : P →ₗ[R] F := (LinearMap.fst R F F').comp P.subtype
  apply IsFlat.of_exact hP hF g₂ f₂
  · intro a b h
    exact Subtype.ext (congrArg (fun p : P ↦ (p : F × F').2) h)
  · intro x
    obtain ⟨x', hx'⟩ := hπ' (π x)
    exact ⟨⟨(x, x'), (memP _).mpr hx'.symm⟩, rfl⟩
  · intro p
    constructor
    · intro h0
      have h0' : (p : F × F').1 = 0 := h0
      have h1 : π' (p : F × F').2 = 0 := by rw [← (memP _).mp p.property, h0', map_zero]
      refine ⟨⟨(p : F × F').2, h1⟩, Subtype.ext (Prod.ext h0'.symm rfl)⟩
    · rintro ⟨k, rfl⟩
      rfl

/-- `HasFlatDimensionLT 2` unpacked: a flat cover with flat kernel. -/
theorem hasFlatDimensionLT_two_iff (M : ModuleCat.{u} R) :
    HasFlatDimensionLT 2 M ↔ ∃ (F : ModuleCat.{u} R) (f : F ⟶ M), IsFlat R F ∧
      Function.Surjective f.hom ∧ IsFlat R (LinearMap.ker f.hom) := by
  rw [hasFlatDimensionLT_succ_iff_ker]
  refine exists_congr fun F ↦ exists_congr fun f ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ hasFlatDimensionLT_one_iff' _

/-- If `fd M ≤ 1`, then *every* flat cover of `M` has a flat kernel. -/
theorem isFlat_ker_of_hasFlatDimensionLT_two {M : Type u} [AddCommGroup M] [Module R M]
    (h : HasFlatDimensionLT 2 (ModuleCat.of R M)) {F : Type*} [AddCommGroup F] [Module R F]
    (hF : IsFlat R F) (π' : F →ₗ[R] M) (hπ' : Function.Surjective π') :
    IsFlat R (LinearMap.ker π') := by
  obtain ⟨G, q, hG, hq, hK⟩ := (hasFlatDimensionLT_two_iff _).mp h
  exact isFlat_ker_of_isFlat_ker hG hF q.hom π' hq hπ' hK

/-- If `0 → A → B → C → 0` is exact, `C` is flat and `B` has a flat cover `q : G ↠ B` with flat
kernel, then `A` has flat dimension `≤ 1`: `ker (p ∘ q) ↠ A` is a flat cover with kernel
`ker q`. -/
theorem hasFlatDimensionLT_two_of_exact {A B C G : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup G] [Module R G]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (H : Function.Exact i p) (hC : IsFlat R C) (hG : IsFlat R G) (q : G →ₗ[R] B)
    (hq : Function.Surjective q) (hK : IsFlat R (LinearMap.ker q)) :
    HasFlatDimensionLT 2 (ModuleCat.of R A) := by
  set N := LinearMap.ker (p ∘ₗ q)
  have hN : IsFlat R N := by
    refine IsFlat.of_exact hG hC N.subtype (p ∘ₗ q) Subtype.val_injective (hp.comp hq) ?_
    intro x
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  have hmem : ∀ n : N, q n ∈ LinearMap.range i := fun n ↦ (H _).mp n.property
  let e := LinearEquiv.ofInjective i hi
  let r : N →ₗ[R] A :=
    e.symm.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range i) (q ∘ₗ N.subtype) hmem
  have hr : ∀ n : N, i (r n) = q n := fun n ↦ by
    change i (e.symm _) = _
    rw [← LinearEquiv.ofInjective_apply (h := hi), LinearEquiv.apply_symm_apply]
    rfl
  refine (hasFlatDimensionLT_two_iff _).mpr ⟨ModuleCat.of R N, ModuleCat.ofHom r, hN, ?_, ?_⟩
  · intro a
    obtain ⟨g, hg⟩ := hq (i a)
    have hgN : g ∈ N := by
      change p (q g) = 0
      rw [hg]
      exact H.apply_apply_eq_zero a
    exact ⟨⟨g, hgN⟩, hi (by rw [ModuleCat.hom_ofHom, hr, hg])⟩
  · -- `ker r ≃ ker q`
    have hkr : ∀ n : N, r n = 0 ↔ q n = 0 := fun n ↦ by
      rw [← hr, map_eq_zero_iff i hi]
    let φ : LinearMap.ker q →ₗ[R] LinearMap.ker (ModuleCat.ofHom r).hom :=
      { toFun := fun k ↦ ⟨⟨k, by
            change p (q k) = 0
            rw [k.property, map_zero]⟩, (hkr _).mpr k.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hbij : Function.Bijective φ := by
      refine ⟨fun a b h ↦ ?_, fun n ↦ ?_⟩
      · exact Subtype.ext (congrArg (fun x : LinearMap.ker (ModuleCat.ofHom r).hom ↦
          ((x : N) : G)) h)
      · exact ⟨⟨((n : N) : G), (hkr n).mp n.property⟩, rfl⟩
    intro l c x hx
    exact hK.of_linearEquiv (LinearEquiv.ofBijective φ hbij) hx

/-- `fd K ≤ 1 ⟹ fd (K × R) ≤ 1`, in the form needed by `hasFlatDimensionLT_two_of_exact`. -/
theorem exists_flat_cover_prod {K : Type u} [AddCommGroup K] [Module R K]
    (h : HasFlatDimensionLT 2 (ModuleCat.of R K)) :
    ∃ (G : ModuleCat.{u} R) (q : G →ₗ[R] K × R), IsFlat R G ∧ Function.Surjective q ∧
      IsFlat R (LinearMap.ker q) := by
  obtain ⟨F, f, hF, hf, hK⟩ := (hasFlatDimensionLT_two_iff _).mp h
  refine ⟨ModuleCat.of R (F × R), f.hom.prodMap LinearMap.id, hF.prod (isFlat_of_projective R),
    fun ⟨k, r⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hf k
    exact ⟨(x, r), by simp [hx]⟩
  · set q : (F × R) →ₗ[R] K × R := f.hom.prodMap LinearMap.id
    have hmemq : ∀ v : F × R, v ∈ LinearMap.ker q ↔ f.hom v.1 = 0 ∧ v.2 = 0 := fun v ↦ by
      simp [q]
    let pr : LinearMap.ker q →ₗ[R] LinearMap.ker f.hom :=
      { toFun := fun v ↦ ⟨(v : F × R).1, ((hmemq _).mp v.property).1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let inc : LinearMap.ker f.hom →ₗ[R] LinearMap.ker q :=
      { toFun := fun k ↦ ⟨((k : F), 0), (hmemq _).mpr ⟨k.property, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (by simp)
        map_smul' := fun c a ↦ Subtype.ext (by simp) }
    intro l c x hx
    exact IsFlat.of_retract hK pr inc (fun v ↦
      Subtype.ext (Prod.ext rfl ((hmemq _).mp v.property).2.symm)) hx

/-- **`w.gl.dim R ≤ 2` ⟹ every left ideal has flat dimension `≤ 1`.** -/
theorem hasFlatDimensionLT_two_ideal (h : weakGlobalDim R ≤ 2) (I : Ideal R) :
    HasFlatDimensionLT 2 (ModuleCat.of R I) := by
  have h' : weakGlobalDim R ≤ ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
  obtain ⟨F, f, hF, hsurj, hK⟩ :=
    (hasFlatDimensionLT_succ_iff_ker 2 _).mp
      ((weakGlobalDim_le_natCast_iff R 2).mp h' (ModuleCat.of R (R ⧸ I)))
  set K := LinearMap.ker f.hom
  obtain ⟨G, q, hG, hq, hKq⟩ := exists_flat_cover_prod hK
  obtain ⟨f₀, hf₀⟩ := hsurj (I.mkQ 1)
  have hmem : ∀ r : I, -((r : R) • f₀) ∈ K := fun r => by
    have : I.mkQ (r : R) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr r.property
    simp only [K, LinearMap.mem_ker, map_neg, map_smul, hf₀, neg_eq_zero]
    rw [← map_smul, smul_eq_mul, mul_one]
    exact this
  let g : I →ₗ[R] K × R :=
    LinearMap.prod (LinearMap.codRestrict K (-(LinearMap.toSpanSingleton R F f₀ ∘ₗ I.subtype))
      hmem) I.subtype
  let ψ : K × R →ₗ[R] F := K.subtype.coprod (LinearMap.toSpanSingleton R F f₀)
  have hgi : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (congrArg Prod.snd hxy)
  have hψs : Function.Surjective ψ := by
    intro z
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I (f.hom z)
    refine ⟨(⟨z - r • f₀, ?_⟩, r), ?_⟩
    · simp only [K, LinearMap.mem_ker, map_sub, map_smul, hf₀]
      rw [← hr]
      change Submodule.Quotient.mk r - r • Submodule.Quotient.mk (p := I) 1 = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, sub_self]
    · simp [ψ]
  have hex : Function.Exact g ψ := by
    rintro ⟨k, r⟩
    constructor
    · intro h0
      have h1 : (k : F) + r • f₀ = 0 := by simpa [ψ] using h0
      have hrI : r ∈ I := by
        have := congrArg f.hom h1
        have hk : f.hom k = 0 := k.property
        rw [map_add, hk, map_smul, hf₀, zero_add, map_zero] at this
        rw [← Submodule.Quotient.mk_eq_zero I]
        change r • Submodule.Quotient.mk (p := I) (1 : R) = 0 at this
        rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
      refine ⟨⟨r, hrI⟩, Prod.ext (Subtype.ext ?_) rfl⟩
      exact neg_eq_of_add_eq_zero_left h1
    · rintro ⟨i, hi⟩
      rw [← hi]
      simp [g, ψ, LinearMap.codRestrict]
  exact hasFlatDimensionLT_two_of_exact g ψ hgi hψs hex hF hG q hq hKq

/-- Over a countable ring with `w.gl.dim ≤ 2`, every left ideal has projective dimension `≤ 2`. -/
theorem hasProjectiveDimensionLE_two_ideal [Countable R] (h : weakGlobalDim R ≤ 2) (I : Ideal R) :
    HasProjectiveDimensionLE (ModuleCat.of R I) 2 := by
  obtain ⟨m, hm⟩ := exists_surjective_nat I
  have hφ : Function.Surjective (Finsupp.linearCombination R m) := fun y ↦ by
    obtain ⟨n, rfl⟩ := hm y
    exact ⟨Finsupp.single n 1, by simp⟩
  have hKflat : IsFlat R (LinearMap.ker (Finsupp.linearCombination R m)) :=
    isFlat_ker_of_hasFlatDimensionLT_two (hasFlatDimensionLT_two_ideal h I)
      (isFlat_finsupp ℕ) _ hφ
  have : Countable (LinearMap.ker (Finsupp.linearCombination R m)) := Subtype.countable
  have h₁ := CountablyPresentedFlat.hasProjectiveDimensionLE_one_of_isFlat_of_countable
    (LinearMap.ker (Finsupp.linearCombination R m)) hKflat
  let S : ShortComplex (ModuleCat.{u} R) :=
    { X₁ := ModuleCat.of R (LinearMap.ker (Finsupp.linearCombination R m))
      X₂ := ModuleCat.of R (ℕ →₀ R)
      X₃ := ModuleCat.of R I
      f := ModuleCat.ofHom (LinearMap.ker (Finsupp.linearCombination R m)).subtype
      g := ModuleCat.ofHom (Finsupp.linearCombination R m)
      zero := by
        ext x
        exact congrArg Subtype.val x.property }
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩) Subtype.val_injective hφ
  have : HasProjectiveDimensionLT S.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R) (ℕ →₀ R)).mp inferInstance)
  have h₂ : HasProjectiveDimensionLT S.X₂ 3 :=
    hasProjectiveDimensionLT_of_ge S.X₂ 1 3 (by norm_num)
  exact hS.hasProjectiveDimensionLT_X₃ 2 h₁ h₂

/-- **Jensen, Theorem 1 at weak dimension `≤ 2`, countable case**: a countable ring of weak
global dimension `≤ 2` has left global dimension `≤ 3`. -/
theorem globalDimension_le_three_of_countable_of_weakGlobalDim_le_two [Countable R]
    (h : weakGlobalDim R ≤ 2) : globalDimension.{u} R ≤ 3 := by
  simpa using globalDimension_le_succ_of_forall_ideal R 2 (hasProjectiveDimensionLE_two_ideal h)

end CountableWeakGlobalDimTwo

end DartLean
