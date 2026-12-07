module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

namespace DartLean

/-! # T_101413

Left duality realizes kernels of nonzero maps from left ideals to simple modules by
right multiplication. This makes the sets of such maps countable over a countable ring,
and projection extends the bound to submodules of all finite free modules. A split
proper self-embedding of a finite free module would produce countably many independent
copies of its defect, yielding uncountably many maps to a simple quotient of the defect.
-/

variable {R : Type*} [Ring R]

private theorem countable_of_countable_fibers {A B : Type*} [Countable B] (f : A → B)
    (h : ∀ b, Countable {a // f a = b}) : Countable A := by
  let := h
  let enc (a : A) : Σ b, {a // f a = b} := ⟨f a, a, rfl⟩
  have hinj : Function.Injective enc :=
    fun _ _ eq => congrArg (fun x : Σ b, {a // f a = b} => x.2.val) eq
  exact hinj.countable

/-- A left ideal in a countable left dual ring has only countably many maps into a simple module. -/
theorem countable_linearMap_ideal_of_left_dual [Countable R] (hd : P_91.left R) (L : Ideal R)
    {W : Type*} [AddCommGroup W] [Module R W] [IsSimpleModule R W] : Countable (L →ₗ[R] W) := by
  classical
  have := IsSimpleModule.nontrivial (R := R) (M := W)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have : Countable W := ((isSimpleModule_iff_toSpanSingleton_surjective
    (R := R) (M := W)).mp inferInstance |>.2 w hw).countable
  have hex (f : L →ₗ[R] W) : ∃ a : R, LinearMap.ker f =
      LinearMap.ker ((LinearMap.mulRight R a).comp L.subtype) := by
    by_cases hf : f = 0
    · refine ⟨0, ?_⟩
      ext x
      simp [hf]
    let K : Ideal R := (LinearMap.ker f).map L.subtype
    have hK : Submodule.comap L.subtype K = LinearMap.ker f :=
      Submodule.comap_map_eq_of_injective L.subtype_injective _
    obtain ⟨x, hx⟩ : ∃ x : L, f x ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    have hxK : (x : R) ∉ K := fun h => hx (show x ∈ LinearMap.ker f from hK ▸ h)
    have hsep : ∃ a : R, (∀ b ∈ K, b * a = 0) ∧ (x : R) * a ≠ 0 := by
      by_contra! h
      apply hxK
      have hm : (x : R) ∈ {y : R | ∀ a : R, (∀ b ∈ K, b * a = 0) → y * a = 0} := h
      rwa [hd K] at hm
    obtain ⟨a, ha, hxa⟩ := hsep
    let K' := LinearMap.ker ((LinearMap.mulRight R a).comp L.subtype)
    have hle : LinearMap.ker f ≤ K' := fun y hy => ha y (Submodule.mem_map_of_mem hy)
    have hne : K' ≠ ⊤ := fun he => hxa (show x ∈ K' from he ▸ Submodule.mem_top)
    refine ⟨a, le_antisymm hle ?_⟩
    rcases eq_or_lt_of_le hle with he | hlt
    · exact he.ge
    · exact (hne ((LinearMap.isCoatom_ker_of_surjective
        (LinearMap.surjective_of_ne_zero hf)).2 _ hlt)).elim
  choose a ha using hex
  apply countable_of_countable_fibers a
  intro b
  let K := LinearMap.ker ((LinearMap.mulRight R b).comp L.subtype)
  have hk (f : {f // a f = b}) : LinearMap.ker f.val = K := by simpa [K, f.property] using ha f.val
  by_cases hK : K = ⊤
  · apply Function.Injective.countable (f := fun _ : {f // a f = b} => ())
    intro f g _
    apply Subtype.ext
    rw [LinearMap.ker_eq_top.mp ((hk f).trans hK), LinearMap.ker_eq_top.mp ((hk g).trans hK)]
  obtain ⟨x, hx⟩ : ∃ x : L, x ∉ K := by
    by_contra! h
    exact hK (Submodule.eq_top_iff'.mpr h)
  apply Function.Injective.countable (f := fun f : {f // a f = b} => f.val x)
  intro f g he
  apply Subtype.ext
  have hx' : f.val x ≠ 0 := fun hz => hx (by simpa only [← hk f] using
    (show x ∈ LinearMap.ker f.val from hz))
  have hs := (isSimpleModule_iff_toSpanSingleton_surjective (R := R) (M := W)).mp
    inferInstance |>.2 (f.val x) hx'
  ext y
  obtain ⟨r, hr⟩ := hs (f.val y)
  have hf : y - r • x ∈ LinearMap.ker f.val := by
    change r • f.val x = f.val y at hr
    rw [LinearMap.mem_ker, map_sub, map_smul, hr, sub_self]
  have hg : y - r • x ∈ LinearMap.ker g.val := by rwa [hk g, ← hk f]
  have hgy : g.val y = r • g.val x := by
    simpa only [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] using hg
  change r • f.val x = f.val y at hr
  change f.val x = g.val x at he
  rw [← hr, hgy, he]

private theorem countable_hom_of_ker_range {M N W : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W] (p : M →ₗ[R] N)
    [Countable (LinearMap.ker p →ₗ[R] W)] [Countable (LinearMap.range p →ₗ[R] W)] :
    Countable (M →ₗ[R] W) := by
  classical
  let res := fun f : M →ₗ[R] W => f.comp (LinearMap.ker p).subtype
  apply countable_of_countable_fibers res
  intro b
  by_cases h : Nonempty {f // res f = b}
  · let g := h.some
    let e := p.quotKerEquivRange
    have hker (f : {f // res f = b}) : LinearMap.ker p ≤ LinearMap.ker (f.val - g.val) := by
      intro x hx
      have he := LinearMap.congr_fun (f.property.trans g.property.symm) ⟨x, hx⟩
      exact sub_eq_zero.mpr he
    let enc (f : {f // res f = b}) :=
      ((LinearMap.ker p).liftQ (f.val - g.val) (hker f)).comp e.symm.toLinearMap
    apply Function.Injective.countable (f := enc)
    intro f f' he
    apply Subtype.ext
    ext x
    have hval := LinearMap.congr_fun he (e ((LinearMap.ker p).mkQ x))
    simp only [enc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hval
    exact sub_left_inj.mp hval
  · let : IsEmpty {f // res f = b} := not_nonempty_iff.mp h
    infer_instance

private theorem countable_hom_free [Countable R] (hd : P_91.left R)
    {W : Type*} [AddCommGroup W] [Module R W] [IsSimpleModule R W]
    (n : ℕ) (L : Submodule R (Fin n → R)) : Countable (L →ₗ[R] W) := by
  induction n with
  | zero =>
    have : Subsingleton L := inferInstance
    infer_instance
  | succ n ih =>
    let p : L →ₗ[R] R := (LinearMap.proj 0).comp L.subtype
    let q : LinearMap.ker p →ₗ[R] (Fin n → R) :=
      LinearMap.pi fun j => (LinearMap.proj j.succ).comp (L.subtype.comp (LinearMap.ker p).subtype)
    have hq : Function.Injective q := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun i => congrFun h i) j
      exact x.property.trans y.property.symm
    let e := LinearEquiv.ofInjective q hq
    have : Countable (LinearMap.ker p →ₗ[R] W) :=
      by
        let := ih (LinearMap.range q)
        apply Function.Injective.countable (f := fun f : LinearMap.ker p →ₗ[R] W =>
          f.comp e.symm.toLinearMap)
        intro f g he
        ext x
        simpa using LinearMap.congr_fun he (e x)
    have := countable_linearMap_ideal_of_left_dual hd (LinearMap.range p) (W := W)
    exact countable_hom_of_ker_range p

private theorem dedekindFinite_end_free [Countable R] (hd : P_91.left R) (n : ℕ) :
    IsDedekindFiniteMonoid (Module.End R (Fin n → R)) := by
  classical
  constructor
  intro v u hvu
  by_contra huv
  let E := LinearMap.ker v
  let d : Module.End R (Fin n → R) := 1 - u * v
  have hdv : v * d = 0 := by simp [d, mul_sub, ← mul_assoc, hvu]
  have hdu : d * u = 0 := by simp [d, sub_mul, mul_assoc, hvu]
  have hdE (x : E) : d x = x := by
    change (x : Fin n → R) - u (v x) = x
    rw [show v x = 0 from x.property, map_zero, sub_zero]
  let p : (Fin n → R) →ₗ[R] E := d.codRestrict E fun x =>
    show (v * d) x = 0 by rw [hdv]; rfl
  have hp (x : E) : p x = x := Subtype.ext (hdE x)
  have hpSurj : Function.Surjective p := fun x => ⟨x, hp x⟩
  have : Module.Finite R E := Module.Finite.of_surjective p hpSurj
  have hE : Nontrivial E := by
    have hdn : d ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    obtain ⟨x, hx⟩ : ∃ x, d x ≠ 0 := by
      by_contra! h
      exact hdn (LinearMap.ext h)
    exact ⟨⟨p x, 0, fun he => hx (congrArg Subtype.val he)⟩⟩
  obtain ⟨K, hK, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R E)).resolve_left bot_ne_top
  let W := E ⧸ K
  have : IsSimpleModule R W := isSimpleModule_iff_isCoatom.mpr hK
  have := IsSimpleModule.nontrivial (R := R) (M := W)
  let em (i : ℕ) : E →ₗ[R] (Fin n → R) := (u ^ i).comp E.subtype
  let pr (i : ℕ) : (Fin n → R) →ₗ[R] E := p.comp (v ^ i)
  have hpr : ∀ i j (x : E), pr i (em j x) = if i = j then x else 0 := by
    intro i
    induction i with
    | zero =>
      intro j x
      cases j with
      | zero => simpa [pr, em] using hp x
      | succ j =>
        have hz : ∀ y, p (u y) = 0 := fun y => Subtype.ext (by
          change (d * u) y = 0
          rw [hdu]; rfl)
        simpa [pr, em, pow_succ', mul_apply_eq_comp] using hz ((u ^ j) x)
    | succ i ih =>
      intro j x
      cases j with
      | zero =>
        simp [pr, em, pow_succ, show v x = 0 from x.property]
      | succ j =>
        have hcancel : v ^ (i + 1) * u ^ (j + 1) = v ^ i * u ^ j := by
          rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (v ^ i), hvu, mul_one]
        change p ((v ^ (i + 1) * u ^ (j + 1)) x) = _
        rw [hcancel]
        simpa [pr, em] using ih j x
  let F := DirectSum.toModule R ℕ (Fin n → R) em
  have hcoord (i : ℕ) : (pr i).comp F = DirectSum.component R ℕ (fun _ => E) i := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    by_cases h : i = j
    · subst j
      simp [F, hpr]
    · simp [F, hpr, h, DirectSum.component.of, Ne.symm h]
  have hF : Function.Injective F := by
    intro x y h
    apply DirectSum.ext_component R
    intro i
    simpa only [← hcoord, LinearMap.comp_apply] using congrArg (pr i) h
  let e := LinearEquiv.ofInjective F hF
  let encode (s : ℕ → Bool) : LinearMap.range F →ₗ[R] W :=
    (DirectSum.toModule R ℕ W (fun i => if s i then K.mkQ else 0)).comp e.symm.toLinearMap
  have henc : Function.Injective encode := by
    intro s t h
    funext i
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨x, hx⟩ := K.mkQ_surjective w
    have he := LinearMap.congr_fun h (e (DirectSum.lof R ℕ (fun _ => E) i x))
    simp only [encode, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      DirectSum.toModule_lof] at he
    have hq : K.mkQ x = w := hx
    cases hs : s i <;> cases ht : t i
    · rfl
    · exact (hw (by simpa [hs, ht, hq] using he.symm)).elim
    · exact (hw (by simpa [hs, ht, hq] using he)).elim
    · rfl
  have := countable_hom_free hd n (LinearMap.range F) (W := W)
  let : Countable (ℕ → Bool) := henc.countable
  obtain ⟨enum, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨i, hi⟩ := he (fun n => !enum n n)
  have hn := congrFun hi i
  cases hdiag : enum i i <;> simp [hdiag] at hn

@[dart_ring_theorem]
theorem T_101413 : P_149 R ∧ P_91.left R → P_42 R := by
  rintro ⟨hc, hd⟩
  let : Countable R := hc
  refine ⟨fun n => ⟨?_⟩⟩
  intro A B h
  have : IsDedekindFiniteMonoid (Module.End R (Fin n → R)) := dedekindFinite_end_free hd n
  have h' : B.toLinearMapRight' * A.toLinearMapRight' = 1 := by
    change B.toLinearMapRight' ∘ₗ A.toLinearMapRight' = _
    rw [← Matrix.toLinearMapRight'_mul, h]
    ext x i
    simp
  apply Matrix.toLinearMapRight'.injective
  rw [Matrix.toLinearMapRight'_mul]
  calc A.toLinearMapRight' * B.toLinearMapRight' = 1 := mul_eq_one_symm h'
    _ = Matrix.toLinearMapRight' (1 : Matrix (Fin n) (Fin n) R) := by
      ext x i
      simp

end DartLean
