module

public import DartLean.Slop.Rings.R_80.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.Endomorphism.EchelonProjection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000080` is a Baer ring (`PROP_000007`)

O'Meara's algebra `B = R_80` is the algebra of continuous operators of `Z = X × Y`
(`X = ℕ → F` with the product topology, `Y = ℕ →₀ F` discrete).  The argument:

* for `S ⊆ B`, the joint kernel `N = ⋂_{s ∈ S} ker s` is **closed**: its `X`-slice
  `N_X = {x | (x, 0) ∈ N}` is cut out by the finitary functionals vanishing on it, because every
  coordinate of `s (·, 0)` is such a functional (`RowFinite`, `FinEntries`);
* every such `N` is the range of an idempotent `e ∈ B` fixing `N` pointwise
  (`R_80.exists_idem_range`): `e (x, y) = (π x + (1 - π) g (q y), q y)`, with `π` the
  lower-triangular echelon projection onto `N_X` (`EchelonProj.proj`, row-finite for free), `q` a
  projection of `Y` onto `p_Y(N)`, and `g : p_Y(N) → X` a linear lift with `(g y, y) ∈ N`;
* hence the right annihilator `r(S) = {b | range b ⊆ N} = e B`.

That is Baer for `Bᵐᵒᵖ`; `P_7` is left–right symmetric.
-/

namespace R_80

open EchelonProj

variable (prm : R_80.Param.{u})

/-- A finite set of coordinates sits below some bound. -/
theorem readsBelow_of_finset {l : (X_80 prm) →ₗ[F_80 prm] F_80 prm} (S : Finset ℕ)
    (h : ∀ x : X_80 prm, (∀ j ∈ S, x j = 0) → l x = 0) : ∃ n, ReadsBelow n l := by
  refine ⟨S.sup id + 1, fun x hx => h x fun j hj => hx j ?_⟩
  have := Finset.le_sup (f := id) hj
  simp only [id] at this
  omega

/-- **Closedness of kernels.**  If `f ∈ B` kills `W × 0`, then it kills `x × 0` for every `x`
annihilated by all finitary functionals vanishing on `W`. -/
theorem apply_eq_zero_of_closure {f : E_80 prm} (hf : f ∈ sub prm) (W : Submodule (F_80 prm) (X_80 prm))
    (hW : ∀ w ∈ W, f (w, 0) = 0) (x : X_80 prm)
    (hx : ∀ (n : ℕ) (l : (X_80 prm) →ₗ[F_80 prm] F_80 prm),
      (∀ w ∈ W, l w = 0) → ReadsBelow n l → l x = 0) :
    f (x, 0) = 0 := by
  obtain ⟨hR, S, T, hS, -⟩ := hf
  refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun k => ?_)
  · let l : (X_80 prm) →ₗ[F_80 prm] F_80 prm :=
      (LinearMap.proj i).comp ((LinearMap.fst _ _ _).comp (f.comp (LinearMap.inl _ _ _)))
    obtain ⟨Si, hSi⟩ := hR i
    obtain ⟨n, hn⟩ := readsBelow_of_finset prm (l := l) Si hSi
    exact hx n l (fun w hw => by simp [l, hW w hw]) hn
  · let l : (X_80 prm) →ₗ[F_80 prm] F_80 prm :=
      (FunLike.evalLinearMap (F_80 prm) (Y_80 prm) k).comp ((LinearMap.snd _ _ _).comp (f.comp (LinearMap.inl _ _ _)))
    obtain ⟨n, hn⟩ := readsBelow_of_finset prm (l := l) S (fun u hu => by simp [l, hS u hu])
    exact hx n l (fun w hw => by simp [l, hW w hw]) hn

/-- A subspace `N ⊆ Z` whose `X`-slice is closed is the range of an idempotent of
`B` fixing it pointwise. -/
theorem exists_idem_range (N : Submodule (F_80 prm) (Z_80 prm))
    (hN : ∀ x : X_80 prm, (∀ (n : ℕ) (l : (X_80 prm) →ₗ[F_80 prm] F_80 prm),
      (∀ w ∈ N.comap (LinearMap.inl _ _ _), l w = 0) → ReadsBelow n l → l x = 0) →
      ((x, 0) : Z_80 prm) ∈ N) :
    ∃ e : E_80 prm, e ∈ sub prm ∧ (∀ z, e z ∈ N) ∧ ∀ z ∈ N, e z = z := by
  classical
  set NX : Submodule (F_80 prm) (X_80 prm) := N.comap (LinearMap.inl _ _ _) with hNX
  set π := proj NX with hπ
  have hπN : ∀ v, ((π v, 0) : Z_80 prm) ∈ N := fun v =>
    hN _ fun n l hl hR => apply_proj_eq_zero NX v n l hl hR
  set NY : Submodule (F_80 prm) (Y_80 prm) := N.map (LinearMap.snd _ _ _) with hNY
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl NY
  set q' := Submodule.projectionOnto NY C hC with hq'
  let σ : N →ₗ[F_80 prm] NY :=
    LinearMap.codRestrict NY ((LinearMap.snd _ _ _).comp N.subtype)
      (fun n => ⟨n, n.property, rfl⟩)
  have hσ : Function.Surjective σ := by
    rintro ⟨y, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have : Module.Free (F_80 prm) NY := Module.Free.of_divisionRing (F_80 prm) NY
  have : Module.Projective (F_80 prm) NY := Module.Projective.of_free
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_rightInverse_of_surjective σ (LinearMap.range_eq_top.mpr hσ)
  let g : NY →ₗ[F_80 prm] X_80 prm := (LinearMap.fst _ _ _).comp (N.subtype.comp ρ)
  have hg : ∀ y : NY, ((g y, (y : Y_80 prm)) : Z_80 prm) ∈ N := by
    intro y
    have h1 : ((ρ y : N) : Z_80 prm) = (g y, (y : Y_80 prm)) := by
      refine Prod.ext rfl ?_
      have := congrArg Subtype.val (LinearMap.congr_fun hρ y)
      exact this
    rw [← h1]
    exact (ρ y).property
  let h : Z_80 prm →ₗ[F_80 prm] X_80 prm := g.comp (q'.comp (LinearMap.snd _ _ _))
  let e : E_80 prm :=
    LinearMap.prod (π.comp (LinearMap.fst _ _ _) + h - π.comp h)
      (NY.subtype.comp (q'.comp (LinearMap.snd _ _ _)))
  have he : ∀ x y, e (x, y) = (π x + g (q' y) - π (g (q' y)), (q' y : Y_80 prm)) := fun _ _ => rfl
  refine ⟨e, ⟨fun i => ⟨Finset.range (i + 1), fun u hu => ?_⟩, ∅, ∅, fun u _ => ?_,
    fun u k _ => ?_⟩, fun z => ?_, fun z hz => ?_⟩
  · rw [he]
    simp only [map_zero, sub_zero, add_zero]
    exact proj_apply_eq_zero NX u i fun j hj => hu j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [he]; simp
  · rw [he]; simp
  · obtain ⟨x, y⟩ := z
    rw [he]
    have : ((π x + g (q' y) - π (g (q' y)), (q' y : Y_80 prm)) : Z_80 prm)
        = (π x, 0) + (g (q' y), (q' y : Y_80 prm)) - (π (g (q' y)), 0) := by
      ext <;> simp
    rw [this]
    exact N.sub_mem (N.add_mem (hπN x) (hg _)) (hπN _)
  · obtain ⟨x, y⟩ := z
    have hy : y ∈ NY := ⟨(x, y), hz, rfl⟩
    have hqy : q' y = ⟨y, hy⟩ := Submodule.projectionOnto_apply_left hC ⟨y, hy⟩
    set x0 := g ⟨y, hy⟩
    have hx0 : x - x0 ∈ NX := by
      change ((x - x0, 0) : Z_80 prm) ∈ N
      have : ((x - x0, 0) : Z_80 prm) = (x, y) - (x0, y) := by ext <;> simp
      rw [this]
      exact N.sub_mem hz (hg ⟨y, hy⟩)
    have hfix := proj_of_mem NX hx0
    rw [map_sub] at hfix
    rw [he, hqy]
    refine Prod.ext ?_ rfl
    change π x + x0 - π x0 = x
    rw [← hπ] at hfix
    linear_combination (norm := abel) hfix

end R_80

open MulOpposite

/-- **`RING_000080` is Baer** (`PROP_000007`; DART: `has_on_left = has_on_right = true`, the
property being left–right symmetric). -/
@[dart_ring_property]
theorem P_7_R_80 (prm : R_80.Param.{u}) : P_7 (R_80 prm) := by
  refine (SymmetricRingProperty.symmetric_iff _ P_7).mpr ?_
  intro X
  classical
  set S : Set (R_80 prm) := unop '' X with hS
  set N : Submodule (F_80 prm) (Z_80 prm) := ⨅ s ∈ S, LinearMap.ker s.val with hN
  have memN : ∀ z, z ∈ N ↔ ∀ s ∈ S, s.val z = 0 := by
    intro z
    simp only [hN, Submodule.mem_iInf, LinearMap.mem_ker]
  obtain ⟨e, hemem, heN, hefix⟩ := R_80.exists_idem_range prm N (by
    intro x hx
    refine (memN _).mpr fun s hs => ?_
    refine R_80.apply_eq_zero_of_closure prm s.property (N.comap (LinearMap.inl _ _ _)) (fun w hw => (memN _).mp hw s hs) x ?_
    exact hx)
  let E : R_80 prm := ⟨e, hemem⟩
  have hEE : E * E = E := Subtype.ext (LinearMap.ext fun z => hefix _ (heN z))
  refine (P7.isCompl_iff_eq_span _).mpr ⟨op E, by
    change op E * op E = op E
    rw [← op_mul, hEE], ?_⟩
  -- `y ∈ l(X)` in `Bᵐᵒᵖ` iff the range of `unop y` lies in `N`
  have hann : ∀ y : (R_80 prm)ᵐᵒᵖ, y ∈ leftAnnihilator X ↔ ∀ z, (unop y).val z ∈ N := by
    intro y
    constructor
    · intro hy z
      refine (memN _).mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have h0 := hy x hx
      have : unop x * unop y = 0 := by
        rw [← unop_mul, h0, unop_zero]
      exact LinearMap.congr_fun (congrArg Subtype.val this) z
    · intro hy x hx
      apply unop_injective
      rw [unop_mul, unop_zero]
      refine Subtype.ext (LinearMap.ext fun z => ?_)
      exact (memN _).mp (hy z) _ ⟨x, hx, rfl⟩
  ext y
  rw [Ideal.mem_span_singleton']
  constructor
  · intro hy
    refine ⟨y, ?_⟩
    apply unop_injective
    rw [unop_mul, unop_op]
    exact Subtype.ext (LinearMap.ext fun z => hefix _ ((hann y).mp hy z))
  · rintro ⟨c, rfl⟩
    refine (hann _).mpr fun z => ?_
    rw [unop_mul, unop_op]
    exact heN _

end DartLean
