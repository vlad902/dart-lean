module

public import DartLean.Slop.Injectivity.MatrixUnitsNotSimpleInjective
public import DartLean.Slop.Rings.R_80.AtomMu00
public import DartLean.Slop.Matrix.CompressiblePrimeMinimal
public import DartLean.Slop.Rings.R_80.Corner
public import DartLean.Slop.Endomorphism.EndModFiniteRankNotMax
public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.RingTheorems.T_100094
public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Socle.MaxRingSemiArtinian
public import DartLean.Slop.RingProperties.P_177.Meta
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Regular.CleanMatrix
public import DartLean.Slop.EventuallyToeplitz.EndClean
public import DartLean.Slop.Divisibility.CuntzPairBezout
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_9.Def

@[expose] public section

/-! # `R_80`: ring-property facts

Proofs of `P_m` facts about `R_80` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000009` ("prime") holds for `RING_000080`.**  O'Meara records `B` as prime with
nonzero socle (K. C. O'Meara, *A new setting for constructing von Neumann regular rings*, Comm.
Algebra **45** (2017) 2186–2194, pp. 2188–2189).

The proof is the transitivity of `B` on `Z ∖ {0}` (`R_80.exists_mem_sub_apply_eq`): if `a ≠ 0` and
`b ≠ 0`, pick `z₀` with `b z₀ ≠ 0` and `z₁` with `a z₁ ≠ 0`, and let `f ∈ B` be a rank-one
operator carrying `b z₀` to `z₁`.  Then `(a f b) z₀ = a z₁ ≠ 0`, so `a f b ≠ 0`. -/
@[dart_ring_property]
theorem P_9_R_80 (prm : R_80.Param.{u}) : P_9 (R_80 prm) := by
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : b = 0
  · exact Or.inr hb
  exfalso
  obtain ⟨z₀, hz₀⟩ := R_80.exists_apply_ne_zero hb
  obtain ⟨z₁, hz₁⟩ := R_80.exists_apply_ne_zero ha
  obtain ⟨f, hfm, hf⟩ := R_80.exists_mem_sub_apply_eq hz₀ z₁
  have hzero : (a * ⟨f, hfm⟩ * b : R_80 prm).val z₀ = 0 := by
    rw [hab ⟨f, hfm⟩]
    rfl
  have hcoe : (a * ⟨f, hfm⟩ * b : R_80 prm).val z₀
      = a.val (f (b.val z₀)) := rfl
  rw [hcoe, hf] at hzero
  exact hz₁ hzero

end

section

namespace R_80

variable {prm : R_80.Param.{u}}

/-- The inclusion `Y ↪ X` sitting in the `(1,2)` block: `(x, y) ↦ (y, 0)`.  The `M` block of
O'Meara's `B` is *unconstrained*, so this really is an element of `B`, and it is the one that
breaks von Neumann regularity: it has infinite rank, while any `b a` can only feed it back
through the `(2,1)` block `N`, which has finite rank. -/
noncomputable def incl (prm : R_80.Param.{u}) : E_80 prm :=
  (LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm)).comp
    ((Finsupp.lcoeFun).comp (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)))

theorem incl_apply (z : Z_80 prm) : incl prm z = ((z.2 : X_80 prm), 0) := rfl

theorem incl_mem : incl prm ∈ sub prm := by
  classical
  refine ⟨fun i => ⟨∅, fun u _ => ?_⟩, ∅, ∅, fun u _ => ?_, fun u i _ => ?_⟩ <;>
    simp [incl_apply]

theorem fg_of_le_fg {S T : Submodule (F_80 prm) (Z_80 prm)} (hT : T.FG) (h : S ≤ T) : S.FG := by
  have : Module.Finite (F_80 prm) T := Module.Finite.iff_fg.mpr hT
  have : IsNoetherian (F_80 prm) T := isNoetherian_of_isNoetherianRing_of_finite (F_80 prm) T
  exact Submodule.FG.of_le_of_isNoetherian h

/-- The finite-rank elements of `R_80`: `{b | range b is finitely generated}`, a two-sided ideal. -/
noncomputable def finRankIdeal (prm : R_80.Param.{u}) : TwoSidedIdeal (R_80 prm) :=
  TwoSidedIdeal.mk' {b | (LinearMap.range b.val).FG}
    (by
      change (LinearMap.range (0 : E_80 prm)).FG
      rw [LinearMap.range_zero]; exact Submodule.fg_bot)
    (by
      intro x y hx hy
      change (LinearMap.range (x.val + y.val)).FG
      exact fg_of_le_fg (Submodule.FG.sup hx hy) (LinearMap.range_add_le x.val y.val))
    (by
      intro x hx
      change (LinearMap.range (-x.val)).FG
      rw [LinearMap.range_neg]; exact hx)
    (by
      intro x y hy
      change (LinearMap.range (x.val * y.val)).FG
      rw [Module.End.mul_eq_comp, LinearMap.range_comp]
      exact Submodule.FG.map _ hy)
    (by
      intro x y hx
      change (LinearMap.range (x.val * y.val)).FG
      rw [Module.End.mul_eq_comp]
      exact fg_of_le_fg hx (LinearMap.range_comp_le_range _ _))

theorem mem_finRankIdeal {b : R_80 prm} :
    b ∈ finRankIdeal prm ↔ (LinearMap.range b.val).FG :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- `incl` as an element of `R_80`. -/
noncomputable def inclElt (prm : R_80.Param.{u}) : R_80 prm := ⟨incl prm, incl_mem⟩

theorem inclElt_mul_mul_inclElt_mem (r : R_80 prm) :
    inclElt prm * r * inclElt prm ∈ finRankIdeal prm := by
  classical
  obtain ⟨-, S, T, -, hT⟩ := r.property
  rw [mem_finRankIdeal]
  refine fg_of_le_fg (T := Submodule.span (F_80 prm)
    ((fun t : ℕ => ((Pi.single t 1 : X_80 prm), (0 : Y_80 prm))) '' (T : Set ℕ)))
    (Submodule.fg_span (Set.Finite.image _ T.finite_toSet)) ?_
  rintro _ ⟨z, rfl⟩
  set w : Y_80 prm := (r.val ((z.2 : X_80 prm), 0)).2 with hw
  have hwT : ∀ i, i ∉ T → w i = 0 := fun i hi => hT _ i hi
  have hz : (inclElt prm * r * inclElt prm).val z = ((w : X_80 prm), (0 : Y_80 prm)) := rfl
  rw [hz]
  have hsum : ((w : X_80 prm), (0 : Y_80 prm)) =
      ∑ t ∈ T, w t • ((Pi.single t 1 : X_80 prm), (0 : Y_80 prm)) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    funext k
    simp only [Prod.fst_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hk : k ∈ T
    · simp [hk]
    · simp [hk, hwT k hk]
  rw [hsum]
  exact Submodule.sum_mem _ fun t ht =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)

theorem not_fg_Y : ¬ (⊤ : Submodule (F_80 prm) (Y_80 prm)).FG := by
  intro h
  have : Module.Finite (F_80 prm) (Y_80 prm) := ⟨h⟩
  have hfin : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := F_80 prm) (ι := ℕ))
  exact not_finite ℕ

theorem inclElt_not_mem : inclElt prm ∉ finRankIdeal prm := by
  intro h
  rw [mem_finRankIdeal] at h
  let g : Y_80 prm →ₗ[F_80 prm] Z_80 prm := (inclElt prm).val ∘ₗ LinearMap.inr _ _ _
  have hg : Function.Injective g := by
    intro y y' hyy
    have := congrArg (fun v : Z_80 prm => v.1) hyy
    exact DFunLike.coe_injective this
  refine not_fg_Y (Submodule.fg_of_fg_map_injective g hg ?_)
  refine fg_of_le_fg h ?_
  rw [← LinearMap.range_eq_map]
  rintro _ ⟨y, rfl⟩
  exact ⟨_, rfl⟩

end R_80

/-- **`RING_000080` is not fully semiprime** (`PROP_000016`): the ideal `K` of finite-rank
operators is proper, `x = R_80.incl` satisfies `x r x ∈ K` for all `r` (the `N` block has finitely
many entries) but `x ∉ K`, so `R/K` is not semiprime. -/
@[dart_ring_property]
theorem not_P_16_R_80 (prm : R_80.Param.{u}) : ¬ P_16 (R_80 prm) := by
  intro h
  have hK : R_80.finRankIdeal prm ≠ ⊤ := by
    intro htop
    refine R_80.inclElt_not_mem (prm := prm) ?_
    rw [htop]
    exact TwoSidedIdeal.mem_top _
  exact R_80.inclElt_not_mem (prm := prm) ((semiprime_quotient_iff _).1 (h _ hK) (R_80.inclElt prm)
    fun r => R_80.inclElt_mul_mul_inclElt_mem r)

end

section

namespace R_80

variable {prm : R_80.Param.{u}}

/-- `s_j` on `X`: `x'_{2i+j} = x_i`, `x'_{2i+1-j} = 0`. -/
noncomputable def sX (prm : R_80.Param.{u}) (j : ℕ) : X_80 prm →ₗ[F_80 prm] X_80 prm where
  toFun x k := if k % 2 = j then x (k / 2) else 0
  map_add' x y := by
    funext k
    by_cases h : k % 2 = j <;> simp [h]
  map_smul' c x := by
    funext k
    by_cases h : k % 2 = j <;> simp [h]

/-- `s_j` on `Y`. -/
noncomputable def sY (prm : R_80.Param.{u}) (j : ℕ) : Y_80 prm →ₗ[F_80 prm] Y_80 prm :=
  Finsupp.lmapDomain (F_80 prm) (F_80 prm) (fun i : ℕ => 2 * i + j)

/-- `t_j` on `X`: `x ↦ (x_{2i+j})_i`. -/
noncomputable def tX (prm : R_80.Param.{u}) (j : ℕ) : X_80 prm →ₗ[F_80 prm] X_80 prm :=
  LinearMap.funLeft (F_80 prm) (F_80 prm) (fun i : ℕ => 2 * i + j)

theorem inj_two_mul_add (j : ℕ) : Function.Injective (fun i : ℕ => 2 * i + j) := by
  intro a b h
  simp only at h
  omega

/-- `t_j` on `Y`: `y ↦ (y_{2i+j})_i`. -/
noncomputable def tY (prm : R_80.Param.{u}) (j : ℕ) : Y_80 prm →ₗ[F_80 prm] Y_80 prm :=
  Finsupp.lcomapDomain (fun i : ℕ => 2 * i + j) (inj_two_mul_add j)

theorem prodMap_mem (f : X_80 prm →ₗ[F_80 prm] X_80 prm) (g : Y_80 prm →ₗ[F_80 prm] Y_80 prm)
    (hf : ∀ i, ∃ S : Finset ℕ, ∀ u : X_80 prm, (∀ j ∈ S, u j = 0) → f u i = 0) :
    f.prodMap g ∈ sub prm := by
  refine ⟨fun i => ?_, ∅, ∅, fun u _ => ?_, fun u i _ => ?_⟩
  · obtain ⟨S, hS⟩ := hf i
    exact ⟨S, fun u hu => hS u hu⟩
  · simp
  · simp

theorem sMap_mem (j : ℕ) : (sX prm j).prodMap (sY prm j) ∈ sub prm := by
  refine prodMap_mem _ _ fun i => ⟨{i / 2}, fun u hu => ?_⟩
  have := hu (i / 2) (Finset.mem_singleton_self _)
  simp [sX, this]

theorem tMap_mem (j : ℕ) : (tX prm j).prodMap (tY prm j) ∈ sub prm := by
  refine prodMap_mem _ _ fun i => ⟨{2 * i + j}, fun u hu => ?_⟩
  have := hu (2 * i + j) (Finset.mem_singleton_self _)
  simp [tX, this]

/-- `s_j` as an element of `R_80`. -/
noncomputable def sElt (prm : R_80.Param.{u}) (j : ℕ) : R_80 prm :=
  ⟨(sX prm j).prodMap (sY prm j), sMap_mem j⟩

/-- `t_j` as an element of `R_80`. -/
noncomputable def tElt (prm : R_80.Param.{u}) (j : ℕ) : R_80 prm :=
  ⟨(tX prm j).prodMap (tY prm j), tMap_mem j⟩

theorem tElt_mul_sElt (j l : ℕ) (hj : j < 2) (hl : l < 2) :
    tElt prm j * sElt prm l = if j = l then 1 else 0 := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨x, y⟩ := w
  by_cases h : j = l
  · subst h
    rw [ite_eq_left rfl]
    refine Prod.ext ?_ ?_
    · funext i
      have : (2 * i + j) % 2 = j := by omega
      have h2 : (2 * i + j) / 2 = i := by omega
      change tX prm j (sX prm j x) i = x i
      simp [tX, sX, this, h2]
    · change tY prm j (sY prm j y) = y
      ext i
      simp [tY, sY, Finsupp.mapDomain_apply_of_injective (inj_two_mul_add j)]
  · rw [ite_eq_right h]
    refine Prod.ext ?_ ?_
    · funext i
      have : ¬ j % 2 = l := by omega
      change tX prm j (sX prm l x) i = 0
      simp [tX, sX, this]
    · change tY prm j (sY prm l y) = 0
      ext i
      simp only [tY, sY, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
        Finsupp.lmapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨a, ha⟩
      simp only at ha
      omega

end R_80

/-- **`RING_000080` is left Bezout** (`PROP_000067`) via a Cuntz pair of shifts. -/
@[dart_ring_property]
theorem P_67_left_R_80 (prm : R_80.Param.{u}) : P_67.left (R_80 prm) := by
  have k00 := R_80.tElt_mul_sElt (prm := prm) 0 0 (by omega) (by omega)
  have k01 := R_80.tElt_mul_sElt (prm := prm) 0 1 (by omega) (by omega)
  have k10 := R_80.tElt_mul_sElt (prm := prm) 1 0 (by omega) (by omega)
  have k11 := R_80.tElt_mul_sElt (prm := prm) 1 1 (by omega) (by omega)
  simp only [ite_true, ite_false, zero_ne_one, one_ne_zero] at k00 k01 k10 k11
  exact isBezout_of_cuntz (R_80.sElt prm 0) (R_80.sElt prm 1) (R_80.tElt prm 0) (R_80.tElt prm 1)
    k00 k01 k10 k11

end

section

/-- **`RING_000080` is not Dedekind-finite** (`PROP_000041`).  From the Cuntz pair of
`P_67.lean` (`t₀s₀ = t₁s₁ = 1`, `t₀s₁ = 0`): `s₀t₀ = 1` would give `s₁ = s₀t₀s₁ = 0`, but
`t₁s₁ = 1 ≠ 0`. -/
@[dart_ring_property]
theorem not_P_41_R_80 (prm : R_80.Param.{u}) : ¬ P_41 (R_80 prm) := by
  intro h
  have : IsDedekindFiniteMonoid (R_80 prm) := h
  have k00 := R_80.tElt_mul_sElt (prm := prm) 0 0 (by omega) (by omega)
  have k01 := R_80.tElt_mul_sElt (prm := prm) 0 1 (by omega) (by omega)
  have k11 := R_80.tElt_mul_sElt (prm := prm) 1 1 (by omega) (by omega)
  simp only [ite_true, ite_false, zero_ne_one] at k00 k01 k11
  have hst : R_80.sElt prm 0 * R_80.tElt prm 0 = 1 := this.mul_eq_one_symm k00
  have hs1 : R_80.sElt prm 1 = 0 := by
    rw [← one_mul (R_80.sElt prm 1), ← hst, mul_assoc, k01, mul_zero]
  rw [hs1, mul_zero] at k11
  exact zero_ne_one k11

end

section

/-- **`RING_000080` is clean** (`PROP_000052`).  Both Peirce corners at the projection `eX` onto
`X` are clean: `(1 − eX) B (1 − eX) ≅ End_F(Y)` is clean (`Ster2014.isClean_moduleEnd_any`), and
`eX B eX` is anti-isomorphic to it through the involution, cleanness being left-right symmetric;
then `isClean_of_corner_isClean` glues. -/
@[dart_ring_property]
theorem P_52_R_80 (prm : R_80.Param.{u}) : P_52 (R_80 prm) := by
  have h2 : IsClean ((R_80.eX_idem prm).one_sub).Corner :=
    IsClean.of_ringEquiv (Ster2014.isClean_moduleEnd_any (F_80 prm) (Y_80 prm))
      (R_80.cornerYEquiv prm)
  have h1 : IsClean (R_80.eX_idem prm).Corner :=
    IsClean.of_ringEquiv (P_52.symmetric h2) (R_80.cornerXEquiv prm).symm
  exact isClean_of_corner_isClean (R_80.eX_idem prm) h1 h2

end

section

/-- **`RING_000080` is not right simple-injective** (`PROP_000107`): the matrix units
`E_{ij}` with the minimal right ideal `E₀₀ B` and finite row `0` of the `U` block, via
`MUNotSI.not_P_107_right`. -/
@[dart_ring_property]
theorem not_P_107_right_R_80 (prm : R_80.Param.{u}) : ¬ P_107.right (R_80 prm) := by
  refine MUNotSI.not_P_107_right (u := R_80.mu prm) R_80.mu_mul (R_80.mu_ne_zero 0 0)
    (R_80.isAtom_span_mu00_op prm) fun a => ?_
  obtain ⟨S, hS⟩ := a.property.1 0
  refine ⟨S.sup id + 1, fun i hi => ?_⟩
  have hiS : i ∉ S := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  change (R_80.mu prm 0 0).val (a.val ((R_80.mu prm i i).val w)) = 0
  rw [R_80.mu00_apply]
  have h1 : (a.val ((R_80.mu prm i i).val w)).1 0 = 0 := by
    change (a.val (R_80.muU prm i i w)).1 0 = 0
    rw [R_80.muU_apply]
    exact hS _ fun j hj => by
      have : j ≠ i := fun h => hiS (h ▸ hj)
      simp [this]
  rw [h1, zero_smul]

end

section

namespace R_80

variable {prm : R_80.Param.{u}}

/-- The scalar operator `c • id`, as an element of `R_80`. -/
noncomputable def scal (prm : R_80.Param.{u}) (c : F_80 prm) : R_80 prm :=
  ⟨c • LinearMap.id, by
    refine ⟨fun i => ⟨{i}, fun u hu => ?_⟩, ∅, ∅, fun u _ => ?_, fun u i _ => ?_⟩
    · simp [hu i (Finset.mem_singleton_self i)]
    · simp
    · simp⟩

theorem scal_apply (c : F_80 prm) (w : Z_80 prm) : (scal prm c).val w = c • w := rfl

theorem scal_central (c : F_80 prm) : scal prm c ∈ Set.center (R_80 prm) := by
  rw [Semigroup.mem_center_iff]
  intro r
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  change r.val (c • w) = c • r.val w
  rw [map_smul]

/-- `E₀₀ a E₀₀ = (a (e₀,0))₀ · E₀₀`. -/
theorem mu00_mul_mul_mu00 (a : R_80 prm) :
    mu prm 0 0 * a * mu prm 0 0 = scal prm ((a.val (z₀ prm)).1 0) * mu prm 0 0 := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  change (mu prm 0 0).val (a.val ((mu prm 0 0).val w)) =
    ((a.val (z₀ prm)).1 0) • (mu prm 0 0).val w
  simp only [mu00_apply, map_smul]
  simp only [smul_smul]
  rw [mul_comm]

theorem scal_mul_scal (c d : F_80 prm) : scal prm c * scal prm d = scal prm (c * d) :=
  Subtype.ext (LinearMap.ext fun w => by
    change c • d • w = (c * d) • w
    rw [smul_smul])

theorem scal_one : scal prm (1 : F_80 prm) = 1 :=
  Subtype.ext (LinearMap.ext fun w => by
    change (1 : F_80 prm) • w = w
    rw [one_smul])

theorem coeff_scal (c : F_80 prm) : ((scal prm c).val (z₀ prm)).1 0 = c := by
  change (c • z₀ prm).1 0 = c
  simp [z₀]

theorem mu00_idem : IsIdempotentElem (mu prm 0 0) := by
  change mu prm 0 0 * mu prm 0 0 = mu prm 0 0
  rw [mu_mul, ite_eq_left rfl]

theorem mu00_scal_comm (c : F_80 prm) : mu prm 0 0 * scal prm c = scal prm c * mu prm 0 0 :=
  (Semigroup.mem_center_iff.mp (scal_central c) (mu prm 0 0))

theorem corner_scal_mul (c d : F_80 prm) :
    scal prm c * mu prm 0 0 * (scal prm d * mu prm 0 0) = scal prm (c * d) * mu prm 0 0 :=
  calc scal prm c * mu prm 0 0 * (scal prm d * mu prm 0 0)
      = scal prm c * (mu prm 0 0 * scal prm d) * mu prm 0 0 := by simp only [mul_assoc]
    _ = scal prm c * (scal prm d * mu prm 0 0) * mu prm 0 0 := by rw [mu00_scal_comm]
    _ = scal prm c * scal prm d * (mu prm 0 0 * mu prm 0 0) := by simp only [mul_assoc]
    _ = scal prm (c * d) * mu prm 0 0 := by rw [scal_mul_scal, mu00_idem.eq]

end R_80

/-- **`RING_000080` is compressible** (`PROP_000144`): `B` is prime, and the corner of
`ε = E₀₀` is `F · ε` with `F` embedded as central scalar operators. -/
@[dart_ring_property]
theorem P_144_R_80 (prm : R_80.Param.{u}) : P_144 (R_80 prm) := by
  refine p144_of_prime_of_corner_field (ε := R_80.mu prm 0 0)
    (fun a b h => P_9_R_80 prm a b h) R_80.mu00_idem (R_80.mu_ne_zero 0 0) ?_ ?_ ?_
  · intro a b
    rw [R_80.mu00_mul_mul_mu00, R_80.mu00_mul_mul_mu00, R_80.corner_scal_mul, R_80.corner_scal_mul,
      mul_comm]
  · intro a ha
    set c := (a.val (R_80.z₀ prm)).1 0 with hc
    have hc0 : c ≠ 0 := by
      intro h0
      apply ha
      rw [R_80.mu00_mul_mul_mu00, ← hc, h0]
      have : R_80.scal prm (0 : F_80 prm) = 0 :=
        Subtype.ext (LinearMap.ext fun w => by
          change (0 : F_80 prm) • w = 0
          rw [zero_smul])
      rw [this, zero_mul]
    refine ⟨R_80.scal prm c⁻¹, ?_⟩
    rw [R_80.mu00_mul_mul_mu00, R_80.mu00_mul_mul_mu00, ← hc, R_80.coeff_scal,
      R_80.corner_scal_mul, inv_mul_cancel₀ hc0, R_80.scal_one, one_mul]
  · exact fun a => ⟨R_80.scal prm _, R_80.scal_central _, (R_80.mu00_mul_mul_mu00 a).symm⟩

end

section

/-- **`RING_000080` is not a left max ring** (`PROP_000148`), for every field `F`.  Its corner
`(1 − eX) B (1 − eX) ≅ End_F(Y)` (`R_80.cornerYEquiv`) would be left max (`MP_7_P_148`), hence so
would its quotient `End_F(Y) ⧸ finite rank`, which is not (`EndModFin.not_P_148_left`). -/
@[dart_ring_property]
theorem not_P_148_left_R_80 (prm : R_80.Param.{u}) : ¬ P_148.left (R_80 prm) := by
  intro h
  have hc : P_148.left ((R_80.eX_idem prm).one_sub).Corner := MP_7_P_148 _ h
  have hE : P_148.left (Module.End (F_80 prm) (Y_80 prm)) :=
    P_148.well_defined (R_80.cornerYEquiv prm).symm hc
  exact EndModFin.not_P_148_left (MarkovMaxPI.P_148_left_of_surjective (EndModFin.mk (F_80 prm))
    EndModFin.mk_surjective hE)

/-- **`RING_000080` is not a right max ring**: transport of the left side along the
involution (`T_496`, `T_100094`). -/
@[dart_ring_property]
theorem not_P_148_right_R_80 (prm : R_80.Param.{u}) : ¬ P_148.right (R_80 prm) := fun h =>
  not_P_148_left_R_80 prm ((T_100094 P_148 (T_496 (P_163_R_80 prm))).mpr h)

end

section

/-- **`RING_000080` is not left semi-Artinian** (`PROP_000177`).  Its corner
`(1 − eX) B (1 − eX) ≅ End_F(Y)` (`R_80.cornerYEquiv`) would be left semi-Artinian (`MP_7_P_177`),
hence so would its quotient `End_F(Y) ⧸ finite rank`, which is not
(`EndModFin.not_P_177_left`). -/
@[dart_ring_property]
theorem not_P_177_left_R_80 (prm : R_80.Param.{u}) : ¬ P_177.left (R_80 prm) := by
  intro h
  have hc : P_177.left ((R_80.eX_idem prm).one_sub).Corner := MP_7_P_177 _ h
  have hE : P_177.left (Module.End (F_80 prm) (Y_80 prm)) :=
    P_177.well_defined (R_80.cornerYEquiv prm).symm hc
  exact EndModFin.not_P_177_left (MaxRingSA.P_177_left_of_surjective (EndModFin.mk (F_80 prm))
    EndModFin.mk_surjective hE)

/-- **`RING_000080` is not right semi-Artinian**: transport of the left side along the
involution (`T_496`, `T_100094`). -/
@[dart_ring_property]
theorem not_P_177_right_R_80 (prm : R_80.Param.{u}) : ¬ P_177.right (R_80 prm) := fun h =>
  not_P_177_left_R_80 prm ((T_100094 P_177 (T_496 (P_163_R_80 prm))).mpr h)

end

end DartLean
