module

public import DartLean.Slop.Rings.R_67.Layers
public import DartLean.Slop.Injectivity.MatrixUnitsNotSimpleInjective
public import DartLean.Slop.Rings.R_70.Properties
public import DartLean.Slop.Matrix.CompressiblePrimeMinimal
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_67.Dimension
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.Rings.R_67.CornerSpanAntiAut
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.EventuallyToeplitz.SterSShift
public import DartLean.Slop.Rings.R_67.P_52

@[expose] public section

/-! # `R_67`: ring-property facts

Proofs of `P_m` facts about `R_67` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

/- `Subring.toCommRing` makes every instance search on `↥(R_67.sub prm)` / `↥(SterS.sub F F)`
re-try (and fail) `CommRing (SterS.E _)` many times during unification; none of these rings is
commutative. -/
attribute [-instance] Subring.toCommRing

section

/-! ### `RING_000067` is not Dedekind finite (`PROP_000041`, left)

DaRT records `PROP_000041` for `RING_000067` as `has_on_left = false` (`origin: input`) with the
reason

> One can find elements `x, y` in the base ring such that `xy = 1` and `yx ≠ 1` and replace the
> `1,1` position of the identity matrix with each to show it is not Dedekind finite

(the right-hand cell is `origin: derived`, from `PROP_000041` being left–right symmetric, so it
is not proved here).

The construction is carried out literally.  The base ring is `R₇₀ = S(F, F)` and the two
elements are the shifts: `τ σ = 1` while `σ τ : e₀ ↦ e₁` (`SterS.vShift_mul_uShift`,
`SterS.uShift_mul_vShift_ne_one` in `DartLean/Slop/EventuallyToeplitz/SterSShift.lean`).  Writing `E₀₀` for the
matrix unit `SterS.mu00` of `M_ω(R₇₀)`, put

  `P = 1 + (τ − 1)·E₀₀`,  `Q = 1 + (σ − 1)·E₀₀`.

Both lie in `R = T + F` (each is `κ(1)` plus a matrix with a single nonzero entry), and since
`E₀₀² = E₀₀`,

  `P Q = 1 + (τσ − 1)·E₀₀ = 1`,  `Q P = 1 + (στ − 1)·E₀₀ ≠ 1`.
-/

open SterS

namespace R_67

variable {prm : R_67.Param}

/-- `1 + c·E₀₀` lies in DaRT's `R = T + F`: it is `κ(1)` plus a matrix with one nonzero entry. -/
theorem one_add_mu00_mem (c : R_70F prm) : (1 : SterS.E (R_70F prm)) + mu00 c ∈ sub prm :=
  ⟨1, mu00 c, finEntries_mu00 c, by rw [map_one]⟩

/-- `1 + c·E₀₀`, as an element of `RING_000067`. -/
noncomputable def corner (prm : R_67.Param) (c : R_70F prm) : R_67 prm :=
  ⟨1 + mu00 c, one_add_mu00_mem c⟩

/-- `(1 + c E₀₀)(1 + c' E₀₀) = 1 + (c + c' + c c') E₀₀`, since `E₀₀² = E₀₀`. -/
theorem corner_mul (c c' : R_70F prm) :
    corner prm c * corner prm c' = corner prm (c + c' + c * c') := by
  refine Subtype.ext ?_
  change (1 + mu00 c) * (1 + mu00 c') = 1 + mu00 (c + c' + c * c')
  rw [mu00_add, mu00_add, ← mu00_mul]
  noncomm_ring

theorem corner_eq_one_iff (c : R_70F prm) : corner prm c = 1 ↔ c = 0 := by
  constructor
  · intro h
    have h' : (1 : SterS.E (R_70F prm)) + mu00 c = 1 := congrArg Subtype.val h
    have h2 := congrArg (fun f => entry f 0 0) h'
    simp only [entry_add, entry_one, entry_mu00_zero_zero] at h2
    simpa using h2
  · rintro rfl
    refine Subtype.ext ?_
    change (1 : SterS.E (R_70F prm)) + mu00 (0 : R_70F prm) = 1
    rw [(mu00_eq_zero_iff (0 : R_70F prm)).2 rfl, add_zero]

/-- Šter's `σ = shiftUp`, as an element of the base ring `R₇₀ = S(F, F)` of `RING_000067`. -/
noncomputable def sigma (prm : R_67.Param) : R_70F prm := uShift (F_67 prm)

/-- Šter's `τ = shiftDown`, as an element of the base ring `R₇₀ = S(F, F)` of `RING_000067`. -/
noncomputable def tau (prm : R_67.Param) : R_70F prm := vShift (F_67 prm)

theorem tau_mul_sigma (prm : R_67.Param) : tau prm * sigma prm = 1 :=
  vShift_mul_uShift (F_67 prm)

theorem sigma_mul_tau_ne_one (prm : R_67.Param) : sigma prm * tau prm ≠ 1 :=
  uShift_mul_vShift_ne_one (F_67 prm)

end R_67

/-- **`RING_000067` is not Dedekind finite** -/
@[dart_ring_property]
theorem not_P_41_R_67 (prm : R_67.Param) : ¬ P_41 (R_67 prm) := by
  intro h
  have hd : IsDedekindFiniteMonoid (R_67 prm) := h
  -- the two shifts of the base ring `R₇₀ = S(F, F)`
  set σ : R_70F prm := R_67.sigma prm with hσ
  set τ : R_70F prm := R_67.tau prm with hτ
  have hτσ : τ * σ = 1 := R_67.tau_mul_sigma prm
  have hστ : σ * τ ≠ 1 := R_67.sigma_mul_tau_ne_one prm
  -- `P Q = 1`
  have hPQ : R_67.corner prm (τ - 1) * R_67.corner prm (σ - 1) = 1 := by
    rw [R_67.corner_mul, R_67.corner_eq_one_iff]
    have heq : τ - 1 + (σ - 1) + (τ - 1) * (σ - 1) = τ * σ - 1 := by noncomm_ring
    rw [heq, hτσ, sub_self]
  -- Dedekind finiteness would give `Q P = 1`
  have hQP := mul_eq_one_comm.mp hPQ
  rw [R_67.corner_mul, R_67.corner_eq_one_iff] at hQP
  have heq : σ - 1 + (τ - 1) + (σ - 1) * (τ - 1) = σ * τ - 1 := by noncomm_ring
  rw [heq, sub_eq_zero] at hQP
  exact hστ hQP

end

section

/-! ### `RING_000067` is neither left nor right simple-injective (`PROP_000107`)

With `e₀₀ ∈ B = R_70F` the rank-one idempotent `E₀₀` and `εᵢⱼ = e₀₀ E_{ij} ∈ R`, the `εᵢⱼ` are
matrix units, `R ε₀₀` and `ε₀₀ R` are minimal (`e₀₀` is a rank-one generator of `B`), and for
every `a = κ(λ) + N ∈ R` only finitely many entries of column `0` and of row `0` of `a` are
nonzero.  `MUNotSI.not_P_107_left`/`_right` (Šter's `ε_i` argument). -/

universe u

namespace R_67.L

open SterS R_67

variable {prm : R_67.Param.{u}}

/-- The rank-one idempotent `E₀₀` of `B = R_70F`. -/
noncomputable def e00B (prm : R_67.Param.{u}) : R_70F prm :=
  sterEquiv (F_67 prm) (rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0))

theorem e00B_isGen : IsGen (e00B prm) := (isGen_rk _ _).map _

theorem e00B_mul_self : e00B prm * e00B prm = e00B prm := by
  rw [e00B, ← map_mul]
  congr 1
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  change ((rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) : ↥(R_70sub (F_67 prm))) : E_70 (F_67 prm))
    (((rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) : ↥(R_70sub (F_67 prm))) : E_70 (F_67 prm)) v) = _
  simp [e_70, FunLike.evalLinearMap_apply]

theorem e00B_ne_zero : e00B prm ≠ 0 := by
  intro h
  have h1 : rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) = (0 : ↥(R_70sub (F_67 prm))) :=
    (sterEquiv (F_67 prm)).injective (by rw [map_zero]; exact h)
  have h2 := congrArg (fun x : ↥(R_70sub (F_67 prm)) => (x : E_70 (F_67 prm)) (e_70 0) 0) h1
  simp [e_70, FunLike.evalLinearMap_apply] at h2

/-- `εᵢⱼ = e₀₀ E_{ij}`. -/
noncomputable def eps (prm : R_67.Param.{u}) (i j : ℕ) : R_67 prm := mk (e00B prm) i j

theorem eps_mul (i j k l : ℕ) :
    eps prm i j * eps prm k l = if j = k then eps prm i l else 0 := by
  refine Subtype.ext ?_
  change muAt (e00B prm) i j * muAt (e00B prm) k l = _
  rw [muAt_mul, e00B_mul_self]
  split_ifs <;> rfl

theorem eps_ne_zero : eps prm 0 0 ≠ 0 := by
  intro h
  have := congrArg (fun x : R_67 prm => entry x.val 0 0) h
  simp only [eps, val_mk, entry_muAt, ite_true] at this
  exact e00B_ne_zero this

/-- Column `0` and row `0` of any element of `R` are finite. -/
theorem exists_entry_eq_zero (a : R_67 prm) :
    ∃ n, ∀ i, n ≤ i → entry a.val i 0 = 0 ∧ entry a.val 0 i = 0 := by
  obtain ⟨lam, N, ⟨S, h1, h2⟩, hx⟩ := a.property
  refine ⟨S.sup id + 1, fun i hi => ?_⟩
  have hiS : i ∉ S := fun hmem => by
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  have hi0 : i ≠ 0 := by omega
  rw [hx, R_67.kappa_eq, entry_add, entry_add, entry_diag, entry_diag,
    ite_eq_right (Ne.symm hi0), ite_eq_right hi0, zero_add, zero_add]
  exact ⟨h2 0 i hiS, by rw [entry_def, h1 i hiS]; rfl⟩

theorem isAtom_eps_left : IsAtom (Ideal.span ({eps prm 0 0} : Set (R_67 prm))) := by
  refine isAtom_span_singleton eps_ne_zero fun y hy hy0 => ?_
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨b, hb⟩ := hmin_left 0 (by norm_num) (eps prm 0 0) ⟨e00B prm, 0, 0, e00B_isGen, e00B_ne_zero, rfl⟩ a hy0
  have hb' : b * a * eps prm 0 0 - eps prm 0 0 = 0 := hb
  refine Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩
  rw [← mul_assoc]
  exact sub_eq_zero.mp hb'

theorem isAtom_eps_right :
    IsAtom (Ideal.span ({MulOpposite.op (eps prm 0 0)} : Set (R_67 prm)ᵐᵒᵖ)) := by
  refine isAtom_span_singleton (by simpa using eps_ne_zero) fun y hy hy0 => ?_
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨b, hb⟩ := hmin_right 0 (by norm_num) (MulOpposite.op (eps prm 0 0))
    ⟨e00B prm, 0, 0, e00B_isGen, e00B_ne_zero, rfl⟩ a (fun h => hy0 (MulOpposite.unop_injective h))
  have hb' : b * a * MulOpposite.op (eps prm 0 0) - MulOpposite.op (eps prm 0 0) = 0 :=
    MulOpposite.unop_injective hb
  refine Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩
  rw [← mul_assoc]
  exact sub_eq_zero.mp hb'

end R_67.L

open R_67.L in
/-- **`RING_000067` is not left simple-injective** (`PROP_000107`). -/
@[dart_ring_property]
theorem not_P_107_left_R_67 (prm : R_67.Param.{u}) : ¬ P_107.left (R_67 prm) :=
  MUNotSI.not_P_107_left (u := eps prm) eps_mul eps_ne_zero isAtom_eps_left fun a => by
    obtain ⟨n, hn⟩ := exists_entry_eq_zero a
    refine ⟨n, fun i hi => ?_⟩
    rw [eps, eps, mk_mul_mul_mk, (hn i hi).1, mul_zero, zero_mul, mk_zero]

open R_67.L in
/-- **`RING_000067` is not right simple-injective** (`PROP_000107`). -/
@[dart_ring_property]
theorem not_P_107_right_R_67 (prm : R_67.Param.{u}) : ¬ P_107.right (R_67 prm) :=
  MUNotSI.not_P_107_right (u := eps prm) eps_mul eps_ne_zero isAtom_eps_right fun a => by
    obtain ⟨n, hn⟩ := exists_entry_eq_zero a
    refine ⟨n, fun i hi => ?_⟩
    rw [eps, eps, mk_mul_mul_mk, (hn i hi).2, mul_zero, zero_mul, mk_zero]

end

section

/-! ### `RING_000067` is compressible (`PROP_000144`)

The rank-one argument in the ring-theoretic form `p144_of_prime_of_corner_field`: `R_67` is prime
(`R_67.L.hprime`), and for the minimal idempotent `ε = e₀₀ E₀₀` the corner `ε R ε = F ε` is the
field `κ(F) ε`, with `κ(F)` central.  (`e₀₀ b e₀₀ = b₀₀ e₀₀` in `B = R_70F`.) -/

universe u

namespace R_67.L

open SterS R_67

variable {prm : R_67.Param.{u}}

theorem kap_central (t : F_67 prm) : kap (prm := prm) t ∈ Set.center (R_67 prm) := by
  rw [Semigroup.mem_center_iff]
  intro g
  refine Subtype.ext ?_
  change g.val * R_67.kappa prm t = R_67.kappa prm t * g.val
  rw [R_67.kappa_eq]
  exact (diag_mul_comm (DartLean.R_67.P52.cF_central t) g.val).symm

theorem kap_mul_kap (s t : F_67 prm) : kap (prm := prm) s * kap t = kap (s * t) :=
  Subtype.ext (map_mul (R_67.kappa prm) s t).symm

theorem kap_zero : kap (prm := prm) 0 = 0 := Subtype.ext (map_zero (R_67.kappa prm))

theorem kap_one : kap (prm := prm) 1 = 1 := Subtype.ext (map_one (R_67.kappa prm))

theorem kap_mul_mk (t : F_67 prm) (b : R_70F prm) (i j : ℕ) :
    kap t * mk b i j = mk (R_67.cF prm t * b) i j := by
  refine Subtype.ext ?_
  change R_67.kappa prm t * muAt b i j = muAt (R_67.cF prm t * b) i j
  rw [R_67.kappa_eq, muAt, muAt, ← mul_assoc, ← diagHom_apply, ← diagHom_apply, ← diagHom_apply,
    ← map_mul]

/-- `e₀₀ b e₀₀ = b₀₀ · e₀₀` in `B`. -/
theorem e00B_corner (b : R_70F prm) : ∃ t : F_67 prm, e00B prm * b * e00B prm =
    R_67.cF prm t * e00B prm := by
  set b' := (sterEquiv (F_67 prm)).symm b
  refine ⟨(b' : E_70 (F_67 prm)) (e_70 0) 0, ?_⟩
  have hcF : R_67.cF prm ((b' : E_70 (F_67 prm)) (e_70 0) 0) = sterEquiv (F_67 prm)
      ⟨algebraMap (F_67 prm) (E_70 (F_67 prm)) ((b' : E_70 (F_67 prm)) (e_70 0) 0),
        R70.toeplitz_70_algebraMap _⟩ := by
    refine Subtype.ext (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
    change (diag _ v) i = (algebraMap (F_67 prm) (E_70 (F_67 prm)) _ v) i
    rw [diag_apply, Module.algebraMap_end_apply, smul_apply, smul_eq_mul]
  rw [hcF, e00B, ← RingEquiv.apply_symm_apply (sterEquiv (F_67 prm)) b, ← map_mul, ← map_mul,
    ← map_mul]
  congr 1
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  change ((rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) : ↥(R_70sub (F_67 prm))) : E_70 (F_67 prm))
    ((b' : E_70 (F_67 prm)) (((rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) : ↥(R_70sub (F_67 prm))) :
      E_70 (F_67 prm)) v)) = algebraMap (F_67 prm) (E_70 (F_67 prm)) _
      (((rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) : ↥(R_70sub (F_67 prm))) : E_70 (F_67 prm)) v)
  simp only [rk_apply, map_smul, Module.algebraMap_end_apply, FunLike.evalLinearMap_apply, smul_smul]

theorem eps_corner (a : R_67 prm) : ∃ t : F_67 prm, eps prm 0 0 * a * eps prm 0 0 =
    kap t * eps prm 0 0 := by
  obtain ⟨t, ht⟩ := e00B_corner (entry a.val 0 0)
  exact ⟨t, by rw [eps, mk_mul_mul_mk, ht, kap_mul_mk]⟩

end R_67.L

open R_67.L in
/-- **`RING_000067` is compressible** (`PROP_000144`). -/
@[dart_ring_property]
theorem P_144_R_67 (prm : R_67.Param.{u}) : P_144 (R_67 prm) := by
  have hεε : eps prm 0 0 * eps prm 0 0 = eps prm 0 0 := by rw [eps_mul, ite_eq_left rfl]
  have hcomm' : ∀ s t : F_67 prm, kap s * eps prm 0 0 * (kap t * eps prm 0 0) =
      kap (s * t) * eps prm 0 0 := by
    intro s t
    rw [mul_assoc, ← mul_assoc (eps prm 0 0), Semigroup.mem_center_iff.mp (kap_central t)
      (eps prm 0 0), mul_assoc (kap t), hεε, ← mul_assoc, kap_mul_kap]
  refine p144_of_prime_of_corner_field (fun a b h => hprime 0 (by norm_num) a b h)
    (ε := eps prm 0 0) hεε eps_ne_zero ?_ ?_ ?_
  · intro a b
    obtain ⟨s, hs⟩ := eps_corner a
    obtain ⟨t, ht⟩ := eps_corner b
    rw [hs, ht, hcomm', hcomm', mul_comm]
  · intro a ha
    obtain ⟨s, hs⟩ := eps_corner a
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [kap_zero, zero_mul] at hs
      exact ha hs
    refine ⟨kap s⁻¹, ?_⟩
    obtain ⟨t, ht⟩ := eps_corner (kap (prm := prm) s⁻¹)
    have ht' : t = s⁻¹ := by
      have h1 : eps prm 0 0 * kap s⁻¹ * eps prm 0 0 = kap s⁻¹ * eps prm 0 0 := by
        rw [Semigroup.mem_center_iff.mp (kap_central s⁻¹) (eps prm 0 0), mul_assoc, hεε]
      rw [h1] at ht
      have := congrArg (fun x : R_67 prm => SterS.entry x.val 0 0) ht
      simp only [eps, kap_mul_mk, val_mk, SterS.entry_muAt, ite_true] at this
      have h2 : R_67.cF prm s⁻¹ * e00B prm * e00B prm = R_67.cF prm t * e00B prm * e00B prm := by
        rw [this]
      rw [mul_assoc, mul_assoc, e00B_mul_self] at h2
      by_contra hne
      have h3 : R_67.cF prm (s⁻¹ - t) * e00B prm = 0 := by
        rw [map_sub, sub_mul, h2, sub_self]
      have h4 : R_67.cF prm (s⁻¹ - t)⁻¹ * (R_67.cF prm (s⁻¹ - t) * e00B prm) = e00B prm := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), map_one,
          one_mul]
      rw [h3, mul_zero] at h4
      exact e00B_ne_zero h4.symm
    rw [ht, hs, ht', hcomm', inv_mul_cancel₀ hs0, kap_one, one_mul]
  · intro a
    obtain ⟨s, hs⟩ := eps_corner a
    exact ⟨kap s, kap_central s, hs.symm⟩

end

section

/-! ### `RING_000067` is a left and right max ring (`PROP_000148`)

The `CornerChain` criterion applies along the chain `0 < M_fin(I_B) < T < R` (`Layers.lean`):
each layer is spanned by elements generating minimal one-sided ideals modulo the previous layer
(rank-one entries of `B = R_70F`; the diagonal units `E_{ii}`, whose corner modulo `M_fin(I_B)` is
the field `B / I_B = F((X))`; `1`, as `R / T = F`).  So every nonzero module has a maximal submodule
(`SocleDiv.p148_left_of_layers`), on both sides. -/

@[dart_ring_property]
theorem P_148_left_R_67 (prm : R_67.Param.{u}) : P_148.left (R_67 prm) :=
  SocleDiv.p148_left_of_layers (n := 3) (P := R_67.L.Lay prm) (G := R_67.L.Gen prm) (fun _ h => h)
    trivial R_67.L.hspan_left R_67.L.hmin_left

@[dart_ring_property]
theorem P_148_right_R_67 (prm : R_67.Param.{u}) : P_148.right (R_67 prm) :=
  SocleDiv.p148_left_of_layers (n := 3) (P := R_67.L.LayOp prm) (G := R_67.L.GenOp prm)
    (fun _ h => MulOpposite.unop_injective h) trivial R_67.L.hspan_right R_67.L.hmin_right

end

section

/-! ### `RING_000067` is not countable (`PROP_000149`)

DaRT records `PROP_000149` for `RING_000067` as `has = false`.  The ring is
`R = T + F ⊆ M_ω(R₇₀)`, and `Dimension.lean` already computes its cardinality exactly:
`#(R_67 prm) = #F ^ ℵ₀` (`R_67_card_eq`).  Since `F` is a field it has at least two elements, so
`#(R_67 prm) ≥ 2 ^ ℵ₀ > ℵ₀` by Cantor — the ring is uncountable for *every* parameter, not just
for the `𝔽₂` witness.
-/

/-- **`PROP_000149` ("countable") fails for `RING_000067`.** -/
@[dart_ring_property]
theorem not_P_149_R_67 (prm : R_67.Param.{u}) : ¬ P_149 (R_67 prm) := by
  intro h
  have hle : Cardinal.mk (R_67 prm) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_67_card_eq prm] at hle
  have h2 : (2 : Cardinal) ≤ Cardinal.mk (F_67 prm) :=
    Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hpow : (2 : Cardinal) ^ Cardinal.aleph0 ≤ Cardinal.mk (F_67 prm) ^ Cardinal.aleph0 :=
    Cardinal.power_le_power_right h2
  exact absurd (hpow.trans hle) (not_le_of_gt (Cardinal.cantor Cardinal.aleph0))

end

section

/-! ### `RING_000067` is not anti-automorphic (`PROP_000162`)

Šter-sweep lemma S6, via `R_67.isEmpty_antiAut`: `R = R_67` is prime, `ε = e₀₀ E₀₀` is an
idempotent with `ε R ε = κ(F) ε` a field, and

* `R ε` is countably spanned over the central `κ(F)`: `x ε` lives in column `0`, has finitely many
  nonzero entries `c e₀₀ ∈ B e₀₀`, and `c e₀₀ = ∑ₖ c_{k0} E_{k0}` in `B`
  (spanning set `{E_{k0} E_{a0}}`, `R_67.L.mul_eps_mem`);
* `ε R` is not countably spanned over `ε R ε`: the `F`-linear map `Θ` reading row `0` of the
  `(0,0)` entry maps `ε R` onto `F^ℕ`, which has uncountable `F`-dimension (Erdős–Kaplansky). -/

universe u

namespace R_67.L

open SterS R_67 R_67

variable {prm : R_67.Param.{u}}

/-- The rank-one matrix unit `E_{k0}` of `B = R_70F`. -/
noncomputable def Ek (prm : R_67.Param.{u}) (k : ℕ) : R_70F prm :=
  sterEquiv (F_67 prm) (rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 k))

theorem cF_eq (t : F_67 prm) : R_67.cF prm t = sterEquiv (F_67 prm)
    ⟨algebraMap (F_67 prm) (E_70 (F_67 prm)) t, R70.toeplitz_70_algebraMap _⟩ := by
  refine Subtype.ext (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
  change (diag _ v) i = (algebraMap (F_67 prm) (E_70 (F_67 prm)) _ v) i
  rw [diag_apply, Module.algebraMap_end_apply, smul_apply, smul_eq_mul]

/-- `c e₀₀ = ∑ₖ c_{k0} E_{k0}` in `B`. -/
theorem mul_e00B (c : R_70F prm) :
    c * e00B prm = ∑ k ∈ (((sterEquiv (F_67 prm)).symm c : E_70 (F_67 prm)) (e_70 0)).support,
      R_67.cF prm ((((sterEquiv (F_67 prm)).symm c : E_70 (F_67 prm)) (e_70 0)) k) * Ek prm k := by
  apply (sterEquiv (F_67 prm)).symm.injective
  rw [RingEquiv.map_mul, RingEquiv.map_sum (sterEquiv (F_67 prm)).symm]
  simp_rw [map_mul, cF_eq, Ek, e00B, RingEquiv.symm_apply_apply]
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  rw [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, mul_apply_eq_comp, rk_apply,
    LinearMap.sum_apply, map_smul]
  simp only [Subring.coe_mul, mul_apply_eq_comp, rk_apply, Module.algebraMap_end_apply]
  set w := ((sterEquiv (F_67 prm)).symm c : E_70 (F_67 prm)) (e_70 0)
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, e_70, Finsupp.smul_single_one]

theorem mul_eps_eq (x : R_67 prm) : ∃ n, x * eps prm 0 0 =
    ∑ a ∈ Finset.range n, mk (entry x.val a 0 * e00B prm) a 0 := by
  obtain ⟨n, hn⟩ := exists_entry_eq_zero x
  refine ⟨n, Subtype.ext (ext_entry fun p q => ?_)⟩
  change entry (x.val * muAt (e00B prm) 0 0) p q = _
  rw [val_sum, entry_sum, entry_mul_muAt]
  simp only [val_mk, entry_muAt]
  by_cases hq : q = 0
  · subst hq
    by_cases hp : p < n
    · simp [hp]
    · simp [hp, (hn p (by omega)).1]
  · simp [hq]

/-- `R ε` is countably spanned over the central `κ(F)`. -/
theorem mul_eps_mem (x : R_67 prm) : x * eps prm 0 0 ∈ AddSubmonoid.closure
    {y | ∃ s ∈ Set.range (fun p : ℕ × ℕ => mk (Ek prm p.2) p.1 0),
      ∃ z ∈ Set.range (kap (prm := prm)), y = s * z} := by
  obtain ⟨n, hn⟩ := mul_eps_eq x
  rw [hn]
  refine AddSubmonoid.sum_mem _ fun a _ => ?_
  rw [mul_e00B, mk_sum]
  refine AddSubmonoid.sum_mem _ fun k _ => ?_
  rw [← kap_mul_mk]
  refine AddSubmonoid.subset_closure ⟨_, ⟨(a, k), rfl⟩,
    kap ((((sterEquiv (F_67 prm)).symm (entry x.val a 0) : E_70 (F_67 prm)) (e_70 0)) k), ⟨_, rfl⟩, ?_⟩
  exact (Semigroup.mem_center_iff.mp (kap_central _) _).symm

/-- Row `0` of the `(0, 0)` entry. -/
noncomputable def Θ (prm : R_67.Param.{u}) : R_67 prm →+ (ℕ → F_67 prm) where
  toFun x j := entry (entry x.val 0 0).val 0 j
  map_zero' := rfl
  map_add' x y := by
    funext j
    change entry (entry (x.val + y.val) 0 0).val 0 j = _
    rw [entry_add]
    exact entry_add _ _ 0 j

theorem Θ_kap (t : F_67 prm) (y : R_67 prm) : Θ prm (kap t * y) = t • Θ prm y := rfl

/-- The row vector `v` placed in row `0` of `B`. -/
noncomputable def rowB (v : ℕ → F_67 prm) : R_70F prm :=
  sterEquiv (F_67 prm) (rk (Finsupp.linearCombination (F_67 prm) v) (e_70 0))

theorem Θ_row (v : ℕ → F_67 prm) : Θ prm (eps prm 0 0 * mk (rowB v) 0 0) = v := by
  funext j
  rw [eps, mk_mul_mk]
  change entry (entry (muAt (e00B prm * rowB v) 0 0) 0 0).val 0 j = v j
  rw [entry_muAt, ite_eq_left rfl, ite_eq_left rfl]
  change (((rk (FunLike.evalLinearMap (F_67 prm) (V_70 (F_67 prm)) 0) (e_70 0) : ↥(R_70sub (F_67 prm))) : E_70 (F_67 prm))
    (((rk (Finsupp.linearCombination (F_67 prm) v) (e_70 0) : ↥(R_70sub (F_67 prm))) :
      E_70 (F_67 prm)) (e_70 j))) 0 = v j
  simp [e_70, FunLike.evalLinearMap_apply]

theorem not_leftCS : ¬ LeftCS (eps prm 0 0) := by
  rintro ⟨S, hS, hspan⟩
  set V := Submodule.span (F_67 prm) ((fun s => Θ prm (eps prm 0 0 * s)) '' S) with hV
  have hmem : ∀ x, Θ prm (eps prm 0 0 * x) ∈ V := by
    intro x
    refine AddSubmonoid.closure_induction (motive := fun y _ => Θ prm y ∈ V) ?_ ?_ ?_ (hspan x)
    · rintro _ ⟨a, s, hs, rfl⟩
      obtain ⟨t, ht⟩ := eps_corner a
      rw [ht, mul_assoc, Θ_kap]
      exact V.smul_mem t (Submodule.subset_span ⟨s, hs, rfl⟩)
    · rw [map_zero]
      exact V.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact V.add_mem hx hy
  have htop : V = ⊤ := eq_top_iff.2 fun v _ => by
    have := hmem (mk (rowB v) 0 0)
    rwa [Θ_row] at this
  have h1 : Module.rank (F_67 prm) V ≤ Cardinal.aleph0 :=
    (rank_span_le _).trans (hS.image _).le_aleph0
  rw [htop, rank_top, rank_fun_infinite, Cardinal.mk_le_aleph0_iff] at h1
  have hinj : Function.Injective
      (fun (b : ℕ → Bool) (n : ℕ) => if b n then (1 : F_67 prm) else 0) := by
    intro a b hab
    funext n
    have := congrFun hab n
    cases ha : a n <;> cases hb : b n <;> simp_all
  have hc := Cardinal.mk_le_aleph0_iff.mpr hinj.countable
  rw [Cardinal.mk_arrow] at hc
  simp only [Cardinal.lift_eq_id, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat, id_eq,
    Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0] at hc
  exact absurd hc (not_le.mpr (Cardinal.cantor _))

end R_67.L

open R_67.L in
/-- **`RING_000067` is not anti-automorphic** (`PROP_000162`). -/
@[dart_ring_property]
theorem not_P_162_R_67 (prm : R_67.Param.{u}) : ¬ P_162 (R_67 prm) := by
  have hεε : eps prm 0 0 * eps prm 0 0 = eps prm 0 0 := by rw [eps_mul, ite_eq_left rfl]
  have hZ : ∀ z ∈ Set.range (kap (prm := prm)), ∀ w : R_67 prm, z * w = w * z := by
    rintro _ ⟨t, rfl⟩ w
    exact (Semigroup.mem_center_iff.mp (kap_central t) w).symm
  refine not_nonempty_iff.mpr (R_67.isEmpty_antiAut
    (fun a b h => hprime 0 (by norm_num) a b h) hεε eps_ne_zero ?_ hZ
    (Set.countable_range _) mul_eps_mem not_leftCS)
  intro x hx
  obtain ⟨s, hs⟩ := eps_corner x
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [kap_zero, zero_mul] at hs
    exact hx hs
  refine ⟨kap s⁻¹, ?_⟩
  have h1 : eps prm 0 0 * kap s⁻¹ * eps prm 0 0 = kap s⁻¹ * eps prm 0 0 := by
    rw [Semigroup.mem_center_iff.mp (kap_central s⁻¹) (eps prm 0 0), mul_assoc, hεε]
  rw [h1, hs, mul_assoc, ← mul_assoc (eps prm 0 0),
    Semigroup.mem_center_iff.mp (kap_central s) (eps prm 0 0), mul_assoc (kap s), hεε,
    ← mul_assoc, kap_mul_kap, inv_mul_cancel₀ hs0, kap_one, one_mul]

end

end DartLean
