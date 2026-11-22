module

public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingProperties.P_86.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Left Goldie rings with `J · Soc(R_R) = 0`: the double-annihilator chain

Engine of `T_101061` and `T_101062`.  `l`, `r` are one-sided annihilators, `J = J(R)`,
`S_k = l(Jᵏ)` and `Z_k = l(S_k)`.

* `GoldieSocle.isArtinianRing_of_chain` — for a nilpotent two-sided ideal `I` with ACC on left
  annihilators, if `l(I)` lies in an Artinian left ideal `L` and (via `op`) in a Noetherian left
  ideal `T` of `Rᵐᵒᵖ`, then `R` is left Artinian.  For `x ∈ Z_k`, `s ∈ S_{k+1}` one has
  `x s ∈ l(I)`; DCC on right annihilators (`NY422.exists_finset_rightAnn`) picks a finite
  `F ⊆ Z_k` with `r(F) ⊆ r(Z_k)`, `s ↦ (f s)_{f ∈ F}` shows `S_{k+1}` is finitely generated modulo
  `S_{k+1} ∩ r(Z_k)`, say by `g₁, …, g_m`, and `x ↦ (x gᵢ)ᵢ` embeds `Z_k / Z_{k+1}` in `Lᵐ`.  The
  chain `R = Z_0 ⊇ Z_1 ⊇ ⋯ ⊇ Z_n = 0` then has Artinian factors.
* `GoldieSocle.jacobson_mul_eq_zero` — `J ⊆ Z_r` ∧ `R ⧸ J` semisimple ⟹ `J · l(J) = 0`: `l(J)` lies
  in `Soc(R_R)`, and `r(j)` (essential) contains every minimal right ideal.
* `GoldieSocle.fg_socle_of_isCSRing` — left CS with a complete set of local idempotents `fᵢ` ⟹
  `Soc(_R R)` finitely generated (`R fᵢ` uniform, `NY422.exists_mul_eq_of_mem_socle`).
* `GoldieSocle.isArtinianRing_of_p86` — `J` nilpotent, `R ⧸ J` semisimple, left Goldie,
  `J · l(J) = 0` and `Soc(R_R)` finitely generated ⟹ left Artinian.
-/

namespace GoldieSocle

variable {R : Type u} [Ring R]

/-- `l(I) = {x | x I = 0}` for a left ideal `I`, as a right ideal. -/
def lAnnR (I : Ideal R) : Submodule Rᵐᵒᵖ R where
  carrier := {x | ∀ y ∈ I, x * y = 0}
  add_mem' {a b} ha hb y hy := by rw [add_mul, ha y hy, hb y hy, add_zero]
  zero_mem' y _ := zero_mul y
  smul_mem' a x hx y hy := by
    rw [MulOpposite.smul_eq_mul_unop, mul_assoc]
    exact hx _ (I.mul_mem_left _ hy)

theorem mem_lAnnR {I : Ideal R} {x : R} : x ∈ lAnnR I ↔ ∀ y ∈ I, x * y = 0 := Iff.rfl

/-- **The double-annihilator chain.**  `I` nilpotent and two-sided, ACC on left annihilators,
`l(I)` inside an Artinian left ideal `L` and inside a Noetherian right ideal `T` (as a left ideal
of `Rᵐᵒᵖ`) ⟹ `R` is left Artinian. -/
theorem isArtinianRing_of_chain (I : Ideal R) [I.IsTwoSided] (hI : IsNilpotent I)
    (h89 : P_89.left R) (L : Ideal R) [IsArtinian R L]
    (hL : ∀ x : R, (∀ j ∈ I, x * j = 0) → x ∈ L)
    (T : Ideal Rᵐᵒᵖ) [IsNoetherian Rᵐᵒᵖ T]
    (hT : ∀ x : R, (∀ j ∈ I, x * j = 0) → op x ∈ T) : IsArtinianRing R := by
  classical
  set S : ℕ → Ideal R := fun k => leftAnnihilator ((I ^ k : Ideal R) : Set R) with hS
  set Z : ℕ → Ideal R := fun k => leftAnnihilator ((S k : Ideal R) : Set R) with hZ
  have hkey : ∀ k, ∀ x ∈ Z k, ∀ s ∈ S (k + 1), ∀ j ∈ I, x * s * j = 0 := by
    intro k x hx s hs j hj
    rw [mul_assoc]
    refine hx _ fun a ha => ?_
    rw [mul_assoc]
    exact hs _ (NY422.mul_mem_pow_succ hj ha)
  have hZanti : ∀ k, Z (k + 1) ≤ Z k := fun k x hx s hs =>
    hx s fun a ha => hs a (Ideal.pow_le_pow_right (Nat.le_succ k) ha)
  have step : ∀ k, IsArtinian R (Z (k + 1)) → IsArtinian R (Z k) := by
    intro k hk
    obtain ⟨F, hFX, hF⟩ := NY422.exists_finset_rightAnn h89 ((Z k : Ideal R) : Set R)
    let S' : Submodule Rᵐᵒᵖ R := lAnnR (I ^ (k + 1))
    let φ : S' →ₗ[Rᵐᵒᵖ] (F → T) :=
      { toFun := fun s f => ⟨op (f.val * s.val), hT _ (hkey k f.val (hFX f.property) s.val s.property)⟩
        map_add' := fun s t => by funext f; ext; simp [mul_add]
        map_smul' := fun a s => by
          funext f; ext; simp [MulOpposite.smul_eq_mul_unop, mul_assoc] }
    obtain ⟨T0, hT0⟩ := IsNoetherian.noetherian (LinearMap.range φ)
    have hpre : ∀ t : T0, ∃ s : S', φ s = t := fun t => by
      have : (t : F → T) ∈ LinearMap.range φ := hT0 ▸ Submodule.subset_span t.property
      exact this
    choose pre hpre using hpre
    let ψ : Z k →ₗ[R] (T0 → L) :=
      { toFun := fun x t => ⟨x.val * (pre t).val, hL _ (hkey k x.val x.property _ (pre t).property)⟩
        map_add' := fun x y => by funext t; ext; simp [add_mul]
        map_smul' := fun a x => by funext t; ext; simp [mul_assoc] }
    refine isArtinian_of_range_eq_ker (Submodule.inclusion (hZanti k)) ψ ?_
    ext x
    rw [Submodule.range_inclusion, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · intro hx
      funext t
      ext
      exact hx _ (pre t).property
    · intro hx s hs
      let μ : S' →ₗ[Rᵐᵒᵖ] R :=
        { toFun := fun s => x.val * s.val
          map_add' := fun s t => by simp [mul_add]
          map_smul' := fun a s => by simp [MulOpposite.smul_eq_mul_unop, mul_assoc] }
      have hspan : Submodule.span Rᵐᵒᵖ (Set.range pre) ≤ LinearMap.ker μ := by
        rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        exact congrArg Subtype.val (congrFun hx t)
      have hker : LinearMap.ker φ ≤ LinearMap.ker μ := fun s hs0 => by
        refine hF s.val (fun f hf => ?_) x.val x.property
        have := congrArg (fun g => ((g ⟨f, hf⟩ : T) : Rᵐᵒᵖ)) (LinearMap.mem_ker.mp hs0)
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          ZeroMemClass.coe_zero] at this
        exact op_injective (this.trans op_zero.symm)
      have hmem : φ ⟨s, hs⟩ ∈ Submodule.map φ (Submodule.span Rᵐᵒᵖ (Set.range pre)) := by
        have hle : LinearMap.range φ ≤ Submodule.map φ (Submodule.span Rᵐᵒᵖ (Set.range pre)) := by
          rw [← hT0, Submodule.span_le]
          intro t ht
          exact ⟨pre ⟨t, ht⟩, Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩, hpre ⟨t, ht⟩⟩
        exact hle (LinearMap.mem_range_self φ _)
      obtain ⟨u, hu, hφu⟩ := hmem
      have hsu : (⟨s, hs⟩ : S') = (⟨s, hs⟩ - u) + u := by abel
      have : (⟨s, hs⟩ : S') ∈ LinearMap.ker μ := by
        rw [hsu]
        exact add_mem (hker (by rw [LinearMap.mem_ker, map_sub, hφu, sub_self])) (hspan hu)
      exact this
  obtain ⟨n, hn⟩ := hI
  have hZn : Z n = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have h1 : (1 : R) ∈ S n := fun a ha => by
      rw [hn, Ideal.zero_eq_bot] at ha
      rw [(Submodule.mem_bot R).mp ha, mul_zero]
    have := hx 1 h1
    rw [mul_one] at this
    exact (Submodule.mem_bot R).mpr this
  have hZ0 : Z 0 = ⊤ := by
    refine eq_top_iff.mpr fun x _ s hs => ?_
    have := hs 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    rw [mul_one] at this
    rw [this, mul_zero]
  have hall : ∀ m k, k + m = n → IsArtinian R (Z k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [add_zero] at hk
      rw [hk, hZn]
      infer_instance
    | succ m ih =>
      intro k hk
      exact step k (ih (k + 1) (by omega))
  have h0 := hall n 0 (zero_add n)
  rw [hZ0] at h0
  exact isArtinian_of_linearEquiv (Submodule.topEquiv (R := R) (M := R))

/-- **`J ⊆ Z_r` ⟹ `J · l(J) = 0`** when `R ⧸ J` is semisimple: `l(J)` is the right socle, and
the essential right ideal `r(j)` contains every minimal right ideal. -/
theorem jacobson_mul_eq_zero [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (hJZ : ∀ A ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {A}))
    {z : R} (hz : ∀ j ∈ Ring.jacobson R, z * j = 0) {j : R} (hj : j ∈ Ring.jacobson R) :
    j * z = 0 := by
  have hzop : op z ∈ Ring.socle Rᵐᵒᵖ := Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr hz
  have hjop : op j ∈ Ring.jacobson Rᵐᵒᵖ := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  have hle : Ring.socle Rᵐᵒᵖ ≤ leftAnnihilator {op j} := by
    refine TauCeti.socle_le fun p hp => ?_
    have hat : IsAtom p := isSimpleModule_iff_isAtom.mp hp
    have hne : leftAnnihilator {op j} ⊓ p ≠ ⊥ := hJZ _ hjop p hat.1
    rcases hat.le_iff.mp (inf_le_right : leftAnnihilator {op j} ⊓ p ≤ p) with h | h
    · exact absurd h hne
    · rw [← h]; exact inf_le_left
  have := hle hzop
  rw [mem_leftAnnihilator_singleton, ← op_mul] at this
  exact op_injective (this.trans op_zero.symm)

/-- **Left CS with a complete set of local idempotents ⟹ `Soc(_R R)` finitely generated**: each
`R fᵢ` is uniform, so `Soc · fᵢ` lies in `R kᵢ` for any nonzero `kᵢ ∈ Soc · fᵢ`. -/
theorem fg_socle_of_isCSRing (hcs : IsCSRing R) {n : ℕ} {f : Fin n → R} (hsum : ∑ i, f i = 1)
    (hloc : ∀ i, IsLocalIdempotent (f i)) : (Ring.socle R).FG := by
  classical
  have hk : ∀ i, ∃ k : R, k ∈ Ring.socle R ∧ k * f i = k ∧
      (k = 0 → ∀ x ∈ Ring.socle R, x * f i = 0) := by
    intro i
    by_cases h : ∃ x ∈ Ring.socle R, x * f i ≠ 0
    · obtain ⟨x, hx, hx0⟩ := h
      exact ⟨x * f i, Ideal.mul_mem_right _ _ hx,
        by rw [mul_assoc, (hloc i).isIdempotentElem.eq], fun h0 => absurd h0 hx0⟩
    · push Not at h
      exact ⟨0, zero_mem _, zero_mul _, fun _ => h⟩
  choose k hkS hkf hk0 using hk
  refine ⟨Finset.univ.image k, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hkS i
  · intro z hz
    have hz' : z = ∑ i, z * f i := by rw [← Finset.mul_sum, hsum, mul_one]
    rw [hz']
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h0 : k i = 0
    · rw [hk0 i h0 z hz]; exact zero_mem _
    · obtain ⟨s, hs⟩ := NY422.exists_mul_eq_of_mem_socle hcs (hloc i) h0 (hkf i) hz
      rw [hs]
      exact Submodule.smul_mem _ s (Submodule.subset_span (by simp))

/-- **Engine.**  `J` nilpotent, `R ⧸ J` semisimple, left Goldie, `J · l(J) = 0` and `Soc(R_R)`
finitely generated ⟹ `R` left Artinian. -/
theorem isArtinianRing_of_p86 (hJ : IsNilpotent (Ring.jacobson R))
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (h86 : P_86.left R)
    (hJS : ∀ z : R, (∀ j ∈ Ring.jacobson R, z * j = 0) → ∀ j ∈ Ring.jacobson R, j * z = 0)
    (hfg : (Ring.socle Rᵐᵒᵖ).FG) : IsArtinianRing R := by
  obtain ⟨h85, hwf⟩ := h86
  have h89 : P_89.left R := P_89_left_of_wellFoundedGT hwf
  have : Module.Finite R (Ring.socle R) :=
    Module.Finite.iff_fg.mpr (fg_socle_of_hasFiniteUniformDimension h85)
  have : IsArtinian R (Ring.socle R) := inferInstance
  have : Module.Finite Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) := Module.Finite.iff_fg.mpr hfg
  have : IsNoetherian Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) := inferInstance
  exact isArtinianRing_of_chain (Ring.jacobson R) hJ h89 (Ring.socle R)
    (fun x hx => rightAnnihilatorIdeal_jacobson_le_socle R
      (mem_rightAnnihilatorIdeal.mpr fun j hj => hJS x hx j hj))
    (Ring.socle Rᵐᵒᵖ) fun x hx => Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr hx

end GoldieSocle

end DartLean
