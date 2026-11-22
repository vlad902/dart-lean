module

public import DartLean.Slop.FPF.FPFSemiArtinianHelpers
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_48.Def

@[expose] public section

universe u

namespace DartLean

namespace FPFSASemilocal

/-! # Left FPF ∧ right semi-Artinian: the engine for "⟹ semilocal"

Right ideals of `R` are left ideals of `Rᵐᵒᵖ` (`Ideal Rᵐᵒᵖ`); a minimal right ideal is an atom
of `Ideal Rᵐᵒᵖ`. Throughout, `N = socAnn R = r(soc R_R) = {y | U y = 0 for every minimal right
ideal U}`, a two-sided ideal.

* `jacobson_le_socAnn` — `J ⊆ N` (a simple right module is killed by `J`).
* **`P_24_of_socAnn_le`**: if `R` is left FPF and right semi-Artinian then
  `R ⧸ N` embeds, as a right module, into a finite product of minimal right ideals; so
  `N ⊆ J` gives semilocal. The isomorphism types of minimal right ideals are grouped by
  annihilator; their homogeneous components `H_A` are independent two-sided ideals, so there are
  finitely many classes (`FPFSemiArtinian.finite_of_ideals`), and each class is cut out by
  finitely many elements (`FPFKaschSemilocal.exists_finite_ann`).
* **`rAnn_le_jacobson`**: in a left FPF ring with `I_0`, a right-multiplication-closed
  set `X` meeting every nonzero two-sided ideal has `r(X) ⊆ J`. A left ideal `L` maximal with
  `L ∩ X = 0` is core-free, so left FPF gives `1 = Σ aₖ yₖ` with `L yₖ = 0`; a nonzero idempotent
  `u ∈ yₖ r(X)` would give `(L + R u) ∩ X = 0`, hence `u ∈ L` and `u = u² ∈ L u = 0`.
* **`socAnn_le_jacobson_of_P_48`**: `rAnn_le_jacobson` for `X` the union of the minimal right
ideals.
-/

open MulOpposite

variable {R : Type u} [Ring R]

/-- `r(soc R_R)`: the elements killed on the left by every minimal right ideal. -/
def socAnn (R : Type u) [Ring R] : Ideal R where
  carrier := {y | ∀ U : Ideal Rᵐᵒᵖ, IsAtom U → ∀ u ∈ U, unop u * y = 0}
  add_mem' {a b} ha hb U hU u hu := by rw [mul_add, ha U hU u hu, hb U hU u hu, add_zero]
  zero_mem' U _ u _ := mul_zero _
  smul_mem' c y hy U hU u hu := by
    have := hy U hU _ (U.smul_mem (op c) hu)
    rw [smul_eq_mul, ← mul_assoc]
    simpa using this

theorem socAnn_mul_mem {y : R} (hy : y ∈ socAnn R) (r : R) : y * r ∈ socAnn R :=
  fun U hU u hu => by rw [← mul_assoc, hy U hU u hu, zero_mul]

/-- `J ⊆ r(soc R_R)`: for `u` in a minimal right ideal `U` and `j ∈ J`, if `u j ≠ 0` then
`u j R = U ∋ u`, so `u (1 - j r) = 0` with `1 - j r` a unit. -/
theorem jacobson_le_socAnn : Ring.jacobson R ≤ socAnn R := by
  intro j hj U hU u hu
  by_contra hne
  have hv : op j * u ∈ U := U.smul_mem _ hu
  have hv0 : op j * u ≠ 0 := fun h => hne (by simpa using congrArg unop h)
  have hspan : Ideal.span {op j * u} = U :=
    (hU.le_iff.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))).resolve_left
      (span_singleton_ne_bot hv0)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hspan.symm ▸ hu : u ∈ Ideal.span {op j * u})
  have hunit : IsUnit (1 - c * op j) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj) (-c)
    simpa [sub_eq_add_neg] using this
  have h0 : (1 - c * op j) * u = 0 := by rw [sub_mul, one_mul, mul_assoc, hc, sub_self]
  obtain ⟨w, hw⟩ := hunit
  have hu0 : u = 0 := by
    calc u = (↑w⁻¹ * ↑w) * u := by simp
      _ = 0 := by rw [mul_assoc, hw, h0, mul_zero]
  exact hne (by rw [hu0]; simp)

/-! ### `R ⧸ r(soc R_R)` is semisimple -/

/-- The annihilator `{y | U y = 0}` of a right ideal `U`. -/
def annU (U : Ideal Rᵐᵒᵖ) : Ideal R where
  carrier := {y | ∀ u ∈ U, unop u * y = 0}
  add_mem' {a b} ha hb u hu := by rw [mul_add, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := mul_zero _
  smul_mem' c y hy u hu := by
    have := hy _ (U.smul_mem (op c) hu)
    rw [smul_eq_mul, ← mul_assoc]
    simpa using this

theorem mem_annU_iff_smul {U : Ideal Rᵐᵒᵖ} {y : R} :
    y ∈ annU U ↔ ∀ t : U, op y • t = 0 := by
  constructor
  · intro hy t
    apply Subtype.ext
    apply unop_injective
    simpa using hy t.val t.property
  · intro hy u hu
    have := congrArg (fun z : U => unop (z : Rᵐᵒᵖ)) (hy ⟨u, hu⟩)
    simpa using this

/-- If two right modules `U₁`, `U₂` are isomorphic to the same `S`, they have the same
annihilator. -/
theorem annU_eq_of_linearEquiv {U₁ U₂ : Ideal Rᵐᵒᵖ} {S : Submodule Rᵐᵒᵖ R}
    (e₁ : S ≃ₗ[Rᵐᵒᵖ] U₁) (e₂ : S ≃ₗ[Rᵐᵒᵖ] U₂) : annU U₁ = annU U₂ := by
  have key : ∀ {U : Ideal Rᵐᵒᵖ} (e : S ≃ₗ[Rᵐᵒᵖ] U) (y : R),
      y ∈ annU U ↔ ∀ s : S, op y • s = 0 := by
    intro U e y
    rw [mem_annU_iff_smul]
    constructor
    · intro h s
      apply e.injective
      rw [map_smul, h, map_zero]
    · intro h t
      rw [← e.apply_symm_apply t, ← map_smul, h, map_zero]
  ext y
  rw [key e₁, key e₂]

/-- A left FPF, right semi-Artinian ring with `r(soc R_R) ⊆ J` is
semilocal. -/
theorem P_24_of_socAnn_le (hfpf : P_79.{u}.left R) (hsA : P_177.right R)
    (hN : socAnn R ≤ Ring.jacobson R) : P_24 R := by
  classical
  -- annihilator classes of minimal right ideals
  let ι : Set (Ideal R) := {A | ∃ U : Ideal Rᵐᵒᵖ, IsAtom U ∧ annU U = A}
  let H : ι → Ideal R := fun A =>
    Ideal.span {x | ∃ U : Ideal Rᵐᵒᵖ, IsAtom U ∧ annU U = A.val ∧ op x ∈ U}
  have hHr : ∀ i, ∀ x ∈ H i, ∀ r : R, x * r ∈ H i := by
    intro i x hx r
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, hU, hUi, hxU⟩ := hx
      refine Submodule.subset_span ⟨U, hU, hUi, ?_⟩
      rw [op_mul]; exact U.smul_mem _ hxU
    | zero => rw [zero_mul]; exact (H i).zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact (H i).add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact (H i).smul_mem a hx
  have hH0 : ∀ i, H i ≠ ⊥ := by
    rintro ⟨A, U, hU, rfl⟩ h0
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
    have : unop u ∈ H ⟨annU U, U, hU, rfl⟩ := Submodule.subset_span ⟨U, hU, rfl, by simpa using huU⟩
    rw [h0, Submodule.mem_bot] at this
    exact hu0 (by simpa using congrArg op this)
  -- right-module hulls
  let Idx : Set ι → Type u := fun E =>
    Σ U : {U : Ideal Rᵐᵒᵖ // IsAtom U ∧ ∃ i ∈ E, annU U = (i : Ideal R)}, R
  let V : Set ι → Submodule Rᵐᵒᵖ R := fun E =>
    ⨆ p : Idx E, LinearMap.range (FPFKaschSemilocal.mulLeftOp p.2 ∘ₗ
      FPFKaschSemilocal.unopLin ∘ₗ (p.1.val : Ideal Rᵐᵒᵖ).subtype)
  have hσ : ∀ (E : Set ι) (p : Idx E), IsSimpleModule Rᵐᵒᵖ (p.1.val : Ideal Rᵐᵒᵖ) :=
    fun E p => isSimpleModule_iff_isAtom.mpr p.1.property.1
  have hVl : ∀ E, ∀ y ∈ V E, ∀ r : R, r * y ∈ V E := by
    intro E y hy r
    refine Submodule.iSup_induction (motive := fun y => r * y ∈ V E) _ hy ?_ ?_ ?_
    · rintro p _ ⟨t, rfl⟩
      refine Submodule.mem_iSup_of_mem (⟨p.1, r * p.2⟩ : Idx E) ⟨t, ?_⟩
      simp [mul_assoc]
    · rw [mul_zero]; exact (V E).zero_mem
    · intro x y hx hy; rw [mul_add]; exact (V E).add_mem hx hy
  have hVgen : ∀ (E : Set ι) (i : ι), i ∈ E → ∀ x ∈ H i, x ∈ V E := by
    intro E i hi x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, hU, hUi, hxU⟩ := hx
      refine Submodule.mem_iSup_of_mem (⟨⟨U, hU, i, hi, hUi⟩, 1⟩ : Idx E) ⟨⟨op x, hxU⟩, ?_⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
        FPFKaschSemilocal.mulLeftOp_apply, one_mul]
      rfl
    | zero => exact (V E).zero_mem
    | add x y _ _ hx hy => exact (V E).add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul]; exact hVl E _ hx a
  have hsup : ∀ (E : Set ι) (x : R), x ∈ (⨆ i : E, H i) → x ∈ V E := by
    intro E x hx
    refine Submodule.iSup_induction (motive := fun x => x ∈ V E) _ hx ?_ ?_ ?_
    · intro i x hx; exact hVgen E i i.property x hx
    · exact (V E).zero_mem
    · intro x y hx hy; exact (V E).add_mem hx hy
  have hss : ∀ E, IsSemisimpleModule Rᵐᵒᵖ (V E) := fun E => by
    have := hσ E
    exact FPFKaschSemilocal.isSemisimpleModule_iSup_range
      (fun p : Idx E => ((p.1.val : Ideal Rᵐᵒᵖ) : Type u)) _
  have htype : ∀ (E : Set ι) (S : Submodule Rᵐᵒᵖ R) [IsSimpleModule Rᵐᵒᵖ S], S ≤ V E →
      ∃ U : Ideal Rᵐᵒᵖ, (∃ i ∈ E, annU U = (i : Ideal R)) ∧ Nonempty (S ≃ₗ[Rᵐᵒᵖ] U) := by
    intro E S _ hS
    have := hσ E
    obtain ⟨p, ⟨e⟩⟩ := FPFKaschSemilocal.exists_linearEquiv_of_le_iSup_range
      (fun p : Idx E => ((p.1.val : Ideal Rᵐᵒᵖ) : Type u)) _ S hS
    exact ⟨p.1.val, p.1.property.2, ⟨e⟩⟩
  have hind : ∀ (E : Set ι) (x : R), x ∈ (⨆ i : E, H i) → x ∈ (⨆ i : ↥Eᶜ, H i) → x = 0 := by
    intro E x h₁ h₂
    by_contra hx
    let Z : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {x}
    have hZ₁ : Z ≤ V E := (Submodule.span_singleton_le_iff_mem _ _).mpr (hsup E x h₁)
    have hZ₂ : Z ≤ V Eᶜ := (Submodule.span_singleton_le_iff_mem _ _).mpr (hsup Eᶜ x h₂)
    have hZ : Z ≠ ⊥ := fun h0 => hx <| by
      have : x ∈ Z := Submodule.mem_span_singleton_self _
      rw [h0, Submodule.mem_bot] at this
      exact this
    have := hss E
    obtain ⟨S, hSZ, hS⟩ := FPFKaschSemilocal.exists_simple_le hZ₁ hZ
    obtain ⟨U₁, ⟨i, hi, hU₁⟩, ⟨e₁⟩⟩ := htype E S (hSZ.trans hZ₁)
    obtain ⟨U₂, ⟨j, hj, hU₂⟩, ⟨e₂⟩⟩ := htype Eᶜ S (hSZ.trans hZ₂)
    have hij : i = j := Subtype.ext (by rw [← hU₁, ← hU₂]; exact annU_eq_of_linearEquiv e₁ e₂)
    exact hj (hij ▸ hi)
  have hfin : Finite ι := FPFSemiArtinian.finite_of_ideals hfpf (Or.inr hsA) H hHr hH0 hind
  have := Fintype.ofFinite ι
  -- representatives and `FPFKaschSemilocal.exists_finite_ann`
  have hrep : ∀ i : ι, ∃ U : Ideal Rᵐᵒᵖ, IsAtom U ∧ annU U = i := fun i => i.property
  choose U hU hUi using hrep
  have hsimple : ∀ i, IsSimpleModule Rᵐᵒᵖ (U i) := fun i => isSimpleModule_iff_isAtom.mpr (hU i)
  have hB : ∀ i, ∃ (k : ℕ) (s : Fin k → U i),
      ∀ a : Rᵐᵒᵖ, (∀ j, a • s j = 0) → ∀ t : U i, a • t = 0 := fun i => by
    have := hsimple i
    refine FPFKaschSemilocal.exists_finite_ann hfpf (U i)
      (FPFKaschSemilocal.unopLin ∘ₗ (U i).subtype) fun x y hxy => ?_
    exact Subtype.ext (unop_injective hxy)
  choose k s hs using hB
  let Φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] ((p : Σ i : ι, Fin (k i)) → U p.1) :=
    LinearMap.pi fun p => LinearMap.toSpanSingleton Rᵐᵒᵖ _ (s p.1 p.2)
  have hker : LinearMap.ker Φ ≤ Ring.jacobson Rᵐᵒᵖ := by
    intro a ha
    have ha' : ∀ i (t : U i), a • t = 0 := fun i => hs i a fun j => by
      have := congrFun (LinearMap.mem_ker.mp ha) ⟨i, j⟩
      simpa [Φ] using this
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff]
    refine hN fun U' hU' u hu => ?_
    let i : ι := ⟨annU U', U', hU', rfl⟩
    have h1 : unop a ∈ annU (U i) := mem_annU_iff_smul.mpr fun t => by
      rw [op_unop]; exact ha' i t
    rw [hUi i] at h1
    exact h1 u hu
  have : ∀ p : Σ i : ι, Fin (k i), IsSimpleModule Rᵐᵒᵖ (U p.1) := fun p => hsimple p.1
  have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ LinearMap.ker Φ) :=
    isArtinian_of_linearEquiv Φ.quotKerEquivRange.symm
  have hart : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isArtinian_of_surjective _ (Submodule.mapQ _ _ LinearMap.id hker) (by
      intro x
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ⟨Submodule.Quotient.mk a, rfl⟩)
  have h24 : P_24 Rᵐᵒᵖ := isArtinian_of_tower Rᵐᵒᵖ hart
  exact P_24.well_defined (RingEquiv.opOp R).symm (P_24.symmetric h24)

/-! ### `r(soc R_R) ⊆ J` -/

/-- In a left FPF ring with `I_0`, if `X` is closed under right multiplication and
meets every nonzero two-sided ideal, then its right annihilator `r(X)` lies in `J(R)`. -/
theorem rAnn_le_jacobson (hfpf : P_79.{u}.left R) (h48 : P_48 R) (X : Set R)
    (hXr : ∀ x ∈ X, ∀ r : R, x * r ∈ X)
    (hX : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → ∃ x ∈ I, x ∈ X ∧ x ≠ 0)
    {n : R} (hn : ∀ x ∈ X, x * n = 0) : n ∈ Ring.jacobson R := by
  classical
  -- Step 1: a maximal left ideal missing `X`.
  let 𝒮 : Set (Ideal R) := {L | ∀ x ∈ L, x ∈ X → x = 0}
  obtain ⟨L, -, hLmax⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hchain y hy => by
    refine ⟨sSup c, fun x hx hxX => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨L', hL'c, hxL'⟩ :=
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp hx
    exact hc hL'c x hxL' hxX) ⊥ (fun x hx _ => (Submodule.mem_bot R).mp hx)
  have hL : L ∈ 𝒮 := hLmax.prop
  -- `L` is core-free.
  have hcore : ∀ x : R, (∀ s, x * s ∈ L) → x = 0 := by
    intro x hx
    let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {r | ∀ s, r * s ∈ L}
      (fun s => by rw [zero_mul]; exact L.zero_mem)
      (fun ha hb s => by rw [add_mul]; exact L.add_mem (ha s) (hb s))
      (fun ha s => by rw [neg_mul]; exact L.neg_mem (ha s))
      (fun {a b} hb s => by rw [mul_assoc]; exact L.smul_mem a (hb s))
      (fun {a b} ha s => by rw [mul_assoc]; exact ha (b * s))
    by_contra hx0
    have hI : I ≠ ⊥ := by
      intro h
      have hxI : x ∈ I := by
        rw [TwoSidedIdeal.mem_mk']
        · exact hx
      rw [h, TwoSidedIdeal.mem_bot] at hxI
      exact hx0 hxI
    obtain ⟨z, hzI, hzX, hz0⟩ := hX I hI
    have hzI' : ∀ s, z * s ∈ L := by
      rw [TwoSidedIdeal.mem_mk'] at hzI
      exact hzI
    exact hz0 (hL z (by simpa using hzI' 1) hzX)
  obtain ⟨m, a, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum hfpf L hcore
  -- Step 2: every `y k * n'` with `n' ∈ r(X)` lies in `J`.
  have key : ∀ k, ∀ n' : R, (∀ x ∈ X, x * n' = 0) → y k * n' ∈ Ring.jacobson R := by
    intro k n' hn'
    by_contra hJ
    -- the right ideal `y k · r(X)`, as a left ideal of `Rᵐᵒᵖ`
    let Y : Ideal Rᵐᵒᵖ :=
      { carrier := {w | ∃ t : R, (∀ x ∈ X, x * t = 0) ∧ unop w = y k * t}
        add_mem' := by
          rintro w₁ w₂ ⟨t₁, ht₁, e₁⟩ ⟨t₂, ht₂, e₂⟩
          refine ⟨t₁ + t₂, fun x hx => by rw [mul_add, ht₁ x hx, ht₂ x hx, add_zero], ?_⟩
          rw [unop_add, e₁, e₂, mul_add]
        zero_mem' := ⟨0, fun x _ => mul_zero x, by simp⟩
        smul_mem' := by
          rintro c w ⟨t, ht, e⟩
          refine ⟨t * unop c, fun x hx => by rw [← mul_assoc, ht x hx, zero_mul], ?_⟩
          rw [smul_eq_mul, unop_mul, e, mul_assoc] }
    have hY : ¬ Y ≤ Ring.jacobson Rᵐᵒᵖ := by
      intro hle
      refine hJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (hle ?_))
      exact ⟨n', hn', rfl⟩
    obtain ⟨e, ⟨t, ht, he⟩, hee, he0⟩ := P_48.symmetric h48 Y hY
    set u : R := unop e with hu
    have huu : u * u = u := by
      rw [hu, ← unop_mul, hee.eq]
    have hu0 : u ≠ 0 := by simpa [hu] using he0
    -- `u` is killed on the left by `L` and by `X`.
    have hLu : ∀ l ∈ L, l * u = 0 := fun l hl => by
      rw [he, ← mul_assoc, hy k l hl, zero_mul]
    have hXu : ∀ x ∈ X, x * u = 0 := fun x hx => by
      rw [he, ← mul_assoc]; exact ht _ (hXr x hx (y k))
    -- `L ⊔ R u` still misses `X`.
    have hL' : L ⊔ Ideal.span {u} ∈ 𝒮 := by
      intro x hx hxX
      obtain ⟨l, hl, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have h1 : (l + r * u) * u = r * u := by
        rw [add_mul, hLu l hl, zero_add, mul_assoc, huu]
      have hru : r * u = 0 := by rw [← h1]; exact hXu _ hxX
      rw [hru, add_zero] at hxX ⊢
      exact hL l hl hxX
    have huL : u ∈ L :=
      hLmax.eq_of_le hL' le_sup_left ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self u)
    exact hu0 (by rw [← huu]; exact hLu u huL)
  -- Step 3: `n = Σ a k (y k n) ∈ J`.
  have : n = ∑ k, a k * (y k * n) := by
    calc n = (∑ k, a k * y k) * n := by rw [hsum, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  rw [this]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (key k n hn)

/-- `r(soc R_R) ⊆ J` for a left FPF, right semi-Artinian ring. -/
theorem socAnn_le_jacobson_of_P_48 (hfpf : P_79.{u}.left R) (hsA : P_177.right R)
    (h48 : P_48 R) : socAnn R ≤ Ring.jacobson R := by
  let X : Set R := {x | ∃ U : Ideal Rᵐᵒᵖ, IsAtom U ∧ op x ∈ U}
  intro n hn
  refine rAnn_le_jacobson hfpf h48 X ?_ ?_ ?_
  · rintro x ⟨U, hU, hx⟩ r
    exact ⟨U, hU, by rw [op_mul]; exact U.smul_mem _ hx⟩
  · intro I hI
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (TwoSidedIdeal.ext fun x =>
        ⟨fun hx => (TwoSidedIdeal.mem_bot R).mpr (h x hx),
          fun hx => (TwoSidedIdeal.mem_bot R).mp hx ▸ I.zero_mem⟩)
    obtain ⟨m, hm0, hU⟩ := FPFSemiArtinian.exists_isAtom_span_mul (R := Rᵐᵒᵖ) hsA
      (by simpa using hx0 : op x ≠ 0)
    refine ⟨x * unop m, I.mul_mem_right _ _ hxI, ⟨_, hU, ?_⟩, ?_⟩
    · simp
    · intro h
      exact hm0 (by apply unop_injective; simpa using h)
  · rintro x ⟨U, hU, hx⟩
    exact hn U hU (op x) hx

end FPFSASemilocal

end DartLean
