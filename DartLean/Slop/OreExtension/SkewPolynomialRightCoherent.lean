module

public import DartLean.Slop.OreExtension.SkewPolynomialPrimitive
public import DartLean.Slop.OreExtension.SkewPolynomialMap
public import DartLean.Slop.Modules.NCColonCoherence
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # `R` right Noetherian ⟹ `R[Y; α]` right coherent, for **any** endomorphism `α`

Let `R` be right Noetherian, `α` any ring endomorphism of `R`, and `B = R[Y; α]` (Mathlib's
`SkewPolynomial R`, elements `∑ rᵢ Yⁱ`, `Y r = α(r) Y`).  Then every finitely generated right ideal
of `B` is finitely presented (`P_87_right_of_isNoetherianRing_op`).  No finiteness of `R` over
`α(R)` and no injectivity of `α` is needed.

Proof.  Fix `g₁, …, gₙ ∈ B`
and let `K = {x ∈ Bⁿ : ∑ gⱼ xⱼ = 0}`.

1. `K ∩ BⁿY = KY`: right multiplication by `Y` shifts coefficients, so it is injective.
2. The constant-term map `c₀ : Bⁿ → Rⁿ` is right `R`-linear on constants; the images
   `V_e = c₀(K_e)` of the degree-`≤ e` parts `K_e` form an ascending chain of right
   `R`-submodules of `Rⁿ`, which stops at some `D` and whose members are finitely generated.
3. Pick finitely many `x ∈ K_e` (`e ≤ D`) whose constant terms generate `V_e`.
4. They generate `K`: for `x ∈ K_e`, subtract a right `R`-combination of the chosen elements of
   degree `≤ min e D` with the same constant term; the difference lies in `K ∩ BⁿY = KY` and is
   `x'Y` with `x' ∈ K_{e-1}`.  Induct on `e`.

This removes the `F`-finiteness hypothesis from the right half of the key lemma in O. Braunling,
*K-theory of semi-linear endomorphisms via the Riemann–Hilbert correspondence*, arXiv:1610.00540,
Lemma 2.17.

Right ideals of `B` are left ideals of `Bᵐᵒᵖ`; everything below is phrased over `Bᵐᵒᵖ` with the
syzygy map `NCColonCoherence.syz`, and unfolded to `B` coefficientwise. -/

namespace DartLean

namespace SkewRightCoherent

open _root_.SkewPolynomial MulOpposite

universe u

section Shift

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- Dividing by `Y` on the right: the coefficients shifted down by one. -/
noncomputable def shiftDown (f : SkewPolynomial R) : SkewPolynomial R :=
  DartLean.SkewPolynomial.mk ((support f).image (· - 1)) (fun i => coeff f (i + 1))

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem coeff_shiftDown (f : SkewPolynomial R) (i : ℕ) :
    coeff (shiftDown f) i = coeff f (i + 1) := by
  classical
  rw [shiftDown, DartLean.SkewPolynomial.coeff_mk]
  split_ifs with h
  · rfl
  · refine (notMem_support_iff.mp fun h' => h ?_).symm
    exact Finset.mem_image.mpr ⟨i + 1, h', by omega⟩

theorem shiftDown_mul_X {f : SkewPolynomial R} (hf : coeff f 0 = 0) : shiftDown f * X = f := by
  refine SkewPolynomial.ext_iff.mpr fun n => ?_
  rcases n with _ | n
  · rw [DartLean.SkewPolynomial.coeff_mul_X_zero, hf]
  · rw [DartLean.SkewPolynomial.coeff_mul_X_succ, coeff_shiftDown]

/-- Right multiplication by `Y` is injective. -/
theorem eq_zero_of_mul_X_eq_zero {f : SkewPolynomial R} (h : f * X = 0) : f = 0 := by
  refine SkewPolynomial.ext_iff.mpr fun n => ?_
  have := congrArg (fun p => coeff p (n + 1)) h
  simpa [DartLean.SkewPolynomial.coeff_mul_X_succ] using this

end Shift

/-- `R` as a right module over itself (a left `Rᵐᵒᵖ`-module) is `Rᵐᵒᵖ`. -/
def opLinearEquiv (R : Type*) [Ring R] : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := op
  invFun := unop
  map_add' _ _ := rfl
  map_smul' r b := by
    change op (b * unop r) = r * op b
    rw [op_mul, op_unop]
  left_inv _ := rfl
  right_inv _ := rfl

section Main

variable {R : Type u} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- Constant terms of a vector over `Bᵐᵒᵖ`. -/
def c0 {n : ℕ} (x : Fin n → (SkewPolynomial R)ᵐᵒᵖ) : Fin n → R :=
  fun j => coeff (unop (x j)) 0

/-- All entries of `x` have `Y`-degree at most `e`. -/
def Bnd {n : ℕ} (e : ℕ) (x : Fin n → (SkewPolynomial R)ᵐᵒᵖ) : Prop :=
  ∀ j i, e < i → coeff (unop (x j)) i = 0

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem Bnd.mono {n : ℕ} {e e' : ℕ} (h : e ≤ e') {x : Fin n → (SkewPolynomial R)ᵐᵒᵖ}
    (hx : Bnd e x) : Bnd e' x := fun j i hi => hx j i (by omega)

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem exists_bnd {n : ℕ} (x : Fin n → (SkewPolynomial R)ᵐᵒᵖ) : ∃ e, Bnd e x :=
  ⟨Finset.univ.sup fun j => DartLean.SkewPolynomial.natDegree (unop (x j)), fun j _ hi =>
    DartLean.SkewPolynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Finset.le_sup (f := fun j => DartLean.SkewPolynomial.natDegree (unop (x j)))
        (Finset.mem_univ j)) hi)⟩

variable {n : ℕ} (a : Fin n → (SkewPolynomial R)ᵐᵒᵖ)

/-- The constant terms of the degree-`≤ e` syzygies lying in `P`: a right `R`-submodule of `Rⁿ`. -/
def W (P : Submodule (SkewPolynomial R)ᵐᵒᵖ (Fin n → (SkewPolynomial R)ᵐᵒᵖ)) (e : ℕ) :
    Submodule Rᵐᵒᵖ (Fin n → R) where
  carrier := {v | ∃ x ∈ P, x ∈ LinearMap.ker (NCColonCoherence.syz a) ∧ Bnd e x ∧ c0 x = v}
  add_mem' := by
    rintro _ _ ⟨x, hxP, hxK, hxB, rfl⟩ ⟨y, hyP, hyK, hyB, rfl⟩
    refine ⟨x + y, P.add_mem hxP hyP, (LinearMap.ker _).add_mem hxK hyK, fun j i hi => ?_, ?_⟩
    · simp [coeff_add, hxB j i hi, hyB j i hi]
    · funext j; simp [c0, coeff_add]
  zero_mem' := ⟨0, P.zero_mem, (LinearMap.ker _).zero_mem, fun j i _ => by simp,
    by funext j; simp [c0]⟩
  smul_mem' := by
    rintro r _ ⟨x, hxP, hxK, hxB, rfl⟩
    refine ⟨op (C (unop r)) • x, P.smul_mem _ hxP, (LinearMap.ker _).smul_mem _ hxK,
      fun j i hi => ?_, ?_⟩
    · change coeff (unop (x j) * C (unop r)) i = 0
      rw [DartLean.SkewPolynomial.coeff_mul_C, hxB j i hi, zero_mul]
    · funext j
      change coeff (unop (x j) * C (unop r)) 0 = c0 x j * unop r
      rw [DartLean.SkewPolynomial.coeff_mul_C]
      rfl

theorem W_mono (P : Submodule (SkewPolynomial R)ᵐᵒᵖ (Fin n → (SkewPolynomial R)ᵐᵒᵖ)) :
    Monotone (W a P) := by
  intro e e' h v ⟨x, hxP, hxK, hxB, hx⟩
  exact ⟨x, hxP, hxK, hxB.mono h, hx⟩

theorem W_le_of_le {P Q : Submodule (SkewPolynomial R)ᵐᵒᵖ (Fin n → (SkewPolynomial R)ᵐᵒᵖ)}
    (h : P ≤ Q) (e : ℕ) : W a P e ≤ W a Q e := by
  intro v ⟨x, hxP, hxK, hxB, hx⟩
  exact ⟨x, h hxP, hxK, hxB, hx⟩

variable [IsNoetherianRing Rᵐᵒᵖ]

instance isNoetherian_op_self : IsNoetherian Rᵐᵒᵖ R :=
  isNoetherian_of_linearEquiv (opLinearEquiv R).symm

/-- **The syzygy module of finitely many elements of `B` is finitely generated as a right
`B`-module.** -/
theorem fg_ker_syz : (LinearMap.ker (NCColonCoherence.syz a)).FG := by
  classical
  set K := LinearMap.ker (NCColonCoherence.syz a) with hK
  obtain ⟨D, hD⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance)
    ⟨fun e => W a ⊤ e, W_mono a ⊤⟩
  have hfg : ∀ e, ∃ T : Finset (Fin n → R), Submodule.span Rᵐᵒᵖ (T : Set _) = W a ⊤ e :=
    fun e => IsNoetherian.noetherian (W a ⊤ e)
  choose T hT using hfg
  have hpick : ∀ e (t : Fin n → R), t ∈ T e → ∃ x, x ∈ K ∧ Bnd e x ∧ c0 x = t := by
    intro e t ht
    have : t ∈ W a ⊤ e := hT e ▸ Submodule.subset_span ht
    obtain ⟨x, -, hxK, hxB, hx⟩ := this
    exact ⟨x, hxK, hxB, hx⟩
  choose pick hpickK hpickB hpickc using hpick
  set G : Finset (Fin n → (SkewPolynomial R)ᵐᵒᵖ) := (Finset.range (D + 1)).biUnion
    fun e => (T e).attach.image fun t => pick e t.val t.property with hG
  have hmemG : ∀ e ≤ D, ∀ t (ht : t ∈ T e), pick e t ht ∈ G := by
    intro e he t ht
    rw [hG, Finset.mem_biUnion]
    exact ⟨e, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hGK : (G : Set _) ⊆ (K : Set (Fin n → (SkewPolynomial R)ᵐᵒᵖ)) := by
    intro x hx
    rw [Finset.mem_coe, hG, Finset.mem_biUnion] at hx
    obtain ⟨e, -, hx⟩ := hx
    obtain ⟨⟨t, ht⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact hpickK e t ht
  set S := Submodule.span (SkewPolynomial R)ᵐᵒᵖ (G : Set (Fin n → (SkewPolynomial R)ᵐᵒᵖ)) with hS
  have hWS : ∀ e ≤ D, W a ⊤ e ≤ W a S e := by
    intro e he
    rw [← hT e, Submodule.span_le]
    intro t ht
    exact ⟨pick e t ht, Submodule.subset_span (hmemG e he t ht), hpickK e t ht, hpickB e t ht,
      hpickc e t ht⟩
  -- every syzygy agrees in constant term with one from `S` of no larger degree
  have hy : ∀ e x, x ∈ K → Bnd e x → ∃ y ∈ S, y ∈ K ∧ Bnd e y ∧ c0 y = c0 x := by
    intro e x hxK hxB
    have hx : c0 x ∈ W a ⊤ e := ⟨x, Submodule.mem_top, hxK, hxB, rfl⟩
    have hx' : c0 x ∈ W a ⊤ (min e D) := by
      rcases le_total e D with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        have := hD e h
        simp only [OrderHom.coe_mk] at this
        rw [this]; exact hx
    obtain ⟨y, hyS, hyK, hyB, hy⟩ := hWS _ (min_le_right _ _) hx'
    exact ⟨y, hyS, hyK, hyB.mono (min_le_left _ _), hy⟩
  have key : ∀ e x, x ∈ K → Bnd e x → x ∈ S := by
    intro e
    induction e with
    | zero =>
      intro x hxK hxB
      obtain ⟨y, hyS, -, hyB, hyc⟩ := hy 0 x hxK hxB
      suffices x = y by rw [this]; exact hyS
      funext j
      refine unop_injective (SkewPolynomial.ext_iff.mpr fun i => ?_)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact (congrFun hyc j).symm
      · rw [hxB j i hi, hyB j i hi]
    | succ k ih =>
      intro x hxK hxB
      obtain ⟨y, hyS, hyK, hyB, hyc⟩ := hy (k + 1) x hxK hxB
      set z := x - y with hz
      have hzK : z ∈ K := K.sub_mem hxK hyK
      have hz0 : ∀ j, coeff (unop (z j)) 0 = 0 := by
        intro j
        have := congrFun hyc j
        simp only [c0] at this
        simp [hz, coeff_sub, this]
      set x' : Fin n → (SkewPolynomial R)ᵐᵒᵖ := fun j => op (shiftDown (unop (z j))) with hx'
      have hzx' : z = op (X : SkewPolynomial R) • x' := by
        funext j
        refine unop_injective ?_
        change unop (z j) = shiftDown (unop (z j)) * X
        rw [shiftDown_mul_X (hz0 j)]
      have hx'K : x' ∈ K := by
        rw [hK, LinearMap.mem_ker] at hzK ⊢
        rw [hzx', map_smul, smul_eq_mul] at hzK
        have h1 : unop (NCColonCoherence.syz a x') * X = 0 := by
          have := congrArg unop hzK
          simpa using this
        exact unop_injective (by simpa using eq_zero_of_mul_X_eq_zero h1)
      have hx'B : Bnd k x' := by
        intro j i hi
        change coeff (shiftDown (unop (z j))) i = 0
        rw [coeff_shiftDown]
        have : Bnd (k + 1) z := by
          intro j i hi
          simp [hz, coeff_sub, hxB j i hi, hyB j i hi]
        exact this j (i + 1) (by omega)
      have hxeq : x = y + z := by rw [hz]; abel
      rw [hxeq, hzx']
      exact S.add_mem hyS (S.smul_mem _ (ih x' hx'K hx'B))
  refine ⟨G, le_antisymm (Submodule.span_le.mpr hGK) fun x hx => ?_⟩
  obtain ⟨e, he⟩ := exists_bnd x
  exact key e x hx he

/-- **`R` right Noetherian ⟹ `R[Y; α]` right coherent**, for any endomorphism `α` (the twist of
the `MulSemiringAction`): every finitely generated right ideal is finitely presented. -/
theorem P_87_right_of_isNoetherianRing_op : P_87.right (SkewPolynomial R) := by
  intro I hI
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : LinearMap.range (NCColonCoherence.syz a) = I := by
    rw [NCColonCoherence.range_syz]; exact ha
  set l : (Fin n → (SkewPolynomial R)ᵐᵒᵖ) →ₗ[(SkewPolynomial R)ᵐᵒᵖ] I :=
    (NCColonCoherence.syz a).codRestrict I (fun v => hrange ▸ LinearMap.mem_range_self _ v)
    with hl
  have hlsurj : Function.Surjective l := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨v, Subtype.ext hv⟩
  have hlker : (LinearMap.ker l).FG := by
    rw [hl, LinearMap.ker_codRestrict]
    exact fg_ker_syz a
  exact Module.finitePresentation_of_free_of_surjective l hlsurj hlker

end Main

end SkewRightCoherent

end DartLean
