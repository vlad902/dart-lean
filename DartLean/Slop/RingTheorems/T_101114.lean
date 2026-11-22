module

public import DartLean.Slop.RingTheorems.T_100663
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch


@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101114` — left principally injective ∧ left finitely cogenerated ⟹ left Kasch

Together with `T_100663_mirror` (same hypotheses ⟹ right Kasch) such a ring is Kasch on both sides.

**Citation.**  None found; this project's own proof.  The semiperfect case is Nicholson–Yousif
(T_100144); no source was found for the general (semilocal) case.

**Proof.**  Let `R` be left P-injective (so left mininjective) and left finitely cogenerated.
1. (`PInjFcogKasch.exists_minimal_family`.)  The left socle is `R x₁ + ⋯ + R xₙ` with `R xᵢ`
   minimal, and `xᵢ z = 0` for all `i` forces `z ∈ J`.  Each `xᵢ R` is a minimal right ideal
   (N–Y 2.21(a)), so `xᵢ J = 0` and the maximal right ideals `r(xᵢ)` meet in `J`: `R` is
   semilocal.
2. *Types.*  The cores `{y | y R ⊆ m}` of maximal left ideals form a finite set `C` of maximal
   two-sided ideals, which are also exactly the cores `{y | R y ⊆ T}` of maximal right ideals
   (semilocal).  Let `A ⊆ C` be the left types `l(R k)` of minimal left ideals `R k`.
3. *A map `A → C`.*  Send `l(R k)` to the right type `r(k R)`; it is well defined by N–Y
   2.21(b) (`typeR_eq_of_typeL_eq`, left mininjective + semilocal).
4. *Onto.*  Let `T` be a maximal right ideal.  Semilocality gives `f ∈ T` with `(1 - f) T ⊆ J`
   and `r₀ = 1 - f ∉ J`, so `a = xᵢ r₀ ≠ 0` for some `i`, and `a T ⊆ xᵢ J = 0`: `r(a) = T`.
   As `a R = xᵢ R`, the right type of `xᵢ` is the core of `T`.
5. `A ⊆ C` finite with a surjection `A → C`, so `A = C`: every maximal left ideal `m` has the
   type of some minimal left ideal `R k`, and over a semilocal ring this gives `0 ≠ w ∈ R k`
   with `l(w) = m` (`exists_mem_span_leftAnn_eq`).  So `R` is left Kasch. -/

namespace PInjFcogKaschLeft

open MinInjKasch ContKasch PInjFcogKasch

variable {R : Type u} [Ring R]

/-- **T_101114, core.** -/
theorem P_81_left (hpi : P_95.left R) (hfc : P_103.left R) : P_81.left R := by
  classical
  have hmi : MinInjective R := minInjective_of_P_95 hpi
  obtain ⟨s, x, hx, hJ⟩ := exists_minimal_family (A := R) hpi hfc
  -- `xᵢ R` is minimal, so `xᵢ J = 0`
  have hxJ : ∀ p, ∀ j ∈ Ring.jacobson R, x p * j = 0 := by
    intro p j hj
    have := jacobson_mul_eq_zero_of_isAtom (R := Rᵐᵒᵖ)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj) (isAtom_op hmi (hx p).isAtom)
    simpa using congrArg unop this
  -- Step 1: semilocal
  have h24op : P_24 Rᵐᵒᵖ := by
    have := Fintype.ofFinite s
    let e := Fintype.equivFin s
    refine P_24_of_finite_maximal (R := Rᵐᵒᵖ)
      (fun i => leftAnnihilator ({op (x (e.symm i).val)} : Set Rᵐᵒᵖ))
      (fun i => isMaximal_leftAnnihilator_of_isAtom (isAtom_op hmi (hx _).isAtom)) fun z hz => ?_
    rw [← op_unop z, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    refine hJ _ fun p hp => ?_
    have := hz (e ⟨p, hp⟩)
    simp only [Equiv.symm_apply_apply, mem_leftAnnihilator, Set.mem_singleton_iff,
      forall_eq] at this
    simpa using congrArg unop this
  have h24 : P_24 R := (SymmetricRingProperty.symmetric_iff' R P_24).2 h24op
  -- Step 2: types
  let tL : R → Set R := fun k => {y | ∀ r, y * r * k = 0}
  let tR : R → Set R := fun k => {y | ∀ r, k * r * y = 0}
  let C : Set (Set R) := {P | ∃ m : Ideal R, m.IsMaximal ∧ P = {y | ∀ r, y * r ∈ m}}
  let A : Set (Set R) := {P | ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ P = tL k}
  have hCfin : C.Finite := finite_setOf_coreL h24
  have hAC : A ⊆ C := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨_, isMaximal_leftAnnihilator_of_isAtom hk, Set.ext fun y => ?_⟩
    simp [tL]
  have hch : ∀ P : A, ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ (P : Set R) = tL k :=
    fun P => P.property
  choose κ hκa hκ using hch
  -- Step 3: the map on types
  let G : A → Set R := fun P => tR (κ P)
  have hwd : ∀ k k' : R, IsAtom (Ideal.span ({k} : Set R)) → IsAtom (Ideal.span ({k'} : Set R)) →
      tL k = tL k' → tR k = tR k' := by
    intro k k' hk hk' h
    ext y
    exact typeR_eq_of_typeL_eq hmi h24 hk hk' (fun z => by
      have := congrArg (z ∈ ·) h
      simpa [tL] using this) y
  -- Step 4: onto
  have hCG : ∀ Q ∈ C, ∃ P : A, G P = Q := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨T, hT, hmT⟩ := exists_isMaximal_coreR_eq h24 hm
    obtain ⟨f, hfT, -, hfix⟩ := exists_idem_mod_jacobson h24op T
    set r₀ : R := 1 - unop f with hr₀def
    have hr₀J : r₀ ∉ Ring.jacobson R := by
      intro h
      have h' : op r₀ ∈ T := Ring.jacobson_le_of_isMaximal T
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 h)
      apply hT.ne_top
      rw [Ideal.eq_top_iff_one]
      have := T.add_mem h' hfT
      simpa [r₀] using this
    have hr₀T : ∀ t ∈ T, r₀ * unop t ∈ Ring.jacobson R := by
      intro t ht
      have e : op (r₀ * unop t) = t - t * f := by
        apply unop_injective
        simp [r₀, sub_mul]
      rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, e]
      exact hfix t ht
    obtain ⟨p, -, hne⟩ : ∃ p ∈ s, x p * r₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hr₀J (hJ r₀ hcon)
    obtain ⟨c, hc⟩ := eq_mul_mul_of_isAtom hmi (hx p).isAtom hne
    set a := x p * r₀ with ha
    -- `r(a) = T`
    have hTa : T = leftAnnihilator ({op a} : Set Rᵐᵒᵖ) := by
      refine hT.eq_of_le (fun h => ?_) fun t ht => ?_
      · have : (1 : Rᵐᵒᵖ) ∈ leftAnnihilator ({op a} : Set Rᵐᵒᵖ) := h ▸ Submodule.mem_top
        simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, one_mul] at this
        exact hne (by simpa using this)
      · simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
        apply unop_injective
        simp only [unop_mul, unop_op, unop_zero, ha, mul_assoc]
        exact hxJ p _ (hr₀T t ht)
    have hmemT : ∀ t : Rᵐᵒᵖ, t ∈ T ↔ a * unop t = 0 := fun t => by
      rw [hTa]
      simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
      constructor
      · intro h; simpa using congrArg unop h
      · intro h; apply unop_injective; simpa using h
    let P : A := ⟨tL (x p), x p, (hx p).isAtom, rfl⟩
    refine ⟨P, ?_⟩
    have hGP : G P = tR (x p) := hwd _ _ (hκa P) (hx p).isAtom (hκ P).symm
    rw [hGP]
    ext y
    simp only [tR, Set.mem_ofPred_eq, hmT, hmemT, unop_mul, unop_op]
    constructor
    · intro hy r
      calc a * (unop r * y) = x p * (r₀ * unop r) * y := by rw [ha]; noncomm_ring
        _ = 0 := hy _
    · intro hy r
      calc x p * r * y = a * (unop (op (c * r)) * y) := by
            rw [unop_op]; conv_lhs => rw [hc]
            rw [ha]; noncomm_ring
        _ = 0 := hy _
  -- Step 5: counting
  have : Finite C := hCfin.to_subtype
  have : Finite A := (hCfin.subset hAC).to_subtype
  let ι : A → C := fun P => ⟨P.val, hAC P.property⟩
  have hι : Function.Injective ι := fun P Q h => Subtype.ext (congrArg Subtype.val h :)
  have hsec : ∀ Q : C, ∃ P : A, G P = Q.val := fun Q => hCG Q.val Q.property
  choose σ hσ using hsec
  have hσinj : Function.Injective σ := fun Q Q' h =>
    Subtype.ext (by rw [← hσ Q, ← hσ Q', h])
  have hιsurj : Function.Surjective ι :=
    (hι.bijective_of_nat_card_le (Nat.card_le_card_of_injective σ hσinj)).2
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨⟨_, k, hk, rfl⟩, hP⟩ := hιsurj ⟨{y | ∀ r, y * r ∈ m}, m, hm, rfl⟩
  have hP' : tL k = {y | ∀ r, y * r ∈ m} := congrArg Subtype.val hP
  obtain ⟨w, -, hw0, hw⟩ := exists_mem_span_leftAnn_eq h24 hm hk fun y => by
    have := congrArg (y ∈ ·) hP'
    simpa [tL] using this.symm
  exact ⟨w, hw0, fun y hy => (hw y).2 hy⟩

end PInjFcogKaschLeft

variable {R : Type u} [Ring R]

/-- **T_101114** (matching `T_101114/LOG.yaml`, side codes `2:95 ∧ 2:103 ⟹ 2:81`):
*left principally injective ∧ left finitely cogenerated ⟹ left Kasch.* -/
@[dart_ring_theorem]
theorem T_101114 : P_95.left R ∧ P_103.left R → P_81.left R :=
  fun ⟨hp, hfc⟩ => PInjFcogKaschLeft.P_81_left hp hfc

/-- **T_101114, mirror** (`3:95 ∧ 3:103 ⟹ 3:81`). -/
theorem T_101114_mirror : P_95.right R ∧ P_103.right R → P_81.right R :=
  fun ⟨hp, hfc⟩ => T_101114 (R := Rᵐᵒᵖ) ⟨hp, hfc⟩

end DartLean
