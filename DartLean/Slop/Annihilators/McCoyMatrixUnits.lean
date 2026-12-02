module

public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.RingTheorems.T_100262
public import DartLean.Slop.Radicals.AbelianPIRTwoPrimal
public import DartLean.Slop.Divisibility.PIRGoldieDecomposition
public import DartLean.Slop.Annihilators.McCoyTools
public import DartLean.Slop.ChainConditions.GoldieSemiprime

@[expose] public section

/-! # McCoy rings and matrix units (T_100698–T_100700)

* `McCoyMatrix.false_of_mul_self_eq_zero` — the engine of `ExchangeMcCoy.sq_eq_zero_quotient_jacobson`
  with its exchange-ring input abstracted: if `φ : R → S` is surjective, idempotents lift along `φ`,
  `1 + ker φ` consists of units, and `S` has `x² = 0` with `c x` a nonzero idempotent, then `R` is
  neither left nor right McCoy (Camillo–Nielsen's Peirce pair, lifted along `φ`).
* `McCoyMatrix.mem_jacobson_of_isNilpotent_of_P_49` (**T_100698 core**): in a Zorn ring that is left or
  right McCoy, `R ⧸ J` has no nonzero square-zero elements (`I₀` puts a nonzero idempotent `c x₀`
  into `R x₀` for `x₀ ∉ J`), so every nilpotent lies in `J`; with `J` nil, the nilpotents are `J`
  and `R` is NI (`P_33_of_P_49_of_P_156`).
* `McCoyMatrix.exists_matrixUnit_of_prime` (the part of Goldie's Theorem B used, left-handed): a
  prime principal left ideal ring with a nonzero square-zero element contains orthogonal
  equivalent idempotents.  Take a primitive idempotent `e`; if `T e` is essential then `e = 1`, `T`
  is Abelian and `AbelianPIR` gives a contradiction; otherwise primeness gives `0 ≠ b ∈ e T` with
  `T e ∩ T b = 0`, and writing `T e ⊕ T b ⊕ C' = T c'` (`c'` regular) as `1 = x₁ b₁ + x₂ b₂ + b₀`
  yields `b₁ x₁ e = e` (primitivity), `b₂ x₂ b₂ = b₂`, `b₂ x₁ b₁ = 0`.
* `McCoyMatrix.P_34_of_isPrincipalIdealRing_of_P_156` (**T_100699**): split `R ⧸ P(R)` into prime
  factors (`PIRSemiprimeSplit.exists_prime_split`); a nilpotent outside `P(R)` survives in some
  factor, whose matrix units, placed in one coordinate of `∏ R ⧸ P j`, lift along the nil kernel
  `P(R)` and refute McCoy.
* `McCoyMatrix.isReduced_of_P_11_of_P_86_left_of_P_156_right` (**T_100700**): in the semisimple
  classical left quotient ring `Q` a square-zero `a ≠ 0` gives a right-McCoy failure
  `(1 - E) + u t`, `E - u t`; clearing left denominators moves the pair into `R[t]`.
-/

universe u

namespace DartLean

namespace McCoyMatrix

open ExchangeMcCoy

variable {R : Type u} [Ring R]

/-- **Lifted Peirce pair.**  Let `φ : R → S` be surjective, with idempotents lifting along `φ` and
`1 + ker φ ⊆ units`.  If `x² = 0` in `S` and `c x` is a nonzero idempotent, then `R` is neither left
nor right McCoy. -/
theorem false_of_mul_self_eq_zero {S : Type*} [Ring S] (φ : R →+* S)
    (hφ : Function.Surjective φ)
    (hlift : ∀ b : S, IsIdempotentElem b → ∃ e : R, IsIdempotentElem e ∧ φ e = b)
    (hker : ∀ j : R, φ j = 0 → IsUnit (1 + j))
    (hmc : P_156.left R ∨ P_156.right R) {x c : S} (hy : x * x = 0)
    (hεI : IsIdempotentElem (c * x)) (hε0 : c * x ≠ 0) : False := by
  set ε := c * x with hε
  set s₁ := ε * c with hs₁
  have hs₁x : s₁ * x = ε := by rw [hs₁, mul_assoc, ← hε, hεI.eq]
  have hεs : ε * s₁ = s₁ := by rw [hs₁, ← mul_assoc, hεI.eq]
  have hεx : ε * x = 0 := by rw [hε, mul_assoc, hy, mul_zero]
  rcases hmc with hl | hr
  · -- left McCoy fails: `(ε, s₁ (1 - ε), x)`
    obtain ⟨E, u, v, hE, h1, h2, h3, hE0⟩ := lift_matrixUnit φ hφ hlift hker hεI
      (u := s₁ * (1 - ε)) (v := x) (by rw [← mul_assoc, hεs])
      (by rw [mul_assoc, sub_mul, one_mul, hεI.eq, sub_self, mul_zero])
      (by rw [mul_assoc, sub_mul, one_mul, hεx, sub_zero, hs₁x]) hε0
    exact not_P_156_left_of_matrixUnit hE h1 h2 h3 hE0 hl
  · -- right McCoy fails: `(h, (1 - h) s₁, x)` with `h = x s₁`, read in `Rᵐᵒᵖ`
    set h := x * s₁ with hh
    have hhI : h * h = h := by rw [hh, mul_assoc, ← mul_assoc s₁, hs₁x, hεs]
    have hh0 : h ≠ 0 := fun h0 => hε0 (by
      rw [← hεI.eq, ← hs₁x, mul_assoc, ← mul_assoc x, ← hh, h0, zero_mul, mul_zero])
    have hxh : x * h = 0 := by rw [hh, ← mul_assoc, hy, zero_mul]
    let φo : Rᵐᵒᵖ →+* Sᵐᵒᵖ := RingHom.op φ
    have hφo : Function.Surjective φo := fun b => ⟨MulOpposite.op (hφ b.unop).choose, by
      simp [φo, (hφ b.unop).choose_spec]⟩
    have hlifto : ∀ b : Sᵐᵒᵖ, IsIdempotentElem b →
        ∃ e : Rᵐᵒᵖ, IsIdempotentElem e ∧ φo e = b := fun b hb => by
      obtain ⟨e, he, hee⟩ := hlift b.unop (by
        change b.unop * b.unop = b.unop
        rw [← MulOpposite.unop_mul, hb.eq])
      exact ⟨MulOpposite.op e, by
        change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
        rw [← MulOpposite.op_mul, he.eq], by simp [φo, hee]⟩
    have hkero : ∀ j : Rᵐᵒᵖ, φo j = 0 → IsUnit (1 + j) := fun j hj => by
      have : φ j.unop = 0 := by
        simpa [φo] using congrArg MulOpposite.unop hj
      have hu := (hker j.unop this).op
      simpa using hu
    obtain ⟨E, u, v, hE, h1, h2, h3, hE0⟩ := lift_matrixUnit φo hφo hlifto hkero
      (ε := MulOpposite.op h) (u := MulOpposite.op ((1 - h) * s₁)) (v := MulOpposite.op x)
      (by change MulOpposite.op h * MulOpposite.op h = MulOpposite.op h
          rw [← MulOpposite.op_mul, hhI])
      (by rw [← MulOpposite.op_mul, mul_assoc, ← mul_assoc s₁, hs₁x, hεs])
      (by rw [← MulOpposite.op_mul, ← mul_assoc, mul_sub, mul_one, hhI, sub_self, zero_mul,
            MulOpposite.op_zero])
      (by rw [← MulOpposite.op_mul, ← mul_assoc, mul_sub, mul_one, hxh, sub_zero])
      (fun h0 => hh0 (MulOpposite.op_injective (by rw [h0, MulOpposite.op_zero])))
    exact not_P_156_left_of_matrixUnit (R := Rᵐᵒᵖ) hE h1 h2 h3 hE0 hr

/-- **T_100698 core.**  In a Zorn ring which is left or right McCoy, every nilpotent element lies in
the Jacobson radical. -/
theorem mem_jacobson_of_isNilpotent_of_P_49 (h49 : P_49 R) (hmc : P_156.left R ∨ P_156.right R)
    {x : R} (hx : IsNilpotent x) : x ∈ Ring.jacobson R := by
  obtain ⟨hI0, hnil⟩ := h49
  let φ : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have hkerN : ∀ y ∈ RingHom.ker φ, IsNilpotent y := fun y hy =>
    hnil y (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  have hlift : ∀ b : R ⧸ Ring.jacobson R, IsIdempotentElem b →
      ∃ e : R, IsIdempotentElem e ∧ φ e = b := fun b hb =>
    exists_isIdempotentElem_eq_of_ker_isNilpotent φ hkerN b (hφ b) hb
  have hker : ∀ j : R, φ j = 0 → IsUnit (1 + j) := fun j hj =>
    NCAdicCompletion.isUnit_one_add_of_mem_jacobson (Ideal.Quotient.eq_zero_iff_mem.mp hj)
  -- `R ⧸ J` has no nonzero square-zero elements
  have hsq : ∀ y : R ⧸ Ring.jacobson R, y * y = 0 → y = 0 := by
    intro y hy
    by_contra hy0
    obtain ⟨x₀, rfl⟩ := hφ y
    have hx₀ : x₀ ∉ Ring.jacobson R := fun h => hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    obtain ⟨e, he, heI, he0⟩ := hI0 (Ideal.span {x₀}) fun h =>
      hx₀ (h (Ideal.mem_span_singleton_self x₀))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp he
    have heJ : c * x₀ ∉ Ring.jacobson R := fun h =>
      he0 (heI.eq_zero_of_isNilpotent (hnil _ h))
    refine false_of_mul_self_eq_zero φ hφ hlift hker hmc (c := φ c) hy ?_ ?_
    · rw [← map_mul]; exact heI.map φ
    · rw [← map_mul]; exact fun h => heJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hred : IsReduced (R ⧸ Ring.jacobson R) := DartLean.DuoDistributive.isReduced_of_sq hsq
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hred.eq_zero _ (hx.map φ))

/-- **T_100698.**  A Zorn ring which is left or right McCoy is NI: its nilpotent elements are exactly
the (nil) Jacobson radical. -/
theorem P_33_of_P_49_of_P_156 (h49 : P_49 R) (hmc : P_156.left R ∨ P_156.right R) : P_33 R := by
  have hmem : ∀ x : R, IsNilpotent x ↔ x ∈ Ring.jacobson R := fun x =>
    ⟨mem_jacobson_of_isNilpotent_of_P_49 h49 hmc, h49.2 x⟩
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
  · rw [hmem] at ha hb ⊢; exact (Ring.jacobson R).add_mem ha hb
  · rw [hmem] at ha ⊢; exact (Ring.jacobson R).mul_mem_left r ha
  · rw [hmem] at ha ⊢; exact (Ring.jacobson R).mul_mem_right r ha

/-! ### Principal left ideal rings (T_100699) -/

section PIR

variable {T : Type*} [Ring T] [IsPrincipalIdealRing T]

/-- In a semiprime principal left ideal ring every left ideal `L` has a complement `C` with
`L ⊕ C = T c`, `c` regular (Goldie's regular-element theorem). -/
theorem exists_compl_span (hsp : P_11 T) (L : Ideal T) :
    ∃ (C : Ideal T) (c : T), Disjoint L C ∧ L ⊔ C = Ideal.span {c} ∧
      (∀ y, y * c = 0 → y = 0) ∧ (∀ y, c * y = 0 → y = 0) := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential L
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (L ⊔ C)).principal
  have hnoeth : IsNoetherianRing T := inferInstance
  have hwf : WellFoundedGT (Submodule T T) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing hnoeth
  have hacc : WellFoundedGT {J : Ideal T // ∃ X : Set T, J = leftAnnihilator X} := inferInstance
  have hdim : HasFiniteUniformDimension T T := hasFiniteUniformDimension_of_wellFoundedGT hwf
  obtain ⟨d, hdmem, hdreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsp hnoeth hess
  rw [hc] at hdmem
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hdmem
  have hcreg := (GoldieBezout.mem_nonZeroDivisors_of_mul hsp hacc hdim hdreg).2
  exact ⟨C, c, hdisj, hc, hcreg.2, hcreg.1⟩

omit [IsPrincipalIdealRing T] in
/-- A left Noetherian nontrivial ring has a primitive idempotent `e ≠ 0`: the only idempotents of
`e T e` are `0` and `e`. -/
theorem exists_primitive [IsNoetherianRing T] [Nontrivial T] :
    ∃ e : T, IsIdempotentElem e ∧ e ≠ 0 ∧
      ∀ f : T, IsIdempotentElem f → e * f = f → f * e = f → f = 0 ∨ f = e := by
  have hwf : WellFoundedGT (Ideal T) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  let s : Set (Ideal T) :=
    {I | ∃ e : T, IsIdempotentElem e ∧ e ≠ 0 ∧ I = Ideal.span {1 - e}}
  obtain ⟨I, ⟨e, he, he0, rfl⟩, hmax⟩ :=
    (wellFounded_gt (α := Ideal T)).has_min s ⟨_, 1, IsIdempotentElem.one, one_ne_zero, rfl⟩
  refine ⟨e, he, he0, fun f hf hef hfe => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hf0, hfe'⟩ := hcon
  have hee : e * e = e := he.eq
  have hff : f * f = f := hf.eq
  have hidem : IsIdempotentElem (e - f) := by
    change (e - f) * (e - f) = e - f
    rw [sub_mul, mul_sub, mul_sub, hee, hef, hfe, hff]; abel
  have hne : e - f ≠ 0 := fun h => hfe' (sub_eq_zero.mp h).symm
  apply hmax _ ⟨e - f, hidem, hne, rfl⟩
  refine lt_of_le_of_ne ?_ fun h => ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Ideal.mem_span_singleton'.mpr ⟨1 - e, ?_⟩
    calc (1 - e) * (1 - (e - f)) = 1 - e - e + e * e + f - e * f := by noncomm_ring
      _ = 1 - e := by rw [hee, hef]; abel
  · have hfmem : f ∈ Ideal.span {1 - (e - f)} :=
      Ideal.mem_span_singleton'.mpr ⟨f, by rw [mul_sub, mul_one, mul_sub, hfe, hff]; abel⟩
    rw [← h] at hfmem
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hfmem
    apply hf0
    rw [← hfe, ← ha, mul_assoc, sub_mul, one_mul, hee, sub_self, mul_zero]

/-- **Goldie's Theorem B, the part used here.**  A prime principal left ideal ring with a nonzero
square-zero element has `X² = 0` and `Y X` a nonzero idempotent (a pair of orthogonal equivalent
idempotents, as in a matrix ring `Mₙ(D)` with `n ≥ 2`). -/
theorem exists_matrixUnit_of_prime
    (hprime : ∀ x y : T, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0) {y : T} (hy0 : y ≠ 0)
    (hyy : y * y = 0) : ∃ X Y : T, X * X = 0 ∧ IsIdempotentElem (Y * X) ∧ Y * X ≠ 0 := by
  have hsp : P_11 T := fun a ha => (hprime a a ha).elim id id
  have : Nontrivial T := ⟨⟨y, 0, hy0⟩⟩
  obtain ⟨e, he, he0, hprim⟩ := exists_primitive (T := T)
  have hee : e * e = e := he.eq
  obtain ⟨C, c, hdisj, hc, hcl, hcr⟩ := exists_compl_span hsp (Ideal.span {e})
  by_cases hC : C = ⊥
  · -- `T e` is essential, so `e = 1` and `T` is Abelian: contradiction
    exfalso
    rw [hC, sup_bot_eq] at hc
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp
      (hc ▸ Ideal.mem_span_singleton_self c : c ∈ Ideal.span {e})
    have he1 : e = 1 := by
      have : c * (1 - e) = 0 := by rw [← ht, mul_assoc, mul_sub, mul_one, hee, sub_self, mul_zero]
      exact (sub_eq_zero.mp (hcr _ this)).symm
    have hab : P_40 T := fun f hf x => by
      rcases hprim f hf (by rw [he1, one_mul]) (by rw [he1, mul_one]) with h | h
      · rw [h, zero_mul, mul_zero]
      · rw [h, he1, one_mul, mul_one]
    exact hy0 (AbelianPIR.eq_zero_of_mul_self_eq_zero hsp hab hyy)
  obtain ⟨z, hzC, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨t, ht⟩ : ∃ t, e * t * z ≠ 0 := by
    by_contra h
    push Not at h
    exact (hprime e z h).elim he0 hz0
  set b := e * t * z with hb
  have hbC : b ∈ C := C.smul_mem (e * t) hzC
  have heb : e * b = b := by rw [hb, ← mul_assoc, ← mul_assoc, hee]
  have hdisjeb : Disjoint (Ideal.span {e}) (Ideal.span {b}) :=
    hdisj.mono_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hbC)
  obtain ⟨C', c', hdisj', hc', hcl', -⟩ :=
    exists_compl_span hsp (Ideal.span {e} ⊔ Ideal.span {b})
  have hspan : ∀ w, w ∈ Ideal.span {e} ⊔ Ideal.span {b} ⊔ C' → ∃ r, r * c' = w := fun w hw => by
    rw [hc'] at hw
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨r, hr⟩
  obtain ⟨b₁, hb₁⟩ := hspan e (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Ideal.mem_span_singleton_self e)))
  obtain ⟨b₂, hb₂⟩ := hspan b (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Ideal.mem_span_singleton_self b)))
  have hc'mem : c' ∈ Ideal.span {e} ⊔ Ideal.span {b} ⊔ C' := by
    rw [hc']; exact Ideal.mem_span_singleton_self c'
  obtain ⟨u, hu, w₀, hw₀, huw⟩ := Submodule.mem_sup.mp hc'mem
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Submodule.mem_sup.mp hu
  obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton'.mp hu₁
  obtain ⟨x₂, rfl⟩ := Ideal.mem_span_singleton'.mp hu₂
  obtain ⟨b₀, hb₀⟩ := hspan w₀ (Submodule.mem_sup_right hw₀)
  -- `1 = x₁ b₁ + x₂ b₂ + b₀`
  have h1 : x₁ * b₁ + x₂ * b₂ + b₀ = 1 := by
    have : (x₁ * b₁ + x₂ * b₂ + b₀ - 1) * c' = 0 := by
      rw [sub_mul, add_mul, add_mul, mul_assoc, mul_assoc, hb₁, hb₂, hb₀, one_mul, hu₁₂, huw,
        sub_self]
    exact sub_eq_zero.mp (hcl' _ this)
  -- independence of `T b₁, T b₂, T b₀`
  have hind : ∀ y₁ y₂ y₀ : T, y₁ * b₁ + y₂ * b₂ + y₀ * b₀ = 0 →
      y₁ * b₁ = 0 ∧ y₂ * b₂ = 0 := by
    intro y₁ y₂ y₀ hy
    have hy' : y₁ * e + y₂ * b + y₀ * w₀ = 0 := by
      rw [← hb₁, ← hb₂, ← hb₀, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, hy,
        zero_mul]
    have hv : y₁ * e + y₂ * b = 0 := by
      have hmem1 : y₁ * e + y₂ * b ∈ Ideal.span {e} ⊔ Ideal.span {b} :=
        Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e))
          (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))
      have hmem2 : y₁ * e + y₂ * b ∈ C' := by
        rw [eq_neg_of_add_eq_zero_left hy']; exact C'.neg_mem (C'.smul_mem y₀ hw₀)
      exact (Submodule.disjoint_def.mp hdisj') _ hmem1 hmem2
    have hv1 : y₁ * e = 0 := by
      have hmem2 : y₁ * e ∈ Ideal.span {b} := by
        rw [eq_neg_of_add_eq_zero_left hv]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))
      exact (Submodule.disjoint_def.mp hdisjeb) _
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)) hmem2
    have hv2 : y₂ * b = 0 := by rw [hv1, zero_add] at hv; exact hv
    refine ⟨hcl' _ ?_, hcl' _ ?_⟩
    · rw [mul_assoc, hb₁, hv1]
    · rw [mul_assoc, hb₂, hv2]
  have hexpand : ∀ a : T, (a * x₁ - 1) * b₁ + a * x₂ * b₂ + a * b₀ = a - b₁ := by
    intro a
    calc (a * x₁ - 1) * b₁ + a * x₂ * b₂ + a * b₀ = a * (x₁ * b₁ + x₂ * b₂ + b₀) - b₁ := by noncomm_ring
      _ = a - b₁ := by rw [h1, mul_one]
  have hexpand2 : ∀ a : T, a * x₁ * b₁ + (a * x₂ - 1) * b₂ + a * b₀ = a - b₂ := by
    intro a
    calc a * x₁ * b₁ + (a * x₂ - 1) * b₂ + a * b₀ = a * (x₁ * b₁ + x₂ * b₂ + b₀) - b₂ := by noncomm_ring
      _ = a - b₂ := by rw [h1, mul_one]
  -- the relations
  have hA0 : b₁ * x₁ * b₁ = b₁ := by
    have := (hind _ _ _ ((hexpand b₁).trans (sub_self b₁))).1
    rwa [sub_mul, one_mul, sub_eq_zero] at this
  have hC : b₂ * x₁ * b₁ = 0 := (hind _ _ _ ((hexpand2 b₂).trans (sub_self b₂))).1
  have hB : b₂ * x₂ * b₂ = b₂ := by
    have := (hind _ _ _ ((hexpand2 b₂).trans (sub_self b₂))).2
    rwa [sub_mul, one_mul, sub_eq_zero] at this
  have heb₁ : e * b₁ = b₁ := by
    have : (e * b₁ - b₁) * c' = 0 := by rw [sub_mul, mul_assoc, hb₁, hee, sub_self]
    exact sub_eq_zero.mp (hcl' _ this)
  have hD : e * b₂ = b₂ := by
    have : (e * b₂ - b₂) * c' = 0 := by rw [sub_mul, mul_assoc, hb₂, heb, sub_self]
    exact sub_eq_zero.mp (hcl' _ this)
  have hb₁0 : b₁ ≠ 0 := fun h => he0 (by rw [← hb₁, h, zero_mul])
  have hb₂0 : b₂ ≠ 0 := fun h => ht (by rw [← hb₂, h, zero_mul])
  -- `f₁ = b₁ x₁ e` is a nonzero idempotent of `e T e`, so it is `e`
  have hA : b₁ * x₁ * e = e := by
    have hf : IsIdempotentElem (b₁ * x₁ * e) := by
      change b₁ * x₁ * e * (b₁ * x₁ * e) = b₁ * x₁ * e
      rw [show b₁ * x₁ * e * (b₁ * x₁ * e) = b₁ * x₁ * (e * b₁) * x₁ * e by noncomm_ring,
        heb₁, hA0]
    rcases hprim _ hf (by rw [← mul_assoc, ← mul_assoc, heb₁])
      (by rw [mul_assoc, hee]) with h | h
    · exfalso
      apply hb₁0
      calc b₁ = b₁ * x₁ * (e * b₁) := by rw [heb₁, hA0]
        _ = b₁ * x₁ * e * b₁ := by noncomm_ring
        _ = 0 := by rw [h, zero_mul]
    · exact h
  have hXE : x₁ * e * b₂ = x₁ * e * b₂ * (x₂ * b₂) := by
    rw [show x₁ * e * b₂ * (x₂ * b₂) = x₁ * e * (b₂ * x₂ * b₂) by noncomm_ring, hB]
  have hEX : x₁ * e * b₂ = x₁ * b₁ * (x₁ * e * b₂) := by
    rw [show x₁ * b₁ * (x₁ * e * b₂) = x₁ * (b₁ * x₁ * e) * b₂ by noncomm_ring, hA]
  have hYX : x₂ * e * b₁ * (x₁ * e * b₂) = x₂ * b₂ := by
    rw [show x₂ * e * b₁ * (x₁ * e * b₂) = x₂ * e * (b₁ * x₁ * e) * b₂ by noncomm_ring, hA,
      show x₂ * e * e * b₂ = x₂ * (e * e * b₂) by noncomm_ring, hee, hD]
  refine ⟨x₁ * e * b₂, x₂ * e * b₁, ?_, ?_, ?_⟩
  · calc x₁ * e * b₂ * (x₁ * e * b₂)
        = x₁ * e * b₂ * (x₂ * b₂) * (x₁ * b₁ * (x₁ * e * b₂)) := by rw [← hXE, ← hEX]
      _ = x₁ * e * b₂ * x₂ * (b₂ * x₁ * b₁) * (x₁ * e * b₂) := by noncomm_ring
      _ = 0 := by rw [hC, mul_zero, zero_mul]
  · rw [hYX]
    change x₂ * b₂ * (x₂ * b₂) = x₂ * b₂
    rw [show x₂ * b₂ * (x₂ * b₂) = x₂ * (b₂ * x₂ * b₂) by noncomm_ring, hB]
  · rw [hYX]
    intro h
    apply hb₂0
    rw [← hB, mul_assoc, h, mul_zero]

/-- A nonzero nilpotent element yields a nonzero square-zero element. -/
theorem exists_mul_self_eq_zero {S : Type*} [Ring S] {y : S} (hy : IsNilpotent y) (hy0 : y ≠ 0) :
    ∃ z : S, z ≠ 0 ∧ z * z = 0 := by
  classical
  set m := Nat.find hy with hm
  have hspec : y ^ m = 0 := Nat.find_spec hy
  have hm0 : m ≠ 0 := fun h => hy0 (by rw [← mul_one y, ← pow_zero y, ← h, hspec, mul_zero])
  have hm1 : m ≠ 1 := fun h => hy0 (by rw [← pow_one y, ← h, hspec])
  refine ⟨y ^ (m - 1), Nat.find_min hy (by omega), ?_⟩
  rw [← pow_add]
  exact pow_eq_zero_of_le (by omega) hspec

/-- **T_100699 core.**  In a principal left ideal ring which is left or right McCoy, every nilpotent
lies in the prime radical. -/
theorem mem_primeRadical_of_isNilpotent_of_P_156 [IsPrincipalIdealRing R]
    (hmc : P_156.left R ∨ P_156.right R) {x : R} (hx : IsNilpotent x) : x ∈ primeRadical R := by
  classical
  by_contra hxS
  set S := (primeRadical R).asIdeal with hSdef
  have hS : S ≠ ⊤ := fun h => hxS (TwoSidedIdeal.mem_asIdeal.mp (by
    rw [← hSdef, h]; exact Submodule.mem_top))
  have hsemi : ∀ y, (∀ r, y * r * y ∈ S) → y ∈ S := fun y hy => by
    rw [TwoSidedIdeal.mem_asIdeal, mem_primeRadical]
    intro P hP
    exact (hP.2 y y fun r => mem_primeRadical.mp (TwoSidedIdeal.mem_asIdeal.mp (hy r)) P hP).elim
      id id
  obtain ⟨k, P, hP2, -, -, hPprime, hcom, hinf⟩ :=
    PIRSemiprimeSplit.exists_prime_split S hS hsemi
  have : ∀ j, (P j).IsTwoSided := hP2
  obtain ⟨i, hxi⟩ : ∃ i, x ∉ P i := by
    by_contra h
    push Not at h
    apply hxS
    have hmem : x ∈ ⨅ j, P j := Submodule.mem_iInf _ |>.mpr h
    rw [hinf] at hmem
    exact TwoSidedIdeal.mem_asIdeal.mp hmem
  -- the prime factor `R ⧸ P i`
  have : IsPrincipalIdealRing (R ⧸ P i) := IsPrincipalIdealRing.of_surjective
    (Ideal.Quotient.mk (P i)) Ideal.Quotient.mk_surjective
  have hprime : ∀ X Y : R ⧸ P i, (∀ r, X * r * Y = 0) → X = 0 ∨ Y = 0 := by
    intro X Y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective X
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective Y
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    exact hPprime i a b fun r => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]; exact h _
  have hy0 : Ideal.Quotient.mk (P i) x ≠ 0 := fun h => hxi (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨z, hz0, hzz⟩ := exists_mul_self_eq_zero (hx.map (Ideal.Quotient.mk (P i))) hy0
  obtain ⟨X, Y, hXX, hYX, hYX0⟩ := exists_matrixUnit_of_prime hprime hz0 hzz
  -- the Chinese remainder map `R → ∏ R ⧸ P j`, with nil kernel `S`
  let φ : R →+* ∀ j, R ⧸ P j := RingHom.pi fun j => Ideal.Quotient.mk (P j)
  have hφ : Function.Surjective φ := fun g => by
    obtain ⟨w, hw⟩ := PIRGoldieDecomposition.quotientInfToPiQuotient_surjective P hcom g
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨r, hw⟩
  have hkerS : ∀ j : R, φ j = 0 → j ∈ S := fun j hj => by
    rw [← hinf, Submodule.mem_iInf]
    intro l
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hj l)
  have hkerN : ∀ j ∈ RingHom.ker φ, IsNilpotent j := fun j hj =>
    isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp (hkerS j hj))
  have hlift : ∀ b : (∀ j, R ⧸ P j), IsIdempotentElem b → ∃ e : R, IsIdempotentElem e ∧ φ e = b :=
    fun b hb => exists_isIdempotentElem_eq_of_ker_isNilpotent φ hkerN b (hφ b) hb
  have hker : ∀ j : R, φ j = 0 → IsUnit (1 + j) := fun j hj => (hkerN j hj).isUnit_one_add
  refine false_of_mul_self_eq_zero φ hφ hlift hker hmc (x := (Pi.single i X : ∀ j, R ⧸ P j))
    (c := (Pi.single i Y : ∀ j, R ⧸ P j))
    ?_ ?_ ?_
  · rw [← Pi.single_mul, hXX, Pi.single_zero]
  · change (Pi.single i Y : ∀ j, R ⧸ P j) * Pi.single i X * (Pi.single i Y * Pi.single i X) = _
    rw [← Pi.single_mul, ← Pi.single_mul, hYX.eq]
  · rw [← Pi.single_mul]
    intro h
    exact hYX0 (by simpa using congrFun h i)

/-- **T_100699.**  A principal left ideal ring which is left or right McCoy is 2-primal. -/
theorem P_34_of_isPrincipalIdealRing_of_P_156 [IsPrincipalIdealRing R]
    (hmc : P_156.left R ∨ P_156.right R) : P_34 R := by
  have hmem : ∀ x : R, IsNilpotent x ↔ x ∈ primeRadical R := fun x =>
    ⟨mem_primeRadical_of_isNilpotent_of_P_156 hmc, isNilpotent_of_mem_primeRadical⟩
  have hNI : P_33 R := by
    refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
    · rw [hmem] at ha hb ⊢; exact (primeRadical R).add_mem ha hb
    · rw [hmem] at ha ⊢; exact (primeRadical R).mul_mem_left r a ha
    · rw [hmem] at ha ⊢; exact (primeRadical R).mul_mem_right a r ha
  exact NITwoPrimal.P_34_of_P_33 hNI fun P hP x hx => primeRadical_le hP ((hmem x).mp hx)

end PIR

/-! ### Semiprime left Goldie rings (T_100700) -/

section Goldie

open Polynomial OreLocalization

/-- The left Ore set of regular elements of a semiprime left Goldie ring (`Goldie.exists_ore`). -/
@[instance_reducible] noncomputable def goldieOreSet (hsemi : P_11 R) (h86 : P_86.left R) :
    OreSet (nonZeroDivisors R) where
  ore_right_cancel r₁ r₂ s hs := by
    refine ⟨1, ?_⟩
    have hzero : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
    have hr : r₁ = r₂ := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ hzero)
    rw [hr]
  oreNum r s := (Goldie.exists_ore hsemi h86.2 h86.1 r s).choose_spec.choose
  oreDenom r s := (Goldie.exists_ore hsemi h86.2 h86.1 r s).choose
  ore_eq r s := (Goldie.exists_ore hsemi h86.2 h86.1 r s).choose_spec.choose_spec

/-- Two elements of the classical quotient ring have a common left denominator. -/
theorem exists_common_denom [OreSet (nonZeroDivisors R)]
    (q₁ q₂ : OreLocalization (nonZeroDivisors R) R) :
    ∃ (S : nonZeroDivisors R) (a₁ a₂ : R), GoldieQuotient.ι (S : R) * q₁ = GoldieQuotient.ι a₁ ∧
      GoldieQuotient.ι (S : R) * q₂ = GoldieQuotient.ι a₂ := by
  obtain ⟨r₁, s₁, h₁⟩ := GoldieQuotient.exists_mul_eq q₁
  obtain ⟨r₂, s₂, h₂⟩ := GoldieQuotient.exists_mul_eq (GoldieQuotient.ι (s₁ : R) * q₂)
  refine ⟨s₂ * s₁, s₂ * r₁, r₂, ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, mul_assoc, h₁, map_mul]
  · rw [Submonoid.coe_mul, map_mul, mul_assoc, h₂]

/-- **T_100700 core.**  A semiprime left Goldie ring which is right McCoy is reduced.  In the
semisimple quotient ring `Q`, a square-zero `x = a ≠ 0` gives a right-McCoy failure
`(1 - E) + u t`, `E - u t` (Camillo–Nielsen's Peirce pair); clearing left denominators moves it
into `R[t]`. -/
theorem isReduced_of_P_11_of_P_86_left_of_P_156_right (hsemi : P_11 R) (h86 : P_86.left R)
    (h156 : P_156.right R) : IsReduced R := by
  refine DartLean.DuoDistributive.isReduced_of_sq fun a ha => ?_
  by_contra ha0
  have : OreSet (nonZeroDivisors R) := goldieOreSet hsemi h86
  have hss : IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R) :=
    GoldieSemiprime.isSemisimpleRing_oreLocalization hsemi h86
  set ι := (GoldieQuotient.ι : R →+* OreLocalization (nonZeroDivisors R) R) with hιdef
  have hι : Function.Injective ι := GoldieQuotient.ι_injective
  set x := ι a with hxdef
  have hx0 : x ≠ 0 := fun h => ha0 (hι (by rw [← hxdef, h, map_zero]))
  have hxx : x * x = 0 := by rw [hxdef, ← map_mul, ha, map_zero]
  -- an idempotent generator `c x` of `Q x`
  obtain ⟨K, hK⟩ := exists_isCompl
    (Ideal.span {x} : Submodule (OreLocalization (nonZeroDivisors R) R) _)
  obtain ⟨h, hh, k, hk, hhk⟩ := Submodule.mem_sup.mp
    (hK.codisjoint.eq_top ▸ Submodule.mem_top : (1 : OreLocalization (nonZeroDivisors R) R) ∈ _)
  have hfix : ∀ y ∈ Ideal.span {x}, y * h = y := fun y hy => by
    have hyk : y * k = 0 := by
      have h1 : y * k ∈ K := K.smul_mem y hk
      have h2 : y * k ∈ Ideal.span {x} := by
        rw [show y * k = y - y * h by rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hhk, mul_one]]
        exact Submodule.sub_mem _ hy (Ideal.mul_mem_left _ y hh)
      exact (Submodule.disjoint_def.mp hK.disjoint) _ h2 h1
    calc y * h = y * (h + k) := by rw [mul_add, hyk, add_zero]
      _ = y := by rw [hhk, mul_one]
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hh
  have hεI : c * x * (c * x) = c * x := hfix _ hh
  have hε0 : c * x ≠ 0 := fun h0 => hx0 (by
    rw [← hfix x (Ideal.mem_span_singleton_self x), h0, mul_zero])
  -- Peirce data `E = x s₁`, `u = (1 - E) s₁`, `v = x`
  set ε := c * x with hε
  set s₁ := ε * c with hs₁
  have hs₁x : s₁ * x = ε := by rw [hs₁, mul_assoc, ← hε, hεI]
  have hεs : ε * s₁ = s₁ := by rw [hs₁, ← mul_assoc, hεI]
  set E := x * s₁ with hE
  have hEE : E * E = E := by rw [hE, mul_assoc, ← mul_assoc s₁, hs₁x, hεs]
  have hE0 : E ≠ 0 := fun h0 => hε0 (by
    rw [← hεI, ← hs₁x, mul_assoc, ← mul_assoc x, ← hE, h0, zero_mul, mul_zero])
  have hxE : x * E = 0 := by rw [hE, ← mul_assoc, hxx, zero_mul]
  set u := (1 - E) * s₁ with hu
  have huE : u * E = u := by rw [hu, hE, mul_assoc, ← mul_assoc s₁, hs₁x, hεs]
  have hEu : E * u = 0 := by rw [hu, ← mul_assoc, mul_sub, mul_one, hEE, sub_self, zero_mul]
  have hxu : x * u = E := by rw [hu, ← mul_assoc, mul_sub, mul_one, hxE, sub_zero]
  have hu0 : u ≠ 0 := fun h0 => hE0 (by rw [← hxu, h0, mul_zero])
  -- clearing denominators
  obtain ⟨S, B₀, B₁', hB₀, hB₁⟩ := exists_common_denom E u
  obtain ⟨σ, hσ⟩ := GoldieQuotient.isUnit_ι S
  obtain ⟨W, A₀, A₁, hA₀, hA₁⟩ := exists_common_denom
    ((1 - E) * (↑σ⁻¹ : OreLocalization (nonZeroDivisors R) R))
    (u * (↑σ⁻¹ : OreLocalization (nonZeroDivisors R) R))
  obtain ⟨ω, hω⟩ := GoldieQuotient.isUnit_ι W
  rw [← hσ] at hB₀ hB₁
  rw [← hω] at hA₀ hA₁
  set f₀ : R[X] := C A₀ + C A₁ * X with hf₀
  set g₀ : R[X] := C B₀ + C (-B₁') * X with hg₀
  have hcoef1 : ∀ p q : R, (C p + C q * X).coeff 1 = q := fun p q => by simp [coeff_C]
  have hcoef0 : ∀ p q : R, (C p + C q * X).coeff 0 = p := fun p q => by simp [coeff_C]
  have hA₁0 : A₁ ≠ 0 := fun h0 => hu0 (by
    rw [h0, map_zero] at hA₁
    have h2 := (ω.isUnit.mul_right_eq_zero).mp hA₁
    rw [← mul_one u, ← σ.inv_mul, ← mul_assoc, h2, zero_mul])
  have hB₁0 : -B₁' ≠ 0 := fun h0 => hu0 (by
    rw [neg_eq_zero] at h0
    rw [h0, map_zero] at hB₁
    exact (σ.isUnit.mul_right_eq_zero).mp hB₁)
  have hf : f₀ ≠ 0 := fun h0 => hA₁0 (by rw [← hcoef1 A₀ A₁, ← hf₀, h0, coeff_zero])
  have hg : g₀ ≠ 0 := fun h0 => hB₁0 (by rw [← hcoef1 B₀ (-B₁'), ← hg₀, h0, coeff_zero])
  have hσσ : (↑σ⁻¹ : OreLocalization (nonZeroDivisors R) R) * ↑σ = 1 := σ.inv_mul
  have hfg : f₀ * g₀ = 0 := by
    rw [hf₀, hg₀, T100262.linear_mul_linear]
    have e0 : A₀ * B₀ = 0 := hι (by
      rw [map_mul, ← hA₀, ← hB₀, map_zero,
        show ↑ω * ((1 - E) * ↑σ⁻¹) * (↑σ * E) = ↑ω * (1 - E) * (↑σ⁻¹ * ↑σ) * E by noncomm_ring,
        hσσ, mul_one, mul_assoc, sub_mul, one_mul, hEE, sub_self, mul_zero])
    have e1 : A₀ * -B₁' + A₁ * B₀ = 0 := hι (by
      rw [map_add, map_mul, map_mul, map_neg, ← hA₀, ← hA₁, ← hB₀, ← hB₁, map_zero,
        show ↑ω * ((1 - E) * ↑σ⁻¹) * -(↑σ * u) + ↑ω * (u * ↑σ⁻¹) * (↑σ * E) =
          ↑ω * ((u * (↑σ⁻¹ * ↑σ) * E) - (1 - E) * (↑σ⁻¹ * ↑σ) * u) by noncomm_ring,
        hσσ, mul_one, mul_one, huE, sub_mul, one_mul, hEu, sub_zero, sub_self, mul_zero])
    have e2 : A₁ * -B₁' = 0 := hι (by
      rw [map_mul, map_neg, ← hA₁, ← hB₁, map_zero,
        show ↑ω * (u * ↑σ⁻¹) * -(↑σ * u) = -(↑ω * u * (↑σ⁻¹ * ↑σ) * u) by noncomm_ring,
        hσσ, mul_one, mul_assoc, ← huE, mul_assoc, ← mul_assoc E, hEu, zero_mul, mul_zero,
        mul_zero, neg_zero])
    rw [e0, e1, e2]; simp
  refine McCoy.not_right_of_no_right_annihilator hf hg hfg (fun r hr => ?_) h156
  have h0 : A₀ * r = 0 := by simpa [hf₀, coeff_C] using hr 0
  have h1 : A₁ * r = 0 := by simpa [hf₀, coeff_C] using hr 1
  set q := (↑σ⁻¹ : OreLocalization (nonZeroDivisors R) R) * ι r with hq
  have hq0 : (1 - E) * q = 0 := by
    have := congrArg ι h0
    rw [map_mul, ← hA₀, map_zero, mul_assoc, mul_assoc, ← hq] at this
    exact (ω.isUnit.mul_right_eq_zero).mp this
  have hq1 : u * q = 0 := by
    have := congrArg ι h1
    rw [map_mul, ← hA₁, map_zero, mul_assoc, mul_assoc, ← hq] at this
    exact (ω.isUnit.mul_right_eq_zero).mp this
  have hqz : q = 0 := by
    have hEq : E * q = q := by rw [sub_mul, one_mul, sub_eq_zero] at hq0; exact hq0.symm
    rw [← hEq, ← hxu, mul_assoc, hq1, mul_zero]
  apply hι
  rw [map_zero]
  calc ι r = ↑σ * q := by rw [hq, ← mul_assoc, σ.mul_inv, one_mul]
    _ = 0 := by rw [hqz, mul_zero]

end Goldie

end McCoyMatrix

end DartLean
