module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import DartLean.Slop.Rings.R_31.Op
public import DartLean.Slop.Rings.R_31.PrimitiveWitness

@[expose] public section

namespace DartLean

universe u

/-! # The two-sided ideals of `RING_000031`: `0`, `U` and `R`

Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics **44**, Pitman
(1980), Example 1.36, p. 29: the ideals of `R = KS/cKS` are exactly `0`, `U = span{t ∈ T, t ≠ 1}`
and `R`, and `R/U ≅ K`.

Here `U` is the kernel of the **augmentation** `R_31.aug : R →ₐ[K] K`, the coefficient of the
basis element `1` (a ring map because `st = 1` in `S` forces `s = t = 1`).  The engine is
`R_31.sub_algebraMap_aug_mem`: for every nonzero two-sided ideal `I` and every `x`,
`x - aug(x) ∈ I` — every basis element `s ≠ 1` is a sandwich `a y b` of any nonzero `y ∈ I`
(`exists_mul_mul_eq_basisElem`).
-/

namespace R_31

open AnalyticTrans

variable {prm : Param.{u}}

theorem eq_one_of_valP_eq {s : S prm} (h : valP s = prm.p) : s = 1 :=
  valP_injective (by rw [h, valP_one])

theorem p_lt_valP_of_ne_one {s : S prm} (h : s ≠ 1) : prm.p < valP s :=
  lt_of_le_of_ne (p_le_valP s) fun e => h (eq_one_of_valP_eq e.symm)

/-- In `S`, `s t = 1` forces `s = 1`. -/
theorem eq_one_of_mul_eq_one {s t : S prm} (h : s * t = 1) : s = 1 := by
  apply eq_one_of_valP_eq
  have h1 : valP (s * t) = prm.p := by rw [h, valP_one]
  rw [valP_mul] at h1
  have h2 : (s : AnalyticTrans) prm.p ≤ (s : AnalyticTrans) (valP t) :=
    AnalyticTrans.le_iff_le.2 (p_le_valP t)
  have := p_le_valP s
  rw [valP_def] at this ⊢
  linarith

variable (prm) in
/-- The indicator of `1` on `S`, a monoid hom `S → K`. -/
noncomputable def augMon : S prm →* prm.K where
  toFun s := by classical exact if s = 1 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    classical
    by_cases ha : a = 1
    · subst ha; simp
    · have hab : a * b ≠ 1 := fun h => ha (eq_one_of_mul_eq_one h)
      simp [ha, hab]

theorem augMon_apply (s : S prm) [Decidable (s = 1)] :
    augMon prm s = if s = 1 then 1 else 0 := by
  simp only [augMon, MonoidHom.coe_mk, OneHom.coe_mk]
  congr

theorem cS_ne_one : cS prm ≠ 1 := fun h => cS_notMem_T (h ▸ one_mem_T)

variable (prm) in
/-- **The augmentation** `R → K`: the coefficient of the basis element `1`. -/
noncomputable def aug : R_31 prm →ₐ[prm.K] prm.K :=
  Ideal.Quotient.liftₐ (cKS prm) (MonoidAlgebra.lift prm.K prm.K (S prm) (augMon prm))
    (cKS_le_ker prm _ (by
      classical
      rw [cAlg, MonoidAlgebra.lift_single, one_smul, augMon_apply]
      simp [cS_ne_one]))

theorem aug_mk (f : KS prm) :
    aug prm (mk prm f) = MonoidAlgebra.lift prm.K prm.K (S prm) (augMon prm) f := rfl

theorem aug_basisElem (s : S prm) [Decidable (s = 1)] :
    aug prm (basisElem prm s) = if s = 1 then 1 else 0 := by
  rw [basisElem, aug_mk, MonoidAlgebra.lift_single, one_smul, augMon_apply]

theorem aug_basisElem_of_ne {s : S prm} (h : s ≠ 1) : aug prm (basisElem prm s) = 0 := by
  classical
  rw [aug_basisElem]
  simp [h]

theorem mk_single (s : S prm) (r : prm.K) :
    mk prm (MonoidAlgebra.single s r) = algebraMap prm.K (R_31 prm) r * basisElem prm s := by
  have h : (MonoidAlgebra.single s r : KS prm) =
      algebraMap prm.K (KS prm) r * MonoidAlgebra.single s 1 := by
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.single_mul_single,
      one_mul, mul_one]
    simp
  rw [h, map_mul, basisElem]
  rfl

/-- **Every basis element `s ≠ 1` lies in every nonzero two-sided ideal.** -/
theorem basisElem_mem_of_ne_bot {I : TwoSidedIdeal (R_31 prm)} (hI : I ≠ ⊥) {s : S prm}
    (hs : s ≠ 1) : basisElem prm s ∈ I := by
  obtain ⟨y, hyI, hy0⟩ : ∃ y ∈ I, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.2 fun y hy => (TwoSidedIdeal.mem_bot _).2 (hcon y hy))
  obtain ⟨a, b, hab⟩ := exists_mul_mul_eq_basisElem (p_lt_valP_of_ne_one hs) hy0
  rw [← hab]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hyI)

/-- **`x - aug(x) ∈ I` for every nonzero two-sided ideal `I`.** -/
theorem sub_algebraMap_aug_mem {I : TwoSidedIdeal (R_31 prm)} (hI : I ≠ ⊥) (x : R_31 prm) :
    x - algebraMap prm.K (R_31 prm) (aug prm x) ∈ I := by
  classical
  obtain ⟨f, rfl⟩ : ∃ f, mk prm f = x := ⟨rep prm x, mk_rep prm x⟩
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have := I.add_mem hf hg
    rw [map_add, map_add, map_add]
    convert this using 1
    abel
  | single s r =>
    rw [mk_single, map_mul, AlgHom.commutes]
    by_cases hs : s = 1
    · subst hs
      simp only [basisElem_one, map_one, mul_one, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self]
      exact I.zero_mem
    · rw [aug_basisElem_of_ne hs, mul_zero, map_zero, sub_zero]
      exact I.mul_mem_left _ _ (basisElem_mem_of_ne_bot hI hs)

/-- **`U = ker aug` lies in every nonzero two-sided ideal.** -/
theorem ker_aug_le {I : TwoSidedIdeal (R_31 prm)} (hI : I ≠ ⊥) :
    TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) ≤ I := by
  intro x hx
  rw [TwoSidedIdeal.mem_ker] at hx
  have := sub_algebraMap_aug_mem hI x
  change aug prm x = 0 at hx
  rwa [hx, map_zero, sub_zero] at this

/-- **A two-sided ideal not inside `U` is everything.** -/
theorem eq_top_of_aug_ne_zero {I : TwoSidedIdeal (R_31 prm)} {x : R_31 prm} (hx : x ∈ I)
    (hax : aug prm x ≠ 0) : I = ⊤ := by
  have hI : I ≠ ⊥ := by
    rintro rfl
    rw [TwoSidedIdeal.mem_bot _] at hx
    exact hax (by rw [hx, map_zero])
  have h1 : algebraMap prm.K (R_31 prm) (aug prm x) ∈ I := by
    have := I.sub_mem hx (sub_algebraMap_aug_mem hI x)
    rwa [sub_sub_cancel] at this
  refine TwoSidedIdeal.eq_top I ?_
  have := I.mul_mem_left (algebraMap prm.K (R_31 prm) (aug prm x)⁻¹) _ h1
  rwa [← map_mul, inv_mul_cancel₀ hax, map_one] at this

/-- **The ideal classification** (Chatters–Hajarnavis p. 29): every two-sided ideal is `0`,
`U = ker aug`, or `R`. -/
theorem twoSidedIdeal_trichotomy (I : TwoSidedIdeal (R_31 prm)) :
    I = ⊥ ∨ I = TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  by_cases htop : I = ⊤
  · exact Or.inr (Or.inr htop)
  refine Or.inr (Or.inl (le_antisymm (fun x hx => ?_) (ker_aug_le hI)))
  rw [TwoSidedIdeal.mem_ker]
  by_contra hax
  exact htop (eq_top_of_aug_ne_zero hx hax)

/-- `U ≠ 0`: it contains the half-translation basis element. -/
theorem ker_aug_ne_bot : TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) ≠ ⊥ := by
  intro h
  have hmem : basisElem prm (t prm) ∈ TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) := by
    rw [TwoSidedIdeal.mem_ker]
    exact aug_basisElem_of_ne fun h1 => by
      have := congrArg valP h1
      rw [valP_one] at this
      simp [valP, coe_t] at this
  rw [h, TwoSidedIdeal.mem_bot _] at hmem
  exact basisElem_ne_zero_of_mem_T t_mem_T hmem

/-- **`R` is a prime ring**: a nonzero `a`, `b` both sandwich to the same non-nilpotent basis
element `v`, and `v · v ≠ 0`. -/
theorem prime_of_mul_mul_eq_zero {a b : R_31 prm} (h : ∀ r, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hvT, hvp, -⟩ := exists_primitive_witness prm
  obtain ⟨c₁, d₁, h₁⟩ := exists_mul_mul_eq_basisElem hvp hcon.1
  obtain ⟨c₂, d₂, h₂⟩ := exists_mul_mul_eq_basisElem hvp hcon.2
  have hne : basisElem prm v * basisElem prm v ≠ 0 := by
    rw [basisElem_mul_eq, ← pow_two]
    exact basisElem_ne_zero_of_mem_T (hvT 2)
  apply hne
  nth_rewrite 1 [← h₁]
  rw [← h₂]
  have : c₁ * a * d₁ * (c₂ * b * d₂) = c₁ * (a * (d₁ * c₂) * b) * d₂ := by noncomm_ring
  rw [this, h, mul_zero, zero_mul]

end R_31

end DartLean
