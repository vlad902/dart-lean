module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_114.NormalForm
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.RingTheorems.T_100448
public import Mathlib.Tactic.ENatToNat

@[expose] public section

namespace DartLean

/-! ### `J(R_114)` is nilpotent of index at most `4`

The augmentation `ε : R_114 ↠ 𝔽₂` is a surjective ring map onto a field, so the Jacobson radical
lies in `ker ε` (`Ring.le_comap_jacobson`, and `J(𝔽₂) = 0`).  The kernel `ker ε` is the image of
DaRT's `A`, and any product of four elements of it vanishes (`R_114.quartic`, from the relators
`r₁r₂r₃r₄`, `rᵢ ∈ A`).  Hence `J(R_114)⁴ = 0`.
-/

namespace R_114

/-- The left ideal `{x | x * t = 0}`. -/
def rAnnL (t : R_114) : Ideal R_114 where
  carrier := {x | x * t = 0}
  add_mem' {x y} hx hy := by simp_all [add_mul]
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all [smul_eq_mul, mul_assoc]

theorem jacobson_le_ker_eps : Ring.jacobson R_114 ≤ RingHom.ker eps := by
  have : RingHomSurjective (eps : R_114 →+* ZMod 2) :=
    ⟨fun z => ⟨algebraMap (ZMod 2) R_114 z, by simp⟩⟩
  refine (Ring.le_comap_jacobson (f := (eps : R_114 →+* ZMod 2))).trans ?_
  have hJ : Ring.jacobson (ZMod 2) ≤ ⊥ :=
    have := Ideal.bot_isMaximal (K := ZMod 2)
    Ring.jacobson_le_of_isMaximal ⊥
  intro x hx
  replace hx := hJ hx
  simpa [RingHom.mem_ker] using hx

theorem pow_four_eq_bot {I : Ideal R_114} (hI : I ≤ RingHom.ker eps) : I ^ 4 = ⊥ := by
  have hK : ∀ x ∈ I, eps x = 0 := fun x hx => RingHom.mem_ker.mp (hI hx)
  refine le_bot_iff.mp ?_
  rw [show 4 = 3 + 1 from rfl, Submodule.pow_succ, Ideal.mul_le]
  intro x hx s hs
  have h3 : I ^ 3 ≤ rAnnL s := by
    rw [show 3 = 2 + 1 from rfl, Submodule.pow_succ, Ideal.mul_le]
    intro y hy r hr
    have h2 : I ^ 2 ≤ rAnnL (r * s) := by
      rw [Submodule.pow_succ, Submodule.pow_one, Ideal.mul_le]
      intro p hp q hq
      change p * q * (r * s) = 0
      rw [← mul_assoc]
      exact quartic p q r s (hK p hp) (hK q hq) (hK r hr) (hK s hs)
    change y * r * s = 0
    rw [mul_assoc]
    exact h2 hy
  exact (Submodule.mem_bot _).mpr (h3 hx)

end R_114

/-- **`SUBSET_000001` for `RING_000114`**: the Jacobson radical is the kernel of the augmentation
`ε : R_114 ↠ 𝔽₂`.  (`⊆` is `jacobson_le_ker_eps`; `⊇` because `ker ε` is nilpotent of index 4,
so `1 + y x` is a unit for every `x ∈ ker ε`.) -/
@[dart_ring_fact]
theorem R_114_jacobson_eq : Ring.jacobson R_114 = RingHom.ker R_114.eps := by
  refine le_antisymm R_114.jacobson_le_ker_eps fun x hx => ?_
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hz : y * x ∈ RingHom.ker R_114.eps := Ideal.mul_mem_left _ y hx
  have h4 : (Ideal.span {y * x}) ^ 4 = ⊥ :=
    R_114.pow_four_eq_bot (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))
  have hn : IsNilpotent (y * x) := by
    refine ⟨4, ?_⟩
    have : (y * x) ^ 4 ∈ (Ideal.span {y * x}) ^ 4 :=
      Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) 4
    rw [h4] at this
    simpa using this
  exact hn.isUnit_one_add

/-- The Jacobson radical of `R_114` is nilpotent: `ker ε` has fourth power `⊥`. -/
theorem R_114_isNilpotent_jacobson : IsNilpotent (Ring.jacobson R_114) :=
  ⟨4, by rw [R_114_jacobson_eq, R_114.pow_four_eq_bot le_rfl]; rfl⟩

/-- The prime radical of `R_114`: its Jacobson radical `ker ε`, which is nilpotent
(`R_114_isNilpotent_jacobson`, `T_100448`). -/
@[dart_ring_fact]
theorem R_114_primeRadical_eq :
    (primeRadical R_114 : Set R_114) = (RingHom.ker R_114.eps : Set R_114) :=
  (T_100448 R_114_isNilpotent_jacobson).symm.trans (congrArg SetLike.coe R_114_jacobson_eq)

/-- The nilpotents of `R_114` are `ker ε`: a nilpotent maps to a nilpotent of the field `𝔽₂`, and
every `x ∈ ker ε` has `x ^ 4 ∈ (ker ε) ^ 4 = ⊥`. -/
@[dart_ring_fact]
theorem R_114_nilpotents_eq : nilpotents R_114 = (RingHom.ker R_114.eps : Set R_114) := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    have : IsNilpotent (R_114.eps x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
    exact RingHom.mem_ker.mpr this.eq_zero
  · intro hx
    refine ⟨4, ?_⟩
    have h := Ideal.pow_mem_pow (show x ∈ RingHom.ker R_114.eps from hx) 4
    rw [R_114.pow_four_eq_bot le_rfl] at h
    simpa using h

theorem R_114_mem_units_iff (x : R_114) : x ∈ units R_114 ↔ R_114.eps x ≠ 0 :=
  have : IsLocalRing R_114 := P_23_R_114
  isUnit_iff_ne_zero_of_jacobson_le_ker (R_114.eps : R_114 →+* ZMod 2) fun x hx => by
    rw [R_114_jacobson_eq] at hx; exact hx

/-- `units R_114` as a set (`R_114_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_114_units_eq :
    (units R_114 : Set R_114) = {x : R_114 | R_114.eps x ≠ 0} :=
  Set.ext fun y => R_114_mem_units_iff (x := y)

/-- **`SUBSET_000009` for `RING_000114`**: `R_114` is finite, so its zero divisors are its
non-units, the elements of augmentation `0`. -/
@[dart_ring_fact]
theorem R_114_zeroDivisors_eq : zeroDivisors R_114 = {x | R_114.eps x = 0} := by
  have : Finite R_114 := P_43_R_114
  rw [zeroDivisors_eq_compl_units_of_finite]
  ext x
  rw [Set.mem_compl_iff, R_114_mem_units_iff, Set.mem_ofPred_eq, not_not]


section

open Polynomial

namespace R_114

open R_114

/-- `𝔽₂[t]/(t⁴)`. -/
abbrev T4 : Type := Polynomial (ZMod 2) ⧸ Ideal.span {(X : Polynomial (ZMod 2)) ^ 4}

/-- The class of `t`. -/
noncomputable def tt : T4 := Ideal.Quotient.mk _ X

/-- The augmentation `𝔽₂[t]/(t⁴) → 𝔽₂`, `t ↦ 0`. -/
noncomputable def epsT : T4 →ₐ[ZMod 2] ZMod 2 :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval 0) fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp

theorem epsT_mk (p : Polynomial (ZMod 2)) : epsT (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_aeval_zero]; rfl

theorem quartic_T4 (q₁ q₂ q₃ q₄ : T4) (h₁ : epsT q₁ = 0) (h₂ : epsT q₂ = 0) (h₃ : epsT q₃ = 0)
    (h₄ : epsT q₄ = 0) : q₁ * q₂ * q₃ * q₄ = 0 := by
  obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  obtain ⟨p₃, rfl⟩ := Ideal.Quotient.mk_surjective q₃
  obtain ⟨p₄, rfl⟩ := Ideal.Quotient.mk_surjective q₄
  rw [epsT_mk, ← Polynomial.X_dvd_iff] at h₁ h₂ h₃ h₄
  obtain ⟨r₁, rfl⟩ := h₁
  obtain ⟨r₂, rfl⟩ := h₂
  obtain ⟨r₃, rfl⟩ := h₃
  obtain ⟨r₄, rfl⟩ := h₄
  rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨r₁ * r₂ * r₃ * r₄, by ring⟩

theorem tt_cube_ne_zero : tt ^ 3 ≠ 0 := by
  rw [tt, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  have := Polynomial.natDegree_le_of_dvd h (pow_ne_zero 3 Polynomial.X_ne_zero)
  simp at this

/-- Generator assignment: `c ↦ t`, everything else `↦ 0`. -/
noncomputable def genT : Fin 7 → T4 := fun i => if i = 6 then tt else 0

noncomputable def φT : R_114Free →ₐ[ZMod 2] T4 := FreeAlgebra.lift (ZMod 2) genT

@[simp] theorem φT_ι (i : Fin 7) : φT (FreeAlgebra.ι (ZMod 2) i) = genT i := by
  simp [φT, FreeAlgebra.lift_ι_apply]

@[simp] theorem φT_A (j : Fin 3) : φT (A j) = 0 := by
  rw [A, φT_ι]
  have h6 : (Fin.castLE (by omega) j : Fin 7) ≠ 6 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castLE]; omega
  simp only [genT, ite_eq_right h6]

@[simp] theorem φT_B (i : Fin 3) : φT (B i) = 0 := by
  rw [B, φT_ι]
  have h6 : (⟨3 + (i : ℕ), by omega⟩ : Fin 7) ≠ 6 := by
    simp only [ne_eq, Fin.ext_iff]; omega
  simp only [genT, ite_eq_right h6]

@[simp] theorem φT_C : φT R_114.C = tt := by simp [R_114.C, genT]

theorem epsT_φT (r : R_114Free) (hr : IsAug r) : epsT (φT r) = 0 := by
  have h : epsT.comp φT = epsFree := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [AlgHom.comp_apply, Function.comp_apply, φT_ι, epsFree_ι, genT]
    split_ifs
    · rw [tt, epsT_mk]; simp
    · exact map_zero _
  have := congrArg (fun f : R_114Free →ₐ[ZMod 2] ZMod 2 => f r) h
  simpa [IsAug] using this.trans hr

theorem φT_rel : ∀ x y : R_114Free, R_114.Rel x y → φT x = φT y := by
  rintro _ _ (_ | _ | _ | _ | _ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r₁, r₂, r₃, r₄, h₁, h₂, h₃, h₄⟩)
  · simp [map_mul]
  · simp [map_mul, map_add]
  · simp [map_mul, map_add]
  · simp [map_mul, map_add]
  · simp [map_mul]
  · simp [map_mul]
  · simp [map_mul]
  · simp [map_mul, map_add]
  · rw [map_zero, map_mul, map_mul, map_mul]
    exact quartic_T4 _ _ _ _ (epsT_φT r₁ h₁) (epsT_φT r₂ h₂) (epsT_φT r₃ h₃) (epsT_φT r₄ h₄)

noncomputable def ψT : R_114 →ₐ[ZMod 2] T4 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨φT, fun {x y} h => φT_rel x y h⟩

@[simp] theorem ψT_mk (x : R_114Free) : ψT (mk x) = φT x := by
  rw [ψT, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

end R_114

end

instance R_114_finite : Finite R_114 := P_43_R_114

theorem R_114_mem_jacobson_iff {x : R_114} : x ∈ Ring.jacobson R_114 ↔ R_114.eps x = 0 := by
  rw [R_114_jacobson_eq, RingHom.mem_ker]

theorem R_114_jacobson_pow_four : Ring.jacobson R_114 ^ 4 = ⊥ :=
  R_114.pow_four_eq_bot R_114.jacobson_le_ker_eps

/-! # Left socle of `RING_000114` via the normal form

`soc(_R R) = r(J) = J³`: an element killed on the left by every generator has no coordinates of
degree `0`, `1`, `2` (degree `0`: it is not a unit; degrees `1`, `2`: the kernel-checked
certificates `socCertList`), so it is a combination of the `258` normal words of length `3`. -/

namespace R_114.N

theorem Φ_nil (x : R_114) : Φ x [] = R_114.eps x := by
  obtain ⟨X, rfl⟩ := R_114.mk_surjective x
  simp only [Φ, rho_mk, R_114.eps_mk]
  rw [rhoFree_deriv X _ [] (fun t ht => by simp at ht)]
  have : ∀ g, act g (δw []) [] = 0 := fun g => act_eq_zero g fun s hs => by simp at hs
  simp [this, δw]

theorem Φ_gen_mul (g : Fin 7) (x : R_114) : Φ (DartLean.R_114.W.gen g * x) = act g (Φ x) := by
  simp [Φ, DartLean.R_114.W.gen, map_mul, mul_apply_eq_comp]

theorem soc_spec : ∀ c ∈ normalList, (dec c).length = 0 ∨ (dec c).length = 3 ∨ socOk c = true := by
  decide +kernel

theorem lt_of_mem_normalList : ∀ c ∈ normalList, c < 512 := by decide +kernel

theorem eval_eq_zero_of_socOk {c : ℕ} (hc : c ∈ normalList) (h : socOk c = true) (f : DartLean.R_114.W.V) (hf : ∀ g, act g f = 0) :
    f (dec c) = 0 := by
  unfold socOk at h
  cases hl : socLookup c with
  | none => rw [hl] at h; cases h
  | some prs =>
      rw [hl] at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hm, hlt⟩, henc⟩ := h
      have := sum_eq_of_maskC zmod2_add_self (fun t => f (dec t)) _ [c] hlt (by simpa using lt_of_mem_normalList c hc) hm
      rw [sum_flatMap_map] at this
      have hz : ∀ p ∈ prs, ((preC (fin7 p.1) p.2).map fun t => f (dec t)).sum = 0 := by
        intro p hp
        have := act_apply (fin7 p.1) f (dec p.2)
        rw [henc p hp, hf] at this
        exact this.symm
      rw [List.sum_eq_zero (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hz p hp)] at this
      simpa using this.symm

/-- An element of `J` killed by all generators on the left has no short coordinates. -/
theorem short_zero {x : R_114} (hx : R_114.eps x = 0) (h : ∀ g, DartLean.R_114.W.gen g * x = 0) {c : ℕ}
    (hc : c ∈ normalList) (hl : (dec c).length ≤ 2) : Φ x (dec c) = 0 := by
  rcases soc_spec c hc with h0 | h3 | hs
  · rw [List.length_eq_zero_iff.mp h0, Φ_nil, hx]
  · omega
  · exact eval_eq_zero_of_socOk hc hs (Φ x) fun g => by rw [← Φ_gen_mul, h g]; simp [Φ]

theorem eq_sum (x : R_114) : x = ∑ c : NW, Ψ x c • mkR (dec c) := by
  apply Ψ_injective
  simp only [map_sum, map_smul, Ψ_mkR]
  funext c'
  simp [Finset.sum_apply, Pi.single_apply]

theorem gen_mem_jacobson (g : Fin 7) : DartLean.R_114.W.gen g ∈ Ring.jacobson R_114 :=
  R_114_mem_jacobson_iff.mpr (DartLean.R_114.W.eps_gen g)

theorem mkR_mem_pow_three {c : ℕ} (hc : c ∈ normalList) (hl : ¬ (dec c).length ≤ 2) :
    mkR (dec c) ∈ Ring.jacobson R_114 ^ 3 := by
  have h3 := (checkPre_spec _ hc).2.2.1
  obtain ⟨x, y, z, hd⟩ := List.length_eq_three.mp (by omega : (dec c).length = 3)
  rw [hd, mkR_cons, mkR_cons, mkR_cons, mkR_nil, mul_one, ← mul_assoc]
  exact mul_mem_pow_succ (k := 2) (mul_mem_pow_succ (k := 1) (mem_pow_one.mpr
    (gen_mem_jacobson x)) (gen_mem_jacobson y)) (gen_mem_jacobson z)

/-- **`r(J) ⊆ J³`.** -/
theorem mem_pow_three {x : R_114} (hx : R_114.eps x = 0) (h : ∀ g, DartLean.R_114.W.gen g * x = 0) :
    x ∈ Ring.jacobson R_114 ^ 3 := by
  rw [eq_sum x]
  refine Submodule.sum_mem _ fun c _ => ?_
  have hc := mem_NWs.mp c.property
  by_cases hl : (dec c).length ≤ 2
  · have : Ψ x c = 0 := short_zero hx h hc hl
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_of_tower_mem _ _ (mkR_mem_pow_three hc hl)

theorem eps_eq_zero_of_gen0_mul {x : R_114} (h : DartLean.R_114.W.gen 0 * x = 0) : R_114.eps x = 0 := by
  by_contra hne
  have h1 : R_114.eps x = 1 := by
    generalize R_114.eps x = e at hne
    fin_cases e
    · exact absurd rfl hne
    · rfl
  obtain ⟨u, rfl⟩ := R_114.isUnit_of_eps_eq_one h1
  have : DartLean.R_114.W.gen 0 = 0 := by
    have := congrArg (· * (↑(u⁻¹) : R_114)) h
    simpa [mul_assoc] using this
  exact R_114T.a0_mul_b2_ne_zero (by rw [← DartLean.R_114T.gen_zero, this, zero_mul])

theorem jacobson_mul_pow_three {j x : R_114} (hj : j ∈ Ring.jacobson R_114)
    (hx : x ∈ Ring.jacobson R_114 ^ 3) : j * x = 0 := by
  have : j * x ∈ Ring.jacobson R_114 ^ 4 := by
    rw [show Ring.jacobson R_114 ^ 4 = Ring.jacobson R_114 * Ring.jacobson R_114 ^ 3 from
      Submodule.pow_succ' (Ring.jacobson R_114) (by norm_num : (3 : ℕ) ≠ 0)]
    exact Submodule.mul_mem_mul hj hx
  rw [R_114_jacobson_pow_four] at this
  exact this

theorem pow_three_mul_jacobson {j x : R_114} (hj : j ∈ Ring.jacobson R_114)
    (hx : x ∈ Ring.jacobson R_114 ^ 3) : x * j = 0 := by
  have : x * j ∈ Ring.jacobson R_114 ^ 4 := mul_mem_pow_succ hx hj
  rw [R_114_jacobson_pow_four] at this
  exact this

theorem mem_socle_iff (x : R_114) : x ∈ Ring.socle R_114 ↔ x ∈ Ring.jacobson R_114 ^ 3 := by
  rw [mem_socle_iff_of_finite]
  refine ⟨fun h => ?_, fun hx j hj => jacobson_mul_pow_three hj hx⟩
  have hg : ∀ g, DartLean.R_114.W.gen g * x = 0 := fun g => h _ (gen_mem_jacobson g)
  exact mem_pow_three (eps_eq_zero_of_gen0_mul (hg 0)) hg

end R_114.N

open R_114.N

/-- **DART's `SUBSET_000008` (left socle) for `RING_000114`: `soc(_R R) = J³`.** -/
@[dart_ring_fact]
theorem R_114_socle_eq : Ring.socle R_114 = Ring.jacobson R_114 ^ 3 := by
  ext x
  exact mem_socle_iff x

/-- **DART's `SUBSET_000006` (left singular ideal) for `RING_000114`: `Z(_R R) = J`.** -/
theorem R_114_mem_singularIdeal_iff (x : R_114) : x ∈ singularIdeal R_114 ↔ R_114.eps x = 0 := by
  have : Finite R_114 := P_43_R_114
  rw [mem_singularIdeal_iff_socle_mul, R_114_socle_eq]
  refine ⟨fun h => ?_, fun hx s hs => pow_three_mul_jacobson (R_114_mem_jacobson_iff.mpr hx) hs⟩
  by_contra hne
  have h1 : R_114.eps x = 1 := by
    generalize R_114.eps x = e at hne
    fin_cases e
    · exact absurd rfl hne
    · rfl
  obtain ⟨u, rfl⟩ := R_114.isUnit_of_eps_eq_one h1
  have hc : R_114.c * R_114.c * R_114.c ∈ Ring.jacobson R_114 ^ 3 := by
    have hc1 : R_114.c ∈ Ring.jacobson R_114 := gen_mem_jacobson 6
    exact mul_mem_pow_succ (k := 2) (mul_mem_pow_succ (k := 1) (mem_pow_one.mpr hc1) hc1) hc1
  have := congrArg (· * (↑(u⁻¹) : R_114)) (h _ hc)
  simp only [Units.mul_inv_cancel_right, zero_mul] at this
  exact DartLean.R_114.W.ccc_ne_zero this

/-- `singularIdeal R_114` as a set (`R_114_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_114_singularIdeal_eq :
    (singularIdeal R_114 : Set R_114) = {x : R_114 | R_114.eps x = 0} :=
  Set.ext fun y => R_114_mem_singularIdeal_iff (x := y)

/-! ### The anti-automorphism `aᵢ ↔ bᵢ`, `c ↦ c`, reversing words

The defining relators of `R_114` are invariant under reversing words and swapping `aᵢ ↔ bᵢ`
(the Hankel relators are symmetric in `(i, j)`, and the families `a₀ r b₀`, `a₂ r b₂`,
`(∑ a) r (∑ b)` are mapped to themselves), so `R_114 ≅ R_114ᵐᵒᵖ`. -/

namespace R_114.N

open MulOpposite

/-- `aᵢ ↔ bᵢ`, `c ↦ c`. -/
def swap7 (i : Fin 7) : Fin 7 := ![3, 4, 5, 0, 1, 2, 6] i

theorem swap7_swap7 (i : Fin 7) : swap7 (swap7 i) = i := by fin_cases i <;> rfl

/-- The anti-homomorphism on the free algebra. -/
noncomputable def τFree : R_114Free →ₐ[ZMod 2] R_114ᵐᵒᵖ :=
  FreeAlgebra.lift (ZMod 2) fun i => op (DartLean.R_114.W.gen (swap7 i))

@[simp] theorem τFree_ι (i : Fin 7) : τFree (FreeAlgebra.ι (ZMod 2) i) = op (DartLean.R_114.W.gen (swap7 i)) := by
  simp [τFree, FreeAlgebra.lift_ι_apply]

theorem eps_unop_τFree (X : R_114Free) : R_114.eps (unop (τFree X)) = R_114.epsFree X := by
  induction X using FreeAlgebra.induction with
  | grade0 r => simp [AlgHom.commutes, MulOpposite.algebraMap_apply]
  | grade1 i => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy, mul_comm]

theorem τFree_rel {x y : R_114Free} (h : R_114.Rel x y) : τFree x = τFree y := by
  have hs : ∀ i, swap7 i = ![3, 4, 5, 0, 1, 2, 6] i := fun _ => rfl
  cases h with
  | a0b0 =>
      simp only [A0, B0, map_mul, τFree_ι, map_zero, ← op_mul]
      exact congrArg op R_114.a_mul_b_zero
  | a1b2_a2b1 =>
      simp only [A1, A2, B1, B2, map_mul, map_add, τFree_ι, map_zero, ← op_mul, ← op_add]
      rw [add_comm]
      exact congrArg op R_114.rel_a1b2_a2b1
  | a0b1_a1b0 =>
      simp only [A0, A1, B0, B1, map_mul, map_add, τFree_ι, map_zero, ← op_mul, ← op_add]
      rw [add_comm]
      exact congrArg op R_114.rel_a0b1_a1b0
  | a0b2_a1b1_a2b0 =>
      simp only [A0, A1, A2, B0, B1, B2, map_mul, map_add, τFree_ι, map_zero, ← op_mul, ← op_add]
      have e : DartLean.R_114.W.gen (swap7 5) * DartLean.R_114.W.gen (swap7 0) + DartLean.R_114.W.gen (swap7 4) * DartLean.R_114.W.gen (swap7 1) +
          DartLean.R_114.W.gen (swap7 3) * DartLean.R_114.W.gen (swap7 2) = R_114.a 2 * R_114.b 0 + R_114.a 1 * R_114.b 1 +
            R_114.a 0 * R_114.b 2 := rfl
      rw [e, show R_114.a 2 * R_114.b 0 + R_114.a 1 * R_114.b 1 + R_114.a 0 * R_114.b 2 =
        R_114.a 0 * R_114.b 2 + R_114.a 1 * R_114.b 1 + R_114.a 2 * R_114.b 0 by abel,
        R_114.rel_a0b2_a1b1_a2b0, op_zero]
  | a2b2 =>
      simp only [A2, B2, map_mul, τFree_ι, map_zero, ← op_mul]
      exact congrArg op R_114.rel_a2b2
  | a0rb0 r hr =>
      simp only [A0, B0, map_mul, τFree_ι, map_zero]
      rw [← op_unop (τFree r), ← op_mul, ← op_mul, ← mul_assoc]
      exact congrArg op (R_114.rel_a0rb0 _ (by rw [eps_unop_τFree]; exact hr))
  | a2rb2 r hr =>
      simp only [A2, B2, map_mul, τFree_ι, map_zero]
      rw [← op_unop (τFree r), ← op_mul, ← op_mul, ← mul_assoc]
      exact congrArg op (R_114.rel_a2rb2 _ (by rw [eps_unop_τFree]; exact hr))
  | asumrbsum r hr =>
      simp only [A0, A1, A2, B0, B1, B2, map_mul, map_add, τFree_ι, map_zero]
      rw [← op_unop (τFree r), ← op_add, ← op_add, ← op_add, ← op_add, ← op_mul, ← op_mul,
        ← mul_assoc]
      have := R_114.rel_asumrbsum (unop (τFree r)) (by rw [eps_unop_τFree]; exact hr)
      exact congrArg op this
  | quartic r₁ r₂ r₃ r₄ h₁ h₂ h₃ h₄ =>
      simp only [map_mul, map_zero]
      rw [← op_unop (τFree r₁), ← op_unop (τFree r₂), ← op_unop (τFree r₃),
        ← op_unop (τFree r₄), ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc]
      exact congrArg op (R_114.quartic _ _ _ _ (by rw [eps_unop_τFree]; exact h₄)
        (by rw [eps_unop_τFree]; exact h₃) (by rw [eps_unop_τFree]; exact h₂)
        (by rw [eps_unop_τFree]; exact h₁))

/-- The anti-homomorphism `R_114 → R_114ᵐᵒᵖ`. -/
noncomputable def τ : R_114 →ₐ[ZMod 2] R_114ᵐᵒᵖ :=
  RingQuot.liftAlgHom (ZMod 2) ⟨τFree, fun _ _ h => τFree_rel h⟩

@[simp] theorem τ_mk (X : R_114Free) : τ (R_114.mk X) = τFree X := by
  rw [τ, R_114.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem τ_invol (x : R_114) : unop (τ (unop (τ x))) = x := by
  obtain ⟨X, rfl⟩ := R_114.mk_surjective x
  induction X using FreeAlgebra.induction with
  | grade0 r => simp [AlgHom.commutes, MulOpposite.algebraMap_apply]
  | grade1 i =>
      simp only [τ_mk, τFree_ι, unop_op, DartLean.R_114.W.gen]
      rw [swap7_swap7]
  | add x y hx hy => simp only [map_add, unop_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, unop_mul, hx, hy]

/-- **`R_114 ≅ R_114ᵐᵒᵖ`.** -/
noncomputable def σ : R_114 ≃+* R_114ᵐᵒᵖ where
  toFun := τ
  invFun z := unop (τ (unop z))
  left_inv := τ_invol
  right_inv z := by
    apply unop_injective
    exact τ_invol (unop z)
  map_mul' := map_mul τ
  map_add' := map_add τ

theorem eps_σ_symm (z : R_114ᵐᵒᵖ) : R_114.eps (σ.symm z) = R_114.eps (unop z) := by
  obtain ⟨X, hX⟩ := R_114.mk_surjective (unop (τ (unop z)))
  have h1 : σ.symm z = unop (τ (unop z)) := rfl
  obtain ⟨Y, hY⟩ := R_114.mk_surjective (unop z)
  rw [h1, ← hY, τ_mk, eps_unop_τFree, R_114.eps_mk]

theorem eps_unop_σ (x : R_114) : R_114.eps (unop (σ x)) = R_114.eps x := by
  obtain ⟨X, rfl⟩ := R_114.mk_surjective x
  change R_114.eps (unop (τ (R_114.mk X))) = _
  rw [τ_mk, eps_unop_τFree, R_114.eps_mk]

theorem map_mem_pow {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {I : Ideal R} {I' : Ideal S}
    (h : ∀ x ∈ I, f x ∈ I') : ∀ (n : ℕ), ∀ x ∈ I ^ n, f x ∈ I' ^ n
  | 0, x, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | n + 1, x, hx => mem_pow_succ_induction (P := fun x => f x ∈ I' ^ (n + 1))
      (fun x y hx hy => by simpa only [map_add] using Submodule.add_mem _ hx hy)
      (fun a ha b hb => by rw [map_mul]; exact mul_mem_pow_succ (map_mem_pow f h n a ha) (h b hb)) hx

theorem σ_mem_jacobson {x : R_114} (hx : x ∈ Ring.jacobson R_114) :
    σ x ∈ Ring.jacobson R_114ᵐᵒᵖ := by
  rw [← op_unop (σ x), TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, R_114_mem_jacobson_iff,
    eps_unop_σ, ← R_114_mem_jacobson_iff]
  exact hx

theorem σ_symm_mem_jacobson {z : R_114ᵐᵒᵖ} (hz : z ∈ Ring.jacobson R_114ᵐᵒᵖ) :
    σ.symm z ∈ Ring.jacobson R_114 := by
  rw [← op_unop z, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, R_114_mem_jacobson_iff] at hz
  rw [R_114_mem_jacobson_iff, eps_σ_symm]
  exact hz

end R_114.N

open R_114.N

/-- **DART's `SUBSET_000007` (right socle) for `RING_000114`: `soc(R_R) = J³`.** -/
@[dart_ring_fact]
theorem R_114_socle_op_eq : Ring.socle R_114ᵐᵒᵖ = Ring.jacobson R_114ᵐᵒᵖ ^ 3 := by
  ext z
  rw [mem_socle_congr σ, R_114_socle_eq]
  constructor
  · intro h
    have := map_mem_pow (σ : R_114 →+* R_114ᵐᵒᵖ) (fun x hx => σ_mem_jacobson hx) 3 _ h
    simpa using this
  · exact map_mem_pow (σ.symm : R_114ᵐᵒᵖ →+* R_114) (fun z hz => σ_symm_mem_jacobson hz) 3 z

/-- **DART's `SUBSET_000005` (right singular ideal) for `RING_000114`: `Z(R_R) = J`.** -/
theorem R_114_mem_singularIdeal_op_iff (x : R_114ᵐᵒᵖ) :
    x ∈ singularIdeal R_114ᵐᵒᵖ ↔ R_114.eps x.unop = 0 := by
  rw [mem_singularIdeal_congr σ, R_114_mem_singularIdeal_iff, eps_σ_symm]

/-- `singularIdeal R_114ᵐᵒᵖ` as a set (`R_114_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_114_singularIdeal_op_eq :
    (singularIdeal R_114ᵐᵒᵖ : Set R_114ᵐᵒᵖ) = {x : R_114ᵐᵒᵖ | R_114.eps x.unop = 0} :=
  Set.ext fun y => R_114_mem_singularIdeal_op_iff (x := y)

instance R_114_isLocalRing : IsLocalRing R_114 := P_23_R_114

/-- **`SUBSET_000010` for `RING_000114`**: the unique maximal left ideal (the nonunits) is the
Jacobson radical (`T_100031`), `R_114_jacobson_eq`. -/
@[dart_ring_fact]
theorem R_114_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_114 = RingHom.ker R_114.eps := by
  rw [← IsLocalRing.jacobson_eq_nonunitsIdeal]; exact R_114_jacobson_eq

end DartLean
