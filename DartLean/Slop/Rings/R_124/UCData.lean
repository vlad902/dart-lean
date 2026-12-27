module

public import DartLean.Slop.Rings.R_124.P_125
public import DartLean.Slop.Rings.R_124.Characters
public import DartLean.Slop.Rings.R_124.PullbackTrdegCatenary

@[expose] public section

/-! # `RING_000124` in the abstract setting of `R_124`

For every `n`, `R' = R_124[Z₁, …, Z_n] ⊆ T' = T[Z₁, …, Z_n]` (`T = F₂[ℚ≥0²]`) with
`B = F₂[Z₁, …, Z_n]`, `ε` the coefficientwise augmentation `evOrigin`, `u = X^{(1,1)}`, `ρ` the
coefficientwise `rho`, `x = X^{(1,0)}`, `y = X^{(0,1)}`, and the tower
`S N = F₂[Z, X^{(1/(N+1)!, 0)}, X^{(0, 1/(N+1)!)}]` is a `R_124.Data`
(`R_124.data`). Hence every `R_124[Z₁, …, Z_n]` is catenary.
-/

namespace DartLean.R_124

open AddMonoidAlgebra R_124.Core

noncomputable instance : Algebra (ZMod 2) R_124 :=
  inferInstanceAs (Algebra (ZMod 2) (AddMonoidAlgebra (ZMod 2) CohnMonoid))

theorem evOrigin_eq_coeff0 (r : R_124) : R_124.evOrigin r = coeff0 r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp [coeff0]
  | add x y hx hy =>
    rw [map_add, hx, hy]
    simp [coeff0, coeff_add]
  | single m c =>
    change AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid R_124.chiOrigin (single m c) = _
    rw [AddMonoidAlgebra.lift_single]
    simp only [R_124.chiOrigin, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, coeff0,
      coeff_single, Finsupp.single_apply]
    by_cases hm : m = 0
    · subst hm
      simp
    · have : ((m : CohnMonoid) : ℚ × ℚ) ≠ 0 := fun h => hm (Subtype.ext h)
      simp [this, Ne.symm hm]

/-- `τ ∈ T` is supported on the open quadrant. -/
def IsInt (τ : T124) : Prop :=
  ∀ s ∈ τ.coeff.support, 0 < ((s : QuadMonoid) : ℚ × ℚ).1 ∧ 0 < ((s : QuadMonoid) : ℚ × ℚ).2

theorem isInt_zero : IsInt 0 := by
  intro s hs
  simp at hs

theorem isInt_add {τ σ : T124} (hτ : IsInt τ) (hσ : IsInt σ) : IsInt (τ + σ) := by
  classical
  intro s hs
  rw [coeff_add] at hs
  rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
  · exact hτ s h
  · exact hσ s h

theorem isInt_mul {τ : T124} (hτ : IsInt τ) (σ : T124) : IsInt (τ * σ) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset τ σ hs)
  obtain ⟨h1, h2⟩ := hτ a ha
  have := b.property
  simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem isInt_sum {ι : Type*} (s : Finset ι) (f : ι → T124) (hf : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isInt_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isInt_iota {r : R_124} (hr : R_124.evOrigin r = 0) : IsInt (iota r) := by
  classical
  intro s hs
  have hs' : s ∈ (Finsupp.mapDomain inclHom (r : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff).support :=
    hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [evOrigin_eq_coeff0] at hr
    exact (Finsupp.mem_support_iff.1 ha) hr
  exact pos_of_ne_zero ha0

/-- The section `T ⊇ (open-quadrant part) → R`. -/
noncomputable def sec (τ : T124) : R_124 :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain inclHom τ.coeff inclHom_injective.injOn)

theorem sec_zero : sec 0 = 0 := by
  apply AddMonoidAlgebra.coeff_injective (R := ZMod 2) (M := CohnMonoid)
  change Finsupp.comapDomain inclHom (0 : T124).coeff _ = 0
  ext
  simp

theorem iota_sec {τ : T124} (hτ : IsInt τ) : iota (sec τ) = τ := by
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapDomain inclHom (Finsupp.comapDomain inclHom τ.coeff _) = τ.coeff
  apply Finsupp.mapDomain_comapDomain _ inclHom_injective
  intro s hs
  obtain ⟨h1, h2⟩ := hτ s hs
  exact ⟨⟨s, Or.inr ⟨h1, h2⟩⟩, Subtype.ext rfl⟩

theorem evOrigin_sec {τ : T124} (hτ : IsInt τ) : R_124.evOrigin (sec τ) = 0 := by
  rw [evOrigin_eq_coeff0]
  change τ.coeff (inclHom 0) = 0
  by_contra h
  have := (hτ _ (Finsupp.mem_support_iff.2 h)).1
  simp [inclHom] at this

/-! ### The polynomial level -/

theorem iota_algebraMap (c : ZMod 2) : iota (algebraMap (ZMod 2) R_124 c) = algebraMap (ZMod 2) T124 c :=
  congrArg (fun f : ZMod 2 →+* T124 => f c) (RingHom.ext_zmod (iota.comp (algebraMap _ _)) _)

theorem evOrigin_algebraMap (c : ZMod 2) : R_124.evOrigin (algebraMap (ZMod 2) R_124 c) = c :=
  congrArg (fun f : ZMod 2 →+* ZMod 2 => f c)
    (RingHom.ext_zmod (R_124.evOrigin.comp (algebraMap _ _)) (RingHom.id _))

/-- `evOrigin` as a `F₂`-algebra map. -/
noncomputable def evAlg : R_124 →ₐ[ZMod 2] ZMod 2 :=
  { R_124.evOrigin with commutes' := evOrigin_algebraMap }

variable (n : ℕ)

/-- `R_124[Z₁, …, Z_n]`. -/
abbrev Rn := MvPolynomial (Fin n) R_124
/-- `T[Z₁, …, Z_n]`. -/
abbrev Tn := MvPolynomial (Fin n) T124
/-- `F₂[Z₁, …, Z_n]`. -/
abbrev Bn := MvPolynomial (Fin n) (ZMod 2)

noncomputable instance : Algebra (Rn n) (Tn n) := (MvPolynomial.map iota).toAlgebra

theorem algebraMap_Rn_Tn (f : Rn n) : algebraMap (Rn n) (Tn n) f = MvPolynomial.map iota f := rfl

instance : IsScalarTower (ZMod 2) (Rn n) (Tn n) := IsScalarTower.of_algebraMap_eq fun c => by
  rw [algebraMap_Rn_Tn]
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.map_C, iota_algebraMap]

/-- The coefficientwise augmentation. -/
noncomputable def εn : Rn n →ₐ[ZMod 2] Bn n := MvPolynomial.mapAlgHom evAlg

/-- The constants. -/
noncomputable def jn : Bn n →ₐ[ZMod 2] Rn n := MvPolynomial.mapAlgHom (Algebra.ofId (ZMod 2) R_124)

theorem εn_apply (f : Rn n) : εn n f = MvPolynomial.map R_124.evOrigin f := rfl

theorem εn_jn (b : Bn n) : εn n (jn n b) = b := by
  change MvPolynomial.map R_124.evOrigin (MvPolynomial.map (algebraMap (ZMod 2) R_124) b) = b
  rw [MvPolynomial.map_map, RingHom.ext_zmod (R_124.evOrigin.comp (algebraMap _ _)) (RingHom.id _),
    MvPolynomial.map_id]

theorem evOrigin_u124 : R_124.evOrigin u124 = 0 := by
  rw [evOrigin_eq_coeff0]
  change (single (pt 1 1 one_pos one_pos) (1 : ZMod 2) : AddMonoidAlgebra (ZMod 2) CohnMonoid).coeff 0 = 0
  rw [coeff_single, Finsupp.single_apply, ite_eq_right]
  intro h
  have := congrArg (fun s : CohnMonoid => (s : ℚ × ℚ).1) h
  simp [pt] at this

theorem coeff_mem_ker {f : Rn n} (hf : f ∈ (εn n).ker) (m : Fin n →₀ ℕ) :
    R_124.evOrigin (f.coeff m) = 0 := by
  have := congrArg (fun g : Bn n => g.coeff m) (RingHom.mem_ker.1 hf)
  change (εn n f).coeff m = (0 : Bn n).coeff m at this
  rwa [εn_apply, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply] at this

theorem ker_le (P : Ideal (Rn n)) [P.IsPrime] (hu : MvPolynomial.C u124 ∈ P) :
    (εn n).ker ≤ P := by
  intro f hf
  have hC : ∀ r : R_124, R_124.evOrigin r = 0 → MvPolynomial.C r ∈ P := by
    intro r hr
    have : (P.comap (MvPolynomial.C : R_124 →+* Rn n)).IsPrime := Ideal.IsPrime.comap _
    have h := sub_const_mem (P := P.comap (MvPolynomial.C : R_124 →+* Rn n)) hu r
    rw [← evOrigin_eq_coeff0, hr, const124, single_zero, sub_zero] at h
    exact h
  rw [MvPolynomial.as_sum f]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.monomial_eq]
  exact P.mul_mem_right _ (hC _ (coeff_mem_ker n hf m))

/-- Coefficientwise `rho`: `ρ t = u t`. -/
noncomputable def ρn (t : Tn n) : Rn n :=
  ∑ m ∈ t.support, MvPolynomial.monomial m (rho (t.coeff m))

theorem algebraMap_ρn (t : Tn n) :
    algebraMap (Rn n) (Tn n) (ρn n t) = algebraMap (Rn n) (Tn n) (MvPolynomial.C u124) * t := by
  rw [algebraMap_Rn_Tn, algebraMap_Rn_Tn, MvPolynomial.map_C, ρn, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, iota_rho, MvPolynomial.C_mul_monomial]

theorem isInt_coeff_mul {r : Rn n} (hr : r ∈ (εn n).ker) (t : Tn n)
    (m : Fin n →₀ ℕ) : IsInt ((MvPolynomial.map iota r * t).coeff m) := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine isInt_sum _ _ fun x _ => ?_
  rw [MvPolynomial.coeff_map]
  exact isInt_mul (isInt_iota (coeff_mem_ker n hr x.1)) _

theorem ker_mul (r : Rn n) (hr : r ∈ (εn n).ker) (t : Tn n) :
    ∃ r' ∈ (εn n).ker,
      algebraMap (Rn n) (Tn n) r' = algebraMap (Rn n) (Tn n) r * t := by
  set τ := MvPolynomial.map iota r * t
  refine ⟨∑ m ∈ τ.support, MvPolynomial.monomial m (sec (τ.coeff m)), ?_, ?_⟩
  · rw [RingHom.mem_ker]
    change εn n _ = 0
    rw [εn_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.map_monomial, evOrigin_sec (isInt_coeff_mul n hr t m),
      MvPolynomial.monomial_zero]
  · rw [algebraMap_Rn_Tn, algebraMap_Rn_Tn, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum (MvPolynomial.map iota r * t)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, iota_sec (isInt_coeff_mul n hr t m)]

/-- `x = X^{(1,0)}`, `y = X^{(0,1)}`. -/
noncomputable def xn : Tn n := MvPolynomial.C (single (unitPt 0) 1)
noncomputable def yn : Tn n := MvPolynomial.C (single (unitPt 1) 1)

theorem xn_mul_yn : xn n * yn n = algebraMap (Rn n) (Tn n) (MvPolynomial.C u124) := by
  rw [algebraMap_Rn_Tn, MvPolynomial.map_C, xn, yn, ← MvPolynomial.C_mul, single_mul_single,
    one_mul, u124, iota_mono]
  congr 2
  apply Subtype.ext
  simp [unitPt, inclHom, pt]

/-! ### Integrality and the tower -/

theorem C_alpha_mem (A : Subalgebra (ZMod 2) (Tn n)) (hx : xn n ∈ A) (hy : yn n ∈ A)
    (p : MvPolynomial (Fin 2) (ZMod 2)) : (MvPolynomial.C (alpha p) : Tn n) ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show alpha (MvPolynomial.C c) = algebraMap (ZMod 2) T124 c from
      MvPolynomial.eval₂_C _ _ _]
    rw [← MvPolynomial.algebraMap_apply]
    exact A.algebraMap_mem c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    refine A.mul_mem hp ?_
    have : alpha (MvPolynomial.X i) = single (unitPt i) 1 := MvPolynomial.eval₂_X _ _ _
    rw [this]
    fin_cases i
    · exact hx
    · exact hy

/-- Every element of `T[Z]` is integral over any subalgebra containing `Z`, `x`, `y`. -/
theorem isIntegral_of_mem (A : Subalgebra (ZMod 2) (Tn n))
    (hX : ∀ i, (MvPolynomial.X i : Tn n) ∈ A) (hx : xn n ∈ A) (hy : yn n ∈ A) (t : Tn n) :
    IsIntegral A t := by
  have hCt : ∀ τ : T124, IsIntegral A (MvPolynomial.C τ : Tn n) := by
    intro τ
    let : Algebra (MvPolynomial (Fin 2) (ZMod 2)) T124 := alpha.toAlgebra
    have hτ : IsIntegral (MvPolynomial (Fin 2) (ZMod 2)) τ := alpha_isIntegral τ
    let φ : MvPolynomial (Fin 2) (ZMod 2) →+* A :=
      { toFun := fun p => ⟨MvPolynomial.C (alpha p), C_alpha_mem n A hx hy p⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }
    exact IsIntegral.map_of_comp_eq φ (MvPolynomial.C : T124 →+* Tn n) (by ext <;> rfl) hτ
  induction t using MvPolynomial.induction_on with
  | C τ => exact hCt τ
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp => exact hp.mul (isIntegral_algebraMap (x := (⟨_, hX i⟩ : A)))

/-- The denominators `(N + 1)!`. -/
def dd (N : ℕ) : ℕ := (N + 1).factorial

theorem dd_pos (N : ℕ) : 0 < dd N := Nat.factorial_pos _

/-- A point of the lattice `(1/(N+1)!) ℕ²`. -/
def latPt (N a b : ℕ) : QuadMonoid :=
  ⟨((a : ℚ) / dd N, (b : ℚ) / dd N), by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩⟩

/-- The `N`-th level `F₂[Z, X^{(1/(N+1)!,0)}, X^{(0,1/(N+1)!)}]`. -/
noncomputable def S (N : ℕ) : Subalgebra (ZMod 2) (Tn n) :=
  Algebra.adjoin (ZMod 2) (Set.range (MvPolynomial.X : Fin n → Tn n) ∪
    {MvPolynomial.C (single (latPt N 1 0) 1), MvPolynomial.C (single (latPt N 0 1) 1)})

theorem X_mem_S (N : ℕ) (i : Fin n) : (MvPolynomial.X i : Tn n) ∈ S n N :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

theorem latPt_mem_S (N a b : ℕ) : (MvPolynomial.C (single (latPt N a b) 1) : Tn n) ∈ S n N := by
  have h : (single (latPt N a b) (1 : ZMod 2) : T124) =
      (single (latPt N 1 0) 1) ^ a * (single (latPt N 0 1) 1) ^ b := by
    rw [single_pow, single_pow, single_mul_single, one_pow, one_pow, one_mul]
    congr 1
    apply Subtype.ext
    ext <;> simp [latPt, div_eq_mul_inv]
  rw [h, map_mul, map_pow, map_pow]
  refine (S n N).mul_mem ((S n N).pow_mem ?_ _) ((S n N).pow_mem ?_ _)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))

theorem latPt_eq_of_dvd {N M : ℕ} (h : dd N ∣ dd M) (a b : ℕ) :
    latPt N a b = latPt M (a * (dd M / dd N)) (b * (dd M / dd N)) := by
  apply Subtype.ext
  have hN : (dd N : ℚ) ≠ 0 := by exact_mod_cast (dd_pos N).ne'
  have hM : (dd M : ℚ) ≠ 0 := by exact_mod_cast (dd_pos M).ne'
  have hc : ((dd M / dd N : ℕ) : ℚ) = (dd M : ℚ) / dd N := Nat.cast_div h hN
  simp only [latPt, Nat.cast_mul, hc]
  ext <;> field_simp

theorem S_mono : Monotone (S n) := by
  intro N M hNM
  have hdvd : dd N ∣ dd M := Nat.factorial_dvd_factorial (by omega)
  rw [S, Algebra.adjoin_le_iff]
  rintro z (⟨i, rfl⟩ | rfl | rfl)
  · exact X_mem_S n M i
  · rw [latPt_eq_of_dvd hdvd]
    exact latPt_mem_S n M _ _
  · rw [latPt_eq_of_dvd hdvd]
    exact latPt_mem_S n M _ _

theorem exists_nat_div_eq {r : ℚ} (hr : 0 ≤ r) {D : ℕ} (hD : 0 < D) (h : r.den ∣ D) :
    ∃ a : ℕ, (a : ℚ) / D = r := by
  refine ⟨r.num.toNat * (D / r.den), ?_⟩
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have hc : ((D / r.den : ℕ) : ℚ) = (D : ℚ) / r.den := Nat.cast_div h hden
  have hnum : ((r.num.toNat : ℕ) : ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  rw [Nat.cast_mul, hc, hnum]
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  calc (r.num : ℚ) * ((D : ℚ) / r.den) / D = (r.num : ℚ) / r.den := by field_simp
    _ = r := Rat.num_div_den r

theorem single_mem_some_S (q : QuadMonoid) (c : ZMod 2) :
    ∃ N, (MvPolynomial.C (single q c) : Tn n) ∈ S n N := by
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) c with rfl | rfl
  · exact ⟨0, by rw [single_zero, map_zero]; exact (S n 0).zero_mem⟩
  set N := (q : ℚ × ℚ).1.den * (q : ℚ × ℚ).2.den
  have h1 : (q : ℚ × ℚ).1.den ∣ dd N := Nat.dvd_factorial (q : ℚ × ℚ).1.den_pos
    (Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (q : ℚ × ℚ).2.den_pos))
  have h2 : (q : ℚ × ℚ).2.den ∣ dd N := Nat.dvd_factorial (q : ℚ × ℚ).2.den_pos
    (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (q : ℚ × ℚ).1.den_pos))
  obtain ⟨a, ha⟩ := exists_nat_div_eq q.property.1 (dd_pos N) h1
  obtain ⟨b, hb⟩ := exists_nat_div_eq q.property.2 (dd_pos N) h2
  have : q = latPt N a b := by
    apply Subtype.ext
    simp only [latPt, ha, hb]
  exact ⟨N, this ▸ latPt_mem_S n N a b⟩

theorem exhaust (t : Tn n) : ∃ N, t ∈ S n N := by
  have hmono := S_mono n
  induction t using MvPolynomial.induction_on with
  | C τ =>
    induction τ using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero]; exact (S n 0).zero_mem⟩
    | add a b ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨M, hM⟩ := hb
      refine ⟨max N M, ?_⟩
      rw [map_add]
      exact (S n _).add_mem (hmono (le_max_left _ _) hN) (hmono (le_max_right _ _) hM)
    | single q c => exact single_mem_some_S n q c
  | add p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨M, hM⟩ := hq
    exact ⟨max N M, (S n _).add_mem (hmono (le_max_left _ _) hN) (hmono (le_max_right _ _) hM)⟩
  | mul_X p i hp =>
    obtain ⟨N, hN⟩ := hp
    exact ⟨N, (S n N).mul_mem hN (X_mem_S n N i)⟩

theorem xn_mem_S (N : ℕ) : xn n ∈ S n N := by
  have : unitPt 0 = latPt N (dd N) 0 := by
    apply Subtype.ext
    have : (dd N : ℚ) ≠ 0 := by exact_mod_cast (dd_pos N).ne'
    simp [unitPt, latPt, this]
  rw [xn, this]
  exact latPt_mem_S n N _ _

theorem yn_mem_S (N : ℕ) : yn n ∈ S n N := by
  have : unitPt 1 = latPt N 0 (dd N) := by
    apply Subtype.ext
    have : (dd N : ℚ) ≠ 0 := by exact_mod_cast (dd_pos N).ne'
    simp [unitPt, latPt, this]
  rw [yn, this]
  exact latPt_mem_S n N _ _

theorem isAffineTower : R_124.IsAffineTower (S n) where
  mono := S_mono n
  exhaust := exhaust n
  finiteType N := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact Subalgebra.fg_def.2 ⟨_, ((Set.finite_range _).union (Set.toFinite _)), rfl⟩
  integral N := ⟨isIntegral_of_mem n (S n N) (X_mem_S n N) (xn_mem_S n N) (yn_mem_S n N)⟩

/-- **`R_124[Z₁, …, Z_n]` in the abstract setting.** -/
noncomputable def data : R_124.Data (ZMod 2) (Rn n) (Tn n) (Bn n) where
  inj := MvPolynomial.map_injective _ iota_injective
  u := MvPolynomial.C u124
  ρ := ρn n
  algebraMap_ρ := algebraMap_ρn n
  j := jn n
  ε := εn n
  ε_j := εn_jn n
  ε_u := by
    rw [εn_apply, MvPolynomial.map_C, evOrigin_u124, map_zero]
  ker_le P _ hu := ker_le n P hu
  ker_mul := ker_mul n
  x := xn n
  y := yn n
  xy := xn_mul_yn n
  S := S n
  tower := isAffineTower n
  integral := by
    refine isIntegral_of_mem n _ (fun i => Algebra.subset_adjoin (Or.inl ⟨MvPolynomial.X i, ?_⟩))
      (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
    change algebraMap (Rn n) (Tn n) (MvPolynomial.map (algebraMap (ZMod 2) R_124)
      (MvPolynomial.X i)) = _
    rw [MvPolynomial.map_X, algebraMap_Rn_Tn, MvPolynomial.map_X]
  fgB := inferInstance

/-- **Every `R_124[Z₁, …, Z_n]` is catenary.** -/
theorem isCatenaryOrder_mvPolynomial : IsCatenaryOrder (PrimeSpectrum (Rn n)) :=
  (data n).isCatenaryOrder

end DartLean.R_124
