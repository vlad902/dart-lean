module

public import DartLean.Ring
public import DartLean.Slop.RingProperties.P_34.Meta
public import DartLean.Slop.RingTheorems.T_100030
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

namespace DartLean

/-! # Generic tools for stating subset data of finite rings -/

/-- In a finite ring the zero divisors are exactly the non-units
(`isUnit_iff_mem_nonZeroDivisors_of_finite`). -/
theorem zeroDivisors_eq_compl_units_of_finite {R : Type*} [Ring R] [Finite R] :
    zeroDivisors R = (units R)ᶜ := by
  ext r
  simp [zeroDivisors, units, isUnit_iff_mem_nonZeroDivisors_of_finite]

/-- In a commutative ring the prime radical is the set of nilpotent elements (commutative rings
are 2-primal: `P_34_of_isMulCommutative`, then `DartLean.T_100030`). -/
theorem primeRadical_eq_nilpotents_of_commRing {R : Type*} [CommRing R] :
    (primeRadical R : Set R) = nilpotents R :=
  DartLean.T_100030 (P_34_of_isMulCommutative R inferInstance)

/-- In a finite monoid with zero an element is nilpotent iff its `|M|`-th power vanishes. -/
theorem isNilpotent_iff_pow_card_eq_zero {M : Type*} [MonoidWithZero M] [Finite M] {x : M} :
    IsNilpotent x ↔ x ^ Nat.card M = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨_, h⟩⟩
  have := Fintype.ofFinite M
  obtain ⟨i, j, hij, hxij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Nat.card M + 1) => x ^ (k : ℕ)) (by simp [Nat.card_eq_fintype_card])
  wlog hlt : (i : ℕ) < j generalizing i j
  · exact this j i hij.symm hxij.symm (lt_of_le_of_ne (not_lt.mp hlt)
      (fun h => hij (Fin.ext h.symm)))
  obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = i + d := ⟨j - i, by omega⟩
  have hdpos : 0 < d := by omega
  have hper : ∀ k : ℕ, x ^ (i : ℕ) = x ^ ((i : ℕ) + k * d) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x ^ (i : ℕ) = x ^ ((i : ℕ) + k * d) := ih
        _ = x ^ (i : ℕ) * x ^ (k * d) := by rw [← pow_add]
        _ = x ^ (j : ℕ) * x ^ (k * d) := by rw [hxij]
        _ = x ^ ((i : ℕ) + (k + 1) * d) := by rw [← pow_add, hd]; congr 1; ring
  have hzero : x ^ (i : ℕ) = 0 := by
    rw [hper n]
    exact pow_eq_zero_of_le (by nlinarith) hn
  exact pow_eq_zero_of_le (by omega) hzero

instance {R : Type*} [Finite R] : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv

/-- **Left socle of a finite ring**: `x ∈ soc(R)` iff `J(R) · x = 0`. -/
theorem mem_socle_iff_of_finite {R : Type*} [Ring R] [Finite R] {x : R} :
    x ∈ Ring.socle R ↔ ∀ j ∈ Ring.jacobson R, j * x = 0 := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal]

/-- A left ideal is essential iff it meets every nonzero cyclic submodule. -/
theorem isEssential_iff_forall_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : Submodule R M} :
    IsEssential N ↔ ∀ m : M, m ≠ 0 → ∃ r : R, r • m ≠ 0 ∧ r • m ∈ N := by
  constructor
  · intro h m hm
    have h1 := h (Submodule.span R {m}) (by simpa using hm)
    obtain ⟨y, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hy.1).2
    exact ⟨r, by rw [hr]; exact hy.2, by rw [hr]; exact (Submodule.mem_inf.mp hy.1).1⟩
  · intro h K hK
    obtain ⟨m, hmK, hm⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨r, hr, hrN⟩ := h m hm
    intro hbot
    have : r • m ∈ N ⊓ K := ⟨hrN, K.smul_mem r hmK⟩
    rw [hbot] at this
    exact hr (by simpa using this)

/-- **Left singular ideal, elementwise**: `z` is singular iff every nonzero `y` has a nonzero left
multiple `r y` killed by `z`. -/
theorem mem_singularIdeal_iff_forall {R : Type*} [Ring R] {z : R} :
    z ∈ singularIdeal R ↔ ∀ y : R, y ≠ 0 → ∃ r : R, r * y ≠ 0 ∧ r * y * z = 0 := by
  rw [mem_singularIdeal, isEssential_iff_forall_ne_zero]
  simp [leftAnnihilator, smul_eq_mul]

namespace TrivSqZeroExt

/-- An element of a trivial extension is nilpotent iff its image in the base ring is. -/
theorem isNilpotent_iff_fst {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] {x : TrivSqZeroExt R M} :
    IsNilpotent x ↔ IsNilpotent x.fst := by
  constructor
  · intro h
    exact h.map (fstRingHom R M)
  · rintro ⟨n, hn⟩
    have h1 : (x ^ n).fst = 0 := by
      rw [show (x ^ n).fst = (fstRingHom R M) (x ^ n) from rfl, map_pow]; exact hn
    have h2 : x ^ n = TrivSqZeroExt.inr (x ^ n).snd := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (x ^ n), h1]; simp
    refine ⟨n * 2, ?_⟩
    rw [pow_mul, pow_two]
    nth_rewrite 1 [h2]
    nth_rewrite 2 [h2]
    exact TrivSqZeroExt.inr_mul_inr _ _ _

end TrivSqZeroExt

/-- **Right singular ideal, elementwise**: `z` is right singular iff every nonzero `y` has a
nonzero right multiple `y r` with `z (y r) = 0`. -/
theorem op_mem_singularIdeal_iff_forall {R : Type*} [Ring R] {z : R} :
    MulOpposite.op z ∈ singularIdeal Rᵐᵒᵖ ↔
      ∀ y : R, y ≠ 0 → ∃ r : R, y * r ≠ 0 ∧ z * (y * r) = 0 := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h y hy
    obtain ⟨r, hr, hr0⟩ := h (MulOpposite.op y) (by simpa using hy)
    obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
    refine ⟨r, ?_, ?_⟩
    · intro h0; apply hr
      rw [← MulOpposite.op_mul, h0, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul] at hr0
      exact MulOpposite.op_injective (hr0.trans MulOpposite.op_zero.symm)
  · intro h y hy
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨r, hr, hr0⟩ := h y (by simpa using hy)
    refine ⟨MulOpposite.op r, ?_, ?_⟩
    · rw [← MulOpposite.op_mul]; intro h0; exact hr (MulOpposite.op_injective h0)
    · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, hr0, MulOpposite.op_zero]

/-- **Right socle of a finite ring**: `x ∈ soc(R_R)` iff `x · J(R) = 0`. -/
theorem op_mem_socle_iff_of_finite {R : Type*} [Ring R] [Finite R] {x : R} :
    MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ ↔ ∀ j ∈ Ring.jacobson R, x * j = 0 := by
  rw [mem_socle_iff_of_finite]
  constructor
  · intro h j hj
    have := h (MulOpposite.op j) ((TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mpr hj)
    rw [← MulOpposite.op_mul] at this
    exact MulOpposite.op_injective this
  · intro h j hj
    obtain ⟨j, rfl⟩ := MulOpposite.op_surjective j
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h j ((TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mp hj))

/-! ### Powers of an ideal, elementwise -/

section IdealPow

variable {R : Type*} [Ring R]

theorem mul_mem_pow_succ {I : Ideal R} {k : ℕ} {a b : R} (ha : a ∈ I ^ k) (hb : b ∈ I) :
    a * b ∈ I ^ (k + 1) := by
  rw [Submodule.pow_succ]
  exact Submodule.mul_mem_mul ha hb

theorem mem_pow_one {I : Ideal R} {a : R} : a ∈ I ^ 1 ↔ a ∈ I := by
  rw [Submodule.pow_one]

/-- **Induction on `I ^ (k+1)`**: to show that every element of `I^(k+1)` satisfies an
additive-closed predicate `P` it suffices to check products `a * b` with `a ∈ I^k`, `b ∈ I`. -/
theorem mem_pow_succ_induction {I : Ideal R} {k : ℕ} {P : R → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ a ∈ I ^ k, ∀ b ∈ I, P (a * b))
    {x : R} (hx : x ∈ I ^ (k + 1)) : P x := by
  rw [Submodule.pow_succ] at hx
  exact Submodule.mul_induction_on hx (fun a ha b hb => hmul a ha b hb) (fun x y => hadd x y)

end IdealPow

/-! ### Prime radical = Jacobson radical for a finite (Artinian) ring -/

section PrimeRadical

variable {R : Type*} [Ring R]

/-- A nilpotent two-sided ideal lies in the prime radical. -/
theorem mem_primeRadical_of_pow_eq_bot {I : Ideal R} [I.IsTwoSided] {n : ℕ} (hn : I ^ n = ⊥)
    {x : R} (hx : x ∈ I) : x ∈ primeRadical R := by
  rw [mem_primeRadical]
  intro P hP
  have key : ∀ k : ℕ, (∀ y ∈ I ^ k, y ∈ P) → ∀ y ∈ I, y ∈ P := by
    intro k
    induction k with
    | zero =>
      intro h
      exfalso
      have h1 : (1 : R) ∈ P := h 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
      exact hP.1 ((TwoSidedIdeal.one_mem_iff P).1 h1)
    | succ k ih =>
      intro h
      by_contra hcon
      push Not at hcon
      obtain ⟨a, haI, haP⟩ := hcon
      refine haP ?_
      refine ih (fun b hb => ?_) a haI
      rcases hP.2 a b (fun r => h _ (by
        rw [Ideal.IsTwoSided.pow_succ]
        exact Submodule.mul_mem_mul (I.mul_mem_right r haI) hb)) with h1 | h1
      · exact absurd h1 haP
      · exact h1
  exact key n (fun y hy => by rw [hn, Submodule.mem_bot] at hy; rw [hy]; exact P.zero_mem) x hx

/-- **If the Jacobson radical is nilpotent, it is the prime radical.** The prime radical is nil,
hence inside `J` (Lam, *A First Course in Noncommutative Rings*, Lemma (4.11)); a nilpotent ideal
lies in every prime ideal. -/
theorem primeRadical_eq_jacobson_of_isNilpotent (hJ : IsNilpotent (Ring.jacobson R)) :
    (primeRadical R : Set R) = Ring.jacobson R := by
  ext x
  constructor
  · intro hx
    rw [SetLike.mem_coe, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hyx : y * x ∈ primeRadical R := (primeRadical R).mul_mem_left y x hx
    exact (isNilpotent_of_mem_primeRadical hyx).isUnit_one_add
  · intro hx
    obtain ⟨n, hn⟩ := hJ
    have hn' : Ring.jacobson R ^ n = ⊥ := hn.trans Ideal.zero_eq_bot
    exact mem_primeRadical_of_pow_eq_bot hn' hx

/-- **For a finite ring the prime radical is the Jacobson radical.** -/
theorem primeRadical_eq_jacobson_of_finite [Finite R] :
    (primeRadical R : Set R) = Ring.jacobson R :=
  primeRadical_eq_jacobson_of_isNilpotent IsSemiprimaryRing.isNilpotent

end PrimeRadical

/-- **Left singular ideal of a finite ring**: `z` is singular iff it kills the left socle on the
right, `soc(R) · z = 0` (a left ideal is essential iff it contains every minimal left ideal). -/
theorem mem_singularIdeal_iff_socle_mul {R : Type*} [Ring R] [Finite R] {z : R} :
    z ∈ singularIdeal R ↔ ∀ s ∈ Ring.socle R, s * z = 0 := by
  rw [mem_singularIdeal]
  constructor
  · intro h s hs
    have hle : Ring.socle R ≤ leftAnnihilator {z} := by
      rw [socle_eq_sSup_atoms]
      refine sSup_le fun A hA => ?_
      by_contra hAle
      apply h A hA.1
      rw [inf_comm]
      have : A ⊓ leftAnnihilator {z} = ⊥ := by
        rcases hA.le_iff.mp inf_le_left with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ inf_le_right) hAle
      exact this
    have := hle hs
    simpa [mem_leftAnnihilator_singleton] using this
  · intro h
    refine IsEssential.mono (fun s hs => ?_) (isEssential_socle_of_isArtinianRing R)
    simpa [mem_leftAnnihilator_singleton] using h s hs

/-- **Left socle of a left Artinian ring**: `x ∈ soc(R)` iff `J(R) · x = 0`. -/
theorem mem_socle_iff_of_isArtinianRing {R : Type*} [Ring R] [IsArtinianRing R] {x : R} :
    x ∈ Ring.socle R ↔ ∀ j ∈ Ring.jacobson R, j * x = 0 := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal]

/-- **Left singular ideal of a left Artinian ring**: `z` is singular iff `soc(R) · z = 0`. -/
theorem mem_singularIdeal_iff_socle_mul_of_isArtinianRing {R : Type*} [Ring R] [IsArtinianRing R]
    {z : R} : z ∈ singularIdeal R ↔ ∀ s ∈ Ring.socle R, s * z = 0 := by
  rw [mem_singularIdeal]
  constructor
  · intro h s hs
    have hle : Ring.socle R ≤ leftAnnihilator {z} := by
      rw [socle_eq_sSup_atoms]
      refine sSup_le fun A hA => ?_
      by_contra hAle
      apply h A hA.1
      rw [inf_comm]
      have : A ⊓ leftAnnihilator {z} = ⊥ := by
        rcases hA.le_iff.mp inf_le_left with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ inf_le_right) hAle
      exact this
    have := hle hs
    simpa [mem_leftAnnihilator_singleton] using this
  · intro h
    refine IsEssential.mono (fun s hs => ?_) (isEssential_socle_of_isArtinianRing R)
    simpa [mem_leftAnnihilator_singleton] using h s hs

/-- **Singular ideal of a commutative ring with a minimum nonzero ideal `(e)`**:
`z` is singular iff `e z = 0`. -/
theorem mem_singularIdeal_iff_of_isLeast {R : Type*} [CommRing R] {e : R} (he : e ≠ 0)
    (hmin : ∀ I : Ideal R, I ≠ ⊥ → Ideal.span {e} ≤ I) {z : R} :
    z ∈ singularIdeal R ↔ e * z = 0 := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h
    obtain ⟨r, hr, hr0⟩ := h e he
    have hne : (Ideal.span {r * e}) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hmem : e ∈ Ideal.span {r * e} := hmin _ hne (Ideal.subset_span rfl)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← hs, mul_assoc, hr0, mul_zero]
  · intro h y hy
    have hne : (Ideal.span {y}) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have hmem : e ∈ Ideal.span {y} := hmin _ hne (Ideal.subset_span rfl)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨r, by rw [hr]; exact he, by rw [hr]; exact h⟩

/-- **A commutative Artinian local ring has singular ideal equal to its Jacobson radical.** -/
theorem coe_singularIdeal_eq_jacobson_of_isArtinianRing_of_isLocalRing {R : Type*} [CommRing R]
    [IsArtinianRing R] [IsLocalRing R] : (singularIdeal R : Set R) = Ring.jacobson R := by
  ext z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul_of_isArtinianRing, SetLike.mem_coe]
  constructor
  · intro h
    by_contra hz
    have hu : IsUnit z := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hz
      exact not_not.mp ((IsLocalRing.mem_maximalIdeal z).not.mp hz |> fun h => by
        simpa [mem_nonunits_iff] using h)
    have hsoc : Ring.socle R = ⊥ := by
      rw [eq_bot_iff]
      intro s hs
      rw [Ideal.mem_bot]
      exact (hu.mul_left_eq_zero).mp (h s hs)
    have hess := isEssential_socle_of_isArtinianRing R
    have := hess ⊤ (by simp)
    rw [hsoc] at this
    simp at this
  · intro hz s hs
    rw [mul_comm]
    exact jacobson_mul_socle_eq_zero hz hs

/-- **Right socle of a right Artinian ring**: `x ∈ soc(R_R)` iff `x · J(R) = 0`. -/
theorem op_mem_socle_iff_of_isArtinianRing {R : Type*} [Ring R] [IsArtinianRing Rᵐᵒᵖ] {x : R} :
    MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ ↔ ∀ j ∈ Ring.jacobson R, x * j = 0 := by
  rw [mem_socle_iff_of_isArtinianRing]
  constructor
  · intro h j hj
    have := h (MulOpposite.op j) ((TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mpr hj)
    rw [← MulOpposite.op_mul] at this
    exact MulOpposite.op_injective this
  · intro h j hj
    obtain ⟨j, rfl⟩ := MulOpposite.op_surjective j
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h j ((TauCeti.Ring.op_mem_jacobson_mulOpposite_iff).mp hj))

end DartLean
