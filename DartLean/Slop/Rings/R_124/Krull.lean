module

public import DartLean.Slop.Rings.R_124.Monomial
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import DartLean.Slop.Rings.R_124.P_123

@[expose] public section

/-! # Krull dimension of `RING_000124` (Cohn's `F₂[Γ]`)

`dim F₂[Γ] = 2`.

* `≤ 2`: every monomial `x = X^γ` is algebraic over `D = F₂[s, t]`, `s = X^{(1,1)}`,
  `t = X^{(1,2)}`: if `Nγ = (p, q) ∈ ℕ²` then `s^q t^p x^N = s^{2p} t^q`.  So `trdeg F₂[Γ] ≤ 2`, and
  `dim ≤ trdeg` (`TauCeti.ringKrullDim_le_toENat_trdeg`).
* `≥ 2`: `0 ⊊ ker φ ⊊ ker ε`, where `φ : F₂[Γ] → F₂[ℚ]`, `X^{(a,b)} ↦ T^a` (prime since `F₂[ℚ]` is
  a domain; `X^{(1,1)} - X^{(1,2)} ∈ ker φ`) and `ε : F₂[Γ] → F₂` is the "constant term"
  homomorphism (`X^γ ↦ 0` for `γ ≠ 0`; a ring hom since `γ + δ = 0` in `Γ` forces `γ = δ = 0`).
  `ker φ ⊆ ker ε` since `(0,0)` is the only point of `Γ` with first coordinate `0`, and
  `X^{(1,1)} ∈ ker ε \ ker φ`.
-/

namespace DartLean

namespace R_124.Core

open AddMonoidAlgebra Algebra

local notation "A" => AddMonoidAlgebra (ZMod 2) CohnMonoid

/-! ### Upper bound -/

/-- `s = X^{(1,1)}`. -/
noncomputable def sGen : A := single (pt 1 1 one_pos one_pos) 1

/-- `t = X^{(1,2)}`. -/
noncomputable def tGen : A := single (pt 1 2 one_pos two_pos) 1

/-- `D = F₂[s, t]`. -/
noncomputable abbrev Dst : Subalgebra (ZMod 2) A := adjoin (ZMod 2) {sGen, tGen}

/-- A multiple of `γ` with natural-number coordinates. -/
theorem exists_nsmul_eq (γ : CohnMonoid) :
    ∃ N p q : ℕ, 0 < N ∧ ((N • γ : CohnMonoid) : ℚ × ℚ) = ((p : ℚ), (q : ℚ)) := by
  set a := (γ : ℚ × ℚ).1
  set b := (γ : ℚ × ℚ).2
  have ha : 0 ≤ a.num := Rat.num_nonneg.mpr (fst_nonneg γ)
  have hb : 0 ≤ b.num := Rat.num_nonneg.mpr (snd_nonneg γ)
  refine ⟨a.den * b.den, a.num.toNat * b.den, b.num.toNat * a.den,
    Nat.mul_pos a.den_pos b.den_pos, ?_⟩
  have hea : ((a.num.toNat : ℤ) : ℚ) = a.num := by exact_mod_cast Int.toNat_of_nonneg ha
  have heb : ((b.num.toNat : ℤ) : ℚ) = b.num := by exact_mod_cast Int.toNat_of_nonneg hb
  have hma := Rat.mul_den_eq_num a
  have hmb := Rat.mul_den_eq_num b
  simp only [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
  refine Prod.ext ?_ ?_
  · change ((a.den * b.den : ℕ) : ℚ) * a = _
    push_cast at hea ⊢
    rw [hea, ← hma]; ring
  · change ((a.den * b.den : ℕ) : ℚ) * b = _
    push_cast at heb ⊢
    rw [heb, ← hmb]; ring

/-- `c · x^N = d` with `c ≠ 0` in a subalgebra `D` makes `x` algebraic over `D`. -/
theorem isAlgebraic_of_mul_pow_eq {D : Subalgebra (ZMod 2) A} {x : A} {N : ℕ} (hN : 0 < N)
    (c d : D) (hc : c ≠ 0) (h : (c : A) * x ^ N = d) : IsAlgebraic D x := by
  refine ⟨Polynomial.C c * Polynomial.X ^ N - Polynomial.C d, fun h0 => hc ?_, ?_⟩
  · have := congrArg (fun f => f.coeff N) h0
    simpa [Polynomial.coeff_C, hN.ne'] using this
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rw [sub_eq_zero]
    exact h

/-- Every monomial is algebraic over `F₂[s, t]`. -/
theorem isAlgebraic_single (γ : CohnMonoid) : IsAlgebraic Dst (single γ (1 : ZMod 2) : A) := by
  obtain ⟨N, p, q, hN, hγ⟩ := exists_nsmul_eq γ
  have hs : sGen ∈ Dst := subset_adjoin (Set.mem_insert _ _)
  have ht : tGen ∈ Dst := subset_adjoin (Set.mem_insert_of_mem _ rfl)
  let c : Dst := ⟨sGen, hs⟩ ^ q * ⟨tGen, ht⟩ ^ p
  let d : Dst := ⟨sGen, hs⟩ ^ (2 * p) * ⟨tGen, ht⟩ ^ q
  have hc' : (c : A) = single (q • pt 1 1 one_pos one_pos + p • pt 1 2 one_pos two_pos) 1 := by
    simp only [c, Subalgebra.coe_mul, Subalgebra.coe_pow, sGen, tGen, single_pow,
      single_mul_single, one_pow, mul_one]
  have hd' : (d : A) = single ((2 * p) • pt 1 1 one_pos one_pos + q • pt 1 2 one_pos two_pos) 1 := by
    simp only [d, Subalgebra.coe_mul, Subalgebra.coe_pow, sGen, tGen, single_pow,
      single_mul_single, one_pow, mul_one]
  refine isAlgebraic_of_mul_pow_eq hN c d (fun h0 => ?_) ?_
  · have : (c : A) = 0 := by rw [h0]; rfl
    exact DartLean.single_one_ne_zero _ (hc' ▸ this)
  · rw [hc', hd', single_pow, single_mul_single, one_pow, mul_one]
    congr 1
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, hγ]
    simp only [AddSubmonoidClass.coe_nsmul, coe_pt]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

instance : Algebra.IsAlgebraic Dst A := by
  refine ⟨fun f => ?_⟩
  change f ∈ Subalgebra.algebraicClosure Dst A
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact Subalgebra.zero_mem _
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | single m r =>
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · rw [single_zero]
      exact Subalgebra.zero_mem _
    · exact isAlgebraic_single m

/-- `trdeg_{F₂} F₂[Γ] ≤ 2`. -/
theorem trdeg_le_two : trdeg (ZMod 2) A ≤ 2 := by
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod 2) ({sGen, tGen} : Set A)).trans ?_
  refine (Cardinal.mk_insert_le).trans ?_
  rw [Cardinal.mk_singleton]
  norm_num

/-! ### Lower bound -/

/-- `X^{(a,b)} ↦ T^a`. -/
noncomputable abbrev phi0 : A →+* AddMonoidAlgebra (ZMod 2) ℚ := phiW 0

/-- The constant-term character of `Γ`. -/
noncomputable def chi : Multiplicative CohnMonoid →* ZMod 2 where
  toFun s := if s.toAdd = 0 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    have key : a.toAdd + b.toAdd = 0 ↔ a.toAdd = 0 ∧ b.toAdd = 0 := by
      constructor
      · intro h
        have h1 := congrArg (fun s : CohnMonoid => (s : ℚ × ℚ).1) h
        have h2 := congrArg (fun s : CohnMonoid => (s : ℚ × ℚ).2) h
        simp only [AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, ZeroMemClass.coe_zero,
          Prod.fst_zero, Prod.snd_zero] at h1 h2
        have := fst_nonneg a.toAdd; have := fst_nonneg b.toAdd
        have := snd_nonneg a.toAdd; have := snd_nonneg b.toAdd
        refine ⟨Subtype.ext (Prod.ext ?_ ?_), Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
          simp <;> linarith
      · rintro ⟨ha, hb⟩; rw [ha, hb, add_zero]
    simp only [toAdd_mul, key]
    split_ifs <;> simp_all

/-- The constant-term homomorphism `ε : F₂[Γ] → F₂`. -/
noncomputable def eps : A →+* ZMod 2 :=
  (AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid chi).toRingHom

theorem eps_eq_coeff (f : A) : eps f = f.coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, coeff_add, add_apply]
  | single m r =>
    simp only [eps, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_single, chi,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, coeff_single, Finsupp.single_apply]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.symm), smul_zero]

theorem coeff_phi0_zero (f : A) : (phi0 f).coeff 0 = f.coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, add_apply, hx, hy, coeff_add,
      add_apply]
  | single m r =>
    rw [show phi0 (single m r) = single (wt 0 m) r from AddMonoidAlgebra.mapDomain_single]
    simp only [coeff_single, Finsupp.single_apply, wt_apply, zero_mul, add_zero]
    by_cases hm : m = 0
    · subst hm; simp
    · have h1 := (pos_of_ne_zero hm).1
      simp [Ne.symm h1.ne', Ne.symm hm]

theorem two_le_ringKrullDim : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
  let P0 : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  let P1 : PrimeSpectrum A := ⟨RingHom.ker phi0, RingHom.ker_isPrime _⟩
  let P2 : PrimeSpectrum A := ⟨RingHom.ker eps, RingHom.ker_isPrime _⟩
  have hu1 : sGen ∉ RingHom.ker phi0 := by
    rw [RingHom.mem_ker, sGen,
      show phi0 (single _ 1) = single (wt 0 (pt 1 1 one_pos one_pos)) 1 from
        AddMonoidAlgebra.mapDomain_single]
    intro h
    have := congrArg (fun x : AddMonoidAlgebra (ZMod 2) ℚ => x.coeff (wt 0 (pt 1 1 one_pos one_pos))) h
    simp [coeff_single] at this
  have hu2 : sGen ∈ RingHom.ker eps := by
    have hne : pt 1 1 one_pos one_pos ≠ 0 := fun h => by
      have := congrArg (fun s : CohnMonoid => (s : ℚ × ℚ).1) h
      simp at this
    rw [RingHom.mem_ker, eps_eq_coeff, sGen, coeff_single, Finsupp.single_apply]
    simp [Ne.symm hne]
  have h01 : P0 < P1 := by
    refine lt_of_le_of_ne (fun x hx => by simp [P0] at hx; simp [hx]) fun h => ?_
    have hmem : sGen - tGen ∈ RingHom.ker phi0 := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, sGen, tGen]
      simp only [phi0, phiW, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, wt_apply, coe_pt, zero_mul, add_zero]
    have : sGen - tGen ∈ (P0.asIdeal) := by rw [show P0 = P1 from h]; exact hmem
    rw [Ideal.mem_bot, sub_eq_zero] at this
    have := congrArg (fun x : A => x.coeff (pt 1 1 one_pos one_pos)) this
    have hne : pt 1 2 one_pos two_pos ≠ pt 1 1 one_pos one_pos := fun h' => by
      have := congrArg (fun s : CohnMonoid => (s : ℚ × ℚ).2) h'
      norm_num at this
    simp [sGen, tGen, coeff_single, hne] at this
  have h12 : P1 < P2 := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun h => hu1 ?_
    · change x ∈ RingHom.ker eps
      rw [RingHom.mem_ker, eps_eq_coeff, ← coeff_phi0_zero, (RingHom.mem_ker).mp hx]
      rfl
    · change sGen ∈ P1.asIdeal; rw [h]; exact hu2
  refine Order.le_krullDim_iff.mpr ⟨⟨2, ![P0, P1, P2], fun i => ?_⟩, rfl⟩
  fin_cases i
  · exact h01
  · exact h12

/-- **`dim F₂[Γ] = 2`.** -/
theorem ringKrullDim_eq_two : ringKrullDim A = 2 :=
  have htrdeg : (Algebra.trdeg (ZMod 2) A).toENat ≤ (2 : ℕ∞) := by
    simpa using Cardinal.toENat.monotone trdeg_le_two
  le_antisymm ((TauCeti.ringKrullDim_le_toENat_trdeg (ZMod 2) A).trans
    (WithBot.coe_le_coe.mpr htrdeg)) two_le_ringKrullDim

end R_124.Core

end DartLean
