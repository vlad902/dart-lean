module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist
public import DartLean.Slop.OreExtension.SkewPolynomialDomain
public import DartLean.Slop.OreExtension.SkewPolynomialMap
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # `𝔽₂⟨x, y⟩` has infinite classical Krull dimension

The argument of `DartLean/Slop/Rings/R_165/Krull.lean` (for the rational free algebra) verbatim
over `𝔽₂`.  For `m ≥ 1` let `Tₘ = 𝔽₂[tᵢ : i ∈ ℤ/m]` with the cyclic shift `σₘ : tᵢ ↦ tᵢ₊₁` (an injective ring
endomorphism, so `Bₘ = Tₘ[y; σₘ]` is a domain), and `ψₘ : 𝔽₂⟨x, y⟩ → Bₘ`, `x ↦ t₀`, `y ↦ y`.
The kernels `Kₘ = ker ψₘ` are (completely) prime.  Reducing indices mod `m` (`t_i ↦ t_{i mod m}`)
is `σ`-equivariant, so `ψₘ` factors through `ψ₂ₘ` and `K₂ₘ ⊆ Kₘ`; the inclusion is strict, since
`yᵐx - xyᵐ ↦ (tₘ - t₀) yᵐ`, which vanishes in `Bₘ` but not in `B₂ₘ`.  Hence
`K₁ ⊋ K₂ ⊋ K₄ ⊋ ⋯` is an infinite strictly descending chain of primes.
-/

namespace DartLean

namespace R_163

open _root_.SkewPolynomial

local notation "FA" => FreeAlgebra (ZMod 2) (Fin 2)

/-- `Tₘ = 𝔽₂[tᵢ : i ∈ ℤ/m]`. -/
def Tm (m : ℕ) : Type := MvPolynomial (ZMod m) (ZMod 2)

noncomputable instance (m : ℕ) : CommRing (Tm m) := inferInstanceAs (CommRing (MvPolynomial _ (ZMod 2)))

instance (m : ℕ) : IsDomain (Tm m) := inferInstanceAs (IsDomain (MvPolynomial (ZMod m) (ZMod 2)))

/-- The variable `tᵢ`. -/
noncomputable def t {m : ℕ} (i : ZMod m) : Tm m := MvPolynomial.X i

/-- The cyclic shift `tᵢ ↦ tᵢ₊₁`. -/
noncomputable def shift (m : ℕ) : Tm m →+* Tm m :=
  (MvPolynomial.rename (fun i : ZMod m => i + 1) :
    MvPolynomial (ZMod m) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (ZMod m) (ZMod 2)).toRingHom

theorem shift_injective (m : ℕ) : Function.Injective (shift m) :=
  MvPolynomial.rename_injective _ (add_left_injective 1)

theorem shift_t {m : ℕ} (i : ZMod m) : shift m (t i) = t (i + 1) :=
  MvPolynomial.rename_X _ _

theorem shift_iterate_t {m : ℕ} (k : ℕ) (i : ZMod m) :
    (⇑(shift m))^[k] (t i) = t (i + (k : ZMod m)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, shift_t, ih]
    congr 1; push_cast; ring

noncomputable instance (m : ℕ) : MulSemiringAction (Multiplicative ℕ) (Tm m) :=
  (shift m).powersMulSemiringAction

theorem phi_eq (m : ℕ) : (SkewPolynomial.φ : Tm m →+* Tm m) = shift m :=
  phi_powersMulSemiringAction (shift m)

/-- `Bₘ = Tₘ[y; σₘ]`. -/
abbrev Bm (m : ℕ) : Type := SkewPolynomial (Tm m)

instance (m : ℕ) : IsDomain (Bm m) :=
  SkewPolynomial.isDomain_of_injective (by rw [phi_eq]; exact shift_injective m)

/-- Ring homomorphisms out of `𝔽₂` have central image (it is `{0, 1}`). -/
theorem zmod2_commute {B : Type*} [Ring B] (f : ZMod 2 →+* B) (q : ZMod 2) (b : B) :
    f q * b = b * f q := by
  rw [← ZMod.natCast_zmod_val q, map_natCast]
  exact Nat.cast_commute _ b

noncomputable instance (m : ℕ) : Algebra (ZMod 2) (Bm m) :=
  RingHom.toAlgebra' ((CRingHom : Tm m →+* Bm m).comp
    (algebraMap (ZMod 2) (MvPolynomial (ZMod m) (ZMod 2)) : ZMod 2 →+* Tm m))
    (fun q b => zmod2_commute _ q b)

/-- `ψₘ : 𝔽₂⟨x, y⟩ → Tₘ[y; σₘ]`, `x ↦ t₀`, `y ↦ y`. -/
noncomputable def psi (m : ℕ) : FA →+* Bm m :=
  (FreeAlgebra.lift (ZMod 2) (fun i : Fin 2 => if i = 0 then C (t 0) else (X : Bm m))).toRingHom

theorem psi_x (m : ℕ) : psi m (FreeAlgebra.ι (ZMod 2) 0) = C (t 0) := by
  simp [psi]

theorem psi_y (m : ℕ) : psi m (FreeAlgebra.ι (ZMod 2) 1) = (X : Bm m) := by
  simp [psi]

/-- Reduction of indices mod `m`, `T₂ₘ → Tₘ`. -/
noncomputable def red (m : ℕ) : Tm (2 * m) →+* Tm m :=
  (MvPolynomial.rename (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m)) :
    MvPolynomial (ZMod (2 * m)) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (ZMod m) (ZMod 2)).toRingHom

theorem red_equivariant (m : ℕ) (r : Tm (2 * m)) :
    red m ((SkewPolynomial.φ : Tm (2 * m) →+* Tm (2 * m)) r) =
      (SkewPolynomial.φ : Tm m →+* Tm m) (red m r) := by
  rw [phi_eq, phi_eq]
  have key : ∀ p : MvPolynomial (ZMod (2 * m)) (ZMod 2),
      MvPolynomial.rename (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m))
        (MvPolynomial.rename (fun i : ZMod (2 * m) => i + 1) p) =
      MvPolynomial.rename (fun i : ZMod m => i + 1)
        (MvPolynomial.rename (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m)) p) := by
    intro p
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    exact congrArg (fun f => MvPolynomial.rename f p) (funext fun i => by simp)
  exact key r

/-- `B₂ₘ → Bₘ`. -/
noncomputable def redB (m : ℕ) : Bm (2 * m) →+* Bm m := DartLean.SkewPolynomial.mapRingHom (red m) (red_equivariant m)

theorem redB_C (m : ℕ) (r : Tm (2 * m)) : redB m (C r) = C (red m r) := by
  have := DartLean.SkewPolynomial.mapRingHom_monomial (red m) (red_equivariant m) 0 r
  exact this

theorem redB_X (m : ℕ) : redB m (X : Bm (2 * m)) = (X : Bm m) := by
  change redB m (monomial 1 1) = monomial 1 1
  rw [redB, DartLean.SkewPolynomial.mapRingHom_monomial, map_one]

theorem redB_comp_psi (m : ℕ) : (redB m).comp (psi (2 * m)) = psi m := by
  refine RingHom.ext fun a => ?_
  induction a using FreeAlgebra.induction with
  | grade0 q =>
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← ZMod.natCast_zmod_val q]
    simp only [map_natCast]
  | grade1 i =>
    fin_cases i
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, psi_x, psi_x, redB_C]
      congr 1
      change MvPolynomial.rename _ (MvPolynomial.X (0 : ZMod (2 * m))) =
        (MvPolynomial.X 0 : MvPolynomial (ZMod m) (ZMod 2))
      rw [MvPolynomial.rename_X, map_zero]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, psi_y, psi_y, redB_X]
  | mul a b ha hb => simp only [map_mul] at ha hb ⊢; rw [ha, hb]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

/-- `Kₘ = ker ψₘ`. -/
noncomputable def K (m : ℕ) : TwoSidedIdeal FA := TwoSidedIdeal.ker (psi m)

theorem K_isPrime (m : ℕ) : IsPrimeIdeal (K m) := isPrimeIdeal_ker (psi m)

theorem K_le (m : ℕ) : K (2 * m) ≤ K m := fun a ha => by
  change a ∈ TwoSidedIdeal.ker (psi m)
  rw [TwoSidedIdeal.mem_ker, ← redB_comp_psi, RingHom.comp_apply,
    (TwoSidedIdeal.mem_ker (f := psi (2 * m))).mp ha, map_zero]

/-- `w = yᵏ x - x yᵏ`. -/
noncomputable def w (k : ℕ) : FA :=
  FreeAlgebra.ι (ZMod 2) 1 ^ k * FreeAlgebra.ι (ZMod 2) 0 - FreeAlgebra.ι (ZMod 2) 0 * FreeAlgebra.ι (ZMod 2) 1 ^ k

theorem psi_w (m k : ℕ) : psi m (w k) = monomial k (t (k : ZMod m) - t 0) := by
  rw [w, map_sub, map_mul, map_mul, map_pow, psi_x, psi_y, ← monomial_zero_left,
    X_pow_mul_monomial, ← monomial_one_right_eq_X_pow, monomial_mul_monomial, phi_eq,
    shift_iterate_t, zero_add, zero_add, Function.iterate_zero, id, mul_one, ← map_sub]

theorem w_mem (m : ℕ) : w m ∈ K m := by
  change w m ∈ TwoSidedIdeal.ker (psi m)
  rw [TwoSidedIdeal.mem_ker, psi_w, ZMod.natCast_self, sub_self, map_zero]

theorem w_notMem (m : ℕ) (hm : 0 < m) : w m ∉ K (2 * m) := by
  change w m ∉ TwoSidedIdeal.ker (psi (2 * m))
  rw [TwoSidedIdeal.mem_ker, psi_w, monomial_eq_zero_iff, sub_eq_zero]
  intro h
  have := MvPolynomial.X_injective (σ := ZMod (2 * m)) (R := ZMod 2) h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd hm this) (by omega)

theorem K_lt (m : ℕ) (hm : 0 < m) : K (2 * m) < K m :=
  lt_of_le_of_ne (K_le m) fun h => w_notMem m hm (h ▸ w_mem m)

end R_163

open R_163 in
/-- **`𝔽₂⟨x, y⟩` has infinite classical Krull dimension**, via the strictly descending chain of
completely prime ideals `K₁ ⊋ K₂ ⊋ K₄ ⊋ ⋯`. -/
theorem ringClassicalKrullDim_freeAlgebra_zmod2 :
    ringClassicalKrullDim (FreeAlgebra (ZMod 2) (Fin 2)) = ⊤ := by
  let f : ℕ → {P : TwoSidedIdeal (FreeAlgebra (ZMod 2) (Fin 2)) // IsPrimeIdeal P} :=
    fun k => ⟨K (2 ^ k), K_isPrime _⟩
  have hf : StrictAnti f := strictAnti_nat_of_succ_lt fun k => by
    change K (2 ^ (k + 1)) < K (2 ^ k)
    rw [pow_succ, mul_comm]
    exact K_lt _ (by positivity)
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨⟨n, fun i => f (n - i), fun i => hf (by
    have := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩, rfl⟩⟩

end DartLean
