module

public import DartLean.Slop.Rings.R_100222.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.Rings.R_100215.Def
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section

/-! # A commutative Goldie ring `R` whose `R[X]` and `R⟦X⟧` are not Goldie

`R = D ⊕ 𝔪⁴ ⊕ (D³ × 𝔽₂)` over `D = 𝔽₂[X₀, X₁, …]` is Goldie: finite uniform dimension
(`P_85_R`) and ACC on annihilators (`P_89_R`).  But `ψ_k φ_i = 0 ⇔ i ≠ k` in `R[X]`, so neither `R[X]` nor `R⟦X⟧` has ACC on annihilators.

This is a much smaller witness for the theorem of J. W. Kerr, *The polynomial ring over a Goldie
ring need not be a Goldie ring*, J. Algebra **134** (1990) 344–352, whose ring (a quotient of
`𝔽₂[aᵢⱼ][u₀,…,u₃]`) needs an eight-page classification of its annihilators.  Here the chain
argument collapses because the torsion part of the product is forced by the torsion-free part
(the "block lemma" `R_100235.block`, a 256-case check over `𝔽₂`). -/

/-! ## A commutative Goldie ring whose polynomial ring is not Goldie — the ring

The witness ring `R` (a much smaller cousin of
J. W. Kerr, *The polynomial ring over a Goldie ring need not be a Goldie ring*, J. Algebra **134**
(1990) 344–352, §2).

Let `D = 𝔽₂[X₀, X₁, …]`, `𝔪 = ker (constantCoeff)` its augmentation ideal, and
`R = Trunc2 μ = D ⊕ V ⊕ W` where

* `V = Fin 4 → 𝔪` — torsion-free but **not** finitely generated (this is essential: over a free
  `V` the construction below cannot work);
* `W = D³ × T`, where `T = 𝔽₂` with `d • t = d(0) t`;
* for `y, z ∈ V`, writing `c_w = Σ_{j + l = w} y_j z_l`,
  `μ y z = (c₁, c₂, c₃, τ (y₀z₂ + y₂z₀ + y₀z₃ + y₃z₀))`, with `τ f = Σᵢ [Xᵢ²] f`.

The `T`-component is `D`-bilinear because `y, z` have no constant term, so that
`[Xᵢ²](y_j z_l) = [Xᵢ] y_j · [Xᵢ] z_l` (`coeff_two_mul_of_mem`).  The key fact is the **block
lemma** `block`: over `𝔽₂`, `(ζσ)₁ = (ζσ)₂ = (ζσ)₃ = 0` in `𝔽₂[s]/(s⁴)` forces
`ζ₀σ₂ + ζ₂σ₀ + ζ₀σ₃ + ζ₃σ₀ = 0`; applied to the `Xᵢ`-blocks it gives `μ_eq_zero_iff`:
**`μ y z = 0` iff `c₁ = c₂ = c₃ = 0`**. -/

namespace DartLean

namespace R_100235

noncomputable section

open MvPolynomial

/-- The prime field. -/
abbrev F := ZMod 2

/-- The base domain `𝔽₂[X₀, X₁, …]`. -/
abbrev D := MvPolynomial ℕ F

/-- The augmentation ideal of `D`. -/
def 𝔪 : Ideal D := RingHom.ker (constantCoeff : D →+* F)

lemma mem_𝔪 {a : D} : a ∈ 𝔪 ↔ a.coeff 0 = 0 := by
  simp [𝔪, RingHom.mem_ker, constantCoeff_eq]

lemma X_mem_𝔪 (i : ℕ) : (X i : D) ∈ 𝔪 := by
  rw [mem_𝔪, coeff_zero_X]

/-! ### Coefficients of products at `0`, `Xᵢ`, `Xᵢ²` -/

lemma coeff_one_mul (i : ℕ) (a b : D) :
    (a * b).coeff (Finsupp.single i 1) =
      a.coeff 0 * b.coeff (Finsupp.single i 1) + a.coeff (Finsupp.single i 1) * b.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

lemma coeff_two_mul (i : ℕ) (a b : D) :
    (a * b).coeff (Finsupp.single i 2) =
      a.coeff 0 * b.coeff (Finsupp.single i 2) +
        a.coeff (Finsupp.single i 1) * b.coeff (Finsupp.single i 1) +
        a.coeff (Finsupp.single i 2) * b.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]
  ring

/-- Elements without constant and linear terms. -/
def Low (f : D) : Prop := f.coeff 0 = 0 ∧ ∀ i, f.coeff (Finsupp.single i 1) = 0

lemma Low.add {f g : D} (hf : Low f) (hg : Low g) : Low (f + g) :=
  ⟨by simp [hf.1, hg.1], fun i => by simp [hf.2 i, hg.2 i]⟩

lemma low_mul {a b : D} (ha : a ∈ 𝔪) (hb : b ∈ 𝔪) : Low (a * b) := by
  rw [mem_𝔪] at ha hb
  refine ⟨?_, fun i => ?_⟩
  · rw [← constantCoeff_eq, map_mul, constantCoeff_eq, ha, zero_mul]
  · rw [coeff_one_mul, ha, hb]; ring

lemma coeff_two_mul_of_mem {a b : D} (ha : a ∈ 𝔪) (hb : b ∈ 𝔪) (i : ℕ) :
    (a * b).coeff (Finsupp.single i 2) =
      a.coeff (Finsupp.single i 1) * b.coeff (Finsupp.single i 1) := by
  rw [mem_𝔪] at ha hb
  rw [coeff_two_mul, ha, hb]; ring

lemma coeff_two_mul_of_low (d : D) {f : D} (hf : Low f) (i : ℕ) :
    (d * f).coeff (Finsupp.single i 2) = d.coeff 0 * f.coeff (Finsupp.single i 2) := by
  rw [coeff_two_mul, hf.1, hf.2 i]; ring

/-! ### The functional `τ f = Σᵢ [Xᵢ²] f` -/

/-- `τ f` is the sum of the coefficients of the squares `Xᵢ²` in `f`. -/
def τ (f : D) : F := ∑ i ∈ f.vars, f.coeff (Finsupp.single i 2)

lemma coeff_single_two_eq_zero {f : D} {i : ℕ} (hi : i ∉ f.vars) :
    f.coeff (Finsupp.single i 2) = 0 := by
  classical
  by_contra h
  apply hi
  rw [mem_vars_iff_mem_support]
  exact ⟨Finsupp.single i 2, mem_support_iff.mpr h, by simp⟩

lemma τ_eq_sum (f : D) (S : Finset ℕ) (hS : ∀ i ∉ S, f.coeff (Finsupp.single i 2) = 0) :
    τ f = ∑ i ∈ S, f.coeff (Finsupp.single i 2) := by
  classical
  unfold τ
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := S)),
    Finset.sum_subset (Finset.subset_union_right (s₁ := f.vars)) (s₂ := f.vars ∪ S)]
  · intro i _ hi; exact hS i hi
  · intro i _ hi; exact coeff_single_two_eq_zero hi

lemma τ_congr {f g : D} (h : ∀ i, f.coeff (Finsupp.single i 2) = g.coeff (Finsupp.single i 2)) :
    τ f = τ g := by
  classical
  rw [τ_eq_sum f (f.vars ∪ g.vars), τ_eq_sum g (f.vars ∪ g.vars)]
  · exact Finset.sum_congr rfl fun i _ => h i
  · intro i hi; exact coeff_single_two_eq_zero fun h' => hi (Finset.mem_union_right _ h')
  · intro i hi; exact coeff_single_two_eq_zero fun h' => hi (Finset.mem_union_left _ h')

lemma τ_eq_zero {f : D} (h : ∀ i, f.coeff (Finsupp.single i 2) = 0) : τ f = 0 := by
  unfold τ; exact Finset.sum_eq_zero fun i _ => h i

lemma τ_add (f g : D) : τ (f + g) = τ f + τ g := by
  classical
  rw [τ_eq_sum (f + g) (f.vars ∪ g.vars), τ_eq_sum f (f.vars ∪ g.vars),
    τ_eq_sum g (f.vars ∪ g.vars), ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun i _ => by simp
  · intro i hi; exact coeff_single_two_eq_zero fun h' => hi (Finset.mem_union_right _ h')
  · intro i hi; exact coeff_single_two_eq_zero fun h' => hi (Finset.mem_union_left _ h')
  · intro i hi
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_single_two_eq_zero fun h' => hi (Finset.mem_union_left _ h'),
      coeff_single_two_eq_zero fun h' => hi (Finset.mem_union_right _ h'), add_zero]

lemma τ_mul_low (d : D) {f : D} (hf : Low f) : τ (d * f) = d.coeff 0 * τ f := by
  rw [τ_eq_sum (d * f) f.vars, τ, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => coeff_two_mul_of_low d hf i
  · intro i hi; rw [coeff_two_mul_of_low d hf i, coeff_single_two_eq_zero hi, mul_zero]

lemma τ_X_mul_X (i k : ℕ) : τ (X i * X k : D) = if i = k then 1 else 0 := by
  classical
  rw [τ_eq_sum _ {i}]
  · rw [Finset.sum_singleton, coeff_two_mul_of_mem (X_mem_𝔪 i) (X_mem_𝔪 k)]
    by_cases h : i = k
    · subst h; simp
    · simp [coeff_X, h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]
  · intro j hj
    rw [coeff_two_mul_of_mem (X_mem_𝔪 i) (X_mem_𝔪 k), coeff_X]
    rw [Finset.mem_singleton] at hj
    simp [Finsupp.single_left_inj one_ne_zero, Ne.symm hj]

/-! ### The modules `V`, `Tor`, `W` -/

/-- The degree-one part `V = 𝔪⁴`. -/
abbrev V := Fin 4 → 𝔪

/-- `𝔽₂` viewed as the simple `D`-module `D/𝔪` (`d • t = d(0) t`). -/
def Tor : Type := F

instance : AddCommGroup Tor := inferInstanceAs (AddCommGroup F)

instance : DecidableEq Tor := inferInstanceAs (DecidableEq F)

instance : Module D Tor := Module.compHom F (constantCoeff : D →+* F)

/-- The identification `𝔽₂ → Tor`. -/
def toT (t : F) : Tor := t

/-- The identification `Tor → 𝔽₂`. -/
def ofT (t : Tor) : F := t

@[simp] lemma ofT_toT (t : F) : ofT (toT t) = t := rfl
@[simp] lemma toT_ofT (t : Tor) : toT (ofT t) = t := rfl
@[simp] lemma toT_add (s t : F) : toT (s + t) = toT s + toT t := rfl
@[simp] lemma toT_zero : toT 0 = 0 := rfl
@[simp] lemma ofT_add (s t : Tor) : ofT (s + t) = ofT s + ofT t := rfl
@[simp] lemma ofT_zero : ofT 0 = 0 := rfl
lemma toT_injective : Function.Injective toT := fun _ _ h => h
lemma smul_toT (d : D) (t : F) : d • toT t = toT (d.coeff 0 * t) := rfl
lemma ofT_smul (d : D) (t : Tor) : ofT (d • t) = d.coeff 0 * ofT t := rfl

/-- The degree-two part `W = D³ × Tor`. -/
abbrev W := (Fin 3 → D) × Tor

/-! ### The multiplication `μ : V × V → W` -/

/-- Weight-one component `y₀z₁ + y₁z₀`. -/
def c1 (y z : V) : D := (y 0 : D) * z 1 + (y 1 : D) * z 0

/-- Weight-two component `y₀z₂ + y₁z₁ + y₂z₀`. -/
def c2 (y z : V) : D := (y 0 : D) * z 2 + (y 1 : D) * z 1 + (y 2 : D) * z 0

/-- Weight-three component `y₀z₃ + y₁z₂ + y₂z₁ + y₃z₀`. -/
def c3 (y z : V) : D := (y 0 : D) * z 3 + (y 1 : D) * z 2 + (y 2 : D) * z 1 + (y 3 : D) * z 0

/-- The argument of `τ` in the torsion component. -/
def targ (y z : V) : D := (y 0 : D) * z 2 + (y 2 : D) * z 0 + (y 0 : D) * z 3 + (y 3 : D) * z 0

lemma low_targ (y z : V) : Low (targ y z) :=
  (((low_mul (y 0).property (z 2).property).add (low_mul (y 2).property (z 0).property)).add
    (low_mul (y 0).property (z 3).property)).add (low_mul (y 3).property (z 0).property)

/-- The multiplication `V × V → W`. -/
def μFun (y z : V) : W := (![c1 y z, c2 y z, c3 y z], toT (τ (targ y z)))

lemma μFun_comm (y z : V) : μFun y z = μFun z y := by
  have h1 : c1 y z = c1 z y := by unfold c1; ring
  have h2 : c2 y z = c2 z y := by unfold c2; ring
  have h3 : c3 y z = c3 z y := by unfold c3; ring
  have h4 : targ y z = targ z y := by unfold targ; ring
  simp only [μFun, h1, h2, h3, h4]

lemma μFun_add_left (y y' z : V) : μFun (y + y') z = μFun y z + μFun y' z := by
  have h1 : c1 (y + y') z = c1 y z + c1 y' z := by
    simp only [c1, Pi.add_apply, Submodule.coe_add]
    ring
  have h2 : c2 (y + y') z = c2 y z + c2 y' z := by
    simp only [c2, Pi.add_apply, Submodule.coe_add]
    ring
  have h3 : c3 (y + y') z = c3 y z + c3 y' z := by
    simp only [c3, Pi.add_apply, Submodule.coe_add]
    ring
  have h4 : targ (y + y') z = targ y z + targ y' z := by
    simp only [targ, Pi.add_apply, Submodule.coe_add]
    ring
  simp only [μFun, h1, h2, h3, h4, τ_add, toT_add, Prod.mk_add_mk]
  congr 1
  funext j; fin_cases j <;> rfl

lemma μFun_smul_left (d : D) (y z : V) : μFun (d • y) z = d • μFun y z := by
  have h1 : c1 (d • y) z = d * c1 y z := by
    simp only [c1, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
    ring
  have h2 : c2 (d • y) z = d * c2 y z := by
    simp only [c2, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
    ring
  have h3 : c3 (d • y) z = d * c3 y z := by
    simp only [c3, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
    ring
  have h4 : targ (d • y) z = d * targ y z := by
    simp only [targ, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
    ring
  simp only [μFun, h1, h2, h3, h4, τ_mul_low d (low_targ y z), Prod.smul_mk, smul_toT]
  congr 1
  funext j; fin_cases j <;> rfl

/-- `μFun` as a `D`-bilinear map. -/
def μ : V →ₗ[D] V →ₗ[D] W :=
  LinearMap.mk₂ D μFun μFun_add_left μFun_smul_left
    (fun y z z' => by rw [μFun_comm, μFun_add_left, μFun_comm z, μFun_comm z'])
    (fun d y z => by rw [μFun_comm, μFun_smul_left, μFun_comm z])

@[simp] lemma μ_apply (y z : V) : μ y z = μFun y z := rfl

lemma μ_comm (y z : V) : μ y z = μ z y := μFun_comm y z

/-- The witness ring `D ⊕ V ⊕ W`. -/
abbrev R := Trunc2 μ

instance : CommRing R :=
  { (inferInstance : Ring R) with
    mul_comm := fun x y => Trunc2.ext (by simp [mul_comm]) (by simp [add_comm])
      (by simp only [Trunc2.mul_w]; rw [μ_comm]; abel) }

/-! ### The block lemma: the torsion component of `μ` is automatic -/

/-- Over `𝔽₂`: if `(ζσ)₁ = (ζσ)₂ = (ζσ)₃ = 0` in `𝔽₂[s]/(s⁴)`, then
`ζ₀σ₂ + ζ₂σ₀ + ζ₀σ₃ + ζ₃σ₀ = 0`. -/
theorem block : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : F,
    a0 * b1 + a1 * b0 = 0 → a0 * b2 + a1 * b1 + a2 * b0 = 0 →
    a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 = 0 →
    a0 * b2 + a2 * b0 + a0 * b3 + a3 * b0 = 0 := by
  decide

lemma coeff_add' (f g : D) (m : ℕ →₀ ℕ) : (f + g).coeff m = f.coeff m + g.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- **`μ y z = 0` iff its three `D`-components vanish.** -/
theorem μ_eq_zero_iff (y z : V) : μ y z = 0 ↔ c1 y z = 0 ∧ c2 y z = 0 ∧ c3 y z = 0 := by
  simp only [μ_apply, μFun, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · funext j; fin_cases j
      · exact h1
      · exact h2
      · exact h3
    · change toT _ = toT 0
      congr 1
      apply τ_eq_zero
      intro i
      have hc : ∀ j l, ((y j : D) * z l).coeff (Finsupp.single i 2) =
          (y j : D).coeff (Finsupp.single i 1) * (z l : D).coeff (Finsupp.single i 1) :=
        fun j l => coeff_two_mul_of_mem (y j).property (z l).property i
      have e1 := congrArg (fun f : D => f.coeff (Finsupp.single i 2)) h1
      have e2 := congrArg (fun f : D => f.coeff (Finsupp.single i 2)) h2
      have e3 := congrArg (fun f : D => f.coeff (Finsupp.single i 2)) h3
      simp only [c1, c2, c3, coeff_add', hc] at e1 e2 e3
      simp only [targ, coeff_add', hc]
      exact block _ _ _ _ _ _ _ _ e1 e2 e3

end

end R_100235

/-! ## `R[X]` and `R⟦X⟧` fail ACC on annihilators

For the ring `R` above, put `gen j i = (0, Xᵢ e_j, 0)` and
`φ_i = gen 0 i + gen 1 i t`, `ψ_k = gen 0 k + gen 1 k t + gen 2 k t² + gen 3 k t³`.  In
characteristic two the `D`-components of `ψ_k φ_i` cancel (the Kerr identity
`(1 + t)(1 + t + t² + t³) = 1 + t⁴`), and the torsion component is `δ_{ik} (t² + t³)`. -/

namespace R_100235

noncomputable section

open Polynomial

/-- The vector `Xᵢ e_j ∈ V`. -/
def xv (j : Fin 4) (i : ℕ) : V := Pi.single j ⟨MvPolynomial.X i, X_mem_𝔪 i⟩

/-- The degree-one element `Xᵢ e_j ∈ R`. -/
def gen (j : Fin 4) (i : ℕ) : R := ⟨0, xv j i, 0⟩

/-- The torsion element `(0, 0, (0, 1)) ∈ R`. -/
def θ : R := ⟨0, 0, (0, toT 1)⟩

lemma gen_mul_gen (a b : Fin 4) (k i : ℕ) : gen a k * gen b i = ⟨0, 0, μFun (xv a k) (xv b i)⟩ := by
  ext <;> simp [gen]

lemma D_add_self (a : D) : a + a = 0 := by
  rw [← two_mul, show (2 : D) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, show (2 : F) = 0 by decide, map_zero,
    zero_mul]

lemma F_add_self (a : F) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma xv_apply (j l : Fin 4) (i : ℕ) :
    ((xv j i l : 𝔪) : D) = if l = j then MvPolynomial.X i else 0 := by
  unfold xv
  by_cases h : l = j
  · subst h; simp
  · simp [h]

@[simp] lemma τ_zero : τ 0 = 0 := τ_eq_zero fun _ => rfl

lemma τ_X (k i : ℕ) : toT (τ (MvPolynomial.X k * MvPolynomial.X i)) =
    if k = i then toT 1 else 0 := by
  rw [τ_X_mul_X]; split_ifs <;> rfl

lemma coef0 (k i : ℕ) : gen 0 k * gen 0 i = 0 := by
  rw [gen_mul_gen]
  refine Trunc2.ext ?_ ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  · funext j; fin_cases j <;> simp [μFun, c1, c2, c3, xv_apply]
  · simp [μFun, targ, xv_apply]

lemma coef1 (k i : ℕ) : gen 0 k * gen 1 i + gen 1 k * gen 0 i = 0 := by
  rw [gen_mul_gen, gen_mul_gen]
  refine Trunc2.ext ?_ ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · funext j; fin_cases j <;> simp [μFun, c1, c2, c3, xv_apply, mul_comm, D_add_self]
  · simp [μFun, targ, xv_apply]

lemma coef2 (k i : ℕ) : gen 1 k * gen 1 i + gen 2 k * gen 0 i = if k = i then θ else 0 := by
  rw [gen_mul_gen, gen_mul_gen]
  refine Trunc2.ext ?_ ?_ (Prod.ext ?_ ?_)
  · split_ifs <;> simp [θ]
  · split_ifs <;> simp [θ]
  · funext j; fin_cases j <;> split_ifs <;> simp [θ, μFun, c1, c2, c3, xv_apply, D_add_self]
  · simp only [Trunc2.add_w, Prod.snd_add, μFun, targ, xv_apply]
    simp [τ_X]
    split_ifs <;> simp [θ]

lemma coef3 (k i : ℕ) : gen 2 k * gen 1 i + gen 3 k * gen 0 i = if k = i then θ else 0 := by
  rw [gen_mul_gen, gen_mul_gen]
  refine Trunc2.ext ?_ ?_ (Prod.ext ?_ ?_)
  · split_ifs <;> simp [θ]
  · split_ifs <;> simp [θ]
  · funext j; fin_cases j <;> split_ifs <;> simp [θ, μFun, c1, c2, c3, xv_apply, D_add_self]
  · simp only [Trunc2.add_w, Prod.snd_add, μFun, targ, xv_apply]
    simp [τ_X]
    split_ifs <;> simp [θ]

lemma coef4 (k i : ℕ) : gen 3 k * gen 1 i = 0 := by
  rw [gen_mul_gen]
  refine Trunc2.ext ?_ ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  · funext j; fin_cases j <;> simp [μFun, c1, c2, c3, xv_apply]
  · simp [μFun, targ, xv_apply]

/-- `φ_i = Xᵢ e₀ + Xᵢ e₁ t`. -/
def φ (i : ℕ) : R[X] := C (gen 0 i) + C (gen 1 i) * X

/-- `ψ_k = X_k e₀ + X_k e₁ t + X_k e₂ t² + X_k e₃ t³`. -/
def ψ (k : ℕ) : R[X] := C (gen 0 k) + C (gen 1 k) * X + C (gen 2 k) * X ^ 2 + C (gen 3 k) * X ^ 3

lemma ψ_mul_φ (k i : ℕ) : ψ k * φ i = C (if k = i then θ else 0) * (X ^ 2 + X ^ 3) := by
  have e : ψ k * φ i = C (gen 0 k * gen 0 i) + C (gen 0 k * gen 1 i + gen 1 k * gen 0 i) * X +
      C (gen 1 k * gen 1 i + gen 2 k * gen 0 i) * X ^ 2 +
      C (gen 2 k * gen 1 i + gen 3 k * gen 0 i) * X ^ 3 + C (gen 3 k * gen 1 i) * X ^ 4 := by
    simp only [ψ, φ, map_add, map_mul]; ring
  rw [e, coef0, coef1, coef2, coef3, coef4]
  simp only [map_zero, zero_mul, zero_add, add_zero]
  ring

lemma θ_ne_zero : θ ≠ 0 := by
  intro h
  have := congrArg (fun r : R => ofT r.w.2) h
  exact absurd this (by decide)

lemma ψ_mul_φ_eq_zero {i k : ℕ} (h : i ≠ k) : ψ k * φ i = 0 := by
  rw [ψ_mul_φ]; simp [Ne.symm h]

lemma ψ_mul_φ_self_ne_zero (i : ℕ) : ψ i * φ i ≠ 0 := by
  intro h
  have := congrArg (fun p : R[X] => p.coeff 2) h
  simp only [ψ_mul_φ, ite_true, coeff_C_mul, coeff_add, coeff_X_pow] at this
  norm_num at this
  exact θ_ne_zero this

/-- `R[X]` fails ACC on annihilators. -/
theorem not_P_89_polynomial : ¬ P_89.left R[X] :=
  R_100222.not_P_89_of_orth φ ψ (fun _ _ h => ψ_mul_φ_eq_zero h) ψ_mul_φ_self_ne_zero

lemma coe_ψ_mul_φ (k i : ℕ) :
    ((ψ k : PowerSeries R) * (φ i : PowerSeries R)) = ((ψ k * φ i : R[X]) : PowerSeries R) :=
  (Polynomial.coe_mul _ _).symm

/-- `R⟦X⟧` fails ACC on annihilators. -/
theorem not_P_89_powerSeries : ¬ P_89.left (PowerSeries R) :=
  R_100222.not_P_89_of_orth (fun i => (φ i : PowerSeries R)) (fun k => (ψ k : PowerSeries R))
    (fun _ _ h => by rw [coe_ψ_mul_φ, ψ_mul_φ_eq_zero h, Polynomial.coe_zero])
    (fun i => by rw [coe_ψ_mul_φ, Ne, Polynomial.coe_eq_zero_iff]; exact ψ_mul_φ_self_ne_zero i)

end

end R_100235

/-! ## The witness ring has finite uniform dimension

`W = D³ × Tor` is essential in `R` (`exists_w_mem`: nondegeneracy of `μ`, `exists_mul_ne_zero`),
and at most one ideal of an independent family can meet `W` only in `Tor = {0, θ}`.  Four nonzero
vectors of `D³` are linearly dependent; multiplying such a relation by `X₀` kills `Tor`, and
independence of the ideals then forces a contradiction. -/

namespace R_100235

noncomputable section

lemma sum_s {ι : Type*} (t : Finset ι) (x : ι → R) : (∑ k ∈ t, x k).s = ∑ k ∈ t, (x k).s :=
  map_sum (AddMonoidHom.mk' Trunc2.s fun _ _ => rfl) x t

lemma sum_v {ι : Type*} (t : Finset ι) (x : ι → R) : (∑ k ∈ t, x k).v = ∑ k ∈ t, (x k).v :=
  map_sum (AddMonoidHom.mk' Trunc2.v fun _ _ => rfl) x t

lemma sum_w {ι : Type*} (t : Finset ι) (x : ι → R) : (∑ k ∈ t, x k).w = ∑ k ∈ t, (x k).w :=
  map_sum (AddMonoidHom.mk' Trunc2.w fun _ _ => rfl) x t

lemma coe_xv_zero (i : ℕ) (l : Fin 4) (hl : l ≠ 0) : ((xv 0 i l : 𝔪) : D) = 0 := by
  rw [xv_apply]; simp [hl]

/-- Nondegeneracy: every nonzero `y ∈ V` pairs nontrivially (in `D³`) with some `z`. -/
lemma exists_mul_ne_zero (y : V) (hy : y ≠ 0) : ∃ z : V, (μ z y).1 ≠ 0 := by
  have hX : (MvPolynomial.X 0 : D) ≠ 0 := MvPolynomial.X_ne_zero 0
  have key : ∃ j, (y j : D) ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext fun j => Subtype.ext (h j))
  by_cases h0 : (y 0 : D) = 0
  · by_cases h1 : (y 1 : D) = 0
    · by_cases h2 : (y 2 : D) = 0
      · have h3 : (y 3 : D) ≠ 0 := by
          obtain ⟨j, hj⟩ := key
          fin_cases j
          · exact absurd h0 hj
          · exact absurd h1 hj
          · exact absurd h2 hj
          · exact hj
        refine ⟨xv 0 0, fun h => h3 ?_⟩
        have e : c3 (xv 0 0) y = MvPolynomial.X 0 * (y 3 : D) := by
          simp [c3, xv_apply, h0, h1, h2]
        have h' : c3 (xv 0 0) y = 0 := congrFun h 2
        rw [e] at h'
        exact (mul_eq_zero.mp h').resolve_left hX
      · refine ⟨xv 0 0, fun h => h2 ?_⟩
        have e : c2 (xv 0 0) y = MvPolynomial.X 0 * (y 2 : D) := by
          simp [c2, xv_apply, h0, h1]
        have h' : c2 (xv 0 0) y = 0 := congrFun h 1
        rw [e] at h'
        exact (mul_eq_zero.mp h').resolve_left hX
    · refine ⟨xv 0 0, fun h => h1 ?_⟩
      have e : c1 (xv 0 0) y = MvPolynomial.X 0 * (y 1 : D) := by
        simp [c1, xv_apply, h0]
      have h' : c1 (xv 0 0) y = 0 := congrFun h 0
      rw [e] at h'
      exact (mul_eq_zero.mp h').resolve_left hX
  · refine ⟨xv 1 0, fun h => h0 ?_⟩
    have e : c1 (xv 1 0) y = MvPolynomial.X 0 * (y 0 : D) := by
      simp [c1, xv_apply]
    have h' : c1 (xv 1 0) y = 0 := congrFun h 0
    rw [e] at h'
    exact (mul_eq_zero.mp h').resolve_left hX

/-- `W` is essential: every nonzero ideal contains a nonzero element of `W`. -/
lemma exists_w_mem (I : Submodule R R) (hI : I ≠ ⊥) :
    ∃ w : W, w ≠ 0 ∧ (⟨0, 0, w⟩ : R) ∈ I := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hs : r.s = 0
  · by_cases hv : r.v = 0
    · refine ⟨r.w, fun h => hr0 (Trunc2.ext hs hv h), ?_⟩
      convert hr using 1
      exact Trunc2.ext hs.symm hv.symm rfl
    · obtain ⟨z, hz⟩ := exists_mul_ne_zero r.v hv
      refine ⟨μ z r.v, fun h => hz (by rw [h]; rfl), ?_⟩
      convert I.smul_mem (⟨0, z, 0⟩ : R) hr using 1
      refine Trunc2.ext ?_ ?_ ?_ <;> simp [hs]
  · let e : W := (![1, 0, 0], 0)
    refine ⟨r.s • e, fun h => hs ?_, ?_⟩
    · have := congrFun (congrArg Prod.fst h) 0
      simpa [e] using this
    · convert I.smul_mem (⟨0, 0, e⟩ : R) hr using 1
      refine Trunc2.ext ?_ ?_ ?_ <;> simp

/-- The unique nonzero element of `W` with zero `D³`-part. -/
lemma eq_θw {w : W} (hw : w ≠ 0) (h1 : w.1 = 0) : (⟨0, 0, w⟩ : R) = θ := by
  have h2 : w.2 = toT 1 := by
    have : ofT w.2 ≠ 0 := fun h => hw (Prod.ext h1 h)
    have key : ∀ t : F, t ≠ 0 → t = 1 := by decide
    exact key _ this
  exact Trunc2.ext rfl rfl (Prod.ext h1 h2)

/-- **`R` has finite uniform dimension.** -/
theorem P_85_R : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  have hw : ∀ n, ∃ w : W, w ≠ 0 ∧ (⟨0, 0, w⟩ : R) ∈ f n := fun n => exists_w_mem (f n) (hne n)
  -- `G n`: `f n` contains an element of `W` with nonzero `D³`-part.
  let G : ℕ → Prop := fun n => ∃ w : W, w.1 ≠ 0 ∧ (⟨0, 0, w⟩ : R) ∈ f n
  have hθ : ∀ n, ¬ G n → θ ∈ f n := by
    intro n hn
    obtain ⟨w, hw0, hwm⟩ := hw n
    have h1 : w.1 = 0 := by by_contra h; exact hn ⟨w, h, hwm⟩
    rwa [eq_θw hw0 h1] at hwm
  have huniq : ∀ n m, ¬ G n → ¬ G m → n = m := by
    intro n m hn hm
    by_contra hnm
    have hd := hind.disjoint_biSup (y := {m}) (x := n) (by simpa using hnm)
    have : θ ∈ ⨆ i ∈ ({m} : Set ℕ), f i := by
      simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]; exact hθ m hm
    exact θ_ne_zero ((Submodule.disjoint_def.mp hd) θ (hθ n hn) this)
  classical
  let e : Fin 4 → ℕ := fun k => if G k then k else 4
  have heG : ∀ k, G (e k) := by
    intro k
    by_cases hk : G k
    · simp only [e, hk, ite_true]
    · simp only [e, hk, ite_false]
      by_contra h4
      have := huniq _ _ hk h4
      omega
  have he : Function.Injective e := by
    intro k k' h
    by_cases hk : G k <;> by_cases hk' : G k' <;> simp only [e, hk, hk', ite_true, ite_false] at h
    · exact Fin.ext h
    · omega
    · omega
    · exact Fin.ext (huniq _ _ hk hk')
  choose w hw1 hwm using heG
  let v : Fin 4 → (Fin 3 → D) := fun k => (w k).1
  have hdep : ¬ LinearIndependent D v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, k0, hk0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let c : Fin 4 → D := fun k => MvPolynomial.X 0 * g k
  let x : Fin 4 → R := fun k => ⟨0, 0, c k • w k⟩
  have hxm : ∀ k, x k ∈ f (e k) := by
    intro k
    convert (f (e k)).smul_mem (⟨c k, 0, 0⟩ : R) (hwm k) using 1
    refine Trunc2.ext ?_ ?_ ?_ <;> simp [x]
  have hsum : ∑ k, x k = 0 := by
    refine Trunc2.ext ?_ ?_ (Prod.ext ?_ ?_)
    · rw [sum_s]; simp [x]
    · rw [sum_v]; simp [x]
    · have : ∑ k, c k • (w k).1 = (MvPolynomial.X 0 : D) • ∑ k, g k • v k := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by simp [c, v, mul_smul]
      rw [sum_w, Prod.fst_sum]
      simp only [x, Prod.smul_fst]
      rw [this, hg, smul_zero]; rfl
    · rw [sum_w, Prod.snd_sum]
      refine (Finset.sum_eq_zero fun k _ => ?_).trans rfl
      simp only [x, Prod.smul_snd]
      apply toT_injective
      change ofT (c k • (w k).2) = 0
      have h0 : (MvPolynomial.X 0 * g k : D).coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, zero_mul]
      rw [ofT_smul, h0, zero_mul]
  have hmem : x k0 ∈ ⨆ i ∈ (Set.range fun k : {k // k ≠ k0} => e k), f i := by
    have : x k0 = -∑ k ∈ Finset.univ.erase k0, x k := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ k0), hsum]
    rw [this]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
    have hk' : k ≠ k0 := Finset.ne_of_mem_erase hk
    exact Submodule.mem_iSup_of_mem (e k) (Submodule.mem_iSup_of_mem ⟨⟨k, hk'⟩, rfl⟩ (hxm k))
  have hnot : e k0 ∉ Set.range fun k : {k // k ≠ k0} => e k := by
    rintro ⟨⟨k, hk⟩, h⟩
    exact hk (he h)
  have hx0 : x k0 = 0 :=
    (Submodule.disjoint_def.mp (hind.disjoint_biSup hnot)) _ (hxm k0) hmem
  have := congrArg (fun r : R => r.w.1) hx0
  simp only [x, Trunc2.zero_w, Prod.smul_fst, Prod.fst_zero] at this
  rcases smul_eq_zero.mp this with h | h
  · exact hk0 ((mul_eq_zero.mp h).resolve_left (MvPolynomial.X_ne_zero 0))
  · exact hw1 k0 h

end

end R_100235

/-! ## The witness ring has ACC on annihilators

Every annihilator of `R` is *homogeneous* (`mul_eq_zero_iff_hom`): it is cut out by conditions on
the three components separately.  The `D`- and `W`-components take only three values each, and
the `V`-component is a **saturated** submodule of `V ⊆ D⁴` (`d • v ∈ N`, `d ≠ 0` ⇒ `v ∈ N`; this
uses `μ_eq_zero_iff`, i.e. the block lemma).  Saturated submodules have a rank `≤ 4` which grows
along strict inclusions, so every ascending chain of annihilators stabilises. -/

namespace R_100235

noncomputable section

/-! ### Chains with finitely many values, and bounded strictly monotone invariants -/

lemma eventually_const_of_finite {α : Type*} [PartialOrder α] (g : ℕ → α) (hg : Monotone g)
    (hfin : (Set.range g).Finite) : ∃ N, ∀ n ≥ N, g n = g N := by
  obtain ⟨m, hm⟩ := hfin.exists_maximal (Set.range_nonempty g)
  obtain ⟨N, rfl⟩ := hm.1
  exact ⟨N, fun n hn => (hm.2 ⟨n, rfl⟩ (hg hn)).antisymm (hg hn) |>.symm ▸ rfl⟩

/-! ### Torsion-freeness of `V` and the inclusion `V → D⁴` -/

/-- The inclusion `V → D⁴`. -/
def ι : V →ₗ[D] (Fin 4 → D) := LinearMap.pi fun j => 𝔪.subtype ∘ₗ LinearMap.proj j

lemma ι_injective : Function.Injective ι := by
  intro y z h
  funext j
  exact Subtype.ext (congrFun h j)

lemma card_le_four {k : ℕ} {v : Fin k → V} (hv : LinearIndependent D v) : k ≤ 4 := by
  have h := (hv.map' ι (LinearMap.ker_eq_bot.mpr ι_injective)).fintype_card_le_finrank
  simpa using h

/-! ### Homogeneity of annihilators -/

lemma mul_s' (a x : R) : (a * x).s = a.s * x.s := rfl
lemma mul_v' (a x : R) : (a * x).v = a.s • x.v + x.s • a.v := rfl
lemma mul_w' (a x : R) : (a * x).w = a.s • x.w + x.s • a.w + μ a.v x.v := rfl

lemma sPart_mul (d : D) (x : R) :
    (⟨d, 0, 0⟩ : R) * x = 0 ↔ d * x.s = 0 ∧ d • x.v = 0 ∧ d • x.w = 0 := by
  constructor
  · intro h
    have hs := congrArg Trunc2.s h
    have hv := congrArg Trunc2.v h
    have hw := congrArg Trunc2.w h
    simp only [mul_s', mul_v', mul_w', smul_zero, add_zero, map_zero, LinearMap.zero_apply,
      Trunc2.zero_s, Trunc2.zero_v, Trunc2.zero_w] at hs hv hw
    exact ⟨hs, hv, hw⟩
  · rintro ⟨hs, hv, hw⟩
    refine Trunc2.ext ?_ ?_ ?_ <;>
      simp only [mul_s', mul_v', mul_w', smul_zero, add_zero, map_zero, LinearMap.zero_apply,
        Trunc2.zero_s, Trunc2.zero_v, Trunc2.zero_w, hs, hv, hw]

lemma vPart_mul (v : V) (x : R) :
    (⟨0, v, 0⟩ : R) * x = 0 ↔ x.s • v = 0 ∧ μ v x.v = 0 := by
  constructor
  · intro h
    have hv := congrArg Trunc2.v h
    have hw := congrArg Trunc2.w h
    simp only [mul_v', mul_w', zero_smul, smul_zero, zero_add, add_zero, Trunc2.zero_v,
      Trunc2.zero_w] at hv hw
    exact ⟨hv, hw⟩
  · rintro ⟨hv, hw⟩
    refine Trunc2.ext ?_ ?_ ?_ <;>
      simp only [mul_s', mul_v', mul_w', zero_mul, zero_smul, smul_zero, add_zero,
        Trunc2.zero_s, Trunc2.zero_v, Trunc2.zero_w, hv, hw]

lemma wPart_mul (w : W) (x : R) : (⟨0, 0, w⟩ : R) * x = 0 ↔ x.s • w = 0 := by
  constructor
  · intro h
    have hw := congrArg Trunc2.w h
    simp only [mul_w', zero_smul, zero_add, map_zero, LinearMap.zero_apply, add_zero,
      Trunc2.zero_w] at hw
    exact hw
  · intro hw
    refine Trunc2.ext ?_ ?_ ?_ <;>
      simp only [mul_s', mul_v', mul_w', zero_mul, zero_smul, smul_zero, add_zero,
        map_zero, LinearMap.zero_apply, Trunc2.zero_s, Trunc2.zero_v, Trunc2.zero_w, hw]

lemma decomp (a : R) : a = (⟨a.s, 0, 0⟩ : R) + ⟨0, a.v, 0⟩ + ⟨0, 0, a.w⟩ := by
  refine Trunc2.ext ?_ ?_ ?_ <;> simp

/-- Annihilation is homogeneous. -/
theorem mul_eq_zero_iff_hom (a x : R) :
    a * x = 0 ↔ (⟨a.s, 0, 0⟩ : R) * x = 0 ∧ (⟨0, a.v, 0⟩ : R) * x = 0 ∧
      (⟨0, 0, a.w⟩ : R) * x = 0 := by
  constructor
  · intro h
    have hs := congrArg Trunc2.s h
    have hv := congrArg Trunc2.v h
    have hw := congrArg Trunc2.w h
    simp only [mul_s', mul_v', mul_w', Trunc2.zero_s, Trunc2.zero_v, Trunc2.zero_w] at hs hv hw
    rw [sPart_mul, vPart_mul, wPart_mul]
    by_cases hxs : x.s = 0
    · rw [hxs, zero_smul, add_zero] at hv
      rw [hxs, zero_smul, add_zero] at hw
      by_cases hxv : x.v = 0
      · rw [hxv, map_zero, add_zero] at hw
        rw [hxv, hxs]
        exact ⟨⟨by rw [mul_zero], smul_zero _, hw⟩, ⟨zero_smul _ _, (μ a.v).map_zero⟩, zero_smul _ _⟩
      · have has : a.s = 0 := (smul_eq_zero.mp hv).resolve_right hxv
        rw [has, zero_smul, zero_add] at hw
        rw [hxs, has]
        exact ⟨⟨by simp, by simp, by simp⟩, ⟨zero_smul _ _, hw⟩, zero_smul _ _⟩
    · have has : a.s = 0 := (mul_eq_zero.mp hs).resolve_right hxs
      rw [has, zero_smul, zero_add] at hv hw
      have hav : a.v = 0 := (smul_eq_zero.mp hv).resolve_left hxs
      rw [hav, map_zero, LinearMap.zero_apply, add_zero] at hw
      rw [has, hav]
      exact ⟨⟨by simp, by simp, by simp⟩, ⟨smul_zero _, by simp⟩, hw⟩
  · rintro ⟨h1, h2, h3⟩
    rw [decomp a, add_mul, add_mul, h1, h2, h3, add_zero, add_zero]

/-! ### The three components of an annihilator -/

/-- `D`-component of the annihilator of `X`. -/
def Scomp (X : Set R) : Set D := {d | ∀ x ∈ X, (⟨d, 0, 0⟩ : R) * x = 0}

/-- `V`-component of the annihilator of `X`. -/
def Ncomp (X : Set R) : Submodule D V where
  carrier := {v | ∀ x ∈ X, x.s • v = 0 ∧ μ v x.v = 0}
  zero_mem' x _ := by simp
  add_mem' {v v'} hv hv' x hx := by
    obtain ⟨h1, h2⟩ := hv x hx
    obtain ⟨h1', h2'⟩ := hv' x hx
    exact ⟨by rw [smul_add, h1, h1', add_zero], by rw [map_add, LinearMap.add_apply, h2, h2',
      add_zero]⟩
  smul_mem' d v hv x hx := by
    obtain ⟨h1, h2⟩ := hv x hx
    exact ⟨by rw [smul_comm, h1, smul_zero], by rw [map_smul, LinearMap.smul_apply, h2,
      smul_zero]⟩

lemma mem_Ncomp {X : Set R} {v : V} : v ∈ Ncomp X ↔ ∀ x ∈ X, (⟨0, v, 0⟩ : R) * x = 0 := by
  simp only [vPart_mul]; rfl

/-- `W`-component of the annihilator of `X`. -/
def Wcomp (X : Set R) : Set W := {w | ∀ x ∈ X, (⟨0, 0, w⟩ : R) * x = 0}

lemma mem_ann_iff (X : Set R) (a : R) :
    (∀ x ∈ X, a * x = 0) ↔ a.s ∈ Scomp X ∧ a.v ∈ Ncomp X ∧ a.w ∈ Wcomp X := by
  constructor
  · intro h
    exact ⟨fun x hx => ((mul_eq_zero_iff_hom a x).mp (h x hx)).1,
      mem_Ncomp.mpr fun x hx => ((mul_eq_zero_iff_hom a x).mp (h x hx)).2.1,
      fun x hx => ((mul_eq_zero_iff_hom a x).mp (h x hx)).2.2⟩
  · rintro ⟨h1, h2, h3⟩ x hx
    exact (mul_eq_zero_iff_hom a x).mpr ⟨h1 x hx, mem_Ncomp.mp h2 x hx, h3 x hx⟩

lemma Scomp_mem (X : Set R) : Scomp X ∈ ({{0}, (𝔪 : Set D), Set.univ} : Set (Set D)) := by
  by_cases h : ∃ x ∈ X, x.s ≠ 0 ∨ x.v ≠ 0 ∨ x.w.1 ≠ 0
  · obtain ⟨x, hx, hx'⟩ := h
    refine Or.inl (Set.eq_singleton_iff_unique_mem.mpr ⟨fun y _ => by
      rw [sPart_mul]; simp, fun d hd => ?_⟩)
    obtain ⟨h1, h2, h3⟩ := (sPart_mul d x).mp (hd x hx)
    rcases hx' with h | h | h
    · exact (mul_eq_zero.mp h1).resolve_right h
    · exact (smul_eq_zero.mp h2).resolve_right h
    · have := congrArg Prod.fst h3
      simp only [Prod.smul_fst, Prod.fst_zero] at this
      exact (smul_eq_zero.mp this).resolve_right h
  · push Not at h
    by_cases h' : ∃ x ∈ X, x.w.2 ≠ 0
    · obtain ⟨x0, hx0, hx0'⟩ := h'
      refine Or.inr (Or.inl (Set.ext fun d => ?_))
      simp only [Scomp, Set.mem_ofPred_eq, SetLike.mem_coe, mem_𝔪]
      constructor
      · intro hd
        have := congrArg (fun w : W => ofT w.2) ((sPart_mul d x0).mp (hd x0 hx0)).2.2
        simp only [Prod.smul_snd, ofT_smul, Prod.snd_zero, ofT_zero] at this
        have hne : ofT x0.w.2 ≠ 0 := hx0'
        exact (mul_eq_zero.mp this).resolve_right hne
      · intro hd x hx
        obtain ⟨hs, hv, hw⟩ := h x hx
        rw [sPart_mul, hs, hv]
        refine ⟨mul_zero _, smul_zero _, Prod.ext ?_ ?_⟩
        · simp [hw]
        · change toT (ofT (d • x.w.2)) = toT 0
          rw [ofT_smul, hd, zero_mul]
    · push Not at h'
      refine Or.inr (Or.inr (Set.eq_univ_of_forall fun d x hx => ?_))
      obtain ⟨hs, hv, hw⟩ := h x hx
      rw [sPart_mul, hs, hv]
      refine ⟨mul_zero _, smul_zero _, ?_⟩
      have : x.w = 0 := Prod.ext hw (h' x hx)
      rw [this, smul_zero]

lemma Wcomp_mem (X : Set R) :
    Wcomp X ∈ ({{0}, {w : W | w.1 = 0}, Set.univ} : Set (Set W)) := by
  by_cases h : ∃ x ∈ X, x.s.coeff 0 ≠ 0
  · obtain ⟨x, hx, hx'⟩ := h
    refine Or.inl (Set.eq_singleton_iff_unique_mem.mpr ⟨fun y _ => by
      rw [wPart_mul]; simp, fun w hw => ?_⟩)
    have h0 := (wPart_mul w x).mp (hw x hx)
    have hs : x.s ≠ 0 := fun h => hx' (by rw [h]; rfl)
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun w : W => ofT w.2) h0
    simp only [Prod.smul_fst, Prod.fst_zero, Prod.smul_snd, ofT_smul, Prod.snd_zero,
      ofT_zero] at h1 h2
    exact Prod.ext ((smul_eq_zero.mp h1).resolve_left hs)
      ((mul_eq_zero.mp h2).resolve_left hx')
  · push Not at h
    by_cases h' : ∃ x ∈ X, x.s ≠ 0
    · obtain ⟨x0, hx0, hx0'⟩ := h'
      refine Or.inr (Or.inl (Set.ext fun w => ?_))
      simp only [Wcomp, Set.mem_ofPred_eq]
      constructor
      · intro hw
        have := congrArg Prod.fst ((wPart_mul w x0).mp (hw x0 hx0))
        simp only [Prod.smul_fst, Prod.fst_zero] at this
        exact (smul_eq_zero.mp this).resolve_left hx0'
      · intro hw x hx
        rw [wPart_mul]
        refine Prod.ext ?_ ?_
        · simp [hw]
        · change toT (ofT (x.s • w.2)) = toT 0
          rw [ofT_smul, h x hx, zero_mul]
    · push Not at h'
      refine Or.inr (Or.inr (Set.eq_univ_of_forall fun w x hx => ?_))
      rw [wPart_mul, h' x hx, zero_smul]

/-! ### Saturation of the `V`-component and its rank -/

lemma Ncomp_saturated (X : Set R) {d : D} (hd : d ≠ 0) {v : V} (hv : d • v ∈ Ncomp X) :
    v ∈ Ncomp X := by
  intro x hx
  obtain ⟨h1, h2⟩ := hv x hx
  refine ⟨?_, ?_⟩
  · rw [smul_comm] at h1
    exact (smul_eq_zero.mp h1).resolve_left hd
  · have key : ∀ y z : V, c1 (d • y) z = d * c1 y z ∧ c2 (d • y) z = d * c2 y z ∧
        c3 (d • y) z = d * c3 y z := by
      intro y z
      refine ⟨?_, ?_, ?_⟩ <;>
        · simp only [c1, c2, c3, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]; ring
    rw [μ_eq_zero_iff] at h2 ⊢
    obtain ⟨k1, k2, k3⟩ := key v x.v
    rw [k1, k2, k3] at h2
    exact ⟨(mul_eq_zero.mp h2.1).resolve_left hd, (mul_eq_zero.mp h2.2.1).resolve_left hd,
      (mul_eq_zero.mp h2.2.2).resolve_left hd⟩

/-- The rank of a submodule of `V`: the largest size of a linearly independent family in it. -/
def rk (N : Submodule D V) : ℕ :=
  sSup {k | ∃ v : Fin k → V, LinearIndependent D v ∧ ∀ i, v i ∈ N}

lemma rk_bdd (N : Submodule D V) :
    BddAbove {k | ∃ v : Fin k → V, LinearIndependent D v ∧ ∀ i, v i ∈ N} :=
  ⟨4, fun _ ⟨_, hv, _⟩ => card_le_four hv⟩

lemma rk_nonempty (N : Submodule D V) :
    {k | ∃ v : Fin k → V, LinearIndependent D v ∧ ∀ i, v i ∈ N}.Nonempty :=
  ⟨0, Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩

lemma rk_le_four (N : Submodule D V) : rk N ≤ 4 :=
  csSup_le (rk_nonempty N) fun _ ⟨_, hv, _⟩ => card_le_four hv

lemma rk_mono {N N' : Submodule D V} (h : N ≤ N') : rk N ≤ rk N' :=
  csSup_le_csSup (rk_bdd N') (rk_nonempty N) fun _ ⟨v, hv, hN⟩ => ⟨v, hv, fun i => h (hN i)⟩

lemma rk_lt {N N' : Submodule D V} (hsat : ∀ d : D, d ≠ 0 → ∀ v : V, d • v ∈ N → v ∈ N)
    (hle : N ≤ N') {z : V} (hz : z ∈ N') (hzN : z ∉ N) : rk N < rk N' := by
  obtain ⟨v, hv, hvN⟩ : ∃ v : Fin (rk N) → V, LinearIndependent D v ∧ ∀ i, v i ∈ N :=
    Nat.sSup_mem (rk_nonempty N) (rk_bdd N)
  have hli : LinearIndependent D (Fin.cons z v : Fin (rk N).succ → V) := by
    refine hv.finCons' z v fun c y hy hcy => ?_
    by_contra hc
    have hyN : y ∈ N := (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvN)) hy
    have : c • z ∈ N := by
      rw [eq_neg_of_add_eq_zero_left hcy]; exact N.neg_mem hyN
    exact hzN (hsat c hc z this)
  refine Nat.lt_of_succ_le (le_csSup (rk_bdd N') ⟨_, hli, fun i => ?_⟩)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]; exact hz
  · rw [Fin.cons_succ]; exact hle (hvN j)

/-! ### ACC on annihilators -/

lemma zero_mem_Ncomp (X : Set R) : (0 : V) ∈ Ncomp X := (Ncomp X).zero_mem

lemma zero_mem_Scomp (X : Set R) : (0 : D) ∈ Scomp X := fun x _ => by rw [sPart_mul]; simp

lemma zero_mem_Wcomp (X : Set R) : (0 : W) ∈ Wcomp X := fun x _ => by rw [wPart_mul]; simp

/-- **`R` has ACC on (left) annihilators.** -/
theorem P_89_R : P_89.left R := by
  intro f hann hmono
  choose X hX using hann
  have hmem : ∀ n a, a ∈ f n ↔ a.s ∈ Scomp (X n) ∧ a.v ∈ Ncomp (X n) ∧ a.w ∈ Wcomp (X n) := by
    intro n a; rw [hX n]; exact mem_ann_iff (X n) a
  have hS : Monotone (fun n => Scomp (X n)) := monotone_nat_of_le_succ fun n d hd => by
    have h := hmono n ((hmem n ⟨d, 0, 0⟩).mpr ⟨hd, zero_mem_Ncomp _, zero_mem_Wcomp _⟩)
    exact ((hmem (n + 1) _).mp h).1
  have hN : Monotone (fun n => Ncomp (X n)) := monotone_nat_of_le_succ fun n v hv => by
    have h := hmono n ((hmem n ⟨0, v, 0⟩).mpr ⟨zero_mem_Scomp _, hv, zero_mem_Wcomp _⟩)
    exact ((hmem (n + 1) _).mp h).2.1
  have hW : Monotone (fun n => Wcomp (X n)) := monotone_nat_of_le_succ fun n w hw => by
    have h := hmono n ((hmem n ⟨0, 0, w⟩).mpr ⟨zero_mem_Scomp _, zero_mem_Ncomp _, hw⟩)
    exact ((hmem (n + 1) _).mp h).2.2
  obtain ⟨N1, hN1⟩ := eventually_const_of_finite _ hS
    ((Set.toFinite ({{0}, (𝔪 : Set D), Set.univ} : Set (Set D))).subset
      (Set.range_subset_iff.mpr fun n => Scomp_mem (X n)))
  obtain ⟨N2, hN2⟩ := eventually_const_of_finite _ hW
    ((Set.toFinite ({{0}, {w : W | w.1 = 0}, Set.univ} : Set (Set W))).subset
      (Set.range_subset_iff.mpr fun n => Wcomp_mem (X n)))
  obtain ⟨N3, hN3⟩ := eventually_const_of_finite (fun n => rk (Ncomp (X n)))
    (fun _ _ h => rk_mono (hN h))
    ((Set.finite_Iic 4).subset (Set.range_subset_iff.mpr fun n => rk_le_four _))
  let n := max N1 (max N2 N3)
  refine ⟨n, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hmem (n + 1) a).mp ha
  have eS : Scomp (X (n + 1)) = Scomp (X n) :=
    (hN1 (n + 1) (by omega)).trans (hN1 n (by omega)).symm
  have eW : Wcomp (X (n + 1)) = Wcomp (X n) :=
    (hN2 (n + 1) (by omega)).trans (hN2 n (by omega)).symm
  have eN : a.v ∈ Ncomp (X n) := by
    by_contra hv
    have hlt := rk_lt (fun d hd v hv => Ncomp_saturated (X n) hd hv)
      (hN (Nat.le_succ n)) h2 hv
    have e1 := hN3 (n + 1) (by omega)
    have e2 := hN3 n (by omega)
    dsimp only at hlt e1 e2
    rw [Nat.succ_eq_add_one] at hlt
    omega
  exact (hmem n a).mpr ⟨eS ▸ h1, eN, eW ▸ h3⟩

end

end R_100235

/-! ## The main theorems -/

namespace R_100235

/-- **`R` is a (commutative) Goldie ring.** -/
theorem P_86_R : P_86.left R := T_116_mirror.mpr ⟨P_89_R, P_85_R⟩

/-- **`R[X]` is not Goldie.** -/
theorem not_P_86_polynomial : ¬ P_86.left (Polynomial R) := fun h =>
  not_P_89_polynomial (T_116_mirror.mp h).1

/-- **`R⟦X⟧` is not Goldie.** -/
theorem not_P_86_powerSeries : ¬ P_86.left (PowerSeries R) := fun h =>
  not_P_89_powerSeries (T_116_mirror.mp h).1

end R_100235

end DartLean
