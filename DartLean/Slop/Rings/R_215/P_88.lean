module

public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_215.Def
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000215` (`R_214[X]`) fails ACC on principal ideals (`PROP_000088`)

This is the point of Heinzer–Lantz's example: William J. Heinzer and David C. Lantz, *ACCP in
polynomial rings: a counterexample*, Proc. Amer. Math. Soc. **121** (1994), 975–977.  With
`R_0 = K[X₁, X₂, …]/({Xₙ(Xₙ₋₁ − Xₙ) : n ≥ 2})` and `R = R_214` its localization at
`(x₁, x₂, …)`, the paper's chain is

> `(a₁x + 1)R[x] ⊆ (a₂x + 1)R[x] ⊆ …`, because `(aₙx + 1)((aₙ₋₁ − aₙ)x + 1) = aₙ₋₁x + 1`.

The inclusion is the displayed identity, which is exactly the defining relation
`aₙ(aₙ₋₁ − aₙ) = 0` (`R_215.rel`).

Heinzer–Lantz prove strictness by expanding the putative quotient `b(x)` coefficient by
coefficient and showing `bₘ = (−1)^{m−1} aₙ₋₁^{m−1}(aₙ − aₙ₋₁) ≠ 0` for every `m`, using their
fact (2) ("no power of `aₙ₋₁` annihilates `aₙ₋₁ − aₙ`"), which in turn needs the free-basis
presentation `Sₙ = Sₙ₋₁[aₙ]`.

The proof below replaces that whole analysis by a single specialization.  For each `N` there is a
ring map `R_214 → K⟦t⟧` sending `xᵢ ↦ t` for `i ≤ N` and `xᵢ ↦ 0` for `i > N` (`R_215.ev`): it
kills every relation `x_{n+1}(xₙ − x_{n+1})` — either `t(t − t) = 0` or `0·(… ) = 0` — and it
inverts everything outside `(x₁, x₂, …)`, because the constant coefficient of the image is the
value of `ev_214` and `K⟦t⟧` is local.  Taking `N = n` turns the putative divisibility
`(aₙx + 1) ∣ (a_{n+1}x + 1)` into `(tx + 1) ∣ 1` in `K⟦t⟧[x]`, i.e. into `tx + 1` being a unit of a
polynomial ring over a domain — impossible, since its degree is `1`.

The reduction from "strictly ascending divisibility chain" to `¬ WellFoundedGT` is
`not_wellFoundedGT_isPrincipal_of_dvd_chain` (`DartLean/Slop/Divisibility/ACCPChain.lean`). -/

namespace R_215

variable (prm : R_214.Param.{u})

/-- The substitution `Xᵢ ↦ t` for `i ≤ N`, `Xᵢ ↦ 0` for `i > N`. -/
noncomputable def sub (N : ℕ+) : ℕ+ → PowerSeries prm.K :=
  fun i => if i ≤ N then PowerSeries.X else 0

/-- The substitution, as a ring map on `K[X₁, X₂, …]`. -/
noncomputable def evPoly (N : ℕ+) : R_214Poly prm →+* PowerSeries prm.K :=
  MvPolynomial.eval₂Hom (algebraMap prm.K (PowerSeries prm.K)) (sub prm N)

theorem I_214_le_ker_evPoly (N : ℕ+) : I_214 prm ≤ RingHom.ker (evPoly prm N) := by
  rw [I_214, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, evPoly, map_mul, map_sub, eval₂Hom_X']
  by_cases h : n + 1 ≤ N
  · have hn : n ≤ N := le_trans (le_of_lt (PNat.lt_add_right n 1)) h
    simp [sub, h, hn]
  · simp [sub, h]

/-- The substitution, as a ring map on `R_0`. -/
noncomputable def evBase (N : ℕ+) : R_214Base prm →+* PowerSeries prm.K :=
  Ideal.Quotient.lift (I_214 prm) (evPoly prm N)
    fun _ ha => RingHom.mem_ker.mp (I_214_le_ker_evPoly prm N ha)

@[simp] theorem evBase_π (N : ℕ+) (f : R_214Poly prm) :
    evBase prm N (π_214 prm f) = evPoly prm N f := rfl

/-- Reducing the substitution mod `t` recovers `ev_214`, the point `xₙ ↦ 0` cutting out
`m_214`. -/
theorem constantCoeff_evBase (N : ℕ+) (a : R_214Base prm) :
    PowerSeries.constantCoeff (evBase prm N a) = ev_214 prm a := by
  obtain ⟨f, rfl⟩ := π_214_surjective prm a
  rw [evBase_π, ev_214_π]
  have key : (PowerSeries.constantCoeff (R := prm.K)).comp (evPoly prm N)
      = MvPolynomial.eval (0 : ℕ+ → prm.K) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [evPoly]
    · simp only [RingHom.coe_comp, Function.comp_apply, evPoly, eval₂Hom_X', eval_X,
        Pi.zero_apply, sub]
      split <;> simp
  exact RingHom.congr_fun key f

theorem isUnit_evBase (N : ℕ+) {a : R_214Base prm} (ha : a ∈ (m_214 prm).primeCompl) :
    IsUnit (evBase prm N a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_evBase]
  refine isUnit_iff_ne_zero.mpr fun h => ha ?_
  rw [m_214_eq_ker]
  exact RingHom.mem_ker.mpr h

/-- The substitution `xᵢ ↦ t` (`i ≤ N`), `xᵢ ↦ 0` (`i > N`), as a ring map out of `R_214`. -/
noncomputable def ev (N : ℕ+) : R_214 prm →+* PowerSeries prm.K :=
  IsLocalization.lift (M := (m_214 prm).primeCompl) (g := evBase prm N)
    fun y => isUnit_evBase prm N y.property

theorem ev_x (N i : ℕ+) :
    ev prm N (algebraMap (R_214Base prm) (R_214 prm) (x_214 prm i))
      = if i ≤ N then PowerSeries.X else 0 := by
  rw [ev, IsLocalization.lift_eq]
  simp [x_214, evPoly, sub]

/-- DaRT's index `n ≥ 1`, as a function of `n - 1 : ℕ`. -/
def idx (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

theorem idx_succ (j : ℕ) : idx (j + 1) = idx j + 1 := rfl

/-- `aₙ`, the image of `xₙ` in `R_214`. -/
noncomputable def a (j : ℕ) : R_214 prm :=
  algebraMap (R_214Base prm) (R_214 prm) (x_214 prm (idx j))

/-- The defining relation `aₙ₊₁(aₙ − aₙ₊₁) = 0`. -/
theorem rel (j : ℕ) : a prm (j + 1) * (a prm j - a prm (j + 1)) = 0 := by
  have hmem : (X (idx j + 1) * (X (idx j) - X (idx j + 1)) : R_214Poly prm) ∈ I_214 prm :=
    Ideal.subset_span ⟨idx j, rfl⟩
  have hzero : x_214 prm (idx j + 1) * (x_214 prm (idx j) - x_214 prm (idx j + 1)) = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem (I := I_214 prm)).mpr hmem
    simpa [x_214, π_214, map_mul, map_sub] using this
  simp only [a, idx_succ, ← map_sub, ← map_mul, hzero, map_zero]

/-- Heinzer–Lantz's chain element `aₙx + 1 ∈ R_214[x]`. -/
noncomputable def chain (j : ℕ) : Polynomial (R_214 prm) :=
  Polynomial.C (a prm j) * Polynomial.X + 1

/-- `aₙx + 1 = (aₙ₊₁x + 1)((aₙ − aₙ₊₁)x + 1)`. -/
theorem chain_dvd (j : ℕ) : chain prm (j + 1) ∣ chain prm j := by
  refine ⟨Polynomial.C (a prm j - a prm (j + 1)) * Polynomial.X + 1, ?_⟩
  have hAB := rel prm j
  have key : (Polynomial.C (a prm (j + 1)) * Polynomial.X + 1)
        * (Polynomial.C (a prm j - a prm (j + 1)) * Polynomial.X + 1)
      = Polynomial.C (a prm (j + 1) * (a prm j - a prm (j + 1))) * Polynomial.X ^ 2
        + (Polynomial.C (a prm (j + 1)) + Polynomial.C (a prm j - a prm (j + 1)))
          * Polynomial.X + 1 := by
    rw [Polynomial.C_mul]; ring
  simp only [chain]
  rw [key, hAB, ← Polynomial.C_add]
  simp

/-- Strictness: specializing `xᵢ ↦ t` for `i ≤ n` and `xᵢ ↦ 0` for `i > n` turns the putative
divisibility into `(tx + 1) ∣ 1` in `K⟦t⟧[x]`. -/
theorem chain_not_dvd (j : ℕ) : ¬ chain prm j ∣ chain prm (j + 1) := by
  rintro ⟨q, hq⟩
  have hmap := congrArg (Polynomial.map (ev prm (idx j))) hq
  rw [Polynomial.map_mul] at hmap
  have h1 : (chain prm j).map (ev prm (idx j))
      = Polynomial.C (PowerSeries.X : PowerSeries prm.K) * Polynomial.X + 1 := by
    simp [chain, a, ev_x, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one]
  have h2 : (chain prm (j + 1)).map (ev prm (idx j)) = 1 := by
    have hlt : ¬ (idx (j + 1) ≤ idx j) := by
      intro h
      have h' : j + 1 + 1 ≤ j + 1 := h
      omega
    simp [chain, a, ev_x, hlt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one]
  rw [h1, h2] at hmap
  have hne : (Polynomial.C (PowerSeries.X : PowerSeries prm.K) * Polynomial.X + 1)
      * (q.map (ev prm (idx j))) = 1 := hmap.symm
  have hpdeg : (Polynomial.C (PowerSeries.X : PowerSeries prm.K) * Polynomial.X + 1).natDegree
      = 1 := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_linear (PowerSeries.X_ne_zero (R := prm.K))
  have hdeg := Polynomial.natDegree_mul (left_ne_zero_of_mul_eq_one hne)
    (right_ne_zero_of_mul_eq_one hne)
  rw [hne, Polynomial.natDegree_one, hpdeg] at hdeg
  omega

end R_215

/-- **`PROP_000088` ("ACC principal") fails for `RING_000215`.** -/
@[dart_ring_property]
theorem not_P_88_left_R_215 (prm : R_215.Param.{u}) : ¬ P_88.left (R_215 prm) :=
  not_wellFoundedGT_isPrincipal_of_dvd_chain (R_215.chain prm) (R_215.chain_dvd prm)
    (R_215.chain_not_dvd prm)

end DartLean
