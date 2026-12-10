module

public import DartLean.Slop.Completion.MaximalRingReduction
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_171.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101937` — catenary ∧ linearly compact ⟹ J-1

**Statement.**  *"ring is catenary AND ring is linearly compact on the left ===> ring is J-1"*
(`T_101937/LOG.yaml`; DaRT's `commutative` hypothesis is part of `P_131`).  The right-handed
mirror is `T_101937_right`.

**Strengthening.**  Catenarity is used only to bound the Krull dimension.  The core result,
`MaximalRing.isOpen_regularLocus`, is: *every commutative linearly compact ring of finite Krull
dimension is J-1*.  DaRT can state this only for fixed dimension values; `T_101937_2` and
`T_101937_3` (`LOG_2`, `LOG_3`) are the dimension-2 and dimension-3 instances for maximal rings,
and `T_101937_finiteDim` is the general Lean form.  The finite-dimension hypothesis cannot be
dropped: maximal valuation rings of infinite rank need not be J-1.

**Proof** (`DartLean/Slop/Completion/MaximalRing*.lean`).
1. A catenary linearly compact ring has finitely many minimal and maximal primes, and chains
   between two primes are bounded, so its dimension is finite (`exists_dimLE_of_catenary`).
2. Reduction to linearly compact domains: at a regular prime `p` with minimal prime `p₁ ⊆ p`,
   the support of `p₁` is closed (linear compactness separates the minimal points of the
   support), so on a basic open around `p` the local rings are those of `R ⧸ p₁`.
3. A linearly compact domain is local.  If it is Noetherian it is complete, hence excellent
   (`T_100948`).  If some nonzero nonunit `x` has `⋂ₙ xⁿR ≠ 0`, then `R[1/x]` is a linearly
   compact domain of smaller dimension, every prime containing `x` is singular (Nakayama on
   `⋂ xⁿR = x·⋂ xⁿR`), and `Reg(R)` is the image of `Reg(R[1/x])` under an open embedding.
   Otherwise `⋂ₙ xⁿR = 0` for every nonzero nonunit, and `MaximalRing.finite_primeSpectrum`
   (an infinite ideal antichain built from an ACCP-failure chain) shows `R` is Noetherian or has
   finite spectrum.

**Citation.**  None: the argument is this project's.
-/

variable {R : Type u} [Ring R]

/-- **Finite-dimensional maximal rings are J-1** (the strong form of `T_101937`). -/
theorem T_101937_finiteDim (h171 : P_171 R) (n : ℕ) (hdim : ringClassicalKrullDim R ≤ n) :
    P_141 R := by
  obtain ⟨hc, hlc⟩ := h171
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, MaximalRing.isOpen_regularLocus (n := n) hlc fun s => ?_⟩
  have h1 := Order.LTSeries.length_le_krullDim s
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  have h2 : (s.length : WithBot ℕ∞) ≤ n := h1.trans hdim
  exact_mod_cast h2

/-- **T_101937** (`0:131 ∧ 2:170 ⟹ 0:141`): *a catenary linearly compact ring is J-1.* -/
@[dart_ring_theorem]
theorem T_101937 : P_131 R ∧ P_170.left R → P_141 R := by
  rintro ⟨⟨hc, hcat⟩, hlc⟩
  let : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, MaximalRing.isOpen_regularLocus_of_catenary hlc hcat⟩

/-- **T_101937, right-handed hypothesis** (the DaRT mirror). -/
theorem T_101937_right : P_131 R ∧ P_170.right R → P_141 R := by
  rintro ⟨h131, hlc⟩
  refine T_101937 ⟨h131, ?_⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ h131.1
  exact P_170.well_defined (RingEquiv.toOpposite R).symm hlc

/-- **T_101937, finite-dimensional form**: a maximal ring of finite classical Krull dimension is
J-1.  The instances `T_101937_2` and `T_101937_3` are the cases of dimension 2 and 3. -/
@[dart_ring_theorem]
theorem T_101937_4 : P_171 R ∧ ringClassicalKrullDim R ≠ ⊤ → P_141 R := by
  rintro ⟨h, hd⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringClassicalKrullDim R ≤ n := by
    induction hk : ringClassicalKrullDim R with
    | bot => exact ⟨0, bot_le⟩
    | coe k =>
      induction k with
      | top => exact absurd hk hd
      | coe m => exact ⟨m, le_rfl⟩
  exact T_101937_finiteDim h n hn

/-- **T_101937, `LOG_2`**: a maximal ring of Krull dimension 2 is J-1. -/
@[dart_ring_theorem]
theorem T_101937_2 : P_171 R ∧ ringClassicalKrullDim R = 2 → P_141 R :=
  fun ⟨h, hd⟩ => T_101937_4 ⟨h, by rw [hd]; decide⟩

/-- **T_101937, `LOG_3`**: a maximal ring of Krull dimension 3 is J-1. -/
@[dart_ring_theorem]
theorem T_101937_3 : P_171 R ∧ ringClassicalKrullDim R = 3 → P_141 R :=
  fun ⟨h, hd⟩ => T_101937_4 ⟨h, by rw [hd]; decide⟩

end DartLean
