module

public import DartLean.Slop.Fields.ImperfectField
public import DartLean.Slop.Rings.R_137.CoeffFiniteSubringNotJapanese

@[expose] public section

/-! # DART `RING_000137`: a DVR that is not N-2

DaRT: *Choose a prime `p` and an infinite degree field extension `K` of a characteristic `p`
field `k` such that `Kᵖ ⊆ k`.  Let the discrete valuation ring `R` be the ring of formal power
series over `K` whose coefficients generate a finite extension of `k`.*

`(p, k, K)` is a free parameter, so `R_137` is an explicit function of `R_137.Param`; nothing
below unfolds `R_137.Param.nonempty`'s witness `p = 2`, `K = 𝔽₂(t₀, t₁, …)`, `k = K²`
(`DartLean/Slop/Fields/ImperfectField.lean`), for which `Kᵖ ⊆ k` holds with equality and `[K : k] = ∞` is
`not_finiteDimensional_imperfectField`.

"whose coefficients generate a finite extension of `k`" is `CoeffFinite` of
`DartLean/Slop/PowerSeries/CoeffFiniteSubring.lean` — the same construction as `RING_000129`, with base field `k`
instead of `kᵖ`; that file also carries the proof that these power series form a subring. -/

namespace DartLean

universe u

/-- DaRT's free parameter for `RING_000137`: a prime `p`, a field `k` of characteristic `p`, and
an infinite-degree extension `K/k` with `Kᵖ ⊆ k`. -/
structure R_137.Param where
  /-- The characteristic. -/
  p : ℕ
  [pp : Fact p.Prime]
  /-- The base field. -/
  k : Type u
  /-- The extension field. -/
  K : Type u
  [kField : Field k]
  [KField : Field K]
  [algebra : Algebra k K]
  [char : CharP k p]
  /-- `[K : k] = ∞`. -/
  infinite_degree : ¬ FiniteDimensional k K
  /-- `Kᵖ ⊆ k`. -/
  pow_mem : ∀ x : K, ∃ a : k, algebraMap k K a = x ^ p

attribute [instance] R_137.Param.pp R_137.Param.kField R_137.Param.KField
  R_137.Param.algebra R_137.Param.char

/-- Vacuity guard: an empty `Param` would make every cell about `R_137` vacuously true.  The
witness is `p = 2`, `K = 𝔽₂(t₀, t₁, …)` and `k = K²`. -/
instance R_137.Param.nonempty : Nonempty R_137.Param.{u} :=
  ⟨{ p := 2
     k := ↥ImperfectSub.{u}
     K := ImperfectField.{u}
     infinite_degree := not_finiteDimensional_imperfectField.{u}
     pow_mem := fun x =>
       ⟨⟨x ^ 2, RingHom.mem_fieldRange.mpr ⟨x, frobenius_def (p := 2) x⟩⟩, rfl⟩ }⟩

/-- The base field `k`. -/
abbrev R_137k (prm : R_137.Param.{u}) : Type u := prm.k

/-- The extension field `K`. -/
abbrev R_137K (prm : R_137.Param.{u}) : Type u := prm.K

/-- `K[[x]]`, the ring `R` sits inside. -/
abbrev R_137A (prm : R_137.Param.{u}) : Type u := PowerSeries (R_137K prm)

/-- **DART `RING_000137`**: the subring of `K[[x]]` of those power series whose coefficients
generate a finite extension of `k`. -/
@[implicit_reducible]
noncomputable def R_137 (prm : R_137.Param.{u}) : Type u :=
  ↥(coeffFiniteSubring (K := R_137K prm) (R_137k prm))

noncomputable instance (prm : R_137.Param.{u}) : CommRing (R_137 prm) :=
  inferInstanceAs (CommRing ↥(coeffFiniteSubring (K := R_137K prm) (R_137k prm)))

instance (prm : R_137.Param.{u}) : Nontrivial (R_137 prm) :=
  inferInstanceAs (Nontrivial ↥(coeffFiniteSubring (K := R_137K prm) (R_137k prm)))

noncomputable instance (prm : R_137.Param.{u}) : IsDomain (R_137 prm) :=
  inferInstanceAs (IsDomain ↥(coeffFiniteSubring (K := R_137K prm) (R_137k prm)))

/-- Membership in `R_137` is DaRT's condition. -/
theorem mem_R_137 (prm : R_137.Param.{u}) {f : R_137A prm} :
    f ∈ coeffFiniteSubring (K := R_137K prm) (R_137k prm) ↔ CoeffFinite (R_137k prm) f :=
  Iff.rfl

/-- `x ∈ R`. -/
theorem X_mem_R_137 (prm : R_137.Param.{u}) : (PowerSeries.X : R_137A prm) ∈
    coeffFiniteSubring (K := R_137K prm) (R_137k prm) :=
  X_mem_coeffFiniteSubring

attribute [dart_ring] R_137

/-! ## `RING_000137` is a discrete valuation ring with uniformizer `x`

`R_137 = coeffFiniteSubring k ⊆ K⟦x⟧`, and `DartLean/Slop/Valuation/CoeffFiniteSubringDVR.lean` proves that
`coeffFiniteSubring F ⊆ K⟦X⟧` is a DVR with uniformizer `X` for *any* field extension `K / F`.
The declarations below also record the two hypotheses on `(p, k, K)` that the negative cells use:
`Kᵖ ⊆ k` (so every element of `K` is integral over `k`) and `[K : k] = ∞` (so `R_137 ≠ K⟦x⟧`). -/

/-- **`RING_000137` is a discrete valuation ring**, with uniformizer `x`. -/
noncomputable instance R_137_isDiscreteValuationRing (prm : R_137.Param.{u}) :
    IsDiscreteValuationRing (R_137 prm) :=
  inferInstanceAs (IsDiscreteValuationRing ↥(coeffFiniteSubring (K := R_137K prm) (R_137k prm)))

/-- The uniformizer `x ∈ R_137`. -/
noncomputable def R_137.X (prm : R_137.Param.{u}) : R_137 prm :=
  subX (K := R_137K prm) (R_137k prm)

/-- `K` has characteristic `p`. -/
theorem R_137.charP_K (prm : R_137.Param.{u}) : CharP (R_137K prm) prm.p :=
  charP_of_injective_algebraMap (algebraMap (R_137k prm) (R_137K prm)).injective prm.p

/-- `Kᵖ ⊆ k`, as membership in `⊥ : IntermediateField k K`. -/
theorem R_137.pow_mem_bot (prm : R_137.Param.{u}) (c : R_137K prm) :
    c ^ prm.p ∈ (⊥ : IntermediateField (R_137k prm) (R_137K prm)) := by
  obtain ⟨a, ha⟩ := prm.pow_mem c
  exact IntermediateField.mem_bot.mpr ⟨a, ha⟩

/-- Every element of `K` is integral over `k`. -/
theorem R_137.isIntegral (prm : R_137.Param.{u}) (c : R_137K prm) :
    IsIntegral (R_137k prm) c :=
  R_137.isIntegral_of_pow_mem_bot prm.p prm.pp.out.ne_zero (R_137.pow_mem_bot prm) c

end DartLean
