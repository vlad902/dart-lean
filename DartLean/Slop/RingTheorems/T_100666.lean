module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.Valuation.FGCSemilocal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-! # `T_100666` — ?-ring ∧ ¬semilocal ⟹ nilpotent radical

In fact `J(R)² = 0`.

**Proof.**  Elementary; no literature source known.  Let `R` be a ?-ring (`P_175`:
arithmetical, a nonzero prime `P` inside every prime with the ideals below `P` a chain, `R ⧸ P` an
h-local domain, `R` not local) that is not semilocal.
1. *Each `n ∈ P` is killed by some `s ∉ P`.*  Take maximal ideals `M ≠ M'`, `s ∈ M ∖ M'`,
   `s' ∈ M' ∖ M`.  `(s n)` and `(s' n)` lie in `P`, so are comparable; `s n = r s' n` gives
   `(s - r s') n = 0` with `s - r s' ∉ P ⊆ M'`, and symmetrically.
2. *`P² = 0`.*  For `x, y ∈ P` take `s ∉ P` with `s x = 0`.  Arithmeticity gives `σ + τ = 1` with
   `σ s ∈ (y)` and `τ y ∈ (s)`.  Then `σ ∈ P` (as `s ∉ P`), so `σ` is nilpotent (`P` lies in every
   prime) and `τ` is a unit; `τ x y ∈ x (s) = 0`, so `x y = 0`.
3. *`J(R) ⊆ P`.*  If `x ∈ J(R) ∖ P`, its image `x̄ ≠ 0` in the h-local domain `D = R ⧸ P` lies in
   every maximal ideal of `D` (these are the images of the maximal ideals of `R`, all containing
   `P`), and by finite character only finitely many maximal ideals of `D` contain `x̄`.  So `R` has
   finitely many maximal ideals and is semilocal: contradiction.
Hence `J(R)² ⊆ P² = 0`.
-/

namespace QRingNotSemilocal

variable {A : Type u} [CommRing A]

/-- Step 1: in a non-local ring whose ideals below the prime `P` form a chain and with `P` inside
every prime, every element of `P` is killed by an element outside `P`. -/
theorem exists_mul_eq_zero {P : Ideal A} (hPmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal A, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) {M M' : Ideal A}
    (hM : M.IsMaximal) (hM' : M'.IsMaximal) (hne : M ≠ M') {n : A} (hn : n ∈ P) :
    ∃ s : A, s ∉ P ∧ s * n = 0 := by
  obtain ⟨s, hsM, hsM'⟩ : ∃ s, s ∈ M ∧ s ∉ M' := by
    by_contra h
    push Not at h
    exact hne (hM.eq_of_le hM'.ne_top h)
  obtain ⟨s', hs'M', hs'M⟩ : ∃ s', s' ∈ M' ∧ s' ∉ M := by
    by_contra h
    push Not at h
    exact hne (hM'.eq_of_le hM.ne_top h).symm
  have hle : ∀ c : A, Ideal.span {c * n} ≤ P := fun c =>
    (Ideal.span_singleton_le_iff_mem _).mpr (P.mul_mem_left c hn)
  rcases hPuni _ _ (hle s) (hle s') with h | h
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    refine ⟨s - r * s', fun hP => hsM' ?_, by rw [sub_mul, mul_assoc, hr, sub_self]⟩
    have := M'.add_mem (hPmin M' hM'.isPrime hP) (M'.mul_mem_left r hs'M')
    simpa using this
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    refine ⟨s' - r * s, fun hP => hs'M ?_, by rw [sub_mul, mul_assoc, hr, sub_self]⟩
    have := M.add_mem (hPmin M hM.isPrime hP) (M.mul_mem_left r hsM)
    simpa using this

/-- Step 2: `P² = 0`. -/
theorem mul_eq_zero (h159 : ∀ I J K : Ideal A, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) {P : Ideal A}
    (hPprime : P.IsPrime) (hPmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q)
    (hkill : ∀ n ∈ P, ∃ s : A, s ∉ P ∧ s * n = 0) {x y : A} (hx : x ∈ P) (hy : y ∈ P) :
    x * y = 0 := by
  obtain ⟨s, hsP, hsx⟩ := hkill x hx
  obtain ⟨σ, τ, u, v, hστ, hσ, hτ⟩ := arithCriterion_of_distrib h159 y s
  have hσP : σ ∈ P := by
    have : σ * s ∈ P := hσ ▸ P.mul_mem_left u hy
    exact (hPprime.mem_or_mem this).resolve_right hsP
  have hσnil : IsNilpotent σ := by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    exact fun Q hQ => hPmin Q hQ hσP
  have hτ' : τ = 1 - σ := by rw [← hστ]; ring
  have hτu : IsUnit τ := hτ' ▸ hσnil.isUnit_one_sub
  have h0 : τ * (x * y) = 0 := by
    calc τ * (x * y) = x * (τ * y) := by ring
      _ = 0 := by rw [hτ, mul_left_comm, mul_comm x s, hsx, mul_zero]
  exact (hτu.mul_right_eq_zero).mp h0

/-- Step 3: the Jacobson radical lies in `P`. -/
theorem jacobson_le {P : Ideal A}
    (hPmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) (hhl : IsHLocal (A ⧸ P)) (h24 : ¬ P_24 A) :
    Ring.jacobson A ≤ P := by
  classical
  intro x hxJ
  by_contra hxP
  set π := Ideal.Quotient.mk P with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hx0 : Ideal.span {π x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, hπ, Ideal.Quotient.eq_zero_iff_mem]
    exact hxP
  have hfin := hhl.finite_maximal _ hx0
  apply h24
  refine DartLean.P_24_of_finite_maximal
    ((hfin.image fun m => m.comap π).subset fun M hM => ?_)
  have hM : M.IsMaximal := hM
  have hPM : P ≤ M := hPmin M hM.isPrime
  have hcm : (M.map π).comap π = M := by
    rw [Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr hPM
  have hmax : (M.map π).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ hπs hM).resolve_left fun htop => ?_
    rw [htop, Ideal.comap_top] at hcm
    exact hM.ne_top hcm.symm
  refine ⟨M.map π, ⟨hmax, ?_⟩, hcm⟩
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem _ (Ring.jacobson_le_of_isMaximal M hxJ)

end QRingNotSemilocal

variable {R : Type u} [Ring R]

/-- **T_100666** (matching `T_100666/LOG.yaml`, side codes `0:175 ∧ ¬0:24 ⟹ 0:21`): *a ?-ring that is
not semilocal has nilpotent Jacobson radical* (in fact `J(R)² = 0`). -/
@[dart_ring_theorem]
theorem T_100666 : P_175 R ∧ ¬ P_24 R → P_21 R := by
  rintro ⟨⟨hc, ⟨hc', h159⟩, ⟨P, hP0, hPprime, hPmin, hPuni, -, hhl⟩, hnl⟩, h24⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hP0 (Subsingleton.elim _ _)
  -- two distinct maximal ideals
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  obtain ⟨M', hM', hne⟩ : ∃ M' : Ideal R, M'.IsMaximal ∧ M ≠ M' := by
    by_contra h
    push Not at h
    exact hnl (IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => (h N hN).symm⟩)
  have hkill : ∀ n ∈ P, ∃ s : R, s ∉ P ∧ s * n = 0 := fun n hn =>
    QRingNotSemilocal.exists_mul_eq_zero hPmin hPuni hM hM' hne hn
  have hJP := QRingNotSemilocal.jacobson_le hPmin hhl h24
  refine ⟨2, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two]
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  rw [Submodule.mem_bot]
  exact QRingNotSemilocal.mul_eq_zero h159 hPprime hPmin hkill (hJP hx) (hJP hy)

end DartLean
