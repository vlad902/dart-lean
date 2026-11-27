module

public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_177.Def


@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100553` — semi-Artinian ∧ analytically unramified ⟹ field

**Statement.**  *"ring is semi-Artinian on the right AND ring is analytically unramified ===> ring
is field"* (`T_100553/LOG.yaml`); commutativity is part of `P_120` (`T_101289_3`).

**Proof.**  Elementary, no literature source.  Let `R` be commutative, semi-Artinian and
analytically unramified (`P_120`: local with reduced `𝔪`-adic completion `R̂`; no Noetherian
clause, following DaRT literally).

1. *Every prime is `𝔪`.*  For a prime `P`, semi-Artinianity gives `M ⊋ P` with `M / P` simple;
   pick `m ∈ M ∖ P`.  Then `m² ∉ P`, so `P + (m²) = M ∋ m`, i.e. `m (1 - r m) ∈ P`, so
   `1 - r m ∈ P ⊆ 𝔪`.  Hence `m` is a unit, `M = R`, and `P ⊆ 𝔪 ⊊ R` forces `P = 𝔪`.
2. *`𝔪 = 𝔪²`.*  So `𝔪` is the nilradical; a nilpotent `x ∈ 𝔪` maps to a nilpotent, hence zero,
   element of the reduced ring `R̂`, i.e. `x ∈ ⋂ 𝔪ⁿ ⊆ 𝔪²`.
3. *`𝔪 = 0`.*  Let `N = ann 𝔪`.  If `N ≠ R`, take `M ⊋ N` with `M / N` simple and `m ∈ M ∖ N`.
   For `a ∈ 𝔪`, `N + (a m)` is `N` or `M`; the latter gives `(1 - r a) m ∈ N`, so `m ∈ N`.
   So `𝔪 m ⊆ N`, i.e. `𝔪² m = 0`, i.e. `𝔪 m = 0`, i.e. `m ∈ N`: contradiction.  So `N = R`,
   `𝔪 = 0`, and `R` is a field.

Neither Noetherianity nor anything beyond `R̂` reduced is used.  Since `R` is commutative the
semi-Artinian side is immaterial: the theorem is stated with DaRT's side code `3` (right), and the
left-handed version is `T_100553_left`.
-/

namespace SemiArtinianAnalyticallyUnramified

variable {R : Type u} [CommRing R]

/-- In a commutative local semi-Artinian ring every prime ideal is the maximal ideal. -/
theorem eq_maximalIdeal_of_isPrime [IsLocalRing R] (h177 : P_177.toPred R) (P : Ideal R)
    (hP : P.IsPrime) : P = maximalIdeal R := by
  obtain ⟨M, hPM, hMne, hmin⟩ := h177 P hP.ne_top
  obtain ⟨m, hmM, hmP⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hPM (Ne.symm hMne))
  have hm2P : m ^ 2 ∉ P := fun h => hmP (hP.mem_of_pow_mem 2 h)
  have hle : P ⊔ Ideal.span {m ^ 2} ≤ M :=
    sup_le hPM ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_of_mem _ hmM 2 two_pos))
  rcases hmin _ le_sup_left hle with h | h
  · exact absurd (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hm2P
  · have hm : m ∈ P ⊔ Ideal.span {m ^ 2} := h ▸ hmM
    obtain ⟨p, hp, y, hy, hpy⟩ := Submodule.mem_sup.mp hm
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : m * (1 - r * m) ∈ P := by
      have : m * (1 - r * m) = p := by linear_combination -hpy
      rw [this]; exact hp
    have h2 : 1 - r * m ∈ P := (hP.mem_or_mem h1).resolve_left hmP
    have hmu : IsUnit m := by
      by_contra hmu
      have hrm : r * m ∈ maximalIdeal R :=
        Ideal.mul_mem_left _ _ ((mem_maximalIdeal m).mpr hmu)
      have : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.add_mem _ (le_maximalIdeal hP.ne_top h2) hrm
        simp at this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
    have hMtop : M = ⊤ := Ideal.eq_top_of_isUnit_mem _ hmM hmu
    rcases hmin (maximalIdeal R) (le_maximalIdeal hP.ne_top) (hMtop ▸ le_top) with h' | h'
    · exact h'.symm
    · exact absurd (h'.trans hMtop) (maximalIdeal.isMaximal R).ne_top

/-- In a commutative local semi-Artinian ring with reduced `𝔪`-adic completion, `𝔪 ≤ 𝔪²`. -/
theorem maximalIdeal_le_sq [IsLocalRing R] (h177 : P_177.toPred R)
    (hred : IsReduced (AdicCompletion (maximalIdeal R) R)) :
    maximalIdeal R ≤ maximalIdeal R ^ 2 := by
  intro x hx
  have hnil : IsNilpotent x := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    rw [eq_maximalIdeal_of_isPrime h177 J hJ]
    exact hx
  have h0 : AdicCompletion.of (maximalIdeal R) R x = 0 :=
    IsReduced.eq_zero _ (hnil.map (algebraMap R (AdicCompletion (maximalIdeal R) R)))
  have h2 := congrArg (fun z : AdicCompletion (maximalIdeal R) R => z.val 2) h0
  simp only [AdicCompletion.of_apply, Submodule.mkQ_apply] at h2
  have h3 : x ∈ (maximalIdeal R ^ 2 • ⊤ : Submodule R R) :=
    (Submodule.Quotient.mk_eq_zero _).mp h2
  simpa [smul_eq_mul, Ideal.mul_top] using h3

/-- **Core of T_100553.** A commutative local semi-Artinian ring whose maximal ideal is idempotent is a
field. -/
theorem isField_of_maximalIdeal_le_sq [IsLocalRing R] (h177 : P_177.toPred R)
    (hsq : maximalIdeal R ≤ maximalIdeal R ^ 2) : IsField R := by
  set N : Ideal R := Module.annihilator R (maximalIdeal R) with hN
  have hmemN : ∀ r : R, r ∈ N ↔ ∀ a ∈ maximalIdeal R, r * a = 0 := by
    intro r
    rw [hN, Module.mem_annihilator]
    refine ⟨fun h a ha => congrArg Subtype.val (h ⟨a, ha⟩), fun h a => Subtype.ext (h a.val a.property)⟩
  by_cases hNtop : N = ⊤
  · rw [isField_iff_maximalIdeal_eq, eq_bot_iff]
    intro a ha
    have := (hmemN 1).mp (hNtop ▸ Submodule.mem_top) a ha
    simpa using this
  exfalso
  obtain ⟨M, hNM, hMne, hmin⟩ := h177 N hNtop
  obtain ⟨m, hmM, hmN⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hNM (Ne.symm hMne))
  -- `𝔪 m ⊆ N`.
  have hstep : ∀ a ∈ maximalIdeal R, a * m ∈ N := by
    intro a ha
    have hle : N ⊔ Ideal.span {a * m} ≤ M :=
      sup_le hNM ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_left _ _ hmM))
    rcases hmin _ le_sup_left hle with h | h
    · exact h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · exfalso
      have hm : m ∈ N ⊔ Ideal.span {a * m} := h ▸ hmM
      obtain ⟨n, hn, y, hy, hny⟩ := Submodule.mem_sup.mp hm
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      have hu : IsUnit (1 - r * a) := by
        by_contra hu
        have h1 : 1 - r * a ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hu
        have h2 : r * a ∈ maximalIdeal R := Ideal.mul_mem_left _ _ ha
        have : (1 : R) ∈ maximalIdeal R := by simpa using Ideal.add_mem _ h1 h2
        exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)
      have he : (1 - r * a) * m = n := by linear_combination -hny
      have : m = ↑hu.unit⁻¹ * n := by
        rw [← he, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      exact hmN (this ▸ Ideal.mul_mem_left _ _ hn)
  -- Hence `m` kills `𝔪 * 𝔪 ⊇ 𝔪`.
  apply hmN
  rw [hmemN]
  intro c hc
  have hc2 : c ∈ maximalIdeal R * maximalIdeal R := by rw [← sq]; exact hsq hc
  refine Submodule.mul_induction_on hc2 (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · have := (hmemN _).mp (hstep a ha) b hb
    linear_combination this
  · rw [mul_add, hx, hy, add_zero]

/-- A commutative local semi-Artinian ring with reduced `𝔪`-adic completion is a field. -/
theorem isField [IsLocalRing R] (h177 : P_177.toPred R)
    (hred : IsReduced (AdicCompletion (maximalIdeal R) R)) : IsField R :=
  isField_of_maximalIdeal_le_sq h177 (maximalIdeal_le_sq h177 hred)

end SemiArtinianAnalyticallyUnramified

variable {R : Type u} [Ring R]

/-- **T_100553, left-handed version** (side codes `2:177 ∧ 0:120 ⟹ 0:54`). -/
theorem T_100553_left : P_177.left R ∧ P_120 R → P_54 R := by
  rintro ⟨h177, hc, hloc, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact SemiArtinianAnalyticallyUnramified.isField h177 hred

/-- **T_100553** (matching `T_100553/LOG.yaml`, side codes `3:177 ∧ 0:120 ⟹ 0:54`):
*right semi-Artinian ∧ analytically unramified ⟹ field.* -/
@[dart_ring_theorem]
theorem T_100553 : P_177.right R ∧ P_120 R → P_54 R := by
  rintro ⟨h177, h120⟩
  have hc : IsMulCommutative R := h120.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T_100553_left ⟨P_177.well_defined (RingEquiv.toOpposite R).symm h177, h120⟩

end DartLean
