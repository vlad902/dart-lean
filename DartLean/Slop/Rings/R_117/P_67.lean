module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Divisibility.BezoutLift
public import DartLean.Slop.Rings.R_117.Def
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

namespace DartLean

/-! # `RING_000117 = ℚ[ℚ]` is a **Bézout** domain (`PROP_000067`)

`(ℚ,+) = ⋃_N (1/N)ℤ` is the increasing union of copies of `ℤ`, so `ℚ[ℚ]` is the increasing union
of the Laurent rings `ℚ[(1/N)ℤ]`, each of which is a localization of a polynomial ring in one
variable.  Any two elements `x, y` have finite support, hence live at a single level `N`, and a
gcd computed there is a gcd in `ℚ[ℚ]`.

Formally we avoid Laurent rings: after multiplying by the **monomial unit** `x^{-m}` (`m` a lower
bound for the two supports) both elements have support in `(1/N)ℕ`, i.e. lie in the image of the
ring hom `ℚ[ℕ] → ℚ[ℚ]` induced by `k ↦ k/N`.  `ℚ[ℕ] ≅ ℚ[X]` is a PID, and
`isBezout_of_pair_lifts` (`DartLean/Slop/Divisibility/BezoutLift.lean`) turns "every pair lifts" into
`IsBezout`.

Note this gives Bézout *without* any degree theory on `AddMonoidAlgebra`, which is unavailable
for a grading monoid with no bottom element (see `DartLean/Slop/MonoidAlgebra/MonoidAlgebraExtremeSupport.lean`). -/

namespace R_117

open AddMonoidAlgebra

instance : IsBezout (AddMonoidAlgebra ℚ ℕ) :=
  IsBezout.of_bijective (RingHom.id (AddMonoidAlgebra ℚ ℕ))
    Function.bijective_id

/-- `φ_N : ℕ →+ ℚ`, `k ↦ k/N`. -/
noncomputable def phiN (N : ℕ) : ℕ →+ ℚ :=
  (AddMonoidHom.mulRight ((N : ℚ)⁻¹)).comp (Nat.castAddMonoidHom ℚ)

theorem phiN_apply (N k : ℕ) : phiN N k = (k : ℚ) * (N : ℚ)⁻¹ := rfl

/-- The level-`N` ring hom `ℚ[ℕ] → ℚ[ℚ]`, `T ↦ x^{1/N}`. -/
noncomputable def levelHom (N : ℕ) : AddMonoidAlgebra ℚ ℕ →+* AddMonoidAlgebra ℚ ℚ :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (phiN N)

/-- A one-sided inverse of `φ_N` on the exponents that actually occur. -/
def psiN (N : ℕ) : ℚ → ℕ := fun q => ((q * (N : ℚ)).num).toNat

theorem phiN_psiN {N : ℕ} (hN : 0 < N) {r : ℚ} (hr0 : 0 ≤ r) (hden : r.den ∣ N) :
    phiN N (psiN N r) = r := by
  obtain ⟨c, hc⟩ := hden
  have hNQ : ((N : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrN : r * (N : ℚ) = ((r.num * (c : ℤ) : ℤ) : ℚ) := by
    rw [hc]
    push_cast
    rw [← mul_assoc, mul_comm r ((r.den : ℚ)), Rat.den_mul_eq_num]
  have hnum : (r * (N : ℚ)).num = r.num * (c : ℤ) := by rw [hrN, Rat.num_intCast]
  have hnn : (0 : ℚ) ≤ r * (N : ℚ) := mul_nonneg hr0 (by positivity)
  have hnum0 : 0 ≤ (r * (N : ℚ)).num := Rat.num_nonneg.mpr hnn
  have hpos : (0 : ℤ) ≤ r.num * (c : ℤ) := by rw [← hnum]; exact hnum0
  have hcast : ((psiN N r : ℕ) : ℚ) = r * (N : ℚ) := by
    have h1 : (psiN N r : ℕ) = (r.num * (c : ℤ)).toNat := by rw [psiN, hnum]
    rw [h1, hrN]
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [phiN_apply, hcast, mul_assoc, mul_inv_cancel₀ hNQ, mul_one]

/-- The monomial shift: multiplying by `x^{-m}` moves the support down by `m`. -/
theorem coeff_shift (m : ℚ) (z : AddMonoidAlgebra ℚ ℚ) (q : ℚ) :
    (AddMonoidAlgebra.single (-m) (1 : ℚ) * z).coeff q = z.coeff (m + q) := by
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  simp

theorem shift_back (m : ℚ) (z : AddMonoidAlgebra ℚ ℚ) :
    AddMonoidAlgebra.single m (1 : ℚ) * (AddMonoidAlgebra.single (-m) (1 : ℚ) * z) = z := by
  rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel,
    ← AddMonoidAlgebra.one_def, one_mul]

/-- If every exponent occurring in `z` lies in `m + (1/N)ℕ`, then `z` is a monomial times an
element of the level-`N` image. -/
theorem exists_lift {N : ℕ} (hN : 0 < N) (m : ℚ) (z : AddMonoidAlgebra ℚ ℚ)
    (hz : ∀ q, z.coeff q ≠ 0 → m ≤ q ∧ (q - m).den ∣ N) :
    z = AddMonoidAlgebra.single m (1 : ℚ) *
      levelHom N (AddMonoidAlgebra.mapDomain (psiN N)
        (AddMonoidAlgebra.single (-m) (1 : ℚ) * z)) := by
  classical
  set w : AddMonoidAlgebra ℚ ℚ := AddMonoidAlgebra.single (-m) (1 : ℚ) * z with hw
  have hsupp : ∀ q ∈ w.coeff.support, phiN N (psiN N q) = q := by
    intro q hq
    have hq0 : w.coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [hw, coeff_shift] at hq0
    obtain ⟨h1, h2⟩ := hz _ hq0
    have hq' : (0 : ℚ) ≤ q := by linarith
    have hden : q.den ∣ N := by simpa using h2
    exact phiN_psiN hN hq' hden
  have hlevel : levelHom N (AddMonoidAlgebra.mapDomain (psiN N) w) = w := by
    apply AddMonoidAlgebra.ext
    have : (levelHom N (AddMonoidAlgebra.mapDomain (psiN N) w)).coeff
        = Finsupp.mapDomain (fun q => phiN N (psiN N q)) w.coeff := by
      simp only [levelHom, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.coeff_mapDomain]
      rw [← Finsupp.mapDomain_comp]
      rfl
    rw [this, Finsupp.mapDomain_congr rfl hsupp]
    exact Finsupp.mapDomain_id
  rw [hlevel, hw, shift_back]

theorem isBezout_ratGroupAlgebra : IsBezout (AddMonoidAlgebra ℚ ℚ) := by
  classical
  refine isBezout_of_pair_lifts (A := AddMonoidAlgebra ℚ ℕ) ?_
  intro x y
  set S : Finset ℚ := x.coeff.support ∪ y.coeff.support with hSdef
  set T : Finset ℚ := insert 0 S with hTdef
  have hTne : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  set m : ℚ := T.min' hTne with hmdef
  have hm : ∀ q ∈ S, m ≤ q := fun q hq =>
    Finset.min'_le T q (by rw [hTdef]; exact Finset.mem_insert_of_mem hq)
  set N : ℕ := ∏ q ∈ S, (q - m).den with hNdef
  have hN : 0 < N := Nat.pos_of_ne_zero (by
    rw [hNdef, Finset.prod_ne_zero_iff]
    exact fun q _ => Rat.den_nz _)
  have hdvd : ∀ q ∈ S, (q - m).den ∣ N := fun q hq => Finset.dvd_prod_of_mem _ hq
  have hx : ∀ q, x.coeff q ≠ 0 → m ≤ q ∧ (q - m).den ∣ N := by
    intro q hq
    have hqS : q ∈ S := by
      rw [hSdef]; exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hq)
    exact ⟨hm q hqS, hdvd q hqS⟩
  have hy : ∀ q, y.coeff q ≠ 0 → m ≤ q ∧ (q - m).den ∣ N := by
    intro q hq
    have hqS : q ∈ S := by
      rw [hSdef]; exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hq)
    exact ⟨hm q hqS, hdvd q hqS⟩
  exact ⟨levelHom N, AddMonoidAlgebra.single m (1 : ℚ),
    AddMonoidAlgebra.mapDomain (psiN N) (AddMonoidAlgebra.single (-m) (1 : ℚ) * x),
    AddMonoidAlgebra.mapDomain (psiN N) (AddMonoidAlgebra.single (-m) (1 : ℚ) * y),
    exists_lift hN m x hx, exists_lift hN m y hy⟩

end R_117

open R_117 in
/-- **`ℚ[ℚ]` is Bézout.** -/
theorem R_117_isBezout : IsBezout R_117 := isBezout_ratGroupAlgebra

/-- `RING_000117` (`ℚ[ℚ]`) **has** `PROP_000067` (Bézout), left cell. -/
@[dart_ring_property]
theorem P_67_left_R_117 : P_67.left R_117 := R_117_isBezout

/-- `RING_000117` (`ℚ[ℚ]`) **has** `PROP_000067` (Bézout), right cell too (`R_117` is
commutative). -/
@[dart_ring_property]
theorem P_67_right_R_117 : P_67.right R_117 := by
  have hcomm : IsMulCommutative R_117 := inferInstance
  exact RingProperty.right_of_isMulCommutative hcomm P_67_left_R_117

end DartLean
