module

public import DartLean.Slop.Valuation.HahnAlgClosed
public import DartLean.Slop.Valuation.IndependentValuations

@[expose] public section

/-!
# The Hahn-series valuation subring is archimedean, and the resulting pair

`HahnMaximal.isMaximalValuationRing` already says that `Ov Γ k = {f | 0 ≤ v f}` is a **maximal**
valuation subring of `HahnSeries Γ k` (Krull/Kaplansky).  This file adds the second ingredient
needed by `IndependentValuations.lean`:

* `HahnIndep.Ov_isArchimedean` — `Ov Γ k` is archimedean (rank one) whenever the value group `Γ`
  is, since `v (x · zⁿ) = v x + n · v z` and `Archimedean Γ` makes `n · v z` cofinal.
* `HahnIndep.mono_mem`, `HahnIndep.inv_mono_notMem`, `HahnIndep.algebraMap_mem` — the monomial
  `t^γ` (`γ > 0`) lies in `Ov`, `t^{-γ}` does not, and all constants lie in `Ov`.
* `HahnIndep.exists_pair_of_isAlgClosed` — **conditional on `IsAlgClosed (HahnSeries Γ k)`**, the
  Hahn field carries *two* maximal valuation subrings summing to it, i.e. Vámos's Theorem A for
  this field.

The `IsAlgClosed` hypothesis is the one genuinely missing input: in characteristic `0` (with `Γ`
archimedean) it is discharged by `HahnAlgClosed.isAlgClosed_hahnSeries`, but the case needed for
`RING_000146` is characteristic `2`, where algebraic closedness of `k((Γ))` is Kaplansky's
theorem and is not available here.
-/

noncomputable section

universe u v

namespace DartLean

namespace HahnIndep

open HahnSeries HahnAlgClosed

variable {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {k : Type v} [Field k]

/-! ### Orders of powers and inverses -/

theorem order_pow {f : HahnSeries Γ k} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).order = n • f.order := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, HahnMaximal.order_mul' (pow_ne_zero _ hf) hf, ih, succ_nsmul]

theorem order_inv {f : HahnSeries Γ k} (hf : f ≠ 0) : (f⁻¹).order = -f.order := by
  have h : (f * f⁻¹).order = f.order + (f⁻¹).order :=
    HahnMaximal.order_mul' hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-! ### Archimedeanness of the Hahn valuation subring -/

theorem mem_Ov_iff_order {f : HahnSeries Γ k} (hf : f ≠ 0) :
    f ∈ Ov Γ k ↔ (0 : Γ) ≤ f.order :=
  HahnMaximal.mem_iff_order (O := Ov Γ k) (fun _ => HahnAlgClosed.mem_Ov) hf

/-- **The Hahn valuation subring is archimedean** when the value group is: for `z` a nonunit
(`0 < v z`) and any `x`, some `x · zⁿ` has nonnegative valuation. -/
theorem Ov_isArchimedean [Archimedean Γ] : IndepVal.IsArchimedean (Ov Γ k) := by
  intro x z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, by simp⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨1, by simp⟩
  have hzinv : z⁻¹ ∉ Ov Γ k :=
    ((ValuationSubring.mem_nonunits_iff_or _).mp hz).resolve_left hz0
  have hzord : (0 : Γ) < z.order := by
    have h2 : ¬ ((0 : Γ) ≤ (z⁻¹).order) := fun h =>
      hzinv ((mem_Ov_iff_order (inv_ne_zero hz0)).mpr h)
    rw [order_inv hz0] at h2
    exact lt_of_not_ge fun h => h2 (neg_nonneg.mpr h)
  obtain ⟨n, hn⟩ := Archimedean.arch (-x.order) hzord
  refine ⟨n, (mem_Ov_iff_order (mul_ne_zero hx0 (pow_ne_zero _ hz0))).mpr ?_⟩
  rw [HahnMaximal.order_mul' hx0 (pow_ne_zero _ hz0), order_pow hz0]
  have h3 := add_le_add_left hn x.order
  rwa [neg_add_cancel, add_comm] at h3

/-- `Ov Γ k` is a maximal valuation ring (Krull/Kaplansky, from `HahnMaximal`). -/
theorem Ov_isMaximalValuationRing : Torch.IsMaximalValuationRing (Ov Γ k) :=
  HahnMaximal.isMaximalValuationRing (O := Ov Γ k) (fun _ => HahnAlgClosed.mem_Ov)

/-! ### Explicit elements -/

theorem mono_mem {γ : Γ} (hγ : 0 ≤ γ) : (mono γ : HahnSeries Γ k) ∈ Ov Γ k :=
  (mem_Ov_iff_order (mono_ne_zero γ)).mpr (by
    rw [mono, HahnSeries.order_single (one_ne_zero)]; exact hγ)

theorem inv_mono_notMem {γ : Γ} (hγ : 0 < γ) : (mono γ : HahnSeries Γ k)⁻¹ ∉ Ov Γ k := by
  intro h
  have := (mem_Ov_iff_order (inv_ne_zero (mono_ne_zero (k := k) γ))).mp h
  rw [order_inv (mono_ne_zero (k := k) γ), mono, HahnSeries.order_single (one_ne_zero)] at this
  exact absurd (neg_nonneg.mp this) (not_le.mpr hγ)

theorem algebraMap_eq_single (c : k) :
    algebraMap k (HahnSeries Γ k) c = HahnSeries.single (0 : Γ) c := by
  rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
  simp

theorem algebraMap_mem (c : k) : algebraMap k (HahnSeries Γ k) c ∈ Ov Γ k := by
  rw [algebraMap_eq_single]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (mem_Ov_iff_order (by simp [hc])).mpr
      (le_of_eq (HahnSeries.order_single hc).symm)

theorem algebraMap_ne_mono {γ : Γ} (hγ : γ ≠ 0) (c : k) :
    algebraMap k (HahnSeries Γ k) c ≠ (mono γ : HahnSeries Γ k) := by
  intro h
  rw [algebraMap_eq_single] at h
  have hco := congrArg (fun f : HahnSeries Γ k => HahnSeries.coeff f γ) h
  simp only [mono, HahnSeries.coeff_single_of_ne hγ, HahnSeries.coeff_single_same] at hco
  exact zero_ne_one hco

/-! ### The pair, conditional on algebraic closedness -/

/-- **Vámos's Theorem A for a Hahn-series field, conditional on its algebraic closedness.**

If `k` is algebraically closed, `Γ` is archimedean and contains a positive element, and the Hahn
field `K = k((Γ))` is algebraically closed, then `K` has two maximal valuation subrings `V₁, V₂`
with `V₁ + V₂ = K` — DaRT's hypothesis for `RING_000146`.

`V₁ = Ov Γ k` (maximal by Krull/Kaplansky, archimedean by `Ov_isArchimedean`) and `V₂ = σ(V₁)`
for an automorphism `σ` of `K` fixing `k` and carrying `t^γ ∈ V₁` to `t^{-γ} ∉ V₁`. -/
theorem exists_pair_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] [Archimedean Γ]
    [IsAlgClosed (HahnSeries Γ k)] {γ : Γ} (hγ : 0 < γ) :
    ∃ V₁ V₂ : ValuationSubring (HahnSeries Γ k), Torch.IsMaximalValuationRing V₁ ∧
      Torch.IsMaximalValuationRing V₂ ∧ V₁ ≠ ⊤ ∧ V₂ ≠ ⊤ ∧
      ∀ x : HahnSeries Γ k, ∃ a ∈ V₁, ∃ b ∈ V₂, x = a + b :=
  IndepVal.exists_pair_of_isAlgClosed (k := k) (Ov Γ k) Ov_isMaximalValuationRing
    Ov_isArchimedean algebraMap_mem (mono_mem hγ.le) (algebraMap_ne_mono hγ.ne')
    (inv_mono_notMem hγ)

end HahnIndep

end DartLean
