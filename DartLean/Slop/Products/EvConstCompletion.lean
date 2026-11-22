module

public import DartLean.Slop.Products.EvConstTail
public import DartLean.Slop.Products.EvConstExchange
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Socle.Socle

@[expose] public section

universe u

namespace DartLean

/-! # Nicholson's `R(D, S)` as an `MP_13` witness

The tail map `EvConst.tail : R(D, S) ↠ S` has as kernel the eventually-zero sequences, an ideal with
local units (`EvConst.tail_ker_localUnits`: `x = x · 1_{[0, N)}`), hence idempotent.  So the
`ker`-adic completion of `R(D, S)` is `S` itself (`not_MP_13_of_surjective_ker_mul_self`,
`not_MP_13_of_surjective_ker_localUnits`), and any property that `R(D, S)` has but `S` lacks fails
`MP_13`.

Over a field `D`, `R(D, S)` has an essential (in particular nonzero) socle — the `D eᵢ` (`EvConst.coord`) are minimal
ideals (`EvConst.isAtom_span_coord`) and every nonzero ideal contains one
(`EvConst.isEssential_socle`) — whereas `S = ℤ` (or `ℤ_(2)`) has zero socle. -/

section Kernel

variable {D : Type*} [CommRing D] (S : Subring D)

/-- The kernel of the tail map `R(D, S) ↠ S` (the eventually-zero sequences) has local units: an
`x` vanishing from `N` on equals `x · 1_{[0, N)}`, and `1_{[0, N)}` is in the kernel.  So the kernel
is an idempotent ideal. -/
theorem EvConst.tail_ker_localUnits :
    ∀ x ∈ RingHom.ker (EvConst.tail S), ∃ e ∈ RingHom.ker (EvConst.tail S), x * e = x := by
  intro x hx
  obtain ⟨b, -, N, hN⟩ := mem_EvConst.mp x.property
  have hb : b = 0 := by
    have := EvConst.tailFun_eq S hN
    rw [RingHom.mem_ker] at hx
    rw [← this]; exact congrArg Subtype.val hx
  subst hb
  let e : EvConst S := ⟨fun i => if i < N then 1 else 0, mem_EvConst.mpr
    ⟨0, S.zero_mem, N, fun i hi => by simp only [show ¬ i < N by omega, ite_false]⟩⟩
  refine ⟨e, ?_, Subtype.ext (funext fun i => ?_)⟩
  · rw [RingHom.mem_ker]
    exact Subtype.ext ((EvConst.tailFun_eq S (N := N) fun i hi => by
      simp only [e, show ¬ i < N by omega, ite_false]).trans (ZeroMemClass.coe_zero _).symm)
  · change (x : ℕ → D) i * (if i < N then 1 else 0) = (x : ℕ → D) i
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero, hN i (by omega)]

end Kernel

section Socle

variable {D : Type*} [Field D] (S : Subring D)

theorem EvConst.mul_coord_one (x : EvConst S) (i : ℕ) :
    x * EvConst.coord S i 1 = EvConst.coord S i ((x : ℕ → D) i) := by
  apply Subtype.ext; funext j
  change (x : ℕ → D) j * (if j = i then 1 else 0) = if j = i then (x : ℕ → D) i else 0
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem EvConst.coord_ne_zero (i : ℕ) {d : D} (hd : d ≠ 0) : EvConst.coord S i d ≠ 0 :=
  fun h => hd (by simpa using congrFun (congrArg Subtype.val h) i)

/-- `(eᵢ)` is a minimal ideal of `R(D, S)`. -/
theorem EvConst.isAtom_span_coord (i : ℕ) :
    IsAtom (Ideal.span {EvConst.coord S i 1}) := by
  refine ⟨fun h => EvConst.coord_ne_zero S i one_ne_zero
    ((Ideal.span_singleton_eq_bot).mp h), fun J hJ => ?_⟩
  by_contra hne
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hyJ)
  rw [EvConst.mul_coord_one] at hyJ hy0
  have hri : (r : ℕ → D) i ≠ 0 := fun h => hy0 (by rw [h]; exact Subtype.ext (by simp; rfl))
  have : EvConst.coord S i 1 ∈ J := by
    have := J.mul_mem_left (EvConst.coord S i ((r : ℕ → D) i)⁻¹) hyJ
    rwa [show EvConst.coord S i ((r : ℕ → D) i)⁻¹ * EvConst.coord S i ((r : ℕ → D) i) =
      EvConst.coord S i 1 from Subtype.ext (by
        funext j; by_cases hj : j = i
        · subst hj; simp [hri]
        · simp [hj])] at this
  exact hJ.not_ge ((Ideal.span_singleton_le_iff_mem _).mpr this)

theorem EvConst.coord_mem_socle (i : ℕ) : EvConst.coord S i 1 ∈ Ring.socle (EvConst S) := by
  rw [socle_eq_sSup_atoms]
  exact (le_sSup (show Ideal.span {EvConst.coord S i 1} ∈ {I : Ideal (EvConst S) | IsAtom I} from
    EvConst.isAtom_span_coord S i)) (Ideal.mem_span_singleton_self _)

theorem EvConst.socle_ne_bot : Ring.socle (EvConst S) ≠ ⊥ := fun h =>
  EvConst.coord_ne_zero S 0 one_ne_zero (by
    simpa [h] using EvConst.coord_mem_socle S 0)

/-- **`R(D, S)` has essential socle.** -/
theorem EvConst.isEssential_socle : IsEssential (Ring.socle (EvConst S)) := by
  intro K hK hinf
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨i, hi⟩ : ∃ i, (x : ℕ → D) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Subtype.ext (funext h))
  have hmem : x * EvConst.coord S i 1 ∈ Ring.socle (EvConst S) ⊓ K :=
    ⟨Ideal.mul_mem_left _ x (EvConst.coord_mem_socle S i), Ideal.mul_mem_right _ K hxK⟩
  rw [hinf, Ideal.mem_bot, EvConst.mul_coord_one] at hmem
  exact EvConst.coord_ne_zero S i hi hmem

end Socle

end DartLean
