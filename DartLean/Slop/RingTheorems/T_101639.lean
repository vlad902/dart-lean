module

public import DartLean.Slop.RingTheorems.T_101292
public import DartLean.Slop.RingTheorems.T_146
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.Matrix.MatrixFinTwo

@[expose] public section

/-! # Abelian left Bézout left nonsingular rings are left Ore

An element with zero left annihilator generates an essential left ideal by direct
finiteness and the Bézout property. Left nonsingularity then also kills its right
annihilator. After factoring out a common right divisor of the two Ore inputs,
the relation module embeds in the first coordinate and has a cyclic generator.
Its first entry is regular because the idempotent generating its left annihilator
is central. No published source for this implication was found.
-/

namespace DartLean
namespace BezoutNonsingularOre

variable {R : Type*} [Ring R]

/-- A generator of a two-generated left ideal, with the corresponding divisibility equations. -/
theorem left_bezout_pair [IsBezout R] (a b : R) :
    ∃ d x y α β : R, a = x * d ∧ b = y * d ∧ d = α * a + β * b := by
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({a, b} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have ha : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have hd' : d ∈ Ideal.span ({a, b} : Set R) := hd ▸ Ideal.mem_span_singleton_self d
  rw [hd, Ideal.mem_span_singleton'] at ha hb
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨α, β, h⟩ := Ideal.mem_span_pair.mp hd'
  exact ⟨d, x, y, α, β, hx.symm, hy.symm, h.symm⟩

private theorem right_regular_of_left_regular [IsBezout R] [IsDedekindFiniteMonoid R]
    (hns : IsLeftNonsingular R) {y : R} (hy : ∀ t : R, t * y = 0 → t = 0)
    (w : R) (hw : y * w = 0) : w = 0 := by
  apply hns w
  refine (BezoutMcCoyCorners.isEssential_span_of_left_regular hy).mono (Ideal.span_le.mpr ?_)
  exact Set.singleton_subset_iff.mpr (mem_leftAnnihilator_singleton.mpr hw)

/-- The projections of the standard rows onto the kernel of `(u,v) ↦ u*x + v*y`
are multiples of a single relation. First-coordinate projection is injective on
the kernel because right multiplication by `y` is injective. -/
theorem exists_relation_generator [IsBezout R] {x y α β : R}
    (hy : ∀ t : R, t * y = 0 → t = 0) (hxy : α * x + β * y = 1) :
    ∃ c q : R, c * x + q * y = 0 ∧
      ∀ u v : R, ∃ t : R,
        t * c + (u * x + v * y) * α = u ∧ t * q + (u * x + v * y) * β = v := by
  let c₁ := 1 - x * α
  let q₁ := -(x * β)
  let c₂ := -(y * α)
  let q₂ := 1 - y * β
  have h₁ : c₁ * x + q₁ * y = 0 := by
    calc c₁ * x + q₁ * y = x - x * (α * x + β * y) := by
           dsimp [c₁, q₁]
           noncomm_ring
      _ = 0 := by simp [hxy]
  have h₂ : c₂ * x + q₂ * y = 0 := by
    calc c₂ * x + q₂ * y = y - y * (α * x + β * y) := by
           dsimp [c₂, q₂]
           noncomm_ring
      _ = 0 := by simp [hxy]
  obtain ⟨c, m, n, k, l, hc₁, hc₂, hc⟩ := left_bezout_pair c₁ c₂
  let q := k * q₁ + l * q₂
  have hq : c * x + q * y = 0 := by
    rw [hc, show q = k * q₁ + l * q₂ from rfl, add_mul, add_mul]
    calc
      k * c₁ * x + l * c₂ * x + (k * q₁ * y + l * q₂ * y) =
          k * (c₁ * x + q₁ * y) + l * (c₂ * x + q₂ * y) := by noncomm_ring
      _ = 0 := by simp [h₁, h₂]
  refine ⟨c, q, hq, fun u v => ⟨u * m + v * n, ?_, ?_⟩⟩
  · rw [add_mul, mul_assoc u, mul_assoc v, ← hc₁, ← hc₂]
    dsimp [c₁, c₂]
    noncomm_ring
  · have hkernel (a b : R) (h : a * c = b) (d : R) (hd : b * x + d * y = 0) :
        a * q = d := by
      apply sub_eq_zero.mp
      apply hy
      rw [sub_mul]
      have h' : b * x + (a * q) * y = 0 := by
        rw [← h, mul_assoc, mul_assoc, ← mul_add, hq, mul_zero]
      exact sub_eq_zero.mpr (add_left_cancel (h'.trans hd.symm))
    rw [add_mul, mul_assoc u, mul_assoc v, hkernel m c₁ hc₁.symm q₁ h₁,
      hkernel n c₂ hc₂.symm q₂ h₂]
    dsimp [q₁, q₂]
    noncomm_ring

/-- Left nonsingular left Bézout rings are left Ore if they have central idempotents
or if their two-by-two matrix ring is directly finite. -/
theorem leftOre [IsBezout R] [IsDedekindFiniteMonoid R] (hns : IsLeftNonsingular R)
    (h : P_40 R ∨ IsDedekindFiniteMonoid (Matrix (Fin 2) (Fin 2) R)) : P_94.left R := by
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  obtain ⟨d, x, y, α, β, ha, hs, hd⟩ := left_bezout_pair a (s : R)
  have hy (t : R) (ht : t * y = 0) : t = 0 :=
    (mem_nonZeroDivisors_iff.mp s.property).2 _ (by rw [hs, ← mul_assoc, ht, zero_mul])
  -- Any nonzero left annihilator of d would meet the essential ideal R y.
  have hdreg (t : R) (ht : t * d = 0) : t = 0 := by
    by_contra ht₀
    have hne : (Ideal.span {y} ⊓ Ideal.span {t} : Ideal R) ≠ ⊥ :=
      BezoutMcCoyCorners.isEssential_span_of_left_regular hy _ (by simpa using ht₀)
    obtain ⟨z, ⟨hzy, hzt⟩, hz⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hzy
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hzt
    have hus : u * (s : R) = 0 := by
      calc u * (s : R) = (u * y) * d := by rw [hs, mul_assoc]
        _ = 0 := by rw [← hv, mul_assoc, ht, mul_zero]
    exact hz (by rw [(mem_nonZeroDivisors_iff.mp s.property).2 u hus, zero_mul])
  have hxy : α * x + β * y = 1 := by
    apply sub_eq_zero.mp
    apply hdreg
    rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, ← ha, ← hs, ← hd, sub_self]
  obtain ⟨c, q, hq, hgen⟩ := exists_relation_generator hy hxy
  obtain ⟨p, hp, hpq⟩ := hgen 1 0
  obtain ⟨r, hr, hrq⟩ := hgen 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at hp hpq hr hrq
  have hcreg (w : R) (hw : c * w = 0) : w = 0 := by
    have h₀ : α * w = 0 := by
      apply right_regular_of_left_regular hns hy
      have hz := congrArg (· * w) hr
      simpa only [add_mul, mul_assoc, hw, mul_zero, zero_add, zero_mul] using hz
    calc
      w = (p * c + x * α) * w := by rw [hp, one_mul]
      _ = 0 := by rw [add_mul, mul_assoc, mul_assoc, hw, h₀, mul_zero, mul_zero, add_zero]
  -- The coefficient g acts as the identity on the generator (c, q).
  let g := c * p + q * r
  have hgc : g * c = c := by
    calc g * c = c * (p * c + x * α) + q * (r * c + y * α) - (c * x + q * y) * α := by
                  dsimp [g]
                  noncomm_ring
      _ = c := by simp [hp, hr, hq]
  have hgq : g * q = q := by
    calc g * q = c * (p * q + x * β) + q * (r * q + y * β) - (c * x + q * y) * β := by
                  dsimp [g]
                  noncomm_ring
      _ = q := by simp [hpq, hrq, hq]
  have hg : g = 1 := by
    rcases h with hab | hdf
    · let e := 1 - g
      have hec : e * c = 0 := by dsimp [e]; rw [sub_mul, one_mul, hgc, sub_self]
      have heq : e * q = 0 := by dsimp [e]; rw [sub_mul, one_mul, hgq, sub_self]
      have heg : e * g = 0 := by
        dsimp [g]
        rw [mul_add, ← mul_assoc, ← mul_assoc, hec, heq, zero_mul, zero_mul, add_zero]
      have he : IsIdempotentElem e := by
        change e * (1 - g) = e
        rw [mul_sub, mul_one, heg, sub_zero]
      exact (sub_eq_zero.mp (hcreg e ((hab e he c).symm.trans hec))).symm
    · let M : Matrix (Fin 2) (Fin 2) R := !![p, x; r, y]
      let N : Matrix (Fin 2) (Fin 2) R := !![c, q; α, β]
      have hMN : M * N = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_apply_fin_two, M, N, hp, hpq, hr, hrq]
      have hNM : N * M = 1 := hdf.mul_eq_one_symm hMN
      simpa [mul_apply_fin_two, M, N, g] using congrFun (congrFun hNM 0) 0
  have hc' (w : R) (hw : w * c = 0) : w = 0 := by
    have hwq : w * q = 0 := by
      apply hy
      simpa [mul_add, ← mul_assoc, hw] using congrArg (w * ·) hq
    calc
      w = w * g := by rw [hg, mul_one]
      _ = 0 := by
        dsimp [g]
        rw [mul_add, ← mul_assoc, ← mul_assoc, hw, hwq, zero_mul, zero_mul, add_zero]
  refine ⟨⟨c, mem_nonZeroDivisors_iff.mpr ⟨hcreg, hc'⟩⟩, -q, ?_⟩
  have hcx : c * x = -(q * y) := eq_neg_of_add_eq_zero_left hq
  change c * a = -q * (s : R)
  calc c * a = (c * x) * d := by rw [ha, mul_assoc]
    _ = -(q * y) * d := by rw [hcx]
    _ = -q * (s : R) := by rw [hs, neg_mul, neg_mul, mul_assoc]

end BezoutNonsingularOre

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101639 : P_67.left R ∧ P_40 R ∧ P_73.left R → P_94.left R := by
  rintro ⟨hb, ha, hns⟩
  let : IsBezout R := hb
  let : IsDedekindFiniteMonoid R := T_146 ha
  exact BezoutNonsingularOre.leftOre hns (.inl ha)

/-- The right-handed form of the implication. -/
theorem T_101639_mirror : P_67.right R ∧ P_40 R ∧ P_73.right R → P_94.right R :=
  fun ⟨hb, ha, hns⟩ => T_101639 (R := Rᵐᵒᵖ) ⟨hb, P_40.symmetric ha, hns⟩

end DartLean
