module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101362` — duo (L) ∧ dual (L) ⟹ essential socle (L)

**Proof.**  Let `K` be a nonzero left ideal and `0 ≠ x ∈ K`.

1. The left annihilator `l(x)` is a proper left ideal (`1 ∉ l(x)`), so it lies in a maximal left
   ideal `M`.
2. `Mx = {m x : m ∈ M}` is a left ideal with `x ∉ Mx`: `x = m x` gives `1 - m ∈ l(x) ⊆ M`.
3. Left duality (`l(r(Mx)) = Mx`) then yields `y ∈ r(Mx)` with `x y ≠ 0`.
4. Left duo: `K` is two-sided, so `s = x y ∈ K`.
5. `M s = (M x) y = 0`, and `R s` is a minimal left ideal: a nonzero `r s` has `r ∉ M`, so
   `1 = m + c r` with `m ∈ M`, whence `s = m s + c r s = c (r s)`.
6. So `0 ≠ s ∈ Soc(_R R) ⊓ K`.

Only step 3 uses duality, and only for the left ideals `Mx`; step 4 is the only use of duo.  The
mirror `T_101362_right` follows at `Rᵐᵒᵖ`.  For the socle conclusion this generalizes `T_101054`
(reversible ∧ dual (L)).  No published source is known. -/

/-- **T_101362** (side codes `2 ∧ 2 ⟹ 2`): a left duo, left dual ring has essential left socle. -/
@[dart_ring_theorem]
theorem T_101362 {R : Type u} [Ring R] : P_84.left R ∧ P_91.left R → P_101.left R := by
  rintro ⟨h84, h91⟩ K hK
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  set f : R →ₗ[R] R := LinearMap.mulRight R x
  have hf : ∀ r, f r = r * x := fun _ => rfl
  obtain ⟨M, hM, hkerM⟩ := Ideal.exists_le_maximal (LinearMap.ker f) (by
    intro h
    have : (1 : R) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    exact hx0 (by simpa [hf] using this))
  set Mx : Ideal R := Submodule.map f M
  -- step 2: `x ∉ Mx`
  have hxMx : x ∉ Mx := by
    rintro hmem
    obtain ⟨m, hm, hmx⟩ := Submodule.mem_map.mp hmem
    have h1 : 1 - m ∈ M := hkerM (by
      change (1 - m) * x = 0
      rw [sub_mul, one_mul]; exact sub_eq_zero.mpr (by simpa [hf] using hmx.symm))
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by simpa using M.add_mem h1 hm))
  -- step 3: duality
  have hdual := h91 Mx
  have hxset : x ∉ {z : R | ∀ y : R, (∀ b ∈ Mx, b * y = 0) → z * y = 0} := by
    rw [hdual]; exact hxMx
  simp only [Set.mem_ofPred_eq, not_forall] at hxset
  obtain ⟨y, hy, hxy⟩ := hxset
  have hMs : ∀ m ∈ M, m * (x * y) = 0 := fun m hm => by
    rw [← mul_assoc]; exact hy _ (Submodule.mem_map.mpr ⟨m, hm, rfl⟩)
  -- step 4: duo
  have hsK : x * y ∈ K := (h84 K).mul_mem_of_left y hxK
  -- step 5: `R s` is minimal
  set s := x * y
  have hatom : IsAtom (Ideal.span {s}) := by
    refine ⟨fun h => hxy ((Ideal.span_singleton_eq_bot).mp h), fun L hL => ?_⟩
    by_contra hL0
    obtain ⟨t, htL, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hL.le htL)
    have hr : r ∉ M := fun hr => ht0 (hMs r hr)
    have hsup : M ⊔ Ideal.span {r} = ⊤ :=
      hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
        hr (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self r)))
    obtain ⟨m, hm, c, hc, hmc⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ _)
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    have hsL : s ∈ L := by
      have : s = d * (r * s) := by
        calc s = (m + d * r) * s := by rw [hmc, one_mul]
          _ = d * (r * s) := by rw [add_mul, hMs m hm, zero_add, mul_assoc]
      rw [this]; exact L.smul_mem d htL
    exact hL.not_ge ((Ideal.span_singleton_le_iff_mem L).mpr hsL)
  have hsoc : Ideal.span {s} ≤ Ring.socle R :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)
  intro hbot
  have : s ∈ Ring.socle R ⊓ K := ⟨hsoc (Ideal.mem_span_singleton_self s), hsK⟩
  rw [hbot, Submodule.mem_bot] at this
  exact hxy this

/-- **T_101362, mirror** (side codes `3 ∧ 3 ⟹ 3`), by `T_101362` at `Rᵐᵒᵖ`. -/
theorem T_101362_right {R : Type u} [Ring R] : P_84.right R ∧ P_91.right R → P_101.right R :=
  T_101362 (R := Rᵐᵒᵖ)

end DartLean
