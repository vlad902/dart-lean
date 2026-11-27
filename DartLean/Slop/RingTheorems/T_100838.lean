module

public import DartLean.Slop.Distributive.DistributiveMaxDuo
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingTheorems.T_101077

@[expose] public section

universe u

namespace DartLean

/-! # `T_100838` — right distributive ∧ left Noetherian ⟹ left quasi-duo

*"ring is distributive on the right AND ring is Noetherian on the left ===> ring is quasi-duo on
the left"*; right Noetherian is implied by right distributive ∧ left Noetherian (`T_101077`).

**Source.**  A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer 1998: by Theorem
9.18(2) a Noetherian right distributive ring is a finite product of Artinian right uniserial rings
(local, hence quasi-duo) and invariant domains (duo); equivalently, via 7.27(2) and 9.16 as below.

**Proof.**  Let `L` be a maximal left ideal and `P = {t | t R ⊆ L}` the annihilator of the simple
module `R ⧸ L`, a two-sided ideal inside `L`.

1. `R` is right duo (`r a ∈ a R`): right distributive + right Noetherian (Tuganbaev 7.27(2),
   `DistributiveMaxDuo.P_84_left_of_P_64_left` on `Rᵐᵒᵖ`).
2. `D = R ⧸ P` is a domain: if `a b ∈ P` and `b s ∉ L`, then `R = L + R b s`, so every `s'` is
   `l + c b s`, and `a s' = a l + a b c' s ∈ L` (right duo: `c b = b c'`); so `a ∈ P`.
3. `D` is right distributive, Noetherian on both sides, and left Ore (Goldie: a left Noetherian
   domain).  By Tuganbaev 9.16 (`DistributiveNoetherianDuo.exists_mul_eq_of_domain` on `Dᵐᵒᵖ`),
   `D` is left duo: `a r ∈ D a`.
4. For `x ∈ L` and `r ∈ R`: `x r - y x ∈ P ⊆ L` for some `y`, and `y x ∈ L`, so `x r ∈ L`.
-/

namespace DistributiveNoetherianQuasiDuo

open MulOpposite DistributiveNoetherianDuo

variable {R : Type u} [Ring R]

/-- Right distributive + right Noetherian ⟹ right duo, elementwise: `r a ∈ a R`. -/
theorem exists_mul_eq_mul_right (hd : P_104.right R) (hN : P_64.right R) (a r : R) :
    ∃ s : R, r * a = a * s := by
  have h84 : P_84.left Rᵐᵒᵖ := DistributiveMaxDuo.P_84_left_of_P_64_left (R := Rᵐᵒᵖ) hd hN
  have := h84 (Ideal.span {op a})
  have hmem : op a * op r ∈ Ideal.span {op a} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨unop s, by simpa using (congrArg unop hs).symm⟩

/-- **Core of T_100838**: right distributive and Noetherian on both sides ⟹ left quasi-duo. -/
theorem P_96_left (hd : P_104.right R) (hNr : P_64.right R) (hNl : P_64.left R) :
    P_96.left R := by
  intro L hL x hx r
  have hduo := exists_mul_eq_mul_right hd hNr
  -- the annihilator of `R ⧸ L`
  let P : Ideal R :=
    { carrier := {t | ∀ s, t * s ∈ L}
      add_mem' := fun ha hb s => by rw [add_mul]; exact L.add_mem (ha s) (hb s)
      zero_mem' := fun s => by rw [zero_mul]; exact L.zero_mem
      smul_mem' := fun c t ht s => by
        rw [smul_eq_mul, mul_assoc]; exact L.mul_mem_left c (ht s) }
  have hmemP : ∀ t, t ∈ P ↔ ∀ s, t * s ∈ L := fun _ => Iff.rfl
  have : P.IsTwoSided := ⟨fun {t} b ht s => by rw [mul_assoc]; exact ht (b * s)⟩
  have hPL : P ≤ L := fun t ht => by simpa using ht 1
  set D := R ⧸ P
  set mk : R →+* D := Ideal.Quotient.mk P
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  -- `D` is a domain
  have : Nontrivial D := by
    refine ⟨⟨0, 1, fun h => hL.ne_top ?_⟩⟩
    have : (1 : R) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; exact h.symm
    exact (Ideal.eq_top_iff_one L).mpr (hPL this)
  have : NoZeroDivisors D := by
    refine ⟨fun {A B} hAB => ?_⟩
    obtain ⟨a, rfl⟩ := hmk A
    obtain ⟨b, rfl⟩ := hmk B
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hAB
    change Ideal.Quotient.mk P a = 0 ∨ Ideal.Quotient.mk P b = 0
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    obtain ⟨s, hs⟩ := not_forall.mp hb
    apply ha
    intro s'
    -- `L + R (b s) = R`
    have hsup : L ⊔ Ideal.span {b * s} = ⊤ :=
      hL.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
        hs (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hs' : s' ∈ L ⊔ Ideal.span {b * s} := hsup ▸ Submodule.mem_top
    obtain ⟨l, hl, z, hz, rfl⟩ := Submodule.mem_sup.mp hs'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨c', hc'⟩ := hduo b c
    rw [mul_add]
    refine L.add_mem (L.mul_mem_left a hl) ?_
    have : a * (c * (b * s)) = a * b * (c' * s) := by
      rw [← mul_assoc c, hc']; simp only [mul_assoc]
    rw [this]
    exact hAB _
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  -- the hypotheses of Tuganbaev 9.16 for `Dᵐᵒᵖ`
  have hdD : P_104.left Dᵐᵒᵖ := PIRDistributive.P_104_right_of_surjective mk hmk hd
  have hNlD : IsNoetherianRing D := by
    have : IsNoetherianRing R := hNl
    exact isNoetherianRing_of_surjective R D mk hmk
  have hNrD : IsNoetherianRing Dᵐᵒᵖ := by
    have : IsNoetherianRing Rᵐᵒᵖ := hNr
    exact isNoetherianRing_of_surjective Rᵐᵒᵖ Dᵐᵒᵖ (RingHom.op mk)
      fun y => ⟨op (hmk (unop y)).choose, by
        apply MulOpposite.unop_injective
        simpa using (hmk (unop y)).choose_spec⟩
  have hro : RightOre Dᵐᵒᵖ := by
    intro X Y hX hY
    obtain ⟨u, v, huv⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing (B := D)
      (fun a ha => by simpa using (mul_self_eq_zero.mp (by simpa using ha 1)))
      (unop X) ⟨unop Y, mem_nonZeroDivisors_of_ne_zero (by simpa using hY)⟩
    refine ⟨op (u : D), op v, ?_, ?_⟩
    · apply MulOpposite.unop_injective
      simpa using huv
    · intro h0
      have h1 : (u : D) * unop X = 0 := by simpa using congrArg unop h0
      exact mul_ne_zero (nonZeroDivisors.coe_ne_zero u) (by simpa using hX) h1
  -- `D` is left duo: `x̄ r̄ = ȳ x̄`
  obtain ⟨Y, hY⟩ := exists_mul_eq_of_domain (D := Dᵐᵒᵖ) hNrD hdD hro (op (mk x)) (op (mk r))
  obtain ⟨y, hy⟩ := hmk (unop Y)
  have hxr : mk (x * r - y * x) = 0 := by
    have := congrArg unop hY
    simp only [unop_mul, unop_op] at this
    rw [map_sub, map_mul, map_mul, hy, this, sub_self]
  have hmemL : x * r - y * x ∈ L := hPL (Ideal.Quotient.eq_zero_iff_mem.mp hxr)
  have := L.add_mem hmemL (L.mul_mem_left y hx)
  simpa using this

end DistributiveNoetherianQuasiDuo

variable {R : Type u} [Ring R]

/-- **T_100838** (matching `T_100838/LOG.yaml`, side codes `3:104 ∧ 2:64 ⟹ 2:96`):
*a right distributive left Noetherian ring is left quasi-duo.* -/
@[dart_ring_theorem]
theorem T_100838 : P_104.right R ∧ P_64.left R → P_96.left R :=
  fun ⟨hd, hNl⟩ => DistributiveNoetherianQuasiDuo.P_96_left hd (T_101077 ⟨hd, hNl⟩).2 hNl

/-- **T_100838, mirror** (side codes `2:104 ∧ 3:64 ⟹ 3:96`). -/
theorem T_100838_right : P_104.left R ∧ P_64.right R → P_96.right R :=
  fun ⟨hd, hNr⟩ => DistributiveNoetherianQuasiDuo.P_96_left (R := Rᵐᵒᵖ)
    ((RingProperty.left_iff_right_op R).mp hd)
    ((RingProperty.left_iff_right_op R).mp (T_101077_mirror ⟨hd, hNr⟩).2) hNr

end DartLean
