module

public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.Localization.SmallCriterion
public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import Mathlib.Tactic.ENatToNat

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Blocks of semiperfect left Bezout rings, and left principal ideal rings

Shared engine of `T_100778`, `T_100779`, `T_100781` and `T_100782`.

* **Block condition** (`blockCond_of_isBezout`): in a semilocal left Bezout ring, `f R e ⊆ J`
  forces `f R e = 0` for idempotents `e, f`.  This is `PIRSerial.mul_eq_zero_of_forall_mul_mem_jacobson`
  with "left Artinian left PIR" weakened to "`R ⧸ J` Artinian, left Bezout": the proof only uses
  that the f.g. left ideal `R x + R(1 - e)` is principal and a cancellation count in `R ⧸ J`.
  Consequently two local idempotents are orthogonal blocks or isomorphic (`PIRSerial.dichotomy`).
* **Every column meets the right socle** (`exists_mul_jacobson_eq_zero`): with the block condition,
  a complete set of local idempotents and `J` nilpotent, every local `e` has `0 ≠ y ∈ R e` with
  `y J = 0`.
* **Direct irreducibility** (`P_30_of_bezout`): a semiperfect, left Bezout, directly irreducible
  (nontrivial) ring has `R ⧸ J` simple Artinian: the local idempotents of one type sum to a
  central idempotent.
* **Co-Hopfian** (`isArtinianRing_of_P_83`): a left PIR in which every element with zero left
  annihilator is a unit is left Artinian.
* **Right continuous** (`P_18_of_P_92_right`): a left PIR that is right continuous is Frobenius.
-/

namespace PIRBlocks

variable {R : Type u} [Ring R]

open PIRSerial ContKasch

/-! ### The block condition for semilocal left Bezout rings -/

section Blocks

variable [IsArtinianRing (R ⧸ Ring.jacobson R)] [IsBezout R]

/-- **Blocks of a semilocal left Bezout ring**: for idempotents `e, f`, if `f R e ⊆ J` then
`f R e = 0`.  (The proof of `PIRSerial.mul_eq_zero_of_forall_mul_mem_jacobson`, which only needs
`R x + R (1 - e)` principal and `R ⧸ J` of finite length.) -/
theorem mul_eq_zero_of_forall_mul_mem_jacobson {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hfJ : ∀ r, f * r * e ∈ Ring.jacobson R) (r : R) : f * r * e = 0 := by
  set x := f * r * e with hxdef
  have hxe : x * e = x := by rw [hxdef, mul_assoc, he.eq]
  obtain ⟨t, ht⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {x} ⊔ Ideal.span {1 - e})
    ((Submodule.fg_span_singleton x).sup (Submodule.fg_span_singleton _))).principal
  have hT : ∀ y, y ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} ↔ ∃ a, a * t = y := fun y => by
    rw [ht]; exact Ideal.mem_span_singleton'
  have htmem : t ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} := (hT t).mpr ⟨1, one_mul t⟩
  obtain ⟨m, hm, c', hc', hmc⟩ := Submodule.mem_sup.mp htmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc'
  set p := t * e with hpdef
  have hp : p = a * x := by
    rw [hpdef, ← hmc, add_mul, mul_assoc, hxe, mul_assoc, sub_mul, one_mul, he.eq, sub_self,
      mul_zero, add_zero]
  obtain ⟨c₁, hc₁⟩ := (hT x).mp (Submodule.mem_sup_left (Ideal.subset_span rfl))
  have hxp : x = c₁ * p := by rw [hpdef, ← mul_assoc, hc₁, hxe]
  set q := t * (1 - e) with hqdef
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  obtain ⟨s, hs⟩ := (hT (1 - e)).mp (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have hsq : s * q = 1 - e := by rw [hqdef, ← mul_assoc, hs, he'.eq]
  have hqe : q * (1 - e) = q := by rw [hqdef, mul_assoc, he'.eq]
  have hpmem : p ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} :=
    Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨a, hp.symm⟩)
  obtain ⟨r', hr'⟩ := (hT p).mp hpmem
  have hpe : p * e = p := by rw [hpdef, mul_assoc, he.eq]
  have hr'p : r' * p = p := by rw [hpdef, ← mul_assoc, hr', hpe]
  have hr'q : r' * q = 0 := by
    rw [hqdef, ← mul_assoc, hr', mul_sub, mul_one, hpe, sub_self]
  have hr'h : r' * (1 - q * s) = r' := by
    rw [mul_sub, mul_one, ← mul_assoc, hr'q, zero_mul, sub_zero]
  set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  let I : Ideal (R ⧸ Ring.jacobson R) :=
    { carrier := {y | ∀ b, y * b * π e = 0}
      add_mem' := fun {y z} hy hz b => by rw [add_mul, add_mul, hy b, hz b, add_zero]
      zero_mem' := fun b => by rw [zero_mul, zero_mul]
      smul_mem' := fun c y hy b => by
        rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_assoc y, hy b, mul_zero] }
  have hIe : ∀ y ∈ I, y * π e = 0 := fun y hy => by simpa using hy 1
  have hI : ∀ y ∈ I, ∀ b, y * b ∈ I := fun y hy b b' => by
    rw [mul_assoc y b b']; exact hy (b * b')
  have hcancel := mul_one_sub_eq_zero I hI hIe (q := π q) (s := π s)
    (by rw [← map_mul, hsq, map_sub, map_one]) (by rw [← map_one π, ← map_sub, ← map_mul, hqe])
  have hfc : f * (c₁ * r') * (1 - q * s) ∈ Ring.jacobson R := by
    have hmemI : π f * π (c₁ * r') ∈ I := fun b => by
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_assoc f]
      exact hfJ _
    have hz : π (f * (c₁ * r') * (1 - q * s)) = 0 := by
      have h := hcancel _ hmemI
      simp only [map_mul, map_sub, map_one] at h ⊢
      exact h
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hfx : f * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hf.eq]
  have hpj : p = (a * (f * (c₁ * r') * (1 - q * s))) * p := by
    calc p = a * x := hp
    _ = a * (f * x) := by rw [hfx]
    _ = a * (f * (c₁ * p)) := by rw [← hxp]
    _ = a * (f * (c₁ * (r' * (1 - q * s) * p))) := by rw [hr'h, hr'p]
    _ = _ := by simp only [mul_assoc]
  have hp0 : p = 0 := eq_zero_of_one_mem_topKer
    ⟨_, (Ring.jacobson R).mul_mem_left a hfc, by rw [one_mul]; exact hpj⟩
  rw [hxp, hp0, mul_zero]

/-- **The block condition** holds in every semilocal left Bezout ring. -/
theorem blockCond_of_isBezout : BlockCond R :=
  fun _ _ he hf h r => mul_eq_zero_of_forall_mul_mem_jacobson hf he h r

end Blocks

/-! ### Every local column meets the right socle -/

/-- With the block condition, a complete family of local idempotents and `J` nilpotent, every
local idempotent `e` has a nonzero `y ∈ R e` with `y J = 0`.

Choose `m` maximal with `e J^m ≠ 0` and `0 ≠ w = e x`, `x ∈ J^m`: then `w J = 0`.  Some `w cᵢ ≠ 0`;
as `w cᵢ ∈ e R cᵢ`, the block condition makes `e ≅ cᵢ` (`a u = e`, `u a = cᵢ`), and
`y = w cᵢ u ∈ R e` works (`y a = w cᵢ ≠ 0`). -/
theorem exists_mul_jacobson_eq_zero (hB : BlockCond R) {n : ℕ} {c : Fin n → R}
    (hc1 : ∑ i, c i = 1) (hcl : ∀ i, IsLocalIdempotent (c i))
    (hJ : IsNilpotent (Ring.jacobson R)) {e : R} (he : IsLocalIdempotent e) :
    ∃ y : R, y ≠ 0 ∧ y * e = y ∧ ∀ j ∈ Ring.jacobson R, y * j = 0 := by
  classical
  obtain ⟨k, hk⟩ := hJ
  have hex : ∃ m, ∀ x ∈ Ring.jacobson R ^ (m + 1), e * x = 0 := ⟨k, fun x hx => by
    rw [Submodule.pow_succ, hk, Submodule.zero_eq_bot, Submodule.bot_mul] at hx
    rw [(Submodule.mem_bot R).mp hx, mul_zero]⟩
  have hm := Nat.find_spec hex
  obtain ⟨x, hxm, hx0⟩ : ∃ x ∈ Ring.jacobson R ^ Nat.find hex, e * x ≠ 0 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · refine ⟨1, ?_, by rw [mul_one]; exact he.ne_zero⟩
      rw [h0, Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      obtain ⟨x, hx, hx0⟩ := this
      rw [Nat.sub_add_cancel hpos] at hx
      exact ⟨x, hx, hx0⟩
  have hwJ : ∀ j ∈ Ring.jacobson R, e * x * j = 0 := fun j hj => by
    rw [mul_assoc]; exact hm _ (by rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul hxm hj)
  obtain ⟨i, hi⟩ : ∃ i, e * x * c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx0
    rw [← mul_one (e * x), ← hc1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => hcon i
  rcases dichotomy hB he (hcl i) with h0 | ⟨a, u, -, -, -, hue, -, hua⟩
  · exact absurd (h0 x) hi
  refine ⟨e * x * c i * u, ?_, by rw [mul_assoc, hue], fun j hj => ?_⟩
  · intro h0
    apply hi
    calc e * x * c i = e * x * c i * c i := by
          rw [mul_assoc (e * x) (c i) (c i), (hcl i).isIdempotentElem.eq]
      _ = e * x * c i * u * a := by rw [mul_assoc (e * x * c i) u a, hua]
      _ = 0 := by rw [h0, zero_mul]
  · rw [mul_assoc, mul_assoc]
    exact hwJ _ ((Ring.jacobson R).mul_mem_left _ ((Ring.jacobson R).mul_mem_left _ hj))

/-! ### Left Artinian from a nil radical -/

/-- A left Noetherian ring with `R ⧸ J` Artinian and `J` nil is left Artinian (Levitzki +
Hopkins–Levitzki). -/
theorem isArtinianRing_of_nil [IsNoetherianRing R] (h24 : IsArtinianRing (R ⧸ Ring.jacobson R))
    (h22 : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsArtinianRing R := by
  have : IsSemiprimaryRing R :=
    ⟨isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24,
      Levitzki.isNilpotent_jacobson h22⟩
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

/-! ### Right Kasch -/

/-- **A left Artinian left Bezout ring is right Kasch**: every maximal right ideal `T` misses a
local idempotent `e` with `e T ⊆ J`, and a nonzero `y ∈ R e` with `y J = 0` kills `T`. -/
theorem P_81_right [IsArtinianRing R] [IsBezout R] : P_81.right R := by
  have hB : BlockCond R := blockCond_of_isBezout
  have hJ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨n, c, hc, hcl⟩ := FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
    IsSemiprimaryRing.isSemisimpleRing fun x hx => ⟨k, by
      have := Ideal.pow_mem_pow hx k
      rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  refine p81_left_of_forall_isMaximal_ann (R := Rᵐᵒᵖ) fun T hT => ?_
  obtain ⟨ε, hε, h1ε, hJε⟩ := exists_local_of_isMaximal (isSemiperfectRing_op hR) hT
  have he : IsLocalIdempotent ε.unop := NY422.isLocalIdempotent_unop hε
  obtain ⟨y, hy0, hye, hyJ⟩ := exists_mul_jacobson_eq_zero hB hc.complete hcl ⟨k, hk⟩ he
  refine ⟨op y, fun h0 => hy0 (op_injective (h0.trans op_zero.symm)), fun t ht => ?_⟩
  have htε : t * ε ∈ T := by
    rw [show t * ε = t - t * (1 - ε) by noncomm_ring]
    exact T.sub_mem ht (T.mul_mem_left t h1ε)
  have hJt : ε.unop * t.unop ∈ Ring.jacobson R := by
    have := hJε t htε
    rw [← op_unop t, ← op_unop ε, ← op_mul, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff] at this
    exact this
  apply unop_injective
  rw [unop_mul, unop_op, unop_zero, ← hye, mul_assoc]
  exact hyJ _ hJt

/-! ### Directly irreducible semiperfect left Bezout rings -/

/-- **A semiperfect, left Bezout, directly irreducible nontrivial ring has `R ⧸ J` simple
Artinian.**  Fix a complete family `ε` of orthogonal local idempotents and one `ε i₀`.  The block
condition kills `ε j R ε k` and `ε k R ε j` whenever `ε j` has the type of `ε i₀` and `ε k` does
not, so the sum `E` of the `ε j` of that type is a central idempotent, `E ≠ 0`, hence `E = 1` and
every `ε k` has the type of `ε i₀`.  Then the isotypic component of that type contains `1`, so
`R ⧸ J` is isotypic, and an isotypic semisimple ring is simple (Wedderburn–Artin). -/
theorem P_30_of_bezout [Nontrivial R] [IsBezout R] (h25 : P_25 R) (h38 : P_38 R) : P_30 R := by
  classical
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr hart
  have hB : BlockCond R := blockCond_of_isBezout
  obtain ⟨n, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := hc.complete
      simp at this
    · exact h0
  set i₀ : Fin n := ⟨0, hn⟩
  set T := typ (ε i₀) with hT
  set C := Finset.univ.filter fun j => typ (ε j) = T with hC
  have hcross : ∀ j k, typ (ε j) ≠ typ (ε k) → ∀ r, ε j * r * ε k = 0 := by
    intro j k hjk
    refine hB _ _ (hloc j).isIdempotentElem (hloc k).isIdempotentElem fun r => ?_
    by_contra h
    exact hjk (typ_eq_of_not_mem (hloc j) (hloc k) h)
  -- `E x = ∑_{j ∈ C} ∑_{k ∈ C} ε j x ε k = x E`
  set E := ∑ j ∈ C, ε j with hE
  have hrow : ∀ j ∈ C, ∀ x : R, ε j * x = ∑ k ∈ C, ε j * x * ε k := by
    intro j hj x
    rw [hC, Finset.sum_filter]
    calc ε j * x = ∑ k, ε j * x * ε k := by rw [← Finset.mul_sum, hc.complete, mul_one]
      _ = _ := Finset.sum_congr rfl fun k _ => by
        split_ifs with hk
        · rfl
        · refine hcross j k ?_ x
          rw [(Finset.mem_filter.mp hj).2]; exact Ne.symm hk
  have hcol : ∀ k ∈ C, ∀ x : R, x * ε k = ∑ j ∈ C, ε j * x * ε k := by
    intro k hk x
    rw [hC, Finset.sum_filter]
    calc x * ε k = ∑ j, ε j * x * ε k := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hc.complete, one_mul]
      _ = _ := Finset.sum_congr rfl fun j _ => by
        split_ifs with hj
        · rfl
        · refine hcross j k ?_ x
          rw [(Finset.mem_filter.mp hk).2]; exact hj
  have hcent : ∀ x : R, E * x = x * E := by
    intro x
    rw [hE, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j hj => hrow j hj x,
      Finset.sum_congr rfl fun k hk => hcol k hk x]
    exact Finset.sum_comm
  have hidem : IsIdempotentElem E := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have hi₀ : i₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hall : ∀ k, typ (ε k) = T := by
    intro k
    by_contra hk
    have hkC : k ∉ C := fun h => hk (Finset.mem_filter.mp h).2
    rcases h38 E hidem hcent with h0 | h1
    · apply (hloc i₀).ne_zero
      rw [← hc.toOrthogonalIdempotents.mul_sum_of_mem hi₀, ← hE, h0, mul_zero]
    · apply (hloc k).ne_zero
      rw [← mul_one (ε k), ← h1, hE, hc.toOrthogonalIdempotents.mul_sum_of_notMem hkC]
  -- `R ⧸ J` is isotypic
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have htop : T = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← map_one π, ← hc.complete, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← hall k]
    exact Submodule.le_isotypicComponent _ (Ideal.mem_span_singleton_self _)
  have : IsSimpleModule (R ⧸ Ring.jacobson R) (Ideal.span {π (ε i₀)}) :=
    isSimpleModule_iff_isAtom.mpr (hloc i₀).isAtom_span_quotient
  have hiso : IsIsotypic (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    (IsIsotypicOfType.of_isotypicComponent_eq_top htop).isIsotypic
  have hnt : Nontrivial (R ⧸ Ring.jacobson R) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    (hloc i₀).not_mem_jacobson (h ▸ Submodule.mem_top)
  exact (isSimpleRing_isArtinianRing_iff.mpr ⟨hss, hiso, hnt⟩).1 |> fun h => ⟨h, hart⟩

/-! ### Left co-Hopfian left principal ideal rings -/

/-- **A left PIR in which every element with zero left annihilator is a unit is left Artinian.**

Let `N` be the prime radical (nilpotent, Levitzki) and `B = R ⧸ N` (semiprime left Noetherian).
For `ā` regular in `B` write `R a + N = R c`, `c = s a + n`, `a = t c`.  Then `t̄ s̄ = 1`, so
`x ↦ x s̄` is a surjective endomorphism of the Noetherian `B`, hence injective; so `x̄ c̄ = 0`
forces `x ∈ N`.  Hence `y ↦ y c` is a surjective endomorphism of the Noetherian module `N`, hence
injective, so `c` has zero left annihilator and is a unit.  Then `R a + N = R` and `ā` is a unit.
So every regular element of `B` is a unit and `B` is semisimple (Goldie,
`Goldie.isSemisimpleRing_of_forall_isUnit`); `R` is semiprimary and left Noetherian, hence left
Artinian. -/
theorem isArtinianRing_of_P_83 [IsPrincipalIdealRing R] (h83 : P_83.left R) :
    IsArtinianRing R := by
  set N := Small.nilRad R with hN
  obtain ⟨K, hK⟩ := Small.exists_pow_nilRad_eq_bot R
  have hsemi := Small.semiprime_quotient_nilRad R
  have hBnoeth : IsNoetherianRing (R ⧸ N) := Small.isNoetherianRing_quotient inferInstance
  set π := Ideal.Quotient.mk N with hπ
  have hunit : ∀ b ∈ nonZeroDivisors (R ⧸ N), IsUnit b := by
    intro b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a} ⊔ N)).principal
    have hcmem : ∀ y, y ∈ Ideal.span {a} ⊔ N ↔ ∃ r, r * c = y := fun y => by
      rw [hc]; exact Ideal.mem_span_singleton'
    obtain ⟨y, hy, m, hm, hym⟩ := Submodule.mem_sup.mp ((hcmem c).mpr ⟨1, one_mul c⟩)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨t, ht⟩ := (hcmem a).mp (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
    have hπm : π m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    have hπc : π c = π s * π a := by rw [← hym, map_add, map_mul, hπm, add_zero]
    have hts : π t * π s = 1 := by
      have : (π t * π s - 1) * π a = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hπc, ← map_mul, ht, sub_self]
      exact sub_eq_zero.mp (hb.2 _ this)
    -- `x ↦ x s̄` is injective on `B`
    have hsinj : ∀ x : R ⧸ N, x * π s = 0 → x = 0 := by
      let f := LinearMap.toSpanSingleton (R ⧸ N) (R ⧸ N) (π s)
      have hf : Function.Surjective f := fun x => ⟨x * π t, by
        change x * π t * π s = x
        rw [mul_assoc, hts, mul_one]⟩
      intro x hx
      exact IsNoetherian.injective_of_surjective_endomorphism f hf
        (show f x = f 0 by change x * π s = 0 * π s; rw [hx, zero_mul])
    have hcreg : ∀ x : R, x * c ∈ N → x ∈ N := by
      intro x hx
      have h1 : π x * π c = 0 := by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hπc, ← mul_assoc] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hsinj _ (hb.2 _ h1))
    -- `y ↦ y c` on `N`
    let ρ : N →ₗ[R] N := (LinearMap.toSpanSingleton R R c).restrict
      (p := N) (q := N) fun y hy => by
        simpa [LinearMap.toSpanSingleton_apply] using N.mul_mem_right c hy
    have hρ : ∀ y : N, (ρ y : R) = y * c := fun y => rfl
    have hρs : Function.Surjective ρ := by
      rintro ⟨z, hz⟩
      obtain ⟨r, hr⟩ := (hcmem z).mp (Submodule.mem_sup_right hz)
      exact ⟨⟨r, hcreg r (hr ▸ hz)⟩, Subtype.ext (by rw [hρ]; exact hr)⟩
    have hρi := IsNoetherian.injective_of_surjective_endomorphism ρ hρs
    have hcu : IsUnit c := h83 c fun y hyc => by
      have hyN : y ∈ N := hcreg y (by rw [hyc]; exact N.zero_mem)
      have := hρi (a₁ := ⟨y, hyN⟩) (a₂ := 0) (Subtype.ext (by rw [hρ]; simpa using hyc))
      exact congrArg Subtype.val this
    have h1 : (1 : R) ∈ Ideal.span {a} ⊔ N := by
      rw [hc]; exact Ideal.mem_span_singleton'.mpr ⟨_, hcu.val_inv_mul⟩
    obtain ⟨y', hy', m', hm', hym'⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
    have hra : π r * π a = 1 := by
      rw [← map_mul, ← map_one π, ← hym', map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hm',
        add_zero]
    have har : π a * π r = 1 := by
      have : (π a * π r - 1) * π a = 0 := by
        rw [sub_mul, one_mul, mul_assoc, hra, mul_one, sub_self]
      exact sub_eq_zero.mp (hb.2 _ this)
    exact ⟨⟨π a, π r, har, hra⟩, rfl⟩
  have hwf : WellFoundedGT (Submodule (R ⧸ N) (R ⧸ N)) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing hBnoeth
  have := hwf
  have hss : IsSemisimpleRing (R ⧸ N) := Goldie.isSemisimpleRing_of_forall_isUnit hsemi
    (Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance)
    (hasFiniteUniformDimension_of_wellFoundedGT hwf) hunit
  have : IsSemiprimaryRing R := FPFNoeth.isSemiprimaryRing_of hK hss
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

/-! ### Left principal ideal rings that are right continuous -/

section Continuous

/-- A left Noetherian right continuous ring is semiperfect: right CS + right C2 make `R` semiregular
(Utumi, `isSemiregularRing_of_isCSRing_of_isC2` on `Rᵐᵒᵖ`), and the von Neumann regular left
Noetherian ring `R ⧸ J` is semisimple. -/
theorem isSemiperfectRing_of_P_92_right [IsNoetherianRing R] (hr : P_92.right R) :
    IsSemiperfectRing R := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff Rᵐᵒᵖ).mp hr
  have h50 : P_50 R := (P_50.symmetric_iff R).mpr
    (p50_of_isSemiregularRing (isSemiregularRing_of_isCSRing_of_isC2 hcs hC2))
  have hsr := isSemiregularRing_of_p50 h50
  have : IsNoetherianRing (R ⧸ Ring.jacobson R) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine ⟨isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular
    (isVonNeumannRegular_quotient_of_isSemiregularRing hsr), fun x hx => ?_⟩
  obtain ⟨e, he, hex⟩ := (P50.liftRad_iff.mp (liftRad_of_isSemiregularRing hsr)) x hx
  exact ⟨e, he, hex⟩

/-- **`J` is nilpotent** in a right continuous left PIR.  `J = R a` with `a R ⊆ R a`; the right
annihilators `r(aᵏ)` are then two-sided, hence stabilise; `r(a)` is an essential right ideal
(Utumi: `J ⊆ Z(R_R)`), so `a` is nilpotent, and `Jᵏ ⊆ R aᵏ`. -/
theorem isNilpotent_jacobson_of_P_92_right [IsPrincipalIdealRing R] (hr : P_92.right R) :
    IsNilpotent (Ring.jacobson R) := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff Rᵐᵒᵖ).mp hr
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (Ring.jacobson R)).principal
  have hJmem : ∀ x, x ∈ Ring.jacobson R ↔ ∃ r, r * a = x := fun x => by
    rw [ha]; exact Ideal.mem_span_singleton'
  have haJ : a ∈ Ring.jacobson R := (hJmem a).mpr ⟨1, one_mul a⟩
  have hnorm1 : ∀ r : R, ∃ c, a * r = c * a := fun r => by
    obtain ⟨c, hc⟩ := (hJmem _).mp ((Ring.jacobson R).mul_mem_right r haJ)
    exact ⟨c, hc.symm⟩
  have hnorm : ∀ (k : ℕ) (r : R), ∃ c, a ^ k * r = c * a ^ k := by
    intro k
    induction k with
    | zero => intro r; exact ⟨r, by simp⟩
    | succ k ih =>
      intro r
      obtain ⟨c₁, hc₁⟩ := hnorm1 r
      obtain ⟨c₂, hc₂⟩ := ih c₁
      exact ⟨c₂, by rw [pow_succ, mul_assoc, hc₁, ← mul_assoc, hc₂, mul_assoc]⟩
  let T : ℕ →o Ideal R :=
    { toFun := fun k =>
        { carrier := {y | a ^ k * y = 0}
          add_mem' := fun {x y} hx hy => by
            simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_add, hx, hy, add_zero]
          zero_mem' := by simp
          smul_mem' := fun x y hy => by
            obtain ⟨c, hc⟩ := hnorm k x
            simp only [Set.mem_ofPred_eq, smul_eq_mul] at hy ⊢
            rw [← mul_assoc, hc, mul_assoc, hy, mul_zero] }
      monotone' := fun k l hkl y hy => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
        change a ^ k * y = 0 at hy
        change a ^ (k + d) * y = 0
        rw [add_comm, pow_add, mul_assoc, hy, mul_zero] }
  have hT : ∀ k y, y ∈ T k ↔ a ^ k * y = 0 := fun _ _ => Iff.rfl
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance T
  have hess := isEssential_ker_of_mem_jacobson hcs hC2
    (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr haJ)
  have han : a ^ n = 0 := by
    by_contra hne
    have hK : Ideal.span {op (a ^ n)} ≠ (⊥ : Ideal Rᵐᵒᵖ) := by
      rw [Ne, Ideal.span_singleton_eq_bot, op_eq_zero_iff]; exact hne
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hK)
    obtain ⟨hzK, hzS⟩ := Submodule.mem_inf.mp hz
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hzS
    have h1 : a ^ (n + 1) * b.unop = 0 := by
      have := LinearMap.mem_ker.mp hzK
      rw [LinearMap.toSpanSingleton_apply, smul_eq_mul] at this
      have := congrArg unop this
      simp only [unop_mul, unop_op, unop_zero] at this
      rw [pow_succ', mul_assoc]; exact this
    have h2 : b.unop ∈ T n := by rw [hn (n + 1) (by omega)]; exact (hT _ _).mpr h1
    apply hz0
    apply unop_injective
    rw [unop_mul, unop_op, unop_zero]
    exact (hT _ _).mp h2
  let P : ℕ → Ideal R := fun k =>
    { carrier := {x | ∃ c, x = c * a ^ k}
      add_mem' := fun {x y} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [hc, hd, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r x ⟨c, hc⟩ => ⟨r * c, by rw [smul_eq_mul, hc, mul_assoc]⟩ }
  have hpow : ∀ k, Ring.jacobson R ^ k ≤ P k := by
    intro k
    induction k with
    | zero => intro x _; exact ⟨x, by simp⟩
    | succ k ih =>
      rw [Submodule.pow_succ]
      refine Submodule.mul_le.mpr fun m hm j hj => ?_
      obtain ⟨c, hc⟩ := ih hm
      obtain ⟨d, hd⟩ := (hJmem j).mp hj
      obtain ⟨c', hc'⟩ := hnorm k d
      exact ⟨c * c', by rw [hc, ← hd, pow_succ, ← mul_assoc, mul_assoc c, hc', mul_assoc,
        mul_assoc, mul_assoc]⟩
  refine ⟨n, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨c, hc⟩ := hpow n hx
  rw [hc, han, mul_zero]
  exact Submodule.zero_mem _

/-- A right continuous left PIR is left Artinian (semiprimary + Hopkins–Levitzki). -/
theorem isArtinianRing_of_P_92_right [IsPrincipalIdealRing R] (hr : P_92.right R) :
    IsArtinianRing R := by
  have hR := isSemiperfectRing_of_P_92_right hr
  have : IsSemiprimaryRing R := ⟨hR.1, isNilpotent_jacobson_of_P_92_right hr⟩
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

/-- **`l(J) ⊆ r(J)`** in a right continuous semilocal ring (Utumi, `socle_mul_jacobson` on
`Rᵐᵒᵖ`). -/
theorem jacobson_mul_eq_zero_of_P_92_right [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (hr : P_92.right R) {x : R} (hx : ∀ j ∈ Ring.jacobson R, x * j = 0) :
    ∀ j ∈ Ring.jacobson R, j * x = 0 := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff Rᵐᵒᵖ).mp hr
  intro j hj
  have hxs : op x ∈ Ring.socle Rᵐᵒᵖ := Dieudonne.op_mem_socle_op_iff_mem_socleRight.mpr hx
  have := socle_mul_jacobson hcs hC2 hxs (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  rw [← op_mul] at this
  exact op_injective (this.trans op_zero.symm)

end Continuous

/-! ### Left serial rings: the socle of `R e` lies in every nonzero `R a ⊆ R e` -/

/-- `R f w` is simple when `f` is local and `J w = 0`: every nonzero `t f w` generates it. -/
theorem exists_eq_mul_of_mul_ne_zero {f w t : R} (hf : IsLocalIdempotent f)
    (hw : ∀ j ∈ Ring.jacobson R, j * w = 0) (h : t * (f * w) ≠ 0) :
    ∃ d, f * w = d * (t * (f * w)) := by
  have htf : t * f ∉ Ring.jacobson R := fun hJ => h (by rw [← mul_assoc]; exact hw _ hJ)
  obtain ⟨s', hs'⟩ : ∃ s', t * f * s' * (t * f) ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    exact htf (ContKasch.mem_jacobson_of_forall_mul_mul hcon)
  have hk : f * s' * t * f ∉ Ring.jacobson R := fun hJ => hs' (by
    rw [show t * f * s' * (t * f) = t * (f * s' * t * f) by simp only [mul_assoc]]
    exact (Ring.jacobson R).mul_mem_left _ hJ)
  rcases hf.mem_jacobson_or_isUnit (f * s' * t * f)
      (by simp only [← mul_assoc, hf.isIdempotentElem.eq])
      (by rw [mul_assoc, hf.isIdempotentElem.eq]) with hJ | ⟨b, -, -, -, hb⟩
  · exact absurd hJ hk
  refine ⟨b * f * s', ?_⟩
  calc f * w = b * (f * s' * t * f) * w := by rw [hb]
    _ = _ := by simp only [mul_assoc]

/-- In a ring whose local columns `R e` are uniserial, an element `z ∈ R e` with `J z = 0` lies in
`R a` for every nonzero `a ∈ R e`. -/
theorem exists_mul_eq_of_lchain (hL : ∀ e : R, IsLocalIdempotent e → LChain e) {n : ℕ}
    {c : Fin n → R} (hc1 : ∑ i, c i = 1) (hcl : ∀ i, IsLocalIdempotent (c i)) {e z a : R}
    (he : IsLocalIdempotent e) (hze : z * e = z) (hz : ∀ j ∈ Ring.jacobson R, j * z = 0)
    (hae : a * e = a) (ha0 : a ≠ 0) : ∃ s, s * a = z := by
  have hmem : ∀ x, x * e = x → Ideal.span {x} ≤ Ideal.span {e} := fun x hx => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩
  have hl : ∀ l, ∃ s, s * a = c l * z := by
    intro l
    by_cases h0 : c l * z = 0
    · exact ⟨0, by rw [zero_mul, h0]⟩
    rcases hL e he _ _ (hmem (c l * z) (by rw [mul_assoc, hze])) (hmem a hae) with h | h
    · exact Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      obtain ⟨d, hd⟩ := exists_eq_mul_of_mul_ne_zero (hcl l) hz (by rw [ht]; exact ha0)
      exact ⟨d, by rw [← ht, ← hd]⟩
  choose s hs using hl
  refine ⟨∑ l, s l, ?_⟩
  rw [Finset.sum_mul, Finset.sum_congr rfl fun l _ => hs l, ← Finset.sum_mul, hc1, one_mul]

/-- **`r(J) ⊆ l(J)`** with the block condition, uniserial local columns and `J` nilpotent: for
`x` with `J x = 0` and each `cₖ`, `x cₖ` lies in `R y` for the `0 ≠ y ∈ R cₖ` with `y J = 0`. -/
theorem mul_jacobson_eq_zero_of_lchain (hB : BlockCond R)
    (hL : ∀ e : R, IsLocalIdempotent e → LChain e) {n : ℕ} {c : Fin n → R} (hc1 : ∑ i, c i = 1)
    (hcl : ∀ i, IsLocalIdempotent (c i)) (hJ : IsNilpotent (Ring.jacobson R)) {x : R}
    (hx : ∀ j ∈ Ring.jacobson R, j * x = 0) : ∀ j ∈ Ring.jacobson R, x * j = 0 := by
  intro j hj
  rw [← mul_one x, ← hc1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨y, hy0, hyk, hyJ⟩ := exists_mul_jacobson_eq_zero hB hc1 hcl hJ (hcl k)
  obtain ⟨s, hs⟩ := exists_mul_eq_of_lchain hL hc1 hcl (hcl k) (z := x * c k) (a := y)
    (by rw [mul_assoc, (hcl k).isIdempotentElem.eq])
    (fun j' hj' => by rw [← mul_assoc, hx j' hj', zero_mul]) hyk hy0
  rw [← hs, mul_assoc, hyJ j hj, mul_zero]

/-! ### Right continuous left PIR: quasi-Frobenius and Frobenius -/

section Frobenius

variable [IsPrincipalIdealRing R] (hr : P_92.right R)
include hr

/-- The common setup: `R` is left Artinian with the block condition, uniserial local columns,
a complete family of local idempotents, `J` nilpotent and `l(J) = r(J)`. -/
theorem setup_of_P_92_right : IsArtinianRing R ∧ BlockCond R ∧
    (∀ e : R, IsLocalIdempotent e → LChain e) ∧ IsNilpotent (Ring.jacobson R) ∧
    (∃ (n : ℕ) (c : Fin n → R), CompleteOrthogonalIdempotents c ∧ ∀ i, IsLocalIdempotent (c i)) ∧
    (∀ x : R, (∀ j ∈ Ring.jacobson R, x * j = 0) ↔ ∀ j ∈ Ring.jacobson R, j * x = 0) := by
  have hart : IsArtinianRing R := isArtinianRing_of_P_92_right hr
  have hB : BlockCond R := blockCond_of_isPrincipalIdealRing
  have hL : ∀ e : R, IsLocalIdempotent e → LChain e := fun e he =>
    lchain_of_P_77 hB P_77_left_of_isPrincipalIdealRing he
  have hJ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨n, c, hc, hcl⟩ := FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
    IsSemiprimaryRing.isSemisimpleRing fun x hx => ⟨k, by
      have := Ideal.pow_mem_pow hx k
      rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
  exact ⟨hart, hB, hL, ⟨k, hk⟩, ⟨n, c, hc, hcl⟩, fun x =>
    ⟨jacobson_mul_eq_zero_of_P_92_right hr,
      mul_jacobson_eq_zero_of_lchain hB hL hc.complete hcl ⟨k, hk⟩⟩⟩

/-- **A right continuous left principal ideal ring is quasi-Frobenius.**  Both elementwise
Dieudonné conditions hold: on the left by right uniformity of `e R` (right CS,
`NY422.exists_mul_eq_right`) and `r(J) ⊆ l(J)`; on the right by uniseriality of `R e` and
`l(J) ⊆ r(J)`.  The annihilator-cover engine then gives right Artinian, and Dieudonné's
criterion QF. -/
theorem P_19_of_P_92_right : P_19 R := by
  obtain ⟨hart, hB, hL, hJ, ⟨n, c, hc, hcl⟩, hlr⟩ := setup_of_P_92_right hr
  obtain ⟨hcs, -⟩ := (p92_left_iff Rᵐᵒᵖ).mp hr
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hEQ : EQCond R := fun e a b he ha0 hea hb =>
    NY422.exists_mul_eq_right hR hcs he ha0 hea ((hlr b).mpr hb)
  have hEQop : EQCond Rᵐᵒᵖ := by
    intro ε a b hε ha0 hεa hb
    have he := NY422.isLocalIdempotent_unop hε
    have hae : a.unop * ε.unop = a.unop := by rw [← unop_mul, hεa]
    have ha0' : a.unop ≠ 0 := fun h => ha0 (by rw [← op_unop a, h, op_zero])
    have hbJ : ∀ j ∈ Ring.jacobson R, b.unop * j = 0 := fun j hj => by
      have := congrArg unop (hb (op j) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj))
      simpa using this
    have hJb := (hlr b.unop).mp hbJ
    obtain ⟨s, hs⟩ := exists_mul_eq_of_lchain hL hc.complete hcl he (z := b.unop * ε.unop)
      (a := a.unop) (by rw [mul_assoc, he.isIdempotentElem.eq])
      (fun j hj => by rw [← mul_assoc, hJb j hj, zero_mul]) hae ha0'
    refine ⟨op s, unop_injective ?_⟩
    rw [unop_mul, unop_mul, unop_op]
    exact hs.symm
  have hfl := UtumiQF.isFiniteLength_op_of_rAnn_wcovBy fun _ _ h => rAnn_wcovBy' hR hEQ h
  have : IsArtinianRing Rᵐᵒᵖ := UtumiQF.isArtinianRing_op_of_isArtinian hfl.1
  exact P_19_of_eqCond hEQ hEQop

/-- **A right continuous left principal ideal ring is Frobenius.**  Write `soc(_R R) = R s`
(left PIR).  `r̄ ↦ r s` maps `R ⧸ J` onto the socle; it is injective by a length count: `R ⧸ J`
has length at most `n` (the number of local idempotents `cᵢ` in a complete family), while the
socle contains the independent minimal left ideals `R yᵢ ⊆ R cᵢ`. -/
theorem P_18_of_P_92_right : P_18 R := by
  classical
  refine ⟨P_19_of_P_92_right hr, ?_⟩
  obtain ⟨hart, hB, hL, hJ, ⟨n, c, hc, hcl⟩, hlr⟩ := setup_of_P_92_right hr
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hcc : ∀ i j, i ≠ j → c i * c j = 0 := fun i j hij => hc.ortho hij
  have hsoc : ∀ x, x ∈ Ring.socle R ↔ ∀ j ∈ Ring.jacobson R, j * x = 0 := fun x =>
    ⟨fun hx _ hj => jacobson_mul_socle_eq_zero hj hx, NY422.mem_socle_of_jac_mul hR⟩
  -- a minimal left ideal `R yᵢ` in each `R cᵢ`
  have hdata : ∀ i, ∃ y, IsMinElt y ∧ y * c i = y := by
    intro i
    obtain ⟨y, hy0, hyc, hyJ⟩ := exists_mul_jacobson_eq_zero hB hc.complete hcl hJ (hcl i)
    refine ⟨y, ⟨hy0, fun t ht => ?_⟩, hyc⟩
    exact exists_mul_eq_of_lchain hL hc.complete hcl (hcl i) (z := y) (a := t * y) hyc
      ((hlr y).mp hyJ) (by rw [mul_assoc, hyc]) ht
  choose y hy hyc using hdata
  -- `n ≤ ℓ(soc)`
  have hlow : (n : ℕ∞) ≤ Module.length R (Ring.socle R) := by
    let Φ₀ : (Π i, Ideal.span {y i}) →ₗ[R] R :=
      ∑ i, (Ideal.span {y i}).subtype ∘ₗ LinearMap.proj i
    have hΦ₀ : ∀ x, Φ₀ x = ∑ i, (x i : R) := fun x => by
      simp [Φ₀, LinearMap.sum_apply]
    have hmem : ∀ x, Φ₀ x ∈ Ring.socle R := fun x => by
      rw [hΦ₀]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨r, hr'⟩ := Ideal.mem_span_singleton'.mp (x i).property
      rw [← hr']
      exact (Ring.socle R).smul_mem r (hy i).mem_socle
    let Φ := Φ₀.codRestrict (Ring.socle R) hmem
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hx0 : Φ₀ x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      rw [Submodule.mem_bot]
      funext j
      have hxi : ∀ i, (x i : R) * c i = x i := fun i => by
        obtain ⟨r, hr'⟩ := Ideal.mem_span_singleton'.mp (x i).property
        rw [← hr', mul_assoc, hyc]
      have key : Φ₀ x * c j = x j := by
        rw [hΦ₀, Finset.sum_mul, Finset.sum_eq_single j]
        · exact hxi j
        · intro i _ hij
          rw [← hxi i, mul_assoc, hcc i j hij, mul_zero]
        · simp
      apply Subtype.ext
      rw [← key, hx0, zero_mul]; rfl
    have h1 := Module.length_le_of_injective Φ hinj
    rw [Module.length_pi_of_fintype] at h1
    have hone : ∀ i, Module.length R (Ideal.span {y i}) = 1 := fun i => by
      have : IsSimpleModule R (Ideal.span {y i}) :=
        isSimpleModule_iff_isAtom.mpr (hy i).isAtom
      exact Module.length_eq_one R _
    simpa [hone] using h1
  -- `ℓ(R ⧸ J) ≤ n`
  have hup : Module.length R (R ⧸ Ring.jacobson R) ≤ n := by
    let φ : (R ⧸ Ring.jacobson R) →ₗ[R] (∀ i, R ⧸ topKernel R (c i)) :=
      (Ring.jacobson R).liftQ (LinearMap.pi fun i => (topKernel R (c i)).mkQ) (by
        intro x hx
        simp only [LinearMap.mem_ker]
        funext i
        simp only [LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
          Submodule.Quotient.mk_eq_zero, mem_topKernel]
        exact (Ring.jacobson R).mul_mem_right _ hx)
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h : ∀ i, r * c i ∈ Ring.jacobson R := fun i => by
        have := congrFun (LinearMap.mem_ker.mp hx) i
        change (Submodule.Quotient.mk r : R ⧸ topKernel R (c i)) = 0 at this
        exact mem_topKernel.mp ((Submodule.Quotient.mk_eq_zero _).mp this)
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      have : r = ∑ i, r * c i := by rw [← Finset.mul_sum, hc.complete, mul_one]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => h i
    refine (Module.length_le_of_injective φ hφ).trans ?_
    rw [Module.length_pi_of_fintype]
    have h1 : ∀ i, Module.length R (R ⧸ topKernel R (c i)) = 1 := fun i => by
      have : IsSimpleModule R (R ⧸ topKernel R (c i)) :=
        isSimpleModule_iff_isCoatom.mpr
          (Ideal.isMaximal_def.mp (isMaximal_topKernel_of_isLocalIdempotent (hcl i)))
      exact Module.length_eq_one R _
    simp [h1]
  -- the surjection `R ⧸ J → soc = R s`
  obtain ⟨s, hs⟩ := (IsPrincipalIdealRing.principal (Ring.socle R)).principal
  have hsS : s ∈ Ring.socle R := by rw [hs]; exact Ideal.mem_span_singleton_self s
  let p : (R ⧸ Ring.jacobson R) →ₗ[R] Ring.socle R :=
    (Ring.jacobson R).liftQ
      (LinearMap.codRestrict (Ring.socle R) (LinearMap.toSpanSingleton R R s)
        fun r => (Ring.socle R).smul_mem r hsS)
      (fun j hj => by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change j • s = 0
        exact (hsoc s).mp hsS j hj)
  have hpsurj : Function.Surjective p := by
    rintro ⟨w, hw⟩
    rw [hs] at hw
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hadd := Module.length_eq_add_of_exact (LinearMap.ker p).subtype p
    (Submodule.subtype_injective _) hpsurj (LinearMap.exact_subtype_ker_map p)
  have hker : Module.length R (LinearMap.ker p) = 0 := by
    have h3 : Module.length R (LinearMap.ker p) + n ≤ 0 + n := by
      rw [zero_add]
      calc Module.length R (LinearMap.ker p) + n
          ≤ Module.length R (LinearMap.ker p) + Module.length R (Ring.socle R) := by gcongr
        _ = Module.length R (R ⧸ Ring.jacobson R) := hadd.symm
        _ ≤ n := hup
    exact le_antisymm ((WithTop.add_le_add_iff_right (ENat.natCast_ne_top n)).mp h3) bot_le
  rw [Module.length_eq_zero_iff] at hker
  have hpinj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot]
    exact (Submodule.subsingleton_iff_eq_bot).mp hker
  exact ⟨(LinearEquiv.ofBijective p ⟨hpinj, hpsurj⟩).symm⟩

end Frobenius

end PIRBlocks

end DartLean
