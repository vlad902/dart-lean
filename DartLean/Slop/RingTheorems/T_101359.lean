module

public import DartLean.Slop.ChainConditions.PIRKrullIntersection
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

universe u

namespace DartLean

/-! # `T_101359` — principal ideal ring (L) ∧ ACC principal (R) ∧ local ∧ ¬prime ⟹ Artinian (L)

DaRT sides: `P_66` (principal ideal ring) and the conclusion `P_63` (Artinian) are on the
**left**, `P_88` (ACC on principal ideals) is on the **right**; `P_23` (local) and `P_9` (prime)
are symmetric.

**Proof.**  This project's own argument (a citation search found no source; it is a special case
of the mirror of Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962), §3,
with right ACCP in place of right Noetherian).  We prove the sharper dichotomy
`left PIR ∧ right ACCP ∧ local ⟹ prime ∨ left Artinian`.

1. The Jacobson radical `J` is the unique maximal left ideal, so `J = R a`; it is two-sided, so
   `a R ⊆ R a` and hence `aⁿ R ⊆ R aⁿ`.  Every element outside `J` is a unit.
2. *Krull intersection* (`PIRKrull.exists_mul_one_sub_eq_zero`):
   `(⋂ₙ R aⁿ)(1 - a v) = 0` for some `v`; `1 - a v` is a unit, so `⋂ₙ R aⁿ = 0`.
3. If `a` is nilpotent, `Jⁿ ⊆ R aⁿ = 0`, so `R` is semiprimary (`R ⧸ J` is a division ring); a
   left Noetherian semiprimary ring is left Artinian (Hopkins–Levitzki,
   `IsSemiprimaryRing.isNoetherian_iff_isArtinian`).
4. Otherwise every nonzero `x` is `u aⁿ` with `u` a unit (take `n` least with `x ∉ R aⁿ⁺¹`), and
   for nonzero `x = u aⁿ`, `y = w aᵐ` we get `x w⁻¹ y = u aⁿ⁺ᵐ ≠ 0`: `R` is prime.
-/

namespace LocalPIRDichotomy

open PIRKrull

variable {R : Type u} [Ring R]

/-- In a local ring, `R ⧸ J(R)` is semisimple (it is a simple module over itself). -/
theorem isSemisimpleRing_quotient_jacobson [IsLocalRing R] :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have hR : IsSimpleModule R (R ⧸ (Ring.jacobson R : Submodule R R)) :=
    isSimpleModule_iff_isCoatom.2 IsLocalRing.isCoatom_jacobson
  let l : (R ⧸ (Ring.jacobson R : Submodule R R)) →ₛₗ[Ideal.Quotient.mk (Ring.jacobson R)]
      (R ⧸ Ring.jacobson R) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        induction x using Submodule.Quotient.induction_on with
        | H x => rfl }
  have : IsSimpleModule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) :=
    (l.isSimpleModule_iff_of_bijective Function.bijective_id).1 hR
  exact inferInstance

/-- **The dichotomy**: a local left principal ideal ring with ACC on principal right ideals is
prime or left Artinian. -/
theorem prime_or_isArtinianRing [IsLocalRing R] [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) :
    P_9 R ∨ IsArtinianRing R := by
  set J := Ring.jacobson R with hJ
  set a := Submodule.IsPrincipal.generator J
  have hJa : J = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  have haJ : a ∈ J := Submodule.IsPrincipal.generator_mem J
  have hmemJ : ∀ x, x ∈ J ↔ ∃ s, x = s * a := fun x => by
    rw [hJa, Ideal.mem_span_singleton']
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩
  have haR : ∀ r, ∃ s, a * r = s * a := fun r => (hmemJ _).1 (Ideal.mul_mem_right r J haJ)
  have hunit : ∀ x, x ∉ J → IsUnit x := fun x hx =>
    (IsLocalRing.isUnit_or_mem_jacobson x).resolve_right hx
  have h1J : (1 : R) ∉ J := fun h => (Ring.jacobson_lt_top R).ne (J.eq_top_of_isUnit_mem h isUnit_one)
  /- Krull intersection. -/
  have hK : ⨅ n : ℕ, Ideal.span {a ^ n} = (⊥ : Ideal R) := by
    refine iInf_span_pow_eq_bot_of_isUnit hacc fun v => hunit _ fun h => h1J ?_
    have := J.add_mem h (Ideal.mul_mem_right v J haJ)
    rwa [sub_add_cancel] at this
  by_cases hnil : ∃ n, a ^ n = 0
  · /- Nilpotent case: left Artinian. -/
    right
    obtain ⟨n, hn⟩ := hnil
    have hsp : IsSemiprimaryRing R :=
      { isSemisimpleRing := isSemisimpleRing_quotient_jacobson
        isNilpotent := ⟨n, by
          have h1 : J ^ n ≤ Ideal.span {a ^ n} := by rw [hJa]; exact span_pow_le haR n
          rw [hn, Ideal.span_singleton_eq_bot.2 rfl] at h1
          exact le_bot_iff.1 h1⟩ }
    exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.1 inferInstance
  · /- Non-nilpotent case: prime. -/
    left
    push Not at hnil
    have hform : ∀ x : R, x ≠ 0 → ∃ u n, IsUnit u ∧ x = u * a ^ n := by
      intro x hx
      have hex : ∃ n, x ∉ Ideal.span {a ^ n} := by
        by_contra hcon
        push Not at hcon
        exact hx ((Submodule.mem_bot R).1 (hK ▸ Submodule.mem_iInf _ |>.2 hcon))
      classical
      let n := Nat.find hex
      have hn : x ∉ Ideal.span {a ^ n} := Nat.find_spec hex
      have hn0 : n ≠ 0 := by
        intro h0
        apply hn
        rw [h0, pow_zero, Ideal.span_singleton_one]
        exact Submodule.mem_top
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hxm : x ∈ Ideal.span {a ^ m} := by
        by_contra h
        exact Nat.find_min hex (show m < n by omega) h
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hxm
      refine ⟨r, m, hunit r fun hr => hn ?_, rfl⟩
      obtain ⟨s, rfl⟩ := (hmemJ r).1 hr
      rw [Ideal.mem_span_singleton', hm]
      exact ⟨s, by rw [pow_succ', mul_assoc]⟩
    intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨u, n, hu, rfl⟩ := hform x hcon.1
    obtain ⟨w, m, hw, rfl⟩ := hform y hcon.2
    have h := hxy (↑hw.unit⁻¹)
    have : u * a ^ n * ↑hw.unit⁻¹ * (w * a ^ m) = u * a ^ (n + m) := by
      rw [pow_add, mul_assoc (u * a ^ n), ← mul_assoc (↑hw.unit⁻¹ : R), hw.val_inv_mul, one_mul,
        mul_assoc]
    rw [this, hu.mul_right_eq_zero] at h
    exact hnil _ h

end LocalPIRDichotomy

variable {R : Type u} [Ring R]

/-- **T_101359** (DaRT sides): left principal ideal ring ∧ ACC on principal right ideals ∧ local ∧
not prime ⟹ left Artinian. -/
@[dart_ring_theorem]
theorem T_101359 : P_66.left R ∧ P_88.right R ∧ P_23 R ∧ ¬ P_9 R → P_63.left R := by
  rintro ⟨h66, h88, h23, h9⟩
  have : IsPrincipalIdealRing R := h66
  have : IsLocalRing R := h23
  exact (LocalPIRDichotomy.prime_or_isArtinianRing h88).resolve_left h9

/-- The mirror of `T_101359`: right principal ideal ring ∧ ACC on principal left ideals ∧ local ∧
not prime ⟹ right Artinian. -/
theorem T_101359_mirror : P_66.right R ∧ P_88.left R ∧ P_23 R ∧ ¬ P_9 R → P_63.right R :=
  fun ⟨h66, h88, h23, h9⟩ => T_101359 (R := Rᵐᵒᵖ)
    ⟨h66, RingProperty.right_op_of_left R h88, P_23.symmetric h23,
      fun h => h9 ((SymmetricRingProperty.symmetric_iff' R P_9).2 h)⟩

end DartLean
