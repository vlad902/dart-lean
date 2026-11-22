module

public import DartLean.Slop.Divisibility.PIDAtomic
public import DartLean.Slop.Socle.VRingSimpleInjective
public import Mathlib.Algebra.Module.Injective

@[expose] public section

universe u v

namespace DartLean

/-!
# Left/right symmetry of the V-property over a two-sided principal ideal domain

**[JLL09] Corollary 3.3** — S. K. Jain, T. Y. Lam and A. Leroy, *Ore extensions and V-domains*,
Contemp. Math. **480** (2009): *an atomic left and right principal ideal domain is a left
V-domain iff it is a right V-domain.*  The `atomic` hypothesis is discharged here
(`DartLean.isAtomicRing_of_isPrincipalIdealRing_op`, `DartLean/Slop/Divisibility/PIDAtomic.lean`), so what is
proved is the stronger

> `P_75.left R ↔ P_75.right R` for every two-sided principal ideal domain `R`.

Everything is left-handed in the repo's sense: `Ideal R` is the lattice of *left* ideals and
`P_75.right R` is by definition `P_75.left Rᵐᵒᵖ`.

## The route

The bridge is [JLL09] Thm. 3.2 **(iv)**, `DartLean.HasFullSums R` (`R f + g R = R` for all nonzero
`f, g`), which is `ᵐᵒᵖ`-invariant on the nose (`DartLean.hasFullSums_op_iff`), so Cor. 3.3 needs no
mirroring argument at all:

* `DartLean.hasFullSums_of_vRing` — **(ii) ⟹ (iv)**.  A left V-ring makes `R ⧸ R p` injective for
  every atom `p` (`DartLean.baer_quotient_of_vRing`, Villamayor's criterion in the direction
  Mathlib and this repo were missing), injective + domain gives divisibility
  (`DartLean.exists_smul_eq_of_baer`), and divisibility of `R ⧸ R p` by `g` is *literally*
  `IsFullSum p g`.  Atomicity then upgrades the atom case to all of (iv).
* `DartLean.sInf_coatoms_eq_bot_of_hasFullSums` — **(iv) ⟹ (ii)**.  Over a left PID every left
  ideal is `R a`, so divisibility is Baer's criterion (`DartLean.baer_of_forall_exists_smul_eq`);
  Baer for every `R ⧸ 𝔪` is the hypothesis of `DartLean.sInf_coatoms_eq_bot_of_baer_quotient`.
* `DartLean.P_75_left_iff_right_of_isPrincipalIdealRing` — Cor. 3.3: (a) at `R`, transport, (b) at
  `Rᵐᵒᵖ`.

[JLL09]'s Lemma 3.1 and the remaining items of their Thm. 3.2 are not on this path and are not
formalized.

## Reusable by-products

`DartLean.baer_quotient_of_vRing` and `DartLean.sInf_coatoms_eq_bot_of_baer_quotient`
(`DartLean/Slop/Socle/VRingSimpleInjective.lean`) together close the circle

> `P_75.left R` ⟺ every simple cyclic left module `R ⧸ 𝔪` satisfies Baer's criterion,

i.e. the equivalence of this repo's radical-theoretic spelling of `PROP_000075` with Villamayor's
original "every simple left module is injective".  Neither direction was available before; the
forward one is proved here.
-/

section Divisible

variable {R : Type u} [Ring R] {Q : Type v} [AddCommGroup Q] [Module R Q]

/-- **Over a domain, a Baer module is divisible.**  Extend `R → Q`, `r ↦ r • x`, along the
injection `R ↪ R`, `r ↦ r * a` (injective because `a ≠ 0` and `R` is a domain); the extension `h`
has `a • h 1 = h a = x`. -/
theorem exists_smul_eq_of_baer [IsDomain R] (hB : Module.Baer R Q) {a : R} (ha : a ≠ 0) (x : Q) :
    ∃ y : Q, a • y = x := by
  obtain ⟨h, hh⟩ := hB.extension_property (LinearMap.toSpanSingleton R R a)
    (fun r s hrs => by
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hrs
      exact mul_right_cancel₀ ha hrs)
    (LinearMap.toSpanSingleton R Q x)
  have hax : h a = x := by
    have := congrArg (fun t : R →ₗ[R] Q => t 1) hh
    simpa [LinearMap.toSpanSingleton_apply] using this
  refine ⟨h 1, ?_⟩
  calc a • h 1 = h (a • (1 : R)) := (map_smul h a 1).symm
    _ = h a := by rw [smul_eq_mul, mul_one]
    _ = x := hax

/-- **Over a left principal ideal ring, a divisible module satisfies Baer's criterion.**  Every
left ideal is `R a`; for `a ≠ 0` pick `y` with `a • y = f a` and extend by `r ↦ r • y`. -/
theorem baer_of_forall_exists_smul_eq [IsPrincipalIdealRing R]
    (h : ∀ a : R, a ≠ 0 → ∀ x : Q, ∃ y : Q, a • y = x) : Module.Baer R Q := by
  intro I f
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [ha] at hx
      simpa [Submodule.span_zero_singleton] using hx
    subst hx0
    simp only [LinearMap.zero_apply]
    exact (map_zero f).symm
  · have hamem : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
    obtain ⟨y, hy⟩ := h a ha0 (f ⟨a, hamem⟩)
    refine ⟨LinearMap.toSpanSingleton R Q y, fun x hx => ?_⟩
    rw [ha] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change (r • a) • y = f (r • (⟨a, hamem⟩ : I))
    rw [map_smul, ← hy, smul_eq_mul, mul_smul]

end Divisible

section Villamayor

variable {R : Type u} [Ring R]

/-- **Villamayor's criterion, the direction `P_75 ⟹ simple modules are injective`.**

If the radical of every left `R`-module vanishes (the `P_75` spelling of "left V ring") then every
simple cyclic left module `R ⧸ 𝔪` satisfies Baer's criterion, hence — by
`Module.Baer.injective` — is injective.  With
`DartLean.sInf_coatoms_eq_bot_of_baer_quotient` (the converse, in
`DartLean/Slop/Socle/VRingSimpleInjective.lean`) this identifies the two standard definitions of a left
V ring.

The proof is the classical one.  Given `f : I →ₗ[R] R ⧸ 𝔪` nonzero on some `x ∈ I`, the image of
`ker f` in `R` is a left ideal missing `x`, so `exists_isMaximal_notMem_of_vRing` supplies a
maximal left ideal `M ⊇ ker f` with `x ∉ M`.  Then `I ⊓ M ≤ ker f` (otherwise `f (I ⊓ M) = R ⧸ 𝔪`
by simplicity and `x` would be pushed into `M`) and `I ⊔ M = ⊤` by maximality.  Writing `1 = a + m`
the extension is simply `r ↦ r • f a`: for `b ∈ I`, `b = b a + b m` with `b m ∈ I ⊓ M ≤ ker f`. -/
theorem baer_quotient_of_vRing
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    {J : Ideal R} (hJ : J.IsMaximal) : Module.Baer R (R ⧸ J) := by
  have hsimple : IsSimpleModule R (R ⧸ J) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ)
  intro I f
  by_cases hf : ∀ (x : R) (hx : x ∈ I), f ⟨x, hx⟩ = 0
  · exact ⟨0, fun x hx => by simp [hf x hx]⟩
  push Not at hf
  obtain ⟨x, hxI, hfx⟩ := hf
  set K : Ideal R := Submodule.map I.subtype (LinearMap.ker f) with hKdef
  have hmemK : ∀ z : R, z ∈ K ↔ ∃ hz : z ∈ I, f ⟨z, hz⟩ = 0 := by
    intro z
    constructor
    · rintro ⟨⟨w, hw⟩, hwk, rfl⟩
      exact ⟨hw, hwk⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨⟨z, hz⟩, hz0, rfl⟩
  have hxK : x ∉ K := by
    rw [hmemK]
    rintro ⟨hz, hz0⟩
    exact hfx hz0
  obtain ⟨M, hMmax, hKM, hxM⟩ := exists_isMaximal_notMem_of_vRing hV K hxK
  have hIM : ∀ (b : R) (hb : b ∈ I), b ∈ M → f ⟨b, hb⟩ = 0 := by
    intro b hb hbM
    by_contra hfb
    have hspan : Submodule.span R {f ⟨b, hb⟩} = ⊤ :=
      (hsimple.eq_bot_or_eq_top _).resolve_left (by
        simpa [Submodule.span_singleton_eq_bot] using hfb)
    obtain ⟨r, hr⟩ : ∃ r : R, r • f ⟨b, hb⟩ = f ⟨x, hxI⟩ :=
      Submodule.mem_span_singleton.mp (by rw [hspan]; exact Submodule.mem_top)
    have hmem : x - r * b ∈ I := I.sub_mem hxI (I.mul_mem_left r hb)
    have hsub : x - r * b ∈ K := by
      rw [hmemK]
      refine ⟨hmem, ?_⟩
      have hval : (⟨x - r * b, hmem⟩ : I) = ⟨x, hxI⟩ - r • (⟨b, hb⟩ : I) := rfl
      rw [hval, map_sub, map_smul, hr, sub_self]
    have hxmem : x ∈ M := by
      have := M.add_mem (hKM hsub) (M.mul_mem_left r hbM)
      simpa using this
    exact hxM hxmem
  have hsup : I ⊔ M = ⊤ := by
    refine (Ideal.isMaximal_def.mp hMmax).2 _ (lt_of_le_of_ne le_sup_right ?_)
    intro hEq
    exact hxM (hEq ▸ (le_sup_left : I ≤ I ⊔ M) hxI)
  obtain ⟨a, ha, m, hm, ham⟩ :=
    Submodule.mem_sup.mp (hsup ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)))
  refine ⟨LinearMap.toSpanSingleton R (R ⧸ J) (f ⟨a, ha⟩), fun b hb => ?_⟩
  have hbdecomp : b = b * a + b * m := by rw [← mul_add, ham, mul_one]
  have hba : b * a ∈ I := I.mul_mem_left b ha
  have hbmeq : b * m = b - b * a := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hbdecomp.symm
  have hbmI : b * m ∈ I := by rw [hbmeq]; exact I.sub_mem hb hba
  have hbmM : b * m ∈ M := M.mul_mem_left b hm
  have hzero : f ⟨b * m, hbmI⟩ = 0 := hIM _ hbmI hbmM
  have hval : (⟨b, hb⟩ : I) = b • (⟨a, ha⟩ : I) + ⟨b * m, hbmI⟩ :=
    Subtype.ext (by simpa [smul_eq_mul] using hbdecomp)
  rw [hval, map_add, map_smul, hzero, add_zero]
  simp [LinearMap.toSpanSingleton_apply]

end Villamayor

section VDomain

variable {R : Type u} [Ring R]

/-- **In a left principal ideal domain `R p` is a maximal left ideal for every atom `p`.**

The converse (`DartLean.exists_irreducible_span_eq_of_isMaximal`) is in
`DartLean/Slop/Divisibility/PIDAtomic.lean`; Mathlib's `PrincipalIdealRing.isMaximal_of_irreducible` is
commutative-only. -/
theorem isMaximal_span_singleton_of_irreducible [IsDomain R] [IsPrincipalIdealRing R] {p : R}
    (hp : Irreducible p) : (Ideal.span ({p} : Set R)).IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop => hp.not_isUnit (span_singleton_eq_top_iff_isUnit.mp htop), ?_⟩
  intro I hI
  obtain ⟨q, hq⟩ := Submodule.IsPrincipal.principal I
  have hpI : p ∈ I := hI.le (Submodule.mem_span_singleton_self p)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hq ▸ hpI)
  have hpbq : p = b * q := by simpa [smul_eq_mul] using hb.symm
  rcases hp.isUnit_or_isUnit hpbq with hu | hu
  · exfalso
    obtain ⟨u, rfl⟩ := hu
    have hqmem : q ∈ Ideal.span ({p} : Set R) :=
      Submodule.mem_span_singleton.mpr ⟨(↑u⁻¹ : R), by
        rw [hpbq, smul_eq_mul, ← mul_assoc]
        simp⟩
    have hle : I ≤ Ideal.span ({p} : Set R) := by
      rw [hq, Ideal.span_le, Set.singleton_subset_iff]
      exact hqmem
    exact hI.ne (le_antisymm hI.le hle)
  · rw [hq]
    exact span_singleton_eq_top_iff_isUnit.mpr hu

/-- **[JLL09] Thm. 3.2, (ii) ⟹ (iii)** (p. 4), for one atom: over a left principal ideal domain
that is a left V ring, `R = R p + g R` for every atom `p` and every `g ≠ 0`.

`R p` is a maximal left ideal, so `R ⧸ R p` is simple, hence injective (V ring), hence divisible
(domain); and divisibility of `R ⧸ R p` by `g` says exactly that every `c : R` is `u p + g v`. -/
theorem isFullSum_of_vRing [IsDomain R] [IsPrincipalIdealRing R]
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥)
    {p g : R} (hp : Irreducible p) (hg : g ≠ 0) : IsFullSum p g := by
  intro c
  have hB : Module.Baer R (R ⧸ Ideal.span ({p} : Set R)) :=
    baer_quotient_of_vRing hV (isMaximal_span_singleton_of_irreducible hp)
  obtain ⟨y, hy⟩ := exists_smul_eq_of_baer hB hg
    (Submodule.Quotient.mk (p := Ideal.span ({p} : Set R)) c)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hmem : c - g * v ∈ Ideal.span ({p} : Set R) := by
    refine (Submodule.Quotient.eq _).mp ?_
    rw [← hy, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨u, v, ?_⟩
  have hup : u * p = c - g * v := by simpa [smul_eq_mul] using hu
  rw [hup]
  abel

/-- **[JLL09] Thm. 3.2, (ii) ⟹ (iv)** (p. 4): a left V ring that is a left principal ideal domain
and is atomic satisfies `R f + g R = R` for all nonzero `f, g`.

Atomicity is a hypothesis rather than an instance because the application at `Rᵐᵒᵖ` gets it from
`Rᵐᵒᵖᵐᵒᵖ`; `DartLean.isAtomicRing_of_isPrincipalIdealRing_op` discharges it for a two-sided
principal ideal domain. -/
theorem hasFullSums_of_vRing [IsDomain R] [IsPrincipalIdealRing R] (hat : IsAtomicRing R)
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥) :
    HasFullSums R :=
  hasFullSums_of_irreducible hat fun _ _ hp hg => isFullSum_of_vRing hV hp hg

/-- **[JLL09] Thm. 3.2, (iv) ⟹ (ii)** (p. 4): a left principal ideal domain with `R f + g R = R`
for all nonzero `f, g` is a left V ring.

Over a left PID every left ideal is `R a`, so `R = R p + a R` for `R p = 𝔪` maximal says that
`R ⧸ 𝔪` is divisible, which *is* Baer's criterion there; `sInf_coatoms_eq_bot_of_baer_quotient`
turns "every `R ⧸ 𝔪` is Baer" into the `P_75` spelling.  The degenerate branch `𝔪 = ⊥` is not
covered by (iv) (which needs `p ≠ 0`) and is handled directly: if `⊥` is a maximal left ideal then
every nonzero `a` generates `⊤`, i.e. `R` is a division ring. -/
theorem sInf_coatoms_eq_bot_of_hasFullSums [IsDomain R] [IsPrincipalIdealRing R]
    (h : HasFullSums R) (M : Type v) [AddCommGroup M] [Module R M] :
    sInf {N : Submodule R M | IsCoatom N} = ⊥ := by
  refine sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ => ?_) M
  refine baer_of_forall_exists_smul_eq fun a ha x => ?_
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal J
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  by_cases hp0 : p = 0
  · -- `J = ⊥` is maximal, so `R` is a division ring.
    have hJbot : J = ⊥ := by
      rw [hp, hp0]
      simp
    have hlt : J < Ideal.span ({a} : Set R) := by
      rw [hJbot]
      refine lt_of_le_of_ne bot_le fun hEq => ha ?_
      have : a ∈ (⊥ : Ideal R) := by
        rw [hEq]
        exact Submodule.mem_span_singleton_self a
      simpa using this
    obtain ⟨u, hu⟩ :=
      span_singleton_eq_top_iff_isUnit.mp ((Ideal.isMaximal_def.mp hJ).2 _ hlt)
    refine ⟨Submodule.Quotient.mk ((↑u⁻¹ : R) * c), ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← mul_assoc, ← hu]
    simp
  · obtain ⟨u, v, huv⟩ := h p a hp0 ha c
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [hp]
    refine Submodule.mem_span_singleton.mpr ⟨-u, ?_⟩
    rw [smul_eq_mul, huv, neg_mul]
    abel

end VDomain

section Corollary

variable (R : Type u) [Ring R]

/-- **[JLL09] Corollary 3.3**, with the `atomic` hypothesis discharged: *a left and right
principal ideal domain is a left V-domain iff it is a right V-domain.*

Run (ii) ⟹ (iv) at `R`, transport with the `ᵐᵒᵖ`-invariance of (iv)
(`DartLean.hasFullSums_op_iff`), run (iv) ⟹ (ii) at `Rᵐᵒᵖ` — and symmetrically.  Atomicity, which
[JLL09] assume, is automatic for a two-sided principal ideal domain
(`DartLean.isAtomicRing_of_isPrincipalIdealRing_op`); it is *not* redundant in their Theorem 3.2,
whose hypothesis is only an atomic *left* PID, since a left PID need not have ACC on principal
right ideals. -/
theorem P_75_left_iff_right_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R]
    [IsPrincipalIdealRing Rᵐᵒᵖ] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M], sInf {N : Submodule R M | IsCoatom N} = ⊥) ↔
      (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        sInf {N : Submodule Rᵐᵒᵖ M | IsCoatom N} = ⊥) := by
  have : IsPrincipalIdealRing Rᵐᵒᵖᵐᵒᵖ :=
    IsPrincipalIdealRing.of_surjective (RingEquiv.opOp R).toRingHom (RingEquiv.opOp R).surjective
  constructor
  · intro hV
    exact sInf_coatoms_eq_bot_of_hasFullSums
      (hasFullSums_op_iff.mpr (hasFullSums_of_vRing isAtomicRing_of_isPrincipalIdealRing_op hV))
  · intro hV
    exact sInf_coatoms_eq_bot_of_hasFullSums
      (hasFullSums_op_iff.mp
        (hasFullSums_of_vRing (R := Rᵐᵒᵖ) isAtomicRing_of_isPrincipalIdealRing_op hV))

end Corollary

end DartLean
