module

public import DartLean.Slop.FPF.PageSemiperfectFPF
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_91.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101248` — semiperfect ∧ FPF (R) ∧ Kasch (R) ⟹ dual (R)

`0:25 ∧ 3:79 ∧ 3:81 ⟹ 3:91`.

**Strengthening.**  The informal row was *serial (L) ∧ FPF (R) ∧ Kasch (R) ⟹ serial (R)*
(`2:77 ∧ 3:79 ∧ 3:81 ⟹ 3:77`).  Its proof needed the left serial hypothesis only for
semiperfectness and for the chain of left annihilators of elements of each `eᵢR`; the FPF and Kasch
hypotheses in fact give that **every right ideal is a right annihilator** (right dual,
`PROP_000091`).  Together with the existing rules *serial (L) ⟹ semiperfect*, *dual (R) ⟹
P-injective (L)* and `T_100871` (*serial (L) ∧ P-injective (L) ⟹ serial (R)*) this recovers the
original row, which is therefore subsumed.  No Morita reduction to a basic ring and none of
Camillo's lemmas (Comm. Algebra 17 (1989) 1951–1954) are needed.

**Proof** (left-handed, `FPFKaschDual.P_91_left`; the theorem is its mirror).  Let `R` be
semiperfect, left FPF and left Kasch, `B` a left ideal and `a ∉ B`.  We find `y` with `B y = 0`
and `a y ≠ 0`, so `a ∉ l(r(B))`.

1. `T = {x | x a ∈ B}` is a proper left ideal (`1 ∉ T`), so `T ⊆ 𝔪` for a maximal left ideal
   `𝔪`.  Left Kasch embeds the simple module `R/𝔪` in `R`; the image `u ≠ 0` of `1 + 𝔪` has
   `𝔪 u = 0`, hence `T u = 0`.
2. `φ : R a + B → R`, `x a + b ↦ x u`, is well defined (`x a + b = 0` puts `x ∈ T`), with
   `φ(a) = u` and `φ(B) = 0`.  Extend it (Baer) to `R → E`, `E` the injective hull of `ₗR`:
   `φ(z) = z c` for some `c ∈ E`.
3. **Page's theorem** (S. S. Page, *Semiperfect FPF rings*, Proc. AMS 89 (1983), Thm 2.1;
   `PageFPF.exists_eq_span_singleton`): the f.g. module `R + R c` between `R` and `E` is `R d`
   with `x d = 0 ⟹ x = 0`.  Write `c = y d`.  Then `(b y) d = b c = 0`, so `b y = 0` for
   `b ∈ B`, and `(a y) d = a c = u ≠ 0`, so `a y ≠ 0`.

**Citation.**  None for the rule: this project's own proof (Page 1983 Thm 2.1 is the only input,
and is itself formalized).  A search of DaRT's publications and the held FPF literature
(Faith–Page, *FPF Ring Theory* (1984); Faticoni, *Semi-perfect FPF rings and applications* (1987);
Camillo (1989)) found no statement of it.  Faticoni 1987 Thm 5.1 (c) ⟹ (a) claims the much
stronger *semiperfect ∧ right FPF ∧ right Kasch ⟹ right PF*, which is false (`docs/errata.md`,
Dubrovin's chain ring `R_100365`); that ring is right dual, as this theorem shows. -/

namespace FPFKaschDual

variable {R : Type u} [Ring R]

/-- **Core.**  Over a semiperfect, left FPF, left Kasch ring, an element outside a left ideal `B`
is separated from `B` by a right multiplier: `B y = 0 ≠ a y`. -/
theorem exists_mul_eq_zero_ne_zero (h25 : P_25 R) (h79 : P_79.{u}.left R)
    (h81 : P_81.{u}.left R) (B : Ideal R) {a : R} (ha : a ∉ B) :
    ∃ y : R, (∀ b ∈ B, b * y = 0) ∧ a * y ≠ 0 := by
  -- Step 1: the annihilated simple module.
  set T : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R a) B with hTdef
  have hmemT : ∀ x, x ∈ T ↔ x * a ∈ B := fun x => by
    simp [hTdef]
  have hT : T ≠ ⊤ := fun h => ha (by simpa using (hmemT 1).mp (h ▸ Submodule.mem_top))
  obtain ⟨𝔪, h𝔪, hT𝔪⟩ := Ideal.exists_le_maximal T hT
  have hsimple : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr h𝔪.out
  obtain ⟨I, -, ⟨g⟩⟩ := h81 (R ⧸ 𝔪) hsimple
  set u : R := (g (Submodule.Quotient.mk 1) : R) with hudef
  have hu0 : u ≠ 0 := by
    intro h
    have h1 : g (Submodule.Quotient.mk 1) = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h1
    exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hmu : ∀ x ∈ 𝔪, x * u = 0 := by
    intro x hx
    have : g (x • Submodule.Quotient.mk 1) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero 𝔪).mpr hx, map_zero]
    rw [map_smul] at this
    simpa [hudef] using congrArg Subtype.val this
  -- Step 2: the partial map and its extension into the injective hull.
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have : Module.Baer R E := Module.Baer.of_injective hι.injective_module
  set π : R × B →ₗ[R] R :=
    LinearMap.toSpanSingleton R R a ∘ₗ LinearMap.fst R R B + B.subtype ∘ₗ LinearMap.snd R R B
    with hπdef
  have hπ : ∀ z : R × B, π z = z.1 * a + z.2 := fun z => by simp [hπdef, smul_eq_mul]
  set ψ : R × B →ₗ[R] E := ι ∘ₗ LinearMap.toSpanSingleton R R u ∘ₗ LinearMap.fst R R B
    with hψdef
  have hψ : ∀ z : R × B, ψ z = ι (z.1 * u) := fun z => by simp [hψdef, smul_eq_mul]
  have hker : LinearMap.ker π ≤ LinearMap.ker ψ := by
    intro z hz
    rw [LinearMap.mem_ker, hπ] at hz
    rw [LinearMap.mem_ker, hψ]
    have hzT : z.1 ∈ T := by
      rw [hmemT, eq_neg_of_add_eq_zero_left hz]
      exact B.neg_mem z.2.property
    rw [hmu z.1 (hT𝔪 hzT), map_zero]
  set φ : LinearMap.range π →ₗ[R] E :=
    (LinearMap.ker π).liftQ ψ hker ∘ₗ (π.quotKerEquivRange).symm.toLinearMap with hφdef
  have hφ : ∀ z : R × B, φ ⟨π z, LinearMap.mem_range_self π z⟩ = ψ z := by
    intro z
    have : (π.quotKerEquivRange).symm ⟨π z, LinearMap.mem_range_self π z⟩ =
        Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [hφdef, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this,
      Submodule.liftQ_apply]
  obtain ⟨φ', hφ'⟩ := this (LinearMap.range π) φ
  set c : E := φ' 1 with hcdef
  have hext : ∀ z : R × B, (π z) • c = ι (z.1 * u) := by
    intro z
    rw [hcdef, ← map_smul, smul_eq_mul, mul_one, hφ' _ (LinearMap.mem_range_self π z), hφ, hψ]
  have hac : a • c = ι u := by
    simpa [hπ] using hext (1, 0)
  have hbc : ∀ b ∈ B, b • c = 0 := by
    intro b hb
    simpa [hπ] using hext (0, ⟨b, hb⟩)
  -- Step 3: Page's theorem.
  set N : Submodule R E := Submodule.span R {ι 1, c} with hNdef
  have hNfg : N.FG := Submodule.fg_span (Set.toFinite _)
  have hle : LinearMap.range ι ≤ N := by
    rintro _ ⟨r, rfl⟩
    rw [show ι r = r • ι 1 by rw [← map_smul, smul_eq_mul, mul_one]]
    exact N.smul_mem r (Submodule.subset_span (Set.mem_insert _ _))
  obtain ⟨d, -, hNd, hd⟩ := PageFPF.exists_eq_span_singleton h25 h79 hι.injective_map
    hι.essential_range hNfg hle
  have hcN : c ∈ Submodule.span R {d} :=
    hNd ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hcN
  refine ⟨y, fun b hb => hd _ ?_, fun h => hu0 (hι.injective_map ?_)⟩
  · rw [mul_smul, hy, hbc b hb]
  · rw [map_zero, ← hac, ← hy, ← mul_smul, h, zero_smul]

/-- **Semiperfect ∧ left FPF ∧ left Kasch ⟹ left dual**: every left ideal is a left
annihilator. -/
theorem P_91_left (h25 : P_25 R) (h79 : P_79.{u}.left R) (h81 : P_81.{u}.left R) :
    P_91.left R := by
  intro B
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  by_contra hxB
  obtain ⟨y, hy, hxy⟩ := exists_mul_eq_zero_ne_zero h25 h79 h81 B hxB
  exact hxy (hx y hy)

end FPFKaschDual

variable {R : Type u} [Ring R]

/-- **T_101248** (`0:25 ∧ 3:79 ∧ 3:81 ⟹ 3:91`): *a semiperfect, right FPF, right Kasch ring is
right dual* (every right ideal is a right annihilator). -/
@[dart_ring_theorem]
theorem T_101248 : P_25 R ∧ P_79.{u}.right R ∧ P_81.{u}.right R → P_91.right R :=
  fun ⟨h25, h79, h81⟩ => FPFKaschDual.P_91_left (R := Rᵐᵒᵖ) (P_25.symmetric h25) h79 h81

/-- **T_101248, mirror** (`0:25 ∧ 2:79 ∧ 2:81 ⟹ 2:91`): *a semiperfect, left FPF, left Kasch ring
is left dual.* -/
theorem T_101248_left : P_25 R ∧ P_79.{u}.left R ∧ P_81.{u}.left R → P_91.left R :=
  fun ⟨h25, h79, h81⟩ => FPFKaschDual.P_91_left h25 h79 h81

end DartLean
