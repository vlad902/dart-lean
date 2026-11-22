module

public import DartLean.RingProperties.P_4.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.RingTheorems.T_30

@[expose] public section

universe u

namespace DartLean

/-! # `T_101058` — prime ∧ FPF (L) ∧ max (L) ⟹ simple Artinian

**Proof.**  Let `R` be prime, left FPF and left max.
1. `R` is left Goldie: a prime ring is semiprime with no nontrivial central idempotents, and a
   semiprime left FPF ring without infinite orthogonal families of central idempotents is left
   Goldie (Faith–Page 3.4(1) + 3.16, `FPFGoldie.P_86_left_and_right_of_fpf`).  So the regular
   elements form a left Ore set and `Q = Qˡ_cl(R)` exists (Goldie's theorem, `Goldie.exists_ore`).
2. `Q` is a nonzero left `R`-module, so (left max) it has a maximal submodule `N`; `S = Q ⧸ N` is
   a simple left module.  `S` is faithful: its annihilator `P` is a two-sided ideal, and if
   `P ≠ 0` it is an essential left ideal (prime ring), hence contains a regular `c` (Goldie);
   but `c` is a unit of `Q`, so `c S = S ≠ 0`.
3. Left FPF: the cyclic faithful module `S` is a generator, so `R` is a quotient of `Sⁿ`, hence a
   semisimple left module (Faith–Page, *FPF Ring Theory*, Prop. 2.8, mirrored: a left primitive
   left FPF ring is semisimple).  A semisimple prime nonzero ring is simple Artinian
   (`T_214Aux`).

The informal sketch this rule came with went through left boundedness and a minimal left ideal;
step 3 replaces that (a faithful simple module over a left FPF ring is a generator).  Only the
maximal submodule of the single module `Q` is used.

**Extra hypothesis: `[Nontrivial R]`.**  This repo's elementwise `P_9` holds in the zero ring,
which is not simple; DaRT's rings are nonzero.

**Citation.**  None: Faith–Page, *FPF Ring Theory* (LMS Lecture Note Series 88, 1984) and the
other held FPF sources were searched for a statement combining FPF with the max condition.  Only
step 3 is in the literature (FP Prop. 2.8); steps 1–2 (that `R` is left primitive) are this
project's.
-/

namespace PrimeFPFMax

open OreLocalization

variable {R : Type u} [Ring R]

/-- **Prime ∧ left FPF ∧ left max ⟹ semisimple.** -/
theorem isSemisimpleRing [Nontrivial R] (h9 : P_9 R) (h79 : P_79.{u}.left R)
    (h148 : P_148.{u}.left R) : IsSemisimpleRing R := by
  have hsp : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := fun a ha =>
    Goldie.semiprime_of_prime h9 a ha
  obtain ⟨hdim, hacc⟩ := (FPFGoldie.P_86_left_and_right_of_fpf hsp h79
    (FPFGoldie.noInfCentralOrth_of_P_38 (DartLean.T_30 h9))).1
  have hns : IsLeftNonsingular R := Goldie.isLeftNonsingular_of_semiprime hsp hacc
  let _ : OreSet (nonZeroDivisors R) :=
    { ore_right_cancel := fun r₁ r₂ s hs => by
        refine ⟨1, ?_⟩
        have hzero : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
        rw [sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ hzero)]
      oreNum := fun r s => (Goldie.exists_ore hsp hacc hdim r s).choose_spec.choose
      oreDenom := fun r s => (Goldie.exists_ore hsp hacc hdim r s).choose
      ore_eq := fun r s => (Goldie.exists_ore hsp hacc hdim r s).choose_spec.choose_spec }
  let Q := OreLocalization (nonZeroDivisors R) R
  have hsmul : ∀ (r : R) (q : Q), r • q = GoldieQuotient.ι r * q := fun r q => by
    rw [← oreDiv_one_smul, smul_eq_mul]
    rfl
  have : Nontrivial Q := GoldieQuotient.ι_injective.nontrivial
  obtain ⟨N, hN⟩ := h148 Q inferInstance
  have : IsSimpleModule R (Q ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  -- the annihilator of `Q ⧸ N` is zero
  have hfaith : FaithfulSMul R (Q ⧸ N) := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    let I : Ideal R :=
      { carrier := {x | ∀ m : Q ⧸ N, x • m = 0}
        add_mem' := fun {x y} hx hy m => by rw [add_smul, hx m, hy m, add_zero]
        zero_mem' := fun m => zero_smul R m
        smul_mem' := fun r x hx m => by rw [smul_eq_mul, mul_smul, hx m, smul_zero] }
    have hI : r₁ - r₂ ∈ I := fun m => by rw [sub_smul, h m, sub_self]
    by_contra hne
    have hIne : I ≠ ⊥ := fun h0 => hne (sub_eq_zero.mp (by
      have := hI; rw [h0, Submodule.mem_bot] at this; exact this))
    have hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I := fun a ha r m => by
      rw [mul_smul, ha]
    obtain ⟨c, hcI, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsp hns hdim
      (Goldie.isEssential_of_prime h9 hIr hIne)
    obtain ⟨q, hq⟩ : ∃ q : Q, q ∉ N := by
      by_contra! hall
      exact hN.1 (eq_top_iff.mpr fun q _ => hall q)
    obtain ⟨u, hu⟩ := GoldieQuotient.isUnit_ι ⟨c, hc⟩
    have hq' : c • ((u⁻¹ : Qˣ) * q) = q := by
      rw [hsmul, ← mul_assoc]
      change GoldieQuotient.ι c * _ * q = q
      rw [← hu, Units.mul_inv, one_mul]
    apply hq
    rw [← Submodule.Quotient.mk_eq_zero, ← hq', Submodule.Quotient.mk_smul]
    exact hcI _
  obtain ⟨n, f, hf⟩ := h79 (Q ⧸ N) inferInstance hfaith
  exact IsSemisimpleModule.of_surjective f hf

end PrimeFPFMax

open PrimeFPFMax in
/-- **T_101058** (side codes `0 ∧ 2 ∧ 2 ⟹ 0`): a prime, left FPF, left max (nonzero) ring is simple
Artinian. -/
@[dart_ring_theorem]
theorem T_101058 {R : Type u} [Ring R] [Nontrivial R] :
    P_9 R ∧ P_79.{u}.left R ∧ P_148.{u}.left R → P_4 R := by
  rintro ⟨h9, h79, h148⟩
  have := isSemisimpleRing h9 h79 h148
  exact ⟨T_214Aux.isSimpleRing_of_prime h9, inferInstance⟩

/-- **T_101058, mirror** (side codes `0 ∧ 3 ∧ 3 ⟹ 0`), by `T_101058` at `Rᵐᵒᵖ`. -/
theorem T_101058_right {R : Type u} [Ring R] [Nontrivial R] :
    P_9 R ∧ P_79.{u}.right R ∧ P_148.{u}.right R → P_4 R := by
  rintro ⟨h9, h79, h148⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_4).mpr
    (T_101058 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_9).mp h9, h79, h148⟩)

end DartLean
