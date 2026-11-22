module

public import DartLean.Slop.Rings.R_146.Torch
public import DartLean.Slop.Valuation.HahnMaximal
public import DartLean.Slop.Valuation.Torch
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-!
# Facchini's extension over a maximal valuation ring is a maximal valuation ring

For a valuation subring `V` of a field `F` of characteristic `p` in which every element has a
`p`-th root, put `T_V = {(x, y) ∈ W₂(F) : x ∈ V} ⧸ {(0, y) : y ∈ M_V}` (`TV V`).  This is the
localization of Facchini's torch ring `RING_000146` at its maximal ideal over `M₁ ∩ S`, and
Facchini (*On the structure of torch rings*, Rocky Mountain J. Math. **13** (1983), §1, proof of
the Lemma, p. 425) asserts it is a maximal valuation ring because `V` is maximal and `F ⧸ M_V`
is linearly compact.  This file proves it:

* `TV V` is local (`isLocalRing_TV`) and Bézout, hence uniserial (`isUniserial_TV`);
* if `V` is maximal, so is `TV V` (`isMaximalValuationRing_TV`).  The congruence argument is
  Shores–Wiegand's (*Rings whose f.g. modules are direct sums of cyclics*, J. Algebra **32**
  (1974), Ex. 4.5), which needs no splitting: congruences modulo ideals `⊇ P` are solved in `V`,
  and the rest, translated into `P ≅ F ⧸ M_V`, by `solve_submodule_system` — linear compactness
  of the `V`-module `F ⧸ M_V`, reduced to that of `V` by rescaling.
-/

universe u

namespace DartLean

namespace R_146.Torch

open R_146

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]

section Valuation

variable (V : ValuationSubring F)

omit hp [CharP F p] in
theorem nonunits_smul_mem :
    ∀ s ∈ V.toSubring, ∀ y ∈ V.nonunits.toAddSubgroup, s * y ∈ V.nonunits.toAddSubgroup := by
  intro s hs y hy
  change s * y ∈ V.nonunits
  change y ∈ V.nonunits at hy
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  calc V.valuation s * V.valuation y ≤ 1 * V.valuation y :=
        mul_le_mul_left ((V.valuation_le_one_iff s).2 hs) _
    _ < 1 := by rwa [one_mul]

/-- `T_V = {(x, y) : x ∈ V} ⧸ {(0, y) : y ∈ M_V}`. -/
abbrev TV : Type u :=
  TorchRing (p := p) V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V)

/-- `↥V ≅ ↥V.toSubring` (the same set). -/
def subringEquiv : V ≃+* V.toSubring where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance isBezout_toSubring : IsBezout V.toSubring :=
  IsBezout.of_bijective ((subringEquiv V : V →+* V.toSubring)) (subringEquiv V).bijective

variable {V}

omit [CharP F p] in
/-- `p`-th roots of elements of `V` stay in `V` (a valuation ring is integrally closed). -/
theorem exists_pow_eq_of_mem (hroot : ∀ x : F, ∃ r : F, r ^ p = x) {s : F} (hs : s ∈ V) :
    ∃ t ∈ V, t ^ p = s := by
  obtain ⟨r, hr⟩ := hroot s
  refine ⟨r, (V.valuation_le_one_iff r).1 ?_, hr⟩
  have hs' := (V.valuation_le_one_iff s).2 hs
  rw [← hr, map_pow] at hs'
  exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 hs'

omit [CharP F p] in
/-- Cyclic `V`-submodules of `F ⧸ M_V` are comparable (twisted by Frobenius, using `p`-th
roots). -/
theorem cycComparable_V (hroot : ∀ x : F, ∃ r : F, r ^ p = x) :
    CycComparable (p := p) V.toSubring V.nonunits.toAddSubgroup := by
  intro y y'
  rcases eq_or_ne y 0 with rfl | hy
  · right
    refine ⟨0, V.toSubring.zero_mem, ?_⟩
    rw [zero_pow hp.out.ne_zero, zero_mul, sub_zero]
    exact zero_mem _
  rcases V.mem_or_inv_mem (y' / y) with h | h
  · obtain ⟨t, ht, htp⟩ := exists_pow_eq_of_mem hroot h
    refine Or.inl ⟨t, ht, ?_⟩
    rw [htp, div_mul_cancel₀ _ hy, sub_self]; exact zero_mem _
  · rw [inv_div] at h
    rcases eq_or_ne y' 0 with rfl | hy'
    · -- then `y / y' = 0⁻¹`-free: `y/0 = 0 ∈ V`, but also `y' / y = 0 ∈ V`
      refine Or.inl ⟨0, V.toSubring.zero_mem, ?_⟩
      rw [zero_pow hp.out.ne_zero, zero_mul, sub_zero]; exact zero_mem _
    obtain ⟨t, ht, htp⟩ := exists_pow_eq_of_mem hroot h
    refine Or.inr ⟨t, ht, ?_⟩
    rw [htp, div_mul_cancel₀ _ hy', sub_self]; exact zero_mem _

omit hp [CharP F p] in
theorem isUnit_of_valuation_eq_one {s : V.toSubring} (hs : V.valuation (s : F) = 1) :
    IsUnit s := by
  have hs0 : (s : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hs; exact zero_ne_one hs
  refine isUnit_iff_exists_inv.2 ⟨⟨(s : F)⁻¹, (V.valuation_le_one_iff _).1 ?_⟩, Subtype.ext ?_⟩
  · rw [map_inv₀, hs, inv_one]
  · simp [hs0]

theorem isLocalRing_TV : IsLocalRing (TV (p := p) V) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  set s := piS _ _ _ x
  by_cases hs : V.valuation (s : F) < 1
  · right
    refine isUnit_of_isUnit_piS (isUnit_of_valuation_eq_one ?_)
    rw [map_sub, map_one]
    change V.valuation (1 - (s : F)) = 1
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg, map_one]),
      map_one]
  · left
    exact isUnit_of_isUnit_piS (isUnit_of_valuation_eq_one
      (le_antisymm ((V.valuation_le_one_iff _).2 s.property) (not_lt.1 hs)))

theorem isUniserial_TV (hroot : ∀ x : F, ∃ r : F, r ^ p = x) :
    Torch.IsUniserial (TV (p := p) V) := by
  have := isLocalRing_TV (p := p) (V := V)
  have : IsBezout (TV (p := p) V) := isBezout (cycComparable_V hroot)
  have := Torch.preValuationRing_of_isLocalRing (A := TV (p := p) V)
  exact Torch.IsUniserial.of_preValuationRing _

omit hp [CharP F p] in
/-- **Linear compactness of `F` modulo a chain of `V`-submodules** (maximal `V`): a pairwise
soluble system `z ≡ yᵢ mod Aᵢ` with the `Aᵢ` totally ordered has a solution.  If some `A_{i₁}`
is proper, it lies in `f V` for any `f ∉ A_{i₁}`, and dividing by `f` turns the subsystem below
`A_{i₁}` into a system of congruences in `V`. -/
theorem solve_submodule_system (hV : Torch.IsMaximalCongruence V.toSubring) {ι : Type u}
    (A : ι → Submodule V.toSubring F) (y : ι → F) (htot : ∀ i j, A i ≤ A j ∨ A j ≤ A i)
    (hpair : ∀ i j, y i - y j ∈ A i ⊔ A j) : ∃ z : F, ∀ i, z - y i ∈ A i := by
  classical
  have hsup : ∀ i j, y i - y j ∈ A i ∨ y i - y j ∈ A j := by
    intro i j
    rcases htot i j with h | h
    · right; rw [← sup_eq_right.mpr h]; exact hpair i j
    · left; rw [← sup_eq_left.mpr h]; exact hpair i j
  by_cases hall : ∀ i, A i = ⊤
  · exact ⟨0, fun i => by rw [hall i]; trivial⟩
  push Not at hall
  obtain ⟨i₁, hi₁⟩ := hall
  obtain ⟨f, hf⟩ : ∃ f, f ∉ A i₁ := by
    by_contra h; push Not at h; exact hi₁ (eq_top_iff.2 fun x _ => h x)
  have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ zero_mem _)
  have hdiv : ∀ a ∈ A i₁, a / f ∈ V := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_div]; exact V.zero_mem
    rcases V.mem_or_inv_mem (a / f) with h | h
    · exact h
    · exfalso
      rw [inv_div] at h
      refine hf ?_
      have : (⟨f / a, h⟩ : V.toSubring) • a ∈ A i₁ := Submodule.smul_mem _ _ ha
      rwa [Subring.smul_def, smul_eq_mul, Subtype.coe_mk, div_mul_cancel₀ _ ha0] at this
  -- the rescaled subsystem below `A i₁`
  let ι' := {i // A i ≤ A i₁}
  have hmem₁ : ∀ i : ι', y i.val - y i₁ ∈ A i₁ := fun i => by
    rcases hsup i.val i₁ with h | h
    · exact i.property h
    · exact h
  let zz : ι' → V.toSubring := fun i => ⟨(y i.val - y i₁) / f, hdiv _ (hmem₁ i)⟩
  let g : V.toSubring →ₗ[V.toSubring] F := LinearMap.toSpanSingleton V.toSubring F f
  have hg : ∀ a : V.toSubring, g a = (a : F) * f := fun a => rfl
  have hzz : ∀ i, ((zz i : V.toSubring) : F) = (y i.val - y i₁) / f := fun _ => rfl
  let B : ι' → Ideal V.toSubring := fun i => (A i.val).comap g
  have hpair' : ∀ i j : ι', zz i - zz j ∈ B i ⊔ B j := by
    intro i j
    have hgz : g (zz i - zz j) = y i.val - y j.val := by
      rw [hg]; push_cast; rw [hzz, hzz]; field_simp; ring
    rcases hsup i.val j.val with h | h
    · exact Ideal.mem_sup_left (show g (zz i - zz j) ∈ A i.val by rw [hgz]; exact h)
    · exact Ideal.mem_sup_right (show g (zz i - zz j) ∈ A j.val by rw [hgz]; exact h)
  obtain ⟨z, hz⟩ := hV ι' zz B hpair'
  have hsmall : ∀ i : ι', y i₁ + (z : F) * f - y i.val ∈ A i.val := by
    intro i
    have h := hz i
    change g (z - zz i) ∈ A i.val at h
    rw [hg] at h
    have : ((z - zz i : V.toSubring) : F) * f = y i₁ + (z : F) * f - y i.val := by
      push_cast; rw [hzz]; field_simp; ring
    rwa [this] at h
  refine ⟨y i₁ + (z : F) * f, fun i => ?_⟩
  by_cases hi : A i ≤ A i₁
  · exact hsmall ⟨i, hi⟩
  · have hle : A i₁ ≤ A i := (htot i i₁).resolve_left hi
    have h1 := hle (hsmall ⟨i₁, le_rfl⟩)
    have h2 : y i₁ - y i ∈ A i := by
      rcases hsup i₁ i with h | h
      · exact hle h
      · exact h
    have := add_mem h1 h2
    rwa [show y i₁ + (z : F) * f - y i₁ + (y i₁ - y i) = y i₁ + (z : F) * f - y i by ring] at this

/-- **`T_V` is a maximal valuation ring when `V` is.** -/
theorem isMaximalValuationRing_TV (hroot : ∀ x : F, ∃ r : F, r ^ p = x)
    (hV : Torch.IsMaximalValuationRing V) : Torch.IsMaximalValuationRing (TV (p := p) V) := by
  classical
  have hV' : Torch.IsMaximalCongruence V.toSubring :=
    (DartLean.Torch.IsMaximalValuationRing.of_ringEquiv' (subringEquiv V) hV).2
  have huni := isUniserial_TV (p := p) (V := V) hroot
  refine ⟨huni, fun ι r J hpair => ?_⟩
  set PP := P V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V) (p := p)
  set π := piS V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V) (p := p)
  by_cases hall : ∀ i, PP ≤ J i
  · have hpair' : ∀ i j, π (r i) - π (r j) ∈ (J i).map π ⊔ (J j).map π := by
      intro i j
      rw [← Ideal.map_sup, ← map_sub]
      exact Ideal.mem_map_of_mem _ (hpair i j)
    obtain ⟨x₀, hx₀⟩ := hV' ι (fun i => π (r i)) (fun i => (J i).map π) hpair'
    refine ⟨tau _ _ _ x₀, fun i => ?_⟩
    have h := hx₀ i
    rw [← piS_tau (M := V.nonunits.toAddSubgroup) (hM := nonunits_smul_mem V) x₀, ← map_sub,
      ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ piS_surjective] at h
    exact (sup_le le_rfl (hall i)) h
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  have hJ₀ : J i₀ ≤ PP := (huni (J i₀) PP).resolve_right hi₀
  have hsupJ : ∀ i j, J i ⊔ J j = J i ∨ J i ⊔ J j = J j := by
    intro i j
    rcases huni (J i) (J j) with h | h
    · exact Or.inr (sup_eq_right.2 h)
    · exact Or.inl (sup_eq_left.2 h)
  let ι' := {i // J i ≤ PP}
  have hmemP : ∀ i : ι', r i.val - r i₀ ∈ PP := fun i => by
    have := hpair i.val i₀
    rcases hsupJ i.val i₀ with h | h
    · rw [h] at this; exact i.property this
    · rw [h] at this; exact hJ₀ this
  choose y hy using fun i : ι' => mem_P.1 (hmemP i)
  let A : ι' → Submodule V.toSubring F := fun i =>
    { carrier := {z | nu V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V) (p := p) z ∈
        J i.val}
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, nu_add] at *; exact add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, nu_zero]; exact zero_mem _
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq] at *
        obtain ⟨t, ht, htp⟩ := exists_pow_eq_of_mem hroot c.property
        rw [Subring.smul_def, smul_eq_mul, ← htp,
          ← tau_mul_nu (S := V.toSubring) (M := V.nonunits.toAddSubgroup)
            (hM := nonunits_smul_mem V) ⟨t, ht⟩]
        exact (J i.val).mul_mem_left _ hz }
  have hA : ∀ i z, z ∈ A i ↔ nu V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V)
      (p := p) z ∈ J i.val := fun _ _ => Iff.rfl
  have htot : ∀ i j, A i ≤ A j ∨ A j ≤ A i := by
    intro i j
    rcases huni (J i.val) (J j.val) with h | h
    · exact Or.inl fun z hz => h hz
    · exact Or.inr fun z hz => h hz
  have hpairA : ∀ i j, y i - y j ∈ A i ⊔ A j := by
    intro i j
    have hnu : nu V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V) (p := p)
        (y i - y j) = r i.val - r j.val := by
      rw [nu_sub, ← hy, ← hy]; ring
    have := hpair i.val j.val
    rcases hsupJ i.val j.val with h | h
    · rw [h] at this
      exact Submodule.mem_sup_left ((hA _ _).2 (hnu ▸ this))
    · rw [h] at this
      exact Submodule.mem_sup_right ((hA _ _).2 (hnu ▸ this))
  obtain ⟨Y, hY⟩ := solve_submodule_system hV' A y htot hpairA
  refine ⟨r i₀ + nu _ _ _ Y, fun i => ?_⟩
  by_cases hi : J i ≤ PP
  · have h := (hA ⟨i, hi⟩ _).1 (hY ⟨i, hi⟩)
    rw [nu_sub, ← hy ⟨i, hi⟩] at h
    convert h using 1; ring
  · have hle : PP ≤ J i := (huni (J i) PP).resolve_left hi
    have h1 : nu V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V) (p := p) Y ∈ J i :=
      hle (nu_mem_P Y)
    have h2 : r i₀ - r i ∈ J i := by
      have := hpair i₀ i
      rwa [sup_eq_right.2 (hJ₀.trans hle)] at this
    convert add_mem h1 h2 using 1; ring

theorem isAlmostMaximalValuationRing_TV (hroot : ∀ x : F, ∃ r : F, r ^ p = x)
    (hV : Torch.IsMaximalValuationRing V) :
    Torch.IsAlmostMaximalValuationRing (TV (p := p) V) :=
  (isMaximalValuationRing_TV hroot hV).isAlmostMaximal

end Valuation

end R_146.Torch

end DartLean
