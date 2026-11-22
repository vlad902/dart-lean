module

public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.RingTheorems.T_254
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

universe u

open MulOpposite OreLocalization

namespace DartLean

/-! # `T_100292` — semiprime right Goldie: left Ore ⟺ left Goldie

**Citation** (`T_100292/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture Note
Series 88, Cambridge (1984), Theorem 1.12C (Goldie's theorem): for a semiprime right Goldie ring,
`R` is left Ore iff `R` is left Goldie (both iff the semisimple classical right quotient ring is
also a classical left quotient ring).

Stated exactly as the entry.

Proof.  `⟸` is `T_254`.  `⟹`: Goldie's theorem on the right (`GoldieQuotient` at `Rᵐᵒᵖ`, with the
Ore set from `T_254`) gives a semisimple ring `Q ⊇ R` in which regular elements are units and
every element is a right fraction `a s⁻¹` (`OreGoldie.P_86_left_of_embedding` takes exactly these
data).  Left annihilators `L` of `R` satisfy `L = R ∩ Q·L`, so `L ↦ Q·L` is strictly monotone and
`Q`'s ACC gives ACC on left annihilators.  With the left Ore condition every element of `Q·L` is
`t⁻¹ l` (`l ∈ L`, `t` regular), so an independent family of left ideals of `R` stays independent
in `Q`, and `Q`'s finite length bounds it. -/

namespace OreGoldie

theorem op_mem_nonZeroDivisors {R : Type*} [Ring R] {x : R} (hx : x ∈ nonZeroDivisors R) :
    (op x) ∈ nonZeroDivisors Rᵐᵒᵖ := by
  obtain ⟨hL, hR⟩ := Submonoid.mem_inf.mp hx
  refine Submonoid.mem_inf.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : y.unop * x = 0 := by simpa using congrArg MulOpposite.unop hy
    exact MulOpposite.unop_injective (by simpa using hR _ this)
  · have : x * y.unop = 0 := by simpa using congrArg MulOpposite.unop hy
    exact MulOpposite.unop_injective (by simpa using hL _ this)

theorem unop_mem_nonZeroDivisors {R : Type*} [Ring R] {x : Rᵐᵒᵖ}
    (hx : x ∈ nonZeroDivisors Rᵐᵒᵖ) : x.unop ∈ nonZeroDivisors R := by
  obtain ⟨hL, hR⟩ := Submonoid.mem_inf.mp hx
  refine Submonoid.mem_inf.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : op y * x = 0 := MulOpposite.unop_injective (by simpa using hy)
    simpa using congrArg MulOpposite.unop (hR _ this)
  · have : x * op y = 0 := MulOpposite.unop_injective (by simpa using hy)
    simpa using congrArg MulOpposite.unop (hL _ this)

/-- **Goldie's second theorem, Goldie case**: the classical left quotient ring of a semiprime
left Goldie ring is semisimple (the argument of `GoldieQuotient.isSemisimpleRing`, with
`Goldie.exists_mem_nonZeroDivisors_of_isEssential` in place of the Noetherian version). -/
theorem isSemisimpleRing_of_goldie {B : Type u} [Ring B] [OreSet (nonZeroDivisors B)]
    (hsemi : P_11 B) (h86 : P_86.left B) :
    IsSemisimpleRing (OreLocalization (nonZeroDivisors B) B) := by
  obtain ⟨hdim, hacc⟩ := h86
  have hns := Goldie.isLeftNonsingular_of_semiprime hsemi hacc
  refine (isSemisimpleModule_iff _ _).mpr ⟨fun L => ?_⟩
  obtain ⟨C, hdisj, hess⟩ :=
    exists_disjoint_sup_essential (Ideal.comap (GoldieQuotient.ι (B := B)) L)
  obtain ⟨c, hcmem, hcreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi hns hdim hess
  refine ⟨GoldieQuotient.extend C, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxL ⟨s, γ, hγ, hx⟩
    have hγL : γ ∈ Ideal.comap (GoldieQuotient.ι (B := B)) L := by
      rw [Ideal.mem_comap, ← hx]
      exact Ideal.mul_mem_left L _ hxL
    have hγ0 : γ = 0 := (Submodule.disjoint_def.mp hdisj) γ hγL hγ
    rw [hγ0, map_zero] at hx
    exact (GoldieQuotient.isUnit_ι s).mul_right_eq_zero.mp hx
  · rw [codisjoint_iff]
    obtain ⟨a, ha, g, hg, hag⟩ := Submodule.mem_sup.mp hcmem
    refine Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_sup.mpr
      ⟨GoldieQuotient.ι a, ha, GoldieQuotient.ι g, GoldieQuotient.ι_mem_extend hg,
        (map_add GoldieQuotient.ι a g).symm⟩) ?_
    rw [hag]
    exact GoldieQuotient.isUnit_ι ⟨c, hcreg⟩

variable {R : Type u} [Ring R]

/-- Left Ore: for `r` and regular `s` there are regular `s'` and `r'` with `s' r = r' s`. -/
theorem exists_ore [OreSet (nonZeroDivisors R)] (r : R) (s : nonZeroDivisors R) :
    ∃ s' ∈ nonZeroDivisors R, ∃ r' : R, s' * r = r' * s :=
  ⟨oreDenom r s, (oreDenom r s).property, oreNum r s, ore_eq r s⟩

section Embedding

variable {Q : Type*} [Ring Q] (κ : R →+* Q) (hunit : ∀ s ∈ nonZeroDivisors R, IsUnit (κ s))
  (hfrac : ∀ q : Q, ∃ a : R, ∃ s ∈ nonZeroDivisors R, q * κ s = κ a)

include hunit hfrac in
/-- With the left Ore condition, every element of `Q·κ(L)` is a left fraction `t⁻¹ l`. -/
theorem exists_of_mem_span [OreSet (nonZeroDivisors R)] (L : Submodule R R) {x : Q}
    (hx : x ∈ Submodule.span Q (κ '' L)) :
    ∃ t ∈ nonZeroDivisors R, ∃ l ∈ L, κ t * x = κ l := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    exact ⟨1, one_mem _, l, hl, by simp⟩
  | zero => exact ⟨1, one_mem _, 0, L.zero_mem, by simp⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨t₁, ht₁, l₁, hl₁, h₁⟩ := ih₁
    obtain ⟨t₂, ht₂, l₂, hl₂, h₂⟩ := ih₂
    obtain ⟨s', hs', r', hore⟩ := exists_ore t₁ ⟨t₂, ht₂⟩
    refine ⟨s' * t₁, Submonoid.mul_mem _ hs' ht₁, s' * l₁ + r' * l₂,
      L.add_mem (L.smul_mem s' hl₁) (L.smul_mem r' hl₂), ?_⟩
    have e2 : κ (s' * t₁) = κ r' * κ t₂ := by rw [hore, map_mul]
    have a1 : κ (s' * t₁) * x₁ = κ (s' * l₁) := by rw [map_mul, mul_assoc, h₁, ← map_mul]
    have a2 : κ (s' * t₁) * x₂ = κ (r' * l₂) := by rw [e2, mul_assoc, h₂, ← map_mul]
    rw [mul_add, a1, a2, map_add]
  | smul q x _ ih =>
    obtain ⟨t, ht, l, hl, h⟩ := ih
    obtain ⟨a, s, hs, hq⟩ := hfrac q
    obtain ⟨s'', hs'', r'', hore⟩ := exists_ore a ⟨t * s, Submonoid.mul_mem _ ht hs⟩
    refine ⟨s'', hs'', r'' * l, L.smul_mem r'' hl, ?_⟩
    obtain ⟨u, hu⟩ := hunit s hs
    -- `κ s'' * q = κ r'' * κ t`
    have hq' : κ s'' * q = κ r'' * κ t := by
      have h1 : κ s'' * q * κ s = κ r'' * κ t * κ s := by
        rw [mul_assoc, hq, ← map_mul, hore, map_mul, map_mul, mul_assoc]
      have h2 := congrArg (· * (↑u⁻¹ : Q)) h1
      simp only [mul_assoc, ← hu, Units.mul_inv, mul_one] at h2
      exact h2
    rw [smul_eq_mul, ← mul_assoc, hq', mul_assoc, h, ← map_mul]

include hunit hfrac in
/-- **Core of T_100292 (`⟹`)**: if `R` embeds in a left Noetherian ring `Q` in which regular
elements are units and every element is a right fraction, and `R` is left Ore, then `R` is
left Goldie. -/
theorem P_86_left_of_embedding [IsNoetherian Q Q] (hinj : Function.Injective κ)
    [OreSet (nonZeroDivisors R)] : P_86.left R := by
  have hreg : ∀ s ∈ nonZeroDivisors R, ∀ y : R, s * y = 0 → y = 0 := fun s hs y hy =>
    (Submonoid.mem_inf.mp hs).1 y hy
  refine ⟨?_, ?_⟩
  · -- finite uniform dimension
    rintro ⟨f, hf0, hind⟩
    let g : ℕ → Submodule Q Q := fun n => Submodule.span Q (κ '' f n)
    have hg0 : ∀ n, g n ≠ ⊥ := fun n => by
      obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hf0 n)
      intro hbot
      have : κ l ∈ g n := Submodule.subset_span ⟨l, hl, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hl0 (hinj (by rw [this, map_zero]))
    have hgind : iSupIndep g := by
      intro i
      rw [Submodule.disjoint_def]
      intro x hxi hxo
      have hle : (⨆ j, ⨆ (_ : j ≠ i), g j) ≤
          Submodule.span Q (κ '' (((⨆ j, ⨆ (_ : j ≠ i), f j : Submodule R R)) : Set R)) :=
        iSup₂_le fun j hj => Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
          (le_iSup₂_of_le (f := fun k (_ : k ≠ i) => f k) j hj le_rfl)))
      obtain ⟨t, ht, l, hl, h⟩ := exists_of_mem_span κ hunit hfrac (f i) hxi
      obtain ⟨t', ht', l', hl', h'⟩ := exists_of_mem_span κ hunit hfrac _ (hle hxo)
      obtain ⟨s', hs', r', hore⟩ := exists_ore t ⟨t', ht'⟩
      have hkey : s' * l = r' * l' := by
        apply hinj
        rw [map_mul, map_mul, ← h, ← h', ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hore]
      have hmem : s' * l ∈ f i ⊓ ⨆ j, ⨆ (_ : j ≠ i), f j :=
        ⟨(f i).smul_mem s' hl, by rw [hkey]; exact Submodule.smul_mem _ r' hl'⟩
      rw [(hind i).eq_bot, Submodule.mem_bot] at hmem
      have hl0 : l = 0 := hreg s' hs' l hmem
      rw [hl0, map_zero] at h
      exact (hunit t ht).mul_right_eq_zero.mp h
    exact (WellFoundedGT.finite_of_iSupIndep hgind hg0).false
  · -- ACC on left annihilators: `L ↦ Q·κ(L)` is strictly monotone
    let Φ : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} → Submodule Q Q :=
      fun I => Submodule.span Q (κ '' I.val)
    have hcomap : ∀ I : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X}, ∀ a : R,
        κ a ∈ Φ I → a ∈ I.val := by
      rintro ⟨I, X, rfl⟩ a ha
      -- `Q·κ(l(X)) ⊆ l_Q(κ X)`
      have hsub : ∀ q ∈ Φ ⟨_, X, rfl⟩, ∀ x ∈ X, q * κ x = 0 := by
        intro q hq
        induction hq using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨l, hl, rfl⟩ := hy
          intro x hx
          rw [← map_mul, mem_leftAnnihilator.mp hl x hx, map_zero]
        | zero => intro x _; rw [zero_mul]
        | add y z _ _ hy hz => intro x hx; rw [add_mul, hy x hx, hz x hx, add_zero]
        | smul c y _ hy => intro x hx; rw [smul_eq_mul, mul_assoc, hy x hx, mul_zero]
      refine mem_leftAnnihilator.mpr fun x hx => hinj ?_
      rw [map_mul, map_zero]
      exact hsub _ ha x hx
    have hmono : StrictMono Φ := by
      intro I J hIJ
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hIJ.le)) fun heq => ?_
      apply hIJ.ne
      refine Subtype.ext (le_antisymm hIJ.le fun a ha => hcomap I a ?_)
      rw [heq]
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    exact hmono.wellFoundedGT

end Embedding

/-- **T_100292, `⟹`**: a semiprime right Goldie ring that is left Ore is left Goldie. -/
theorem P_86_left_of_P_94_left (h11 : P_11 R) (h86r : P_86.right R) (h94 : P_94.left R) :
    P_86.left R := by
  obtain ⟨inst⟩ := h94
  have h11op : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff R P_11).mp h11
  obtain ⟨instB⟩ : P_94.left Rᵐᵒᵖ := T_254 (R := Rᵐᵒᵖ) ⟨h86r, h11op⟩
  have := isSemisimpleRing_of_goldie (B := Rᵐᵒᵖ) h11op h86r
  let κ : R →+* (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ :=
    (RingHom.op (GoldieQuotient.ι (B := Rᵐᵒᵖ))).comp (RingEquiv.opOp R).toRingHom
  have hκ : ∀ r, κ r = op (GoldieQuotient.ι (op r)) := fun r => rfl
  refine P_86_left_of_embedding κ (fun s hs => ?_) (fun q => ?_) (fun a b h => ?_)
  · rw [hκ]
    exact (GoldieQuotient.isUnit_ι ⟨op s, op_mem_nonZeroDivisors hs⟩).op
  · obtain ⟨r, s, h⟩ := GoldieQuotient.exists_mul_eq (unop q)
    refine ⟨unop r, unop (s : Rᵐᵒᵖ), unop_mem_nonZeroDivisors s.property, ?_⟩
    rw [hκ, hκ]
    apply unop_injective
    simpa using h
  · rw [hκ, hκ] at h
    exact op_injective (GoldieQuotient.ι_injective (op_injective h))

end OreGoldie

variable {R : Type u} [Ring R]

/-- **T_100292** (Faith–Page, Thm 1.12C): for a semiprime right Goldie ring, left Ore ⟺ left
Goldie. -/
@[dart_ring_theorem]
theorem T_100292 :
    P_11 R ∧ P_86.right R ∧ P_94.left R ↔ P_11 R ∧ P_86.right R ∧ P_86.left R :=
  and_congr_right_iff.mpr fun h11 => and_congr_right_iff.mpr fun h86r => ⟨OreGoldie.P_86_left_of_P_94_left h11 h86r, fun h => T_254 ⟨h, h11⟩⟩

end DartLean
