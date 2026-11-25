module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Divisibility.BezoutGoldieOreHelpers
public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.ChainConditions.BezoutGoldieQuotient
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.Slop.RingTheorems.T_101222
public import DartLean.Slop.RingTheorems.T_101287
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.ChainConditions.SemisimpleLayerRep
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.ChainConditions.BezoutLayerFinite

@[expose] public section

universe u

namespace DartLean

/-! # `T_101326` — right Bézout ∧ left Goldie ⟹ left Ore

**Proof sketch.**  Let `R` be right Bézout
(`P_67.right`) and left Goldie (`P_86.left`), `P` its prime radical (nilpotent, Lanski), `A = R/P`.

1. `R` is right Ore with finite right uniform dimension (`T_101287`, `T_101222`), so its classical
   right quotient ring `Q` is Dedekind finite.  Then (`BezoutGoldieOre.P_94_left_of_rightOre`) it
   suffices to solve `c a = d s` with `c` left cancellable: dividing `c, d` by a generator of
   `c R + d R` gives a left coefficient with a left inverse in `Q`, hence regular.
2. (G1) `A` is semiprime left Goldie; (G2) the layers `Pᵏ / Pᵏ⁺¹` have finite left uniform
   dimension: each embeds in `R` by `x ↦ x u` for one `u` with `Pᵏ⁺¹ u = 0`
   (`BezoutLayerFinite.layer_finite`; cf. Robson, *Rings in which finitely generated right
   ideals are principal*, Proc. LMS 17 (1967), Cor. 4.2, 4.4).
3. Elements regular modulo `P` are left cancellable and satisfy `c Pᵏ = Pᵏ` (right Bézout, Hopfian
   lemma), so they act bijectively on the layers.  Right multiplication by a regular `s` is
   injective on `Pᵏ / Pᵏ⁺¹` once `Pᵏ⁺¹ s = Pᵏ⁺¹`, hence bijective by a co-Hopfian argument over the
   semiprime Goldie ring `A`; downward induction gives `P s = P`.
4. So `s̄` is regular in `A`, Goldie's theorem solves `c̄ ā = d̄ s̄` with `c̄` regular, and the error
   `c a - d s ∈ P = P s` is absorbed into `d`.

Robson (1967) and Goldie (1960) give only the semiprime quotient; no published source is known
for the statement.
-/

variable {R : Type u} [Ring R]

namespace T_101326Aux

open BezoutLayerFinite

/-! The structural inputs, with `P` the prime radical and `A = R ⧸ P`, are in
`BezoutLayerFinite`: (G1) `A` is semiprime left Goldie (`P_86_left_quotient`, through the semisimple
representation `HullSemisimpleRep.exists_rep_primeRadical` and LCC idempotents conjugated into `A`
from its semisimple right quotient ring); (G2) the layers `Pᵏ / Pᵏ⁺¹` have finite uniform dimension
(`layer_finite`). -/

theorem mul_mem_pow_succ {k : ℕ} {p y : R} (hp : p ∈ primeRadical R) (hy : y ∈ Pp R ^ k) :
    p * y ∈ Pp R ^ (k + 1) := by
  rw [Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul (TwoSidedIdeal.mem_asIdeal.mpr hp) hy

/-- **(S2) `P s = P`** for regular `s`, layer by layer from the top: right multiplication by `s` is
injective on `Pᵏ / Pᵏ⁺¹` once `Pᵏ⁺¹ s = Pᵏ⁺¹`, hence bijective by the co-Hopfian lemma
(`GoldieQuotientHelpers.surjective_of_injective`: finite uniform dimension (G2), `A` semiprime left
Goldie (G1), and elements regular modulo `P` act bijectively on the layers). -/
theorem exists_eq_mul_of_mem (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) :
    ∀ s ∈ nonZeroDivisors R, ∀ p ∈ primeRadical R, ∃ p' ∈ primeRadical R, p = p' * s := by
  intro s hs
  set P := primeRadical R with hP
  set π : R →+* R ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal with hπ
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ P := fun x => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have h86 := P_86_left_quotient hb hg
  have h11 : P_11 (R ⧸ P.asIdeal) := MarkovMaxPICore.P_11_quotient_primeRadical
  obtain ⟨h, hh⟩ := FisherNil.isNilpotent_of_goldie hg (Pp R)
    (fun x hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
  rw [Ideal.zero_eq_bot] at hh
  -- the statement for `Pᵏ`
  let St : ℕ → Prop := fun k => ∀ p ∈ Pp R ^ k, ∃ p' ∈ Pp R ^ k, p = p' * s
  have step : ∀ k, 1 ≤ k → St (k + 1) → St k := by
    intro k hk IH
    set N := Pp R ^ k
    set K : Submodule R ↥N := Submodule.comap N.subtype (Pp R ^ (k + 1))
    have hN' : Pp R ^ (k + 1) ≤ N := Ideal.pow_le_pow_right (by omega)
    let g : ↥N →ₗ[R] ↥N := (LinearMap.mulRight R s).restrict
      (fun y hy => Ideal.mul_mem_right s N hy)
    have hgK : K ≤ K.comap g := fun y hy => by
      change (y : R) * s ∈ Pp R ^ (k + 1)
      exact Ideal.mul_mem_right s _ hy
    let f := K.mapQ K g hgK
    have hf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).mpr fun m hm => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K m
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hm
      obtain ⟨p', hp', hps⟩ := IH _ hm
      have : (y : R) = p' := sub_eq_zero.mp (hs.2 _ (by
        rw [sub_mul]; exact sub_eq_zero.mpr hps))
      rw [Submodule.Quotient.mk_eq_zero]
      change (y : R) ∈ Pp R ^ (k + 1)
      rw [this]; exact hp'
    have hI : ∀ p ∈ P, ∀ m : ↥N ⧸ K, p • m = 0 := by
      intro p hp m
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K m
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact mul_mem_pow_succ hp y.property
    have hreg : ∀ c : R, π c ∈ nonZeroDivisors (R ⧸ P.asIdeal) →
        Function.Injective (fun m : ↥N ⧸ K => c • m) ∧
          Function.Surjective (fun m : ↥N ⧸ K => c • m) := by
      intro c hc
      have hcP : ∀ x, c * x ∈ P → x ∈ P := fun x hx => by
        rw [← hπ0] at hx ⊢
        rw [map_mul] at hx
        exact hc.1 _ hx
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨fun m₁ m₂ hm => ?_, fun m => ?_⟩
      · obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective K m₁
        obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective K m₂
        simp only [← Submodule.Quotient.mk_smul] at hm
        rw [Submodule.Quotient.eq] at hm ⊢
        change c * (y₁ : R) - c * y₂ ∈ Pp R ^ (j + 1 + 1) at hm
        change (y₁ : R) - y₂ ∈ Pp R ^ (j + 1 + 1)
        rw [← mul_sub] at hm
        obtain ⟨z, hz, hcz⟩ := exists_mul_eq_of_mem_pow hb hg hcP (j + 1) hm
        have : (y₁ : R) - y₂ = z := (sub_eq_zero.mp (BezoutGoldieOre.eq_zero_of_mul_eq_zero hb hg P
          (fun x hx => isNilpotent_of_mem_primeRadical hx) hcP
          (by rw [mul_sub, hcz, sub_self]))).symm
        rw [this]; exact hz
      · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K m
        obtain ⟨z, hz, hcz⟩ := exists_mul_eq_of_mem_pow hb hg hcP j y.property
        refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
        change c • Submodule.Quotient.mk _ = _
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        exact Subtype.ext hcz
    have hsurj := GoldieQuotientHelpers.surjective_of_injective P h11 h86
      (layer_finite hb hg k) hI hreg hf
    intro p hp
    obtain ⟨y, hy⟩ := hsurj (Submodule.Quotient.mk ⟨p, hp⟩)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K y
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hy
    change (y : R) * s - p ∈ Pp R ^ (k + 1) at hy
    obtain ⟨z, hz, hzs⟩ := IH _ hy
    refine ⟨y - z, Submodule.sub_mem _ y.property (hN' hz), ?_⟩
    rw [sub_mul, ← hzs]; abel
  have hall : ∀ j k, 1 ≤ k → h ≤ k + j → St k := by
    intro j
    induction j with
    | zero =>
      intro k _ hk p hp
      have : p ∈ (⊥ : Ideal R) := hh ▸ Ideal.pow_le_pow_right (by omega) hp
      rw [Submodule.mem_bot] at this
      exact ⟨0, Submodule.zero_mem _, by rw [this, zero_mul]⟩
    | succ j ih =>
      intro k hk hkj
      exact step k hk (ih (k + 1) (by omega) (by omega))
  intro p hp
  have h1 := hall h 1 le_rfl (by omega) p (by rw [Submodule.pow_one]; exact hp)
  simp only [Submodule.pow_one] at h1
  obtain ⟨p', hp', hps⟩ := h1
  exact ⟨p', TwoSidedIdeal.mem_asIdeal.mp hp', hps⟩

/-- **(S3) Left Ore modulo `P`** with a left coefficient left cancellable modulo `P`: Goldie's
theorem for the semiprime left Goldie ring `A`, at `s̄`, which is regular in `A` because
`x s ∈ P = P s` forces `x ∈ P`. -/
theorem exists_ore_mod (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) :
    ∀ a s : R, s ∈ nonZeroDivisors R → ∃ c d : R, c * a - d * s ∈ primeRadical R ∧
      ∀ y, c * y ∈ primeRadical R → y ∈ primeRadical R := by
  intro a s hs
  set P := primeRadical R with hP
  set π : R →+* R ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal with hπ
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ P := fun x => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have h86 := P_86_left_quotient hb hg
  have h11 : P_11 (R ⧸ P.asIdeal) := MarkovMaxPICore.P_11_quotient_primeRadical
  have hns := Goldie.isLeftNonsingular_of_semiprime h11 h86.2
  have hsA : π s ∈ nonZeroDivisors (R ⧸ P.asIdeal) := by
    refine Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot h86.1 hns fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hπ, ← map_mul, hπ0] at hx
    obtain ⟨p', hp', hps⟩ := exists_eq_mul_of_mem hb hg s hs _ hx
    have : x = p' := sub_eq_zero.mp (hs.2 _ (by rw [sub_mul, hps, sub_self]))
    rw [← hπ, hπ0, this]
    exact hp'
  obtain ⟨u, v, huv⟩ := Goldie.exists_ore h11 h86.2 h86.1 (π a) ⟨π s, hsA⟩
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u : R ⧸ P.asIdeal)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective v
  rw [← hπ] at hc hd
  refine ⟨c, d, ?_, fun y hy => ?_⟩
  · rw [← hπ0, map_sub, map_mul, map_mul, hc, hd, huv, sub_self]
  · rw [← hπ0] at hy ⊢
    rw [map_mul, hc] at hy
    exact u.property.1 _ hy

end T_101326Aux

open T_101326Aux in
/-- **T_101326** (matching `T_101326/LOG.yaml`, side codes `3:67 ∧ 2:86 ⟹ 2:94`):
*right Bézout ∧ left Goldie ⟹ left Ore.*

`R` is right Ore with Dedekind finite classical right quotient ring (`T_101287`, `T_101222`), so
by `BezoutGoldieOre.P_94_left_of_rightOre` it suffices to solve `c a = d s` with `c` left
cancellable.  Solve it modulo `P` (`exists_ore_mod`), absorb the error `p = p' s` (`P s = P`), and
`c` is left cancellable since it is modulo the nil ideal `P`
(`BezoutGoldieOre.eq_zero_of_mul_eq_zero`). -/
@[dart_ring_theorem]
theorem T_101326 : P_67.right R ∧ P_86.left R → P_94.left R := by
  rintro ⟨hb67, hg⟩
  have hb : IsBezout Rᵐᵒᵖ := hb67
  obtain ⟨ore⟩ : P_94.right R := T_101287_right ⟨hb67, hg.1⟩
  let := ore
  have := GoldieQuotientHelpers.isDedekindFiniteMonoid_rightQuotient_of_P_85_right
    (T_101222 ⟨hb67, hg.1⟩)
  refine BezoutGoldieOre.P_94_left_of_rightOre hb fun a s hs => ?_
  obtain ⟨c, d, hcd, hc⟩ := exists_ore_mod hb hg a s hs
  obtain ⟨p', -, hp'⟩ := exists_eq_mul_of_mem hb hg s hs _ hcd
  refine ⟨c, d + p', ?_, fun y hy => BezoutGoldieOre.eq_zero_of_mul_eq_zero hb hg
    (primeRadical R) (fun x hx => isNilpotent_of_mem_primeRadical hx) hc hy⟩
  rw [add_mul, ← hp']
  abel

end DartLean
