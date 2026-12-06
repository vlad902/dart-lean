module

public import DartLean.Slop.ChainConditions.ACCPCorner
public import DartLean.Slop.ChainConditions.BezoutGoldieBlocks
public import DartLean.Slop.ChainConditions.BezoutDivisibleLayer
public import DartLean.Slop.ChainConditions.BezoutHighestLayer
public import DartLean.Slop.ChainConditions.BezoutLayerLength
public import DartLean.Slop.ChainConditions.BezoutMatrixFractions
public import DartLean.Slop.ChainConditions.BezoutRadicalDivisibility
public import DartLean.Slop.ChainConditions.BezoutRankOneCorner
public import DartLean.Slop.ChainConditions.BezoutRegularQuotient
public import DartLean.Slop.ChainConditions.OreModuleBound
public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Radicals.JacobsonKerNil
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingProperties.P_86.Meta
public import DartLean.Slop.ChainConditions.SemiperfectBezoutACCP
public import DartLean.Slop.RingTheorems.T_101608
public import Mathlib.RingTheory.Noetherian.Orzech

@[expose] public section

/-! # Right annihilators over a semiprime left Goldie quotient

The central blocks of the classical left quotient ring pull back to central
idempotents of the ring. An injective block map transfers annihilator ACC
from its simple Artinian target. A surjective block map with nil kernel
makes the source semiperfect, so the semiperfect principal-ideal case applies.
The rank-one reduction uses the matrix-unit argument of J. C. Robson,
*Rings in which finitely generated right ideals are principal*, Proc. London
Math. Soc. (3) 17 (1967), 617–628, Theorems 4.1 and 4.3, with sides interchanged.
-/

namespace DartLean
namespace BezoutGoldieNilKernel

open MulOpposite OreLocalization
open scoped nonZeroDivisors

universe u

variable {R : Type u} [Ring R]

private theorem P_89_right_of_injective {S : Type u} [Ring S] [IsSemisimpleRing S]
    (f : R →+* S) (hf : Function.Injective f) : P_89.right R :=
  LeftPIRCoherent.P_89_left_of_injective (RingHom.op f)
    (fun _ _ h => unop_injective (hf (op_injective h)))
    (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance)

private theorem P_86_left_of_injective_fractions {S : Type u} [Ring S] [IsSemisimpleRing S]
    (f : R →+* S) (hf : Function.Injective f)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r) : P_86.left R := by
  classical
  refine T_116_mirror.mpr ⟨LeftPIRCoherent.P_89_left_of_injective f hf
    (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance), ?_⟩
  rintro ⟨I, hI, hind⟩
  choose x hx hx0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hI i)
  let J (i : ℕ) := Ideal.span {f (x i)}
  have hJ (i : ℕ) : J i ≠ ⊥ := by
    intro h
    have hmem : f (x i) ∈ J i := Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_bot] at hmem
    exact hx0 i (hf (hmem.trans f.map_zero.symm))
  apply (GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing (B := S)) ⟨J, hJ, ?_⟩
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind ⊢
  intro t y hy hsum i hi
  have hcoeff (j : ℕ) (hj : j ∈ t) : ∃ c : S, c * f (x j) = y j :=
    Ideal.mem_span_singleton'.mp (hy j hj)
  choose c hc using fun j : t => hcoeff j j.property
  let c' (j : ℕ) := if hj : j ∈ t then c ⟨j, hj⟩ else 0
  obtain ⟨d, hd, hdc⟩ := BezoutMatrixFractions.exists_common_left_denominator f hfrac c' t
  choose r hr using fun j : t => hdc j j.property
  let z (j : ℕ) := if hj : j ∈ t then r ⟨j, hj⟩ * x j else 0
  have hz (j : ℕ) (hj : j ∈ t) : f (z j) = f d * y j := by
    simp only [z, dite_eq_left hj, map_mul]
    rw [← hr ⟨j, hj⟩, mul_assoc]
    simp only [c', dite_eq_left hj, hc]
  have hzero : ∑ j ∈ t, z j = 0 := by
    apply hf
    rw [map_sum, map_zero, Finset.sum_congr rfl hz, ← Finset.mul_sum, hsum, mul_zero]
  have hz0 := hind t z (fun j hj => by
    simp only [z, dite_eq_left hj]
    exact (I j).smul_mem _ (hx j)) hzero i hi
  exact hd.mul_right_eq_zero.mp (by rw [← hz i hi, hz0, map_zero])

private theorem P_25_of_surjective {S : Type u} [Ring S] [IsSemisimpleRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ a ∈ RingHom.ker f, IsNilpotent a) : P_25 R := by
  have hJ : Ring.jacobson R = RingHom.ker f :=
    jacobson_eq_ker_of_isNilpotent f hf (IsSemisimpleRing.jacobson_eq_bot S)
      (fun a ha => hnil a (RingHom.mem_ker.mpr ha))
  let φ : R ⧸ Ring.jacobson R ≃+* S :=
    (Ideal.quotEquivOfEq hJ).trans (RingHom.quotientKerEquivOfSurjective hf)
  have heq (x : R) : φ (Ideal.Quotient.mk (Ring.jacobson R) x) = f x := by simp [φ]
  have h24 : P_24 R := φ.symm.isArtinianRing
  refine ⟨h24, fun x hx => ?_⟩
  obtain ⟨e, he, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f hnil (f x)
    ⟨x, rfl⟩ (by rw [← heq]; exact hx.map φ)
  exact ⟨e, he, φ.injective (by simpa only [heq] using hfe)⟩

private theorem isUnit_of_layer {C F : Type*} [Ring C] [Ring F] [IsDomain F]
    (f : C →+* F) (hacc : P_88.right C)
    (U : Ideal C) [U.IsTwoSided] (hU : U ≠ ⊥) [Module F U]
    (mulRight : C → U →ₗ[F] U)
    (hmul : ∀ (d : C) (x : U), (mulRight d x : C) = (x : C) * d)
    (hdiv : ∀ d : C, f d ≠ 0 → ∀ x ∈ U, ∃ y ∈ U, x = y * d)
    (htorsion : ∀ d : C, f d ≠ 0 → ∀ x : U, mulRight d x = 0 →
      ∃ a : F, a ≠ 0 ∧ a • x = 0)
    (hArt : ∀ A : Ideal F, ∀ [A.IsTwoSided], A ≠ ⊥ → IsArtinianRing (F ⧸ A))
    {n : ℕ} (hgen : ∀ S : Submodule F U, S.FG →
      ∃ v : Fin n → U, Submodule.span F (Set.range v) = S)
    {d : C} (hd : f d ≠ 0) : IsUnit (f d) := by
  by_contra hunit
  have hinv (a : F) : a * f d ≠ 1 := fun ha => hunit (isUnit_iff_exists_inv'.mpr ⟨a, ha⟩)
  obtain ⟨g, hg, hcyc⟩ := BezoutDivisibleLayer.exists_generator f hacc U ⟨d, hd, hinv⟩ hdiv
  let x : U := ⟨g, hg⟩
  have hx : x ≠ 0 := by
    intro he
    have hg0 : g = 0 := congrArg Subtype.val he
    refine hU (eq_bot_iff.mpr fun y hy => ?_)
    obtain ⟨r, hr⟩ := hcyc y hy
    simp [hr, hg0]
  obtain ⟨v, hv, hgd⟩ := hdiv d hd g hg
  obtain ⟨r, hr⟩ := hcyc v hv
  let t := 1 - r * d
  have ht : f t ≠ 0 := by
    simp only [t, map_sub, map_one, map_mul, sub_ne_zero]
    exact (hinv (f r)).symm
  have hxt : mulRight t x = 0 := Subtype.ext (by
    rw [hmul]
    change g * (1 - r * d) = 0
    rw [mul_sub, mul_one, ← mul_assoc, ← hr, ← hgd, sub_self])
  obtain ⟨a, ha, hax⟩ := htorsion t ht x hxt
  let A := Module.annihilator F U
  have haA : a ∈ A := Module.mem_annihilator.mpr fun y => by
    obtain ⟨b, hb⟩ := hcyc y y.property
    have hy : mulRight b x = y := Subtype.ext ((hmul b x).trans hb.symm)
    rw [← hy, ← map_smul, hax, map_zero]
  have hA : A ≠ ⊥ := fun he => ha (Ideal.mem_bot.mp (he ▸ haA))
  have hlength : IsFiniteLength F U := BezoutLayerLength.isFiniteLength_of_bounded_generators
    (hArt A hA) (fun _ h => Module.mem_annihilator.mp h) hgen
  have : IsNoetherian F U := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlength).1
  have hsurj : Function.Surjective (mulRight t) := fun y => by
    obtain ⟨z, hz, hzt⟩ := hdiv t ht y y.property
    exact ⟨⟨z, hz⟩, Subtype.ext ((hmul t ⟨z, hz⟩).trans hzt.symm)⟩
  exact hx (IsNoetherian.injective_of_surjective_endomorphism (mulRight t) hsurj
    (hxt.trans (map_zero (mulRight t)).symm))

private theorem isUnit_single_add_complement {D : Type*} [DivisionRing D] {n : ℕ}
    (j : Fin n) (a : D) (ha : a ≠ 0) :
    IsUnit (Matrix.single j j a + (1 - Matrix.single j j 1)) := by
  classical
  let d (i : Fin n) := if i = j then a else 1
  have hd : IsUnit d := Pi.isUnit_iff.mpr fun i => by
    by_cases h : i = j <;> simp [d, h, ha, isUnit_iff_ne_zero]
  have he : Matrix.diagonal d = Matrix.single j j a + (1 - Matrix.single j j 1) := by
    ext i k
    by_cases h : i = k
    · subst k
      by_cases hj : i = j
      · subst i
        simp [d]
      · simp [d, hj, Ne.symm hj]
    · have h' : ¬ (j = i ∧ j = k) := fun hij => h (hij.1.symm.trans hij.2)
      simp [d, h, h']
  rw [← he]
  exact hd.map (Matrix.diagonalRingHom (Fin n) D)

/-- A nonzero nilpotent kernel forces the rank-one corner of a left order
to contain the entire division ring. -/
private theorem rankOne_corner_image_eq
    {D : Type u} [DivisionRing D] {n : ℕ} [NeZero n]
    (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* Matrix (Fin n) (Fin n) D) (hnil : IsNilpotent (RingHom.ker f))
    (hK : RingHom.ker f ≠ ⊥)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r)
    (j : Fin n) (u : (Matrix (Fin n) (Fin n) D)ˣ)
    {e : R} (he : IsIdempotentElem e)
    (hef : f e = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D))
    (hMU : ∀ i k, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single i k 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D))
    (hfull : ∃ c d : Fin n → R, ∑ i, c i * e * d i = 1) :
    ∀ a : D, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j a *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D) := by
  classical
  let g := BezoutRankOneCorner.cornerMap f u j he hef
  let F := g.range
  let p : he.Corner →+* F := g.rangeRestrict
  have hp : Function.Surjective p := g.rangeRestrict_surjective
  have hleft := BezoutRankOneCorner.exists_left_fraction f u j he hef hMU hfrac
  let : OreSet (nonZeroDivisors F) := T_254Aux.oreSetOfExists (fun a s => by
    have hs : ((s.val : F) : D) ≠ 0 := fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (Subtype.ext h)
    obtain ⟨b, c, hb, hbc⟩ := hleft ((a : D) * ((s.val : F) : D)⁻¹)
    refine ⟨⟨b, mem_nonZeroDivisors_of_ne_zero (fun h => hb (congrArg Subtype.val h))⟩,
      c, Subtype.ext ?_⟩
    change (b : D) * (a : D) = (c : D) * ((s.val : F) : D)
    rw [← hbc, ← mul_assoc (b : D), mul_assoc ((b : D) * (a : D)),
      inv_mul_cancel₀ hs, mul_one])
  obtain ⟨k, hk, hkN, hkZero⟩ := BezoutHighestLayer.exists_top_power _ hnil hK
  obtain ⟨c, d, hfull⟩ := hfull
  let U := Corner.cornerIdeal he (RingHom.ker f ^ k)
  have hU : U ≠ ⊥ := BezoutHighestLayer.cornerIdeal_ne_bot he c d hfull _ hkN
  have hkill (t : he.Corner) (ht : p t = 0) (x : U) : t • x = 0 := by
    have ht' : g t = 0 := congrArg Subtype.val ht
    have htN : t ∈ Corner.cornerIdeal he (RingHom.ker f) := RingHom.mem_ker.mpr (by
      rw [BezoutRankOneCorner.map_corner_eq f u j he hef,
        show BezoutRankOneCorner.cornerMap f u j he hef t = 0 from ht',
        Matrix.single_zero, mul_zero, zero_mul])
    exact Subtype.ext (BezoutHighestLayer.corner_mul_eq_zero he hkZero htN x.property).1
  let : Module F U := BezoutHighestLayer.moduleOfSurjective (M := ↥U) p hp hkill
  let mulRight := BezoutHighestLayer.rightMul p hp hkill
  have hgen := BezoutHighestLayer.exists_span_layer_generators he hb c d hfull p hp hkill
  have hdiv (t : he.Corner) (ht : p t ≠ 0) (x : he.Corner) (hx : x ∈ U) :
      ∃ y ∈ U, x = y * t := by
    have ht' : g t ≠ 0 := fun ht' => ht (Subtype.ext ht')
    have hc : BezoutRankOneCorner.conjugate f u (Corner.addOneSub he t) =
        Matrix.single j j (g t) + (1 - Matrix.single j j 1) := by
      rw [Corner.addOneSub, map_add, map_sub, map_one,
        (BezoutRankOneCorner.conjugate_eq_iff f u e _).mpr hef,
        (BezoutRankOneCorner.conjugate_eq_iff f u t.val _).mpr
          (BezoutRankOneCorner.map_corner_eq f u j he hef t)]
    have hu : IsUnit (f (Corner.addOneSub he t)) := by
      rw [(BezoutRankOneCorner.conjugate_eq_iff f u _ _).mp hc]
      exact (u.isUnit.mul (isUnit_single_add_complement j (g t) ht')).mul u⁻¹.isUnit
    obtain ⟨y, hy⟩ := BezoutHighestLayer.exists_mul_eq_of_isUnit_completion he hb f hnil hk hu ⟨x, hx⟩
    exact ⟨y, y.property, hy.symm⟩
  have htorsion (t : he.Corner) (ht : p t ≠ 0) (x : U) (hx : mulRight t x = 0) :
      ∃ a : F, a ≠ 0 ∧ a • x = 0 := by
    apply OreModuleBound.torsion_of_surjective_end hgen (mulRight t) _ hx
    intro y
    obtain ⟨z, hz, hz_eq⟩ := hdiv t ht y y.property
    exact ⟨⟨z, hz⟩, Subtype.ext hz_eq.symm⟩
  have hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R := by
    intro a ha
    refine (CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f) ?_)
      (RingHom.mem_ker.mpr ha)
    intro x hx
    obtain ⟨l, hl⟩ := hnil
    have := Ideal.pow_mem_pow hx l
    exact ⟨l, by simpa [hl] using this⟩
  have hArt : ∀ A : Ideal F, ∀ [A.IsTwoSided], A ≠ ⊥ → IsArtinianRing (F ⧸ A) :=
    BezoutRegularQuotient.isArtinianRing_rank_one_quotient f u j he hef hMU hker hb hacc hfrac
  have hunit (s : F) (hs : s ≠ 0) : IsUnit s := by
    obtain ⟨t, rfl⟩ := hp s
    exact isUnit_of_layer p (ACCPCorner.P_88_right_corner he hacc) U hU mulRight
      (BezoutHighestLayer.rightMul_val p hp hkill) hdiv htorsion hArt hgen hs
  intro a
  obtain ⟨s, r, hs, hsr⟩ := hleft a
  have hsu := hunit s (fun h => hs (congrArg Subtype.val h))
  obtain ⟨t, ht⟩ := hp ((↑hsu.unit⁻¹ : F) * r)
  have ht' : g t = a := by
    change ((p t : F) : D) = a
    rw [ht]
    change ((↑hsu.unit⁻¹ : F) : D) * (r : D) = a
    rw [← hsr, ← mul_assoc]
    have hmul := congrArg (fun x : F => (x : D)) hsu.val_inv_mul
    rw [show ((↑hsu.unit⁻¹ : F) : D) * (s : D) = 1 from hmul, one_mul]
  exact ⟨t.val, by rw [← ht']; exact BezoutRankOneCorner.map_corner_eq f u j he hef t⟩

/-- A left Bézout ring with right ACCP and a nilpotent kernel over a left order in a
simple Artinian ring either embeds into that ring or surjects onto it. -/
theorem injective_or_surjective_of_matrix_fractions
    {D : Type u} [DivisionRing D] {n : ℕ} [NeZero n]
    (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* Matrix (Fin n) (Fin n) D) (hnil : IsNilpotent (RingHom.ker f))
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r) :
    Function.Injective f ∨ Function.Surjective f := by
  by_cases hK : RingHom.ker f = ⊥
  · refine Or.inl ((injective_iff_map_eq_zero f).mpr fun a ha => ?_)
    have hm : a ∈ RingHom.ker f := RingHom.mem_ker.mpr ha
    rwa [hK, Ideal.mem_bot] at hm
  · have hnil' (a : R) (ha : a ∈ RingHom.ker f) : IsNilpotent a := by
      obtain ⟨k, hk⟩ := hnil
      have := Ideal.pow_mem_pow ha k
      exact ⟨k, by simpa [hk] using this⟩
    let j : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    obtain ⟨u, e, he, hef, hMU, hfull⟩ :=
      BezoutMatrixFractions.exists_full_lift hb f hfrac hnil' j
    exact Or.inr (BezoutMatrixFractions.surjective_of_conjugate_corner f u hMU j
      (rankOne_corner_image_eq hb hacc f hnil hK hfrac j u he hef hMU hfull))

/-- A left Bézout ring with right ACCP and a semiprime left Goldie quotient by a
nilpotent ideal is a finite product of semiprime left Goldie and semiperfect factors. -/
theorem exists_ringEquiv_pi_of_quotient {S : Type u} [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (hnil : IsNilpotent (RingHom.ker f))
    (hb : IsBezout R) (hacc : P_88.right R) (h11 : P_11 S) (h86 : P_86.left S) :
    ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, Ring (A i)) (_ : R ≃+* ∀ i, A i),
      ∀ i, IsBezout (A i) ∧ P_88.right (A i) ∧
        ((P_11 (A i) ∧ P_86.left (A i) ∧ P_89.right (A i)) ∨ P_25 (A i)) := by
  classical
  have hnil' (a : R) (ha : f a = 0) : IsNilpotent a := by
    obtain ⟨n, hn⟩ := hnil
    have := Ideal.pow_mem_pow (RingHom.mem_ker.mpr ha) n
    exact ⟨n, by simpa [hn] using this⟩
  have hker (a : R) (ha : f a = 0) : a ∈ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
      (fun x hx => hnil' x (RingHom.mem_ker.mp hx)) (RingHom.mem_ker.mpr ha)
  let := GoldieSemiprime.oreSet h11 h86
  let Q := OreLocalization (nonZeroDivisors S) S
  let g : S →+* Q := GoldieQuotient.ι
  have hg : Function.Injective g := GoldieQuotient.ι_injective
  obtain ⟨n, D, d, hD, hd, φ, e, he, hc, heq⟩ :=
    BezoutGoldieBlocks.exists_completeOrthogonalIdempotents_of_quotient f hf hnil' hker hb h11 h86
  let A (i : Fin n) := (he.idem i).Corner
  let B (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let ψ : R →+* ∀ i, B i := φ.toRingHom.comp (g.comp f)
  have hψ (i : Fin n) : ψ (e i) = Pi.single i 1 := heq i
  have hkerψ {x : R} : ψ x = 0 ↔ f x = 0 := by
    refine ⟨fun h => hg (φ.injective ?_), fun h => ?_⟩
    · change ψ x = φ (g 0)
      rw [h, map_zero, map_zero]
    · change φ (g (f x)) = 0
      rw [h, map_zero, map_zero]
  let η : R ≃+* ∀ i, A i := he.ringEquivOfIsMulCentral fun i => Set.mem_center_iff.mp (hc i)
  refine ⟨n, A, inferInstance, η, fun i => ?_⟩
  let π : R →+* A i := (Pi.evalRingHom A i).comp η
  have hπ (x : R) : (π x).val = e i * x * e i := rfl
  have hp (x : A i) : π x.val = x := by
    apply Subtype.ext
    rw [hπ]
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff (he.idem i)).mp x.property
    rw [hl, hr]
  have hπs : Function.Surjective π := fun x => ⟨x.val, hp x⟩
  have hsupport (x : A i) : ψ x.val = Pi.single i (ψ x.val i) := by
    have hx : e i * x.val = x.val :=
      ((Subsemigroup.mem_corner_iff (he.idem i)).mp x.property).1
    conv_lhs => rw [← hx, map_mul, hψ]
    funext j
    change Pi.single i (1 : B i) j * ψ x.val j = Pi.single i (ψ x.val i) j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  let p : A i →+* B i :=
    { toFun := fun x => ψ x.val i
      map_one' := by
        change ψ (e i) i = 1
        simp [hψ]
      map_zero' := by
        change ψ 0 i = 0
        simp
      map_add' := fun x y => by
        change ψ (x.val + y.val) i = _
        rw [map_add]
        rfl
      map_mul' := fun x y => by
        change ψ (x.val * y.val) i = _
        rw [map_mul]
        rfl }
  have hpπ (x : R) : p (π x) = ψ x i := by
    change ψ (π x).val i = _
    rw [hπ, map_mul, map_mul, hψ]
    change Pi.single i (1 : B i) i * ψ x i * Pi.single i 1 i = ψ x i
    simp
  have hK : RingHom.ker p = Ideal.map π (RingHom.ker f) := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective π hπs, RingHom.mem_ker]
    refine ⟨fun hx => ⟨x.val, ?_, hp x⟩, ?_⟩
    · apply RingHom.mem_ker.mpr
      apply hkerψ.mp
      rw [hsupport, show ψ x.val i = 0 from hx, Pi.single_zero]
    · rintro ⟨y, hy, rfl⟩
      rw [hpπ, hkerψ.mpr (RingHom.mem_ker.mp hy)]
      rfl
  have hpow (k : ℕ) {x : A i} (hx : x ∈ RingHom.ker p ^ k) :
      ∃ y ∈ RingHom.ker f ^ k, π y = x := by
    induction k generalizing x with
    | zero =>
      obtain ⟨y, rfl⟩ := hπs x
      exact ⟨y, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
    | succ k ih =>
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hx ⊢
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        obtain ⟨a', ha', rfl⟩ := ih ha
        rw [hK, Ideal.mem_map_iff_of_surjective π hπs] at hb
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨a' * b', Ideal.mul_mem_mul ha' hb', π.map_mul _ _⟩
      · rintro a b ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨a' + b', add_mem ha' hb', π.map_add _ _⟩
  have hn' : IsNilpotent (RingHom.ker p) := by
    obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    rw [Ideal.zero_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hpow k hx
    rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hy
    rw [hy, map_zero]
  have hpfrac (x : B i) : ∃ s r : A i, IsUnit (p s) ∧ p s * x = p r := by
    obtain ⟨a, s, hs⟩ := GoldieQuotient.exists_mul_eq (φ.symm (Pi.single i x))
    obtain ⟨a', rfl⟩ := hf a
    obtain ⟨s', hsf⟩ := hf (s : S)
    have hsunit : IsUnit (ψ s') := by
      change IsUnit (φ (g (f s')))
      rw [hsf]
      exact (GoldieQuotient.isUnit_ι s).map φ.toMonoidHom
    have hsmul : ψ s' * Pi.single i x = ψ a' := by
      change φ (g (f s')) * Pi.single i x = φ (g (f a'))
      rw [hsf, ← φ.apply_symm_apply (Pi.single i x), ← map_mul]
      exact congrArg φ hs
    refine ⟨π s', π a', ?_, ?_⟩
    · rw [hpπ]
      exact hsunit.map (Pi.evalRingHom B i).toMonoidHom
    · rw [hpπ, hpπ]
      have := congrFun hsmul i
      simpa using this
  have hb' : IsBezout (A i) := IsBezout.of_surjective π hπs
  have ha' := ACCPCorner.P_88_right_corner (he.idem i) hacc
  have hcases := injective_or_surjective_of_matrix_fractions hb' ha' p hn' hpfrac
  refine ⟨hb', ha', ?_⟩
  rcases hcases with h | h
  · refine Or.inl ⟨?_, P_86_left_of_injective_fractions p h hpfrac,
      P_89_right_of_injective p h⟩
    intro x hx
    have hzero : f x.val = 0 := h11 _ fun y => by
      obtain ⟨r, rfl⟩ := hf y
      have hprod : x.val * r * x.val = (x * π r * x).val := by
        change x.val * r * x.val = x.val * (e i * r * e i) * x.val
        obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff (he.idem i)).mp x.property
        simp only [← mul_assoc, hr, mul_assoc (x.val * r), hl]
      rw [← map_mul, ← map_mul, hprod, hx, show (0 : A i).val = 0 from rfl, map_zero]
    exact h (by
      change ψ x.val i = p 0
      rw [hkerψ.mpr hzero, Pi.zero_apply, map_zero])
  · exact Or.inr (P_25_of_surjective p h fun a ha => by
      obtain ⟨k, hk⟩ := hn'
      have := Ideal.pow_mem_pow ha k
      exact ⟨k, by simpa [hk] using this⟩)

/-- The finite factors each supply the two annihilator-based chain conditions. -/
theorem chainConditions_of_quotient {S : Type u} [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (hnil : IsNilpotent (RingHom.ker f))
    (hb : IsBezout R) (hacc : P_88.right R) (h11 : P_11 S) (h86 : P_86.left S) :
    P_86.left R ∧ P_89.right R := by
  obtain ⟨n, A, _, η, hA⟩ := exists_ringEquiv_pi_of_quotient f hf hnil hb hacc h11 h86
  by_cases hn : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hn
    have hfac (i : Fin n) : P_86.left (A i) ∧ P_89.right (A i) := by
      obtain ⟨hb', hacc', hcases⟩ := hA i
      rcases hcases with ⟨_, h86', h89'⟩ | h25
      · exact ⟨h86', h89'⟩
      · have h66 := BezoutACCP.isPrincipalIdealRing_of_semiperfect h25 hb' hacc'
        exact ⟨T_10 ((T_49.mp h66).1), T_101608 ⟨h66, T_100 h25.1⟩⟩
    refine ⟨PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_86 A η (fun i => (hfac i).1), ?_⟩
    exact PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_89 (fun i => (A i)ᵐᵒᵖ)
      ((RingEquiv.op η).trans (RingEquiv.piMulOpposite A)) fun i => (hfac i).2
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have : Subsingleton R := η.injective.subsingleton
    refine ⟨T_10 (show IsNoetherianRing R from inferInstance), ?_⟩
    intro x hx _
    exact ⟨0, fun a _ => by
      obtain ⟨X, hX⟩ := hx 0
      rw [hX]
      exact fun _ _ => Subsingleton.elim _ _⟩

/-- Right annihilator ACC is one of the chain conditions obtained from the quotient. -/
theorem P_89_right_of_quotient {S : Type u} [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (hnil : IsNilpotent (RingHom.ker f))
    (hb : IsBezout R) (hacc : P_88.right R) (h11 : P_11 S) (h86 : P_86.left S) :
    P_89.right R := (chainConditions_of_quotient f hf hnil hb hacc h11 h86).2

end BezoutGoldieNilKernel
end DartLean
