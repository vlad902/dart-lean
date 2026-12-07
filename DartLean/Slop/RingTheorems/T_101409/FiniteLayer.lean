module

public import DartLean.Slop.RingTheorems.T_101409.Terminal
public import DartLean.Slop.FPF.FPFAdicLayers

@[expose] public section

namespace DartLean.CoherentPIRadical.DomainLayers

/-! # Finite left rank and right divisibility of nonterminal layers

For complementary powers, an ordinary annihilator lies in the nonterminal layer. Its finite
generators span the layer after left Ore localization, since terminal products are left torsion.
-/

open FPFAdicLayers OreLocalization

universe u

variable {R : Type u} [Ring R] {P : Ideal R} [P.IsTwoSided] [IsDomain (R ⧸ P)]
variable (H : DomainLayers P)

local notation "π" => Ideal.Quotient.mk P

omit [P.IsTwoSided] [IsDomain (R ⧸ P)] in
private theorem pow_ne_bot_of_le {n k : ℕ} (hn : P ^ n ≠ ⊥) (hk : k ≤ n) : P ^ k ≠ ⊥ :=
  fun h => hn (le_antisymm (h ▸ Ideal.pow_le_pow_right hk) bot_le)

include H in
private theorem mul_notMem_of_nonzero_classes {n : ℕ} (hn : P ^ n ≠ ⊥) (hP : P ^ (n + 1) = ⊥)
    {i j : ℕ} (hj : 0 < j) (hij : i + j < n) {x y : R}
    (hx : x ∈ P ^ i) (hy : y ∈ P ^ j)
    (hx0 : x ∉ P ^ (i + 1)) (hy0 : y ∉ P ^ (j + 1)) :
    x * y ∉ P ^ (i + j + 1) := by
  intro hxy
  have hin := pow_ne_bot_of_le hn (show i + 1 ≤ n by omega)
  have hjn := pow_ne_bot_of_le hn (show j + 1 ≤ n by omega)
  have hijn := pow_ne_bot_of_le hn (show i + j + 1 ≤ n by omega)
  have hallY (z : R) (hz : z ∈ P ^ j) : x * z ∈ P ^ (i + j + 1) := by
    by_cases hz' : z ∈ P ^ (j + 1)
    · rw [Nat.add_assoc]
      exact DartLean.PIRNilDomain.mul_mem_pow P hx hz'
    obtain ⟨a, b, ha, hb, he⟩ := H.common_right_multiple j hjn hP hy hz hy0 hz'
    apply H.right_regular (i + j) hijn hP (DartLean.PIRNilDomain.mul_mem_pow P hx hz) hb
    rw [mul_assoc, ← he, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hxy
  have hall (w : R) (hw : w ∈ P ^ i) (z : R) (hz : z ∈ P ^ j) :
      w * z ∈ P ^ (i + j + 1) := by
    by_cases hw' : w ∈ P ^ (i + 1)
    · rw [show i + j + 1 = i + 1 + j by omega]
      exact DartLean.PIRNilDomain.mul_mem_pow P hw' hz
    obtain ⟨a, b, ha, hb, he⟩ := H.common_right_multiple i hin hP hx hw hx0 hw'
    obtain ⟨v, hv, hvz⟩ := H.left_divides hb (j - 1) z (by rwa [Nat.sub_add_cancel hj])
    rw [Nat.sub_add_cancel hj] at hv
    rw [← hvz, ← mul_assoc, ← he, mul_assoc]
    exact hallY (a * v) (Ideal.mul_mem_left _ a hv)
  apply pow_ne_bot_of_le hn (show i + j ≤ n by omega)
  apply pow_eq_bot_of_pow_eq_succ hP
  refine le_antisymm ?_ (Ideal.pow_le_pow_right (by omega))
  intro w hw
  rw [Ideal.IsTwoSided.pow_add] at hw
  exact Submodule.mul_induction_on hw (fun a ha b hb => hall a ha b hb) (fun _ _ => add_mem)

include H in
private theorem exists_complementary_annihilator {n i : ℕ}
    (hn : P ^ n ≠ ⊥) (hP : P ^ (n + 1) = ⊥) (hi : 0 < i) (hin : i < n) :
    ∃ y ∈ P ^ (n - i), leftAnnihilator {y} ≤ P ^ i := by
  let j := n - i
  have hj : 0 < j := Nat.sub_pos_of_lt hin
  have hjlt : j < n := by dsimp [j]; omega
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ P ^ j, y ∉ P ^ (j + 1) := by
    by_contra! h
    apply pow_ne_bot_of_le hn hjlt.le
    exact pow_eq_bot_of_pow_eq_succ hP (le_antisymm h (Ideal.pow_le_pow_right (by omega)))
  refine ⟨y, hy, fun x hx => ?_⟩
  have hxy : x * y = 0 := mem_leftAnnihilator_singleton.mp hx
  have hxpow : ∀ k ≤ i, x ∈ P ^ k := by
    intro k hk
    induction k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
        have hxk : x ∈ P ^ k := ih (Nat.le_of_lt hk)
        by_contra hxk'
        apply H.mul_notMem_of_nonzero_classes hn hP hj (show k + j < n by dsimp [j]; omega)
          hxk hy hxk' hy0
        rw [hxy]
        exact zero_mem _
  exact hxpow i le_rfl

include H in
/-- Nonterminal right multiplication by an outsider is surjective on the adic layer. -/
theorem right_surjective_layer {n i : ℕ}
    (hn : P ^ n ≠ ⊥) (hP : P ^ (n + 1) = ⊥) (hi : 0 < i) (hin : i < n)
    (hmax : ¬ P.IsMaximal) {s : R} (hs : s ∉ P)
    (x : R) (hx : x ∈ P ^ i) : ∃ v ∈ P ^ i, x - v * s ∈ P ^ (i + 1) := by
  classical
  let A := R ⧸ P
  let : OreSet (nonZeroDivisors A) := (DistributiveNoetherianDuo.nonempty_oreSet_of_distrib H.leftDistrib).some
  let K := DistributiveNoetherianDuo.Qt A
  let W := OreLocalization (nonZeroDivisors A) (Layer P i)
  let num : Layer P i →ₛₗ[(OreLocalization.numeratorRingHom : A →+* K)] W :=
    FPFOreBimodule.numeratorLinearMap
  let fm : Layer P i →ₗ[A] Layer P i := FPFOreBimodule.scalarMap (MulOpposite.op (π s))
  let F : W →ₗ[K] W := FPFOreBimodule.map fm
  have hni := pow_ne_bot_of_le hn (show i + 1 ≤ n by omega)
  have leftInj (c : nonZeroDivisors A) :
      Function.Injective fun v : Layer P i => (c : A) • v := by
    intro a b hab
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c : A)
    obtain ⟨y, rfl⟩ := mk_surjective P i a
    obtain ⟨z, rfl⟩ := mk_surjective P i b
    change (c : A) • FPFAdicLayers.mk P i y = (c : A) • FPFAdicLayers.mk P i z at hab
    rw [← hr, residue_smul_mk, residue_smul_mk, mk_eq_mk_iff] at hab
    apply (mk_eq_mk_iff P i).mpr
    apply H.left_regular i hni hP ((P ^ i).sub_mem y.property z.property)
    · intro h
      exact nonZeroDivisors.coe_ne_zero c (hr ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
    · simpa only [Submodule.coe_smul, smul_eq_mul, mul_sub] using hab
  have numInj : Function.Injective num := FPFOreBimodule.numerator_injective leftInj
  have numSurj : Function.Surjective num := by
    intro v
    induction v using OreLocalization.ind with
    | _ v c =>
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c : A)
      have hrP : r ∉ P := fun h => nonZeroDivisors.coe_ne_zero c (hr ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
      obtain ⟨y, rfl⟩ := mk_surjective P i v
      obtain ⟨z, hz, hzy⟩ := H.left_divides hrP (i - 1) y.val
        (by rw [Nat.sub_add_cancel hi]; exact y.property)
      rw [Nat.sub_add_cancel hi] at hz
      refine ⟨FPFAdicLayers.mk P i ⟨z, hz⟩, ?_⟩
      have he : (c : A) • FPFAdicLayers.mk P i ⟨z, hz⟩ = FPFAdicLayers.mk P i y := by
        rw [← hr, residue_smul_mk]
        exact congrArg (FPFAdicLayers.mk P i) (Subtype.ext hzy)
      change FPFAdicLayers.mk P i ⟨z, hz⟩ /ₒ (1 : nonZeroDivisors A) = _
      simpa only [mul_one, Submonoid.smul_def, he] using
        OreLocalization.expand' (FPFAdicLayers.mk P i ⟨z, hz⟩) 1 c
  have fInj : Function.Injective fm := by
    intro a b hab
    obtain ⟨y, rfl⟩ := mk_surjective P i a
    obtain ⟨z, rfl⟩ := mk_surjective P i b
    change MulOpposite.op (π s) • FPFAdicLayers.mk P i y = MulOpposite.op (π s) • FPFAdicLayers.mk P i z at hab
    rw [residue_op_smul_mk, residue_op_smul_mk, mk_eq_mk_iff] at hab
    apply (mk_eq_mk_iff P i).mpr
    apply H.right_regular i hni hP ((P ^ i).sub_mem y.property z.property) hs
    simpa only [sub_mul] using hab
  obtain ⟨y, hy, hAnn⟩ := H.exists_complementary_annihilator hn hP hi hin
  let L := leftAnnihilator ({y} : Set R)
  let G : L →ₛₗ[(OreLocalization.numeratorRingHom : A →+* K).comp π] W :=
    { toFun := fun z => num (FPFAdicLayers.mk P i ⟨z, hAnn z.property⟩)
      map_add' := by
        intro b c
        rw [← map_add, ← map_add]
        rfl
      map_smul' := by
        intro a z
        change num (FPFAdicLayers.mk P i ⟨a * z.val, hAnn (L.mul_mem_left a z.property)⟩) =
          (OreLocalization.numeratorRingHom (π a) : K) • num (FPFAdicLayers.mk P i ⟨z, hAnn z.property⟩)
        rw [← num.map_smulₛₗ (π a) (FPFAdicLayers.mk P i ⟨z, hAnn z.property⟩), residue_smul_mk]
        rfl }
  let : Module.Finite R L := Module.Finite.of_fg_top ((Submodule.fg_top L).mpr (H.fg_ann y))
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := L)
  let U := Submodule.span K ((G : L → W) '' (t : Set L))
  have hG (z : L) : G z ∈ U := by
    have hz : z ∈ Submodule.span R (t : Set L) := ht ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | smul a b _ hb => rw [G.map_smulₛₗ]; exact U.smul_mem _ hb
  have hU : U = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    obtain ⟨z, rfl⟩ := numSurj w
    obtain ⟨z, rfl⟩ := mk_surjective P i z
    have hzy : z.val * y ∈ P ^ n := by
      rw [← Nat.add_sub_of_le hin.le]
      exact DartLean.PIRNilDomain.mul_mem_pow P z.property hy
    obtain ⟨c, hc, hcz⟩ := H.left_torsion_terminal (by omega) hP hn hmax _ hzy
    have hczL : c * z.val ∈ L := mem_leftAnnihilator_singleton.mpr (by rw [mul_assoc, hcz])
    have hU' := hG ⟨c * z.val, hczL⟩
    have hU'' : (OreLocalization.numeratorRingHom (π c) : K) • num (FPFAdicLayers.mk P i z) ∈ U := by
      change num (FPFAdicLayers.mk P i ⟨c * z.val, hAnn hczL⟩) ∈ U at hU'
      rwa [← num.map_smulₛₗ (π c) (FPFAdicLayers.mk P i z), residue_smul_mk]
    have hc0 : (OreLocalization.numeratorRingHom (π c) : K) ≠ 0 :=
      DistributiveNoetherianDuo.ι_ne_zero (fun h => hc (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have hfin := U.smul_mem ((OreLocalization.numeratorRingHom (π c) : K)⁻¹) hU''
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hfin
  let : Module.Finite K W := ⟨⟨t.image G, by simpa only [Finset.coe_image] using hU⟩⟩
  have hsurj : Function.Surjective F :=
    LinearMap.injective_iff_surjective.mp (FPFOreBimodule.map_injective fm fInj)
  obtain ⟨v, hv⟩ := hsurj (num (FPFAdicLayers.mk P i ⟨x, hx⟩))
  obtain ⟨v, rfl⟩ := numSurj v
  have hv' : fm v = FPFAdicLayers.mk P i ⟨x, hx⟩ := numInj (by
    change FPFOreBimodule.map fm (v /ₒ (1 : nonZeroDivisors A)) = _ at hv
    rw [FPFOreBimodule.map_oreDiv] at hv
    exact hv)
  obtain ⟨v, rfl⟩ := mk_surjective P i v
  change MulOpposite.op (π s) • FPFAdicLayers.mk P i v = FPFAdicLayers.mk P i ⟨x, hx⟩ at hv'
  rw [residue_op_smul_mk] at hv'
  exact ⟨v, v.property, (mk_eq_mk_iff P i).mp hv'.symm⟩

end DartLean.CoherentPIRadical.DomainLayers
