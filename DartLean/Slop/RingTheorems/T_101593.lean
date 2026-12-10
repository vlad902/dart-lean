module

public import DartLean.Slop.FPF.FPFRadicalAbsorption
public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers
public import DartLean.Slop.RingTheorems.T_100651
public import DartLean.Slop.Socle.TopSimpleSocleHelpers

@[expose] public section

/-! # Simple tops of finite-dimensional FPF rings with opposite socle

The injective hull gives a semisimple ring of fractions modulo the singular ideal, following
T. G. Faticoni, *Localization in finite-dimensional FPF rings*, Pacific J. Math. 134 (1988),
Corollary 3.3. Extending the annihilator of a simple right ideal to this ring and pulling
back a complement produces a minimal right ideal of the top. No published statement of
this implication is known.
-/

namespace DartLean

open MulOpposite

universe u

section Fractions

variable {B Q : Type u} [Ring B] [Ring Q] (f : B →+* Q)

/-- A left ideal extended to a ring of left fractions consists of left fractions with
numerators in that ideal. -/
private theorem mem_map_has_fraction
    (hclear : ∀ q : Q, ∃ d b : B, IsUnit (f d) ∧ f d * q = f b)
    (M : Ideal B) {q : Q} (hq : q ∈ M.map f) :
    ∃ d b : B, b ∈ M ∧ IsUnit (f d) ∧ f d * q = f b := by
  let I : Ideal Q :=
    { carrier := {q | ∃ d b : B, b ∈ M ∧ IsUnit (f d) ∧ f d * q = f b}
      zero_mem' := ⟨1, 0, M.zero_mem, by simp, by simp⟩
      add_mem' := by
        intro x y
        rintro ⟨d, b, hb, ⟨v, hv⟩, hx⟩ ⟨e, c, hc, he, hy⟩
        obtain ⟨k, a, hk, ha⟩ := hclear (f e * ↑v⁻¹)
        have hka : f k * f e = f a * f d := by
          rw [← ha, ← hv]
          simp [mul_assoc]
        refine ⟨k * e, a * b + k * c, M.add_mem (M.mul_mem_left _ hb) (M.mul_mem_left _ hc),
          by simpa only [map_mul] using hk.mul he, ?_⟩
        simp only [map_mul, map_add, mul_add]
        rw [hka, mul_assoc, hx, ← hka, mul_assoc, hy]
      smul_mem' := by
        intro a q
        rintro ⟨d, b, hb, ⟨v, hv⟩, hq⟩
        obtain ⟨k, c, hk, hc⟩ := hclear (a * ↑v⁻¹)
        have hka : f k * a = f c * f d := by
          rw [← hc, ← hv]
          simp [mul_assoc]
        refine ⟨k, c * b, M.mul_mem_left _ hb, hk, ?_⟩
        change f k * (a * q) = f (c * b)
        rw [← mul_assoc, hka, mul_assoc, hq, map_mul] }
  have hMI : M.map f ≤ I := Ideal.map_le_iff_le_comap.mpr fun b hb =>
    show f b ∈ I from ⟨1, b, hb, by simp, by simp⟩
  exact hMI hq

/-- A simple ring top is Artinian if a nonzero socle exists and the ring has a
semisimple ring of left fractions with regular denominators and kernel inside the radical. -/
private theorem artinian_top_of_left_fractions [IsSemisimpleRing Q]
    (hclear : ∀ q : Q, ∃ d b : B, IsUnit (f d) ∧ f d * q = f b)
    (hreg : ∀ d : B, IsUnit (f d) → ∀ x : B, d * x = 0 → x = 0)
    (hker : ∀ r : B, f r = 0 → r ∈ Ring.jacobson B)
    (hs : P_29 B) (hS : P_100.left B) : P_30 B := by
  have hS' : Ring.socle B ≠ ⊥ := hS
  have hA : ∃ S : Ideal B, IsAtom S := by
    by_contra! h
    apply hS'
    rw [socle_eq_sSup_atoms, eq_bot_iff]
    exact sSup_le fun S hS => False.elim (h S hS)
  obtain ⟨S, hS⟩ := hA
  have : IsSimpleModule B S := isSimpleModule_iff_isAtom.mpr hS
  have := IsSimpleModule.nontrivial (R := B) (M := S)
  obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  let M : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B S s)
  have hM {r : B} : r ∈ M ↔ r * (s : B) = 0 := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact Subtype.ext_iff
  have hJM : Ring.jacobson B ≤ M := fun r hr => LinearMap.mem_ker.mpr
    (Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator B S hr) s)
  have hMt : M.map f ≠ ⊤ := by
    intro ht
    have h1 : (1 : Q) ∈ M.map f := by rw [ht]; exact Submodule.mem_top
    obtain ⟨d, b, hb, hd, he⟩ := mem_map_has_fraction f hclear M h1
    rw [mul_one] at he
    have hb' : IsUnit (f b) := he ▸ hd
    exact hs0 (Subtype.ext (hreg b hb' _ (hM.mp hb)))
  obtain ⟨K, hK⟩ := exists_isCompl (M.map f)
  have hKt : K ≠ ⊥ := by
    intro hk
    simpa [hk] using hMt (by simpa [hk] using hK.sup_eq_top)
  let D := K.comap f
  have hD (r : B) (hr : r ∈ D) (hm : r ∈ M) : r ∈ Ring.jacobson B :=
    hker r (Submodule.disjoint_def.mp hK.disjoint (f r) (Ideal.mem_map_of_mem f hm) hr)
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKt
  obtain ⟨d, b, hd, hb⟩ := hclear q
  have hbD : b ∈ D := by
    change f b ∈ K
    rw [← hb]
    exact K.mul_mem_left _ hq
  have hbM : b ∉ M := by
    intro hm
    have hzero := Submodule.disjoint_def.mp hK.disjoint (f b) (Ideal.mem_map_of_mem f hm) hbD
    rw [← hb] at hzero
    exact hq0 (hd.mul_left_cancel (by simpa using hzero))
  let J := Ring.jacobson B
  let π := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let L := D.map π
  have hlt : IsAtom L := by
    refine ⟨fun hz => hbM (hJM (Ideal.Quotient.eq_zero_iff_mem.mp ?_)), ?_⟩
    · have h : π b ∈ L := Ideal.mem_map_of_mem π hbD
      rw [hz, Submodule.mem_bot] at h
      exact h
    · intro U hU
      by_contra hU0
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      obtain ⟨a, haD, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp (hU.le hu)
      have haM : a ∉ M := fun ha => hu0 (Ideal.Quotient.eq_zero_iff_mem.mpr (hD a haD ha))
      have has : a • s ≠ 0 := fun h => haM (LinearMap.mem_ker.mpr h)
      have hsurj := (isSimpleModule_iff_toSpanSingleton_surjective.mp
        (inferInstance : IsSimpleModule B S)).2 (a • s) has
      apply hU.not_ge
      intro y hy
      obtain ⟨z, hzD, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hy
      obtain ⟨c, hc⟩ := hsurj (z • s)
      have hzM : z - c * a ∈ M := by
        change (z - c * a) • s = 0
        rw [sub_smul, mul_smul, sub_eq_zero]
        exact hc.symm
      have hz : π z = π c * π a := by
        rw [← map_mul]
        exact Ideal.Quotient.eq.mpr (hD _ (D.sub_mem hzD (D.mul_mem_left _ haD)) hzM)
      rw [hz]
      exact U.mul_mem_left _ hu
  have : IsSimpleRing (B ⧸ Ring.jacobson B) := hs
  have hArt : (∃ I : Ideal (B ⧸ Ring.jacobson B), IsAtom I) ↔
      IsArtinianRing (B ⧸ Ring.jacobson B) := (IsSimpleRing.tfae (R := B ⧸ Ring.jacobson B)).out 3 2
  exact ⟨hs, hArt.mp ⟨L, hlt⟩⟩

end Fractions

open HullSemisimpleRep

variable {R : Type u} [Ring R]

private theorem artinian_top (hf : P_79.{u}.left R) (hdim : P_85.left R)
    (htop : P_29 R) (hs : P_100.right R) : P_30 R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let Δ := QCNonIBN.singularIdeal R E
  let Q := Module.End R E ⧸ Δ
  let p : Module.End R E →+* Q := Ideal.Quotient.mk Δ
  let f : Rᵐᵒᵖ →+* Q := (RingEquiv.opOp Q).symm.toRingHom.comp (RingHom.op (rep hι))
  have hf_eq (a : Rᵐᵒᵖ) : f a = p (ext hι (unop a)) := rfl
  have : IsSemisimpleRing Q := HullSemisimpleRep.isSemisimpleRing hι hdim
  have hclear (q : Q) : ∃ d b : Rᵐᵒᵖ, IsUnit (f d) ∧ f d * q = f b := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := Δ) q
    obtain ⟨γ, hγ, hγR, ⟨b, hb⟩⟩ :=
      FPFRegularLift.exists_unit_maps_to_ring hf hdim hι (g (ι 1))
    obtain ⟨d, hd⟩ := hγR 1
    have key (k : Module.End R E) (x : R) (hx : k (ι 1) = ι x) :
        p k = f (op x) := by
      rw [hf_eq, Ideal.Quotient.eq]
      apply QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
      intro r
      rw [LinearMap.sub_apply, ext_apply, sub_eq_zero]
      have hr : ι r = r • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [unop_op, hr, map_smul, hx, ← map_smul, smul_eq_mul]
    have hd' := key γ d hd.symm
    have hb' := key (γ * g) b hb.symm
    exact ⟨op d, op b, hd' ▸ hγ.map p, by rw [← hd', ← map_mul, hb']⟩
  have hreg (d : Rᵐᵒᵖ) (hd : IsUnit (f d)) (x : Rᵐᵒᵖ) (hdx : d * x = 0) : x = 0 := by
    rw [hf_eq] at hd
    obtain ⟨q, hq⟩ := hd.exists_left_inv
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := Δ) q
    have hk : g * ext hι (unop d) - 1 ∈ Δ := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_mul, map_one, hq, sub_self])
    have hu := InjectiveStablyFinite.isUnit_one_add_of_isEssential_ker hι.injective_module hk
    rw [add_comm, sub_add_cancel] at hu
    apply unop_injective
    change unop x = 0
    apply hι.injective_map
    apply ((Module.End.isUnit_iff _).mp hu).1
    have hzero : unop x * unop d = 0 := congrArg unop hdx
    simp [mul_apply_eq_comp, ext_apply, hzero]
  have hker (r : Rᵐᵒᵖ) (hr : f r = 0) : r ∈ Ring.jacobson Rᵐᵒᵖ := by
    by_contra hn
    obtain ⟨n, a, b, he⟩ := exists_sum_mul_mul_eq_one_of_P_29 (P_29.symmetric htop) hn
    have hz : (1 : Q) = 0 := by
      rw [← map_one f, ← he, map_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [hr]
    have hQ : f (0 : Rᵐᵒᵖ) = 1 := (map_zero f).trans hz.symm
    have hu : IsUnit (f (0 : Rᵐᵒᵖ)) := hQ ▸ isUnit_one
    have hR : Nontrivial (Rᵐᵒᵖ) := by
      have : IsSimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := P_29.symmetric htop
      exact Function.Surjective.nontrivial
        (Ideal.Quotient.mk_surjective (I := Ring.jacobson Rᵐᵒᵖ))
    exact one_ne_zero (hreg 0 hu 1 (zero_mul 1))
  exact P_30.well_defined (RingEquiv.opOp R).symm
    (P_30.symmetric (artinian_top_of_left_fractions f hclear hreg hker (P_29.symmetric htop) hs))

/-- A nonzero right socle forces the simple top to be Artinian, hence the ring is right Kasch
and left self-injective. -/
@[dart_ring_theorem]
theorem T_101593 : P_79.{u}.left R ∧ P_85.left R ∧ P_29 R ∧ P_100.right R →
    P_30 R ∧ P_80.left R := by
  rintro ⟨hf, hd, ht, hs⟩
  have h30 := artinian_top hf hd ht hs
  have hK := T_100651 (R := Rᵐᵒᵖ) ⟨P_30.symmetric h30, hs⟩
  exact ⟨h30, FPFKasch.injective_of_P_81_right hf (FPFKaschSemilocal.semilocal hf hK) hK⟩

/-- The opposite-ring form. -/
theorem T_101593_right : P_79.{u}.right R ∧ P_85.right R ∧ P_29 R ∧ P_100.left R →
    P_30 R ∧ P_80.right R := by
  rintro ⟨hf, hd, ht, hs⟩
  obtain ⟨h30, h80⟩ := T_101593 (R := Rᵐᵒᵖ)
    ⟨hf, hd, P_29.symmetric ht, (RingProperty.left_iff_right_op R).mp hs⟩
  exact ⟨P_30.well_defined (RingEquiv.opOp R).symm (P_30.symmetric h30), h80⟩

end DartLean
