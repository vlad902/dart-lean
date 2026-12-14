module

public import DartLean.Slop.RingTheorems.T_102128
public import DartLean.Slop.RingTheorems.T_102142
public import DartLean.Slop.Divisibility.BezoutSemiperfectCompressible

@[expose] public section

/-! # Left Bézout with ACC on right annihilators implies right mininjectivity

A simple right ideal has finite Schur dimension by finite left uniform dimension.
A perturbation of a Bézout cofactor strictly decreases its left annihilator, giving
nilpotence in the quotient by the left fixer ideal. Right annihilator ACC makes the
fixer ideal a single annihilator. It then has a central identity, and mininjectivity
on the supporting semiperfect factor follows from its nil radical.

Nicholson and Yousif, *Quasi-Frobenius Rings*, Lemma 2.1, supplies the elementwise
formulation of mininjectivity. A search found no published source for the implication.
-/

namespace DartLean

open MulOpposite T_120 BezoutAnnihilator BezoutMininjectiveResidue
  BezoutMininjectiveFixers RightMin

universe u

variable {R : Type u} [Ring R]

private theorem finite_over_end_of_finiteUniformDimension (h : P_85.left R)
    (S : Ideal Rᵐᵒᵖ) [IsSimpleModule Rᵐᵒᵖ S] : Module.Finite (Module.End Rᵐᵒᵖ S) S := by
  classical
  let D := Module.End Rᵐᵒᵖ S
  let : DivisionRing D := Module.End.instDivisionRing
  let I := Module.Free.ChooseBasisIndex D S
  let b : Module.Basis I D S := Module.Free.chooseBasis D S
  suffices Finite I from Module.Finite.of_basis b
  apply Finite.of_not_infinite
  intro hi
  let j := Infinite.natEmbedding I
  let x (i : ℕ) : R := (b (j i)).val.unop
  let L (i : ℕ) : Ideal R := Ideal.span {x i}
  refine h ⟨L, fun i hbot => b.ne_zero (j i) ?_, iSupIndep_def.mpr fun i => ?_⟩
  · have hx : x i ∈ L i := Ideal.mem_span_singleton_self _
    rw [hbot] at hx
    exact Subtype.ext (unop_injective ((Submodule.mem_bot R).mp hx))
  · let e : Module.End D S := b.constr ℕ (fun k => if k = j i then b k else 0)
    -- Choose a multiplier on every finite relation instead of all basis vectors at once.
    rw [Submodule.disjoint_def]
    intro a ha hrest
    let V : Ideal R := Ideal.span (x '' {k | k ≠ i})
    have hV : (⨆ k, ⨆ (_ : k ≠ i), L k) ≤ V := by
      refine iSup_le fun k => iSup_le fun hk => ?_
      exact (Ideal.span_singleton_le_iff_mem V).mpr (Ideal.subset_span ⟨k, hk, rfl⟩)
    obtain ⟨F, hF, haF⟩ := Submodule.mem_span_finite_of_mem_span (hV hrest)
    let g (z : F) : ℕ := (hF z.property).choose
    have hg (z : F) : g z ≠ i ∧ x (g z) = z.val := (hF z.property).choose_spec
    let G := Finset.univ.image (fun z : F => b (j (g z)))
    obtain ⟨t, ht⟩ := jacobson_density e (insert (b (j i)) G)
    have hfix : x i * t.unop = x i := by
      have hh := ht (b (j i)) (Finset.mem_insert_self _ _)
      rw [show e (b (j i)) = b (j i) by simp [e, Module.Basis.constr_basis]] at hh
      exact congrArg (fun y : S => y.val.unop) hh.symm
    have hkill (z : F) : z.val * t.unop = 0 := by
      have hh := ht (b (j (g z)))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
      rw [show e (b (j (g z))) = 0 by
        simp [e, Module.Basis.constr_basis, (hg z).1]] at hh
      rw [← (hg z).2]
      exact congrArg (fun y : S => y.val.unop) hh.symm
    have haKill : a * t.unop = 0 := by
      have hker : Ideal.span (F : Set R) ≤ LinearMap.ker (LinearMap.mulRight R t.unop) :=
        Submodule.span_le.mpr fun z hz => hkill ⟨z, hz⟩
      exact hker haF
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rwa [mul_assoc, hfix] at haKill

private theorem perturb_cofactor [IsBezout R] (hdcc : P_90.left R)
    {p d : R} (hd : leftAnnihilator {d} ≠ ⊥) :
    ∃ p', p' * d = p * d ∧ lann {p'} ⊂ lann {p * d} := by
  have hle : lann ({p} : Set R) ⊆ lann {p * d} :=
    leftAnnihilator_singleton_le_mul_right p d
  by_cases he : lann {p} = lann {p * d}
  · have hdisj : Disjoint (Ideal.span {p}) (leftAnnihilator {d}) := by
      refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have hb : b ∈ lann {p * d} := by
        simpa [lann, ← mul_assoc] using (mem_leftAnnihilator_singleton.mp hx')
      rw [← he] at hb
      exact mem_leftAnnihilator_singleton.mp hb
    obtain ⟨a, ha, haY⟩ := Set.not_subset.mp (lann_not_le hdcc hd hdisj)
    change ¬ ∀ w ∈ leftAnnihilator {d}, a * w = 0 at haY
    push Not at haY
    obtain ⟨w, hw, haw⟩ := haY
    have hprod : (p + w) * d = p * d := by
      rw [add_mul, mem_leftAnnihilator_singleton.mp hw, add_zero]
    refine ⟨p + w, hprod, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · rw [← hprod]
      exact leftAnnihilator_singleton_le_mul_right _ _
    · intro he'
      have h1 : a ∈ leftAnnihilator {p} := ha
      have h2 : a ∈ lann {p + w} := he'.symm ▸ (he ▸ ha)
      apply haw
      simpa [mul_add, mem_leftAnnihilator_singleton.mp h1] using
        (mem_leftAnnihilator_singleton.mp h2)
  · exact ⟨p, rfl, Set.ssubset_iff_subset_ne.mpr ⟨hle, he⟩⟩

private theorem wf_lann (hdcc : P_90.left R) :
    WellFounded (fun a b : R => lann {a} ⊂ lann {b}) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨n, hn⟩ := hdcc (fun n => lann {f n}) (fun n => ⟨{f n}, rfl⟩)
    (fun n => (hf n).subset)
  exact (hf n).not_subset hn

private theorem fixedIdeal_eq_rann [IsBezout R] (hacc : P_89.right R)
    {A : Type u} [Ring A] [IsDedekindFiniteMonoid A]
    (f : R →+* A) (hf : Function.Surjective f) :
    ∃ t : R, f t = 1 ∧ ∀ x : R, x ∈ fixedIdeal f hf ↔ t * x = 0 := by
  let T := {t : R // f t = 1}
  have hw : WellFounded (fun a b : T => lann {op b.val} ⊂ lann {op a.val}) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨g, hg⟩ => ?_⟩
    obtain ⟨n, hn⟩ := hacc (fun n => lann {op (g n).val}) (fun n => ⟨_, rfl⟩)
      (fun n => (hg n).subset)
    exact (hg n).not_subset hn
  obtain ⟨t, -, ht⟩ := hw.has_min Set.univ ⟨⟨1, map_one f⟩, Set.mem_univ _⟩
  refine ⟨t.val, t.property, fun x => ⟨?_, fun hx => ⟨t.val, t.property, hx⟩⟩⟩
  rintro ⟨s, hs, hsx⟩
  obtain ⟨a, b, ha, hab⟩ := exists_left_multiple f hf
    (by rw [t.property]; exact isUnit_one) s
  let v : T := ⟨a * s, by simp [ha, hs]⟩
  have hle : lann ({op t.val} : Set Rᵐᵒᵖ) ⊆ lann {op v.val} := by
    intro w hw
    have hh : t.val * w.unop = 0 :=
      congrArg unop (mem_leftAnnihilator_singleton.mp hw)
    change w ∈ leftAnnihilator {op (a * s)}
    rw [mem_leftAnnihilator_singleton]
    apply unop_injective
    change a * s * w.unop = 0
    rw [hab, mul_assoc, hh, mul_zero]
  have hge : lann ({op v.val} : Set Rᵐᵒᵖ) ⊆ lann {op t.val} := by
    by_contra hn
    exact ht v (Set.mem_univ v) (lt_of_le_not_ge hle hn)
  have hx : op x ∈ lann {op v.val} := by
    change op x ∈ leftAnnihilator {op (a * s)}
    rw [mem_leftAnnihilator_singleton]
    apply unop_injective
    change a * s * x = 0
    rw [mul_assoc, hsx, mul_zero]
  exact congrArg unop (mem_leftAnnihilator_singleton.mp (hge hx))

private theorem exists_pow_mem_fixers [IsBezout R] (hdcc : P_90.left R)
    {A : Type u} [Ring A] [IsDedekindFiniteMonoid A]
    (f : R →+* A) (hf : Function.Surjective f)
    (hdetect : ∀ d, ¬ IsUnit (f d) → leftAnnihilator {d} ≠ ⊥)
    {w z : R} (hwz : w * z = 0) (hz : f z = 0) :
    ∃ n : ℕ, z ^ n ∈ fixedIdeal f hf := by
  suffices ∀ p : R, ∀ (d b : R) (n : ℕ), w = p * d → z ^ n = b * d →
      ∃ m : ℕ, z ^ m ∈ fixedIdeal f hf from this w 1 1 0 (by simp) (by simp)
  intro p
  refine (wf_lann hdcc).induction (C := fun p =>
    ∀ (D b : R) (n : ℕ), w = p * D → z ^ n = b * D →
      ∃ m : ℕ, z ^ m ∈ fixedIdeal f hf) p fun p ih D b n hp hb => ?_
  by_cases hu : IsUnit (f p)
  · obtain ⟨t, c, ht, hc⟩ := exists_left_multiple f hf hu 1
    have hDz : D * z ∈ fixedIdeal f hf := by
      refine ⟨t, ht, ?_⟩
      rw [mul_one] at hc
      rw [hc, mul_assoc c p, ← mul_assoc p D, ← hp, hwz, mul_zero]
    exact ⟨n + 1, by rw [pow_succ, hb, mul_assoc]; exact (fixedIdeal f hf).mul_mem_left b hDz⟩
  · obtain ⟨d, a, b', u, v, ha, hb', hd⟩ :=
      BezoutNilSupports.exists_left_gcd (inferInstance : IsBezout R) p (z * b)
    have hdu : ¬ IsUnit (f d) := by
      intro h
      apply hu
      apply isUnit_of_mul_isUnit_right (x := f u)
      simpa [map_mul, hz] using (hd ▸ h : IsUnit (f (u * p + v * (z * b))))
    obtain ⟨a', ha', hlt⟩ := perturb_cofactor hdcc (hdetect d hdu)
    have hlt' : lann {a'} ⊂ lann {p} := by rwa [ha]
    apply ih a' hlt' (d * D) b' (n + 1)
    · rw [← mul_assoc, ha', ← ha, ← hp]
    · rw [pow_succ', hb, ← mul_assoc, hb', mul_assoc]

private theorem leftAnn_ne_bot_of_not_unit_action (S : Ideal Rᵐᵒᵖ)
    [IsSimpleModule Rᵐᵒᵖ S] [Module.Finite (Module.End Rᵐᵒᵖ S) S] (d : R)
    (hd : ¬ IsUnit (action S d)) : leftAnnihilator {d} ≠ ⊥ := by
  let : DivisionRing (Module.End Rᵐᵒᵖ S) := Module.End.instDivisionRing
  intro hbot
  apply hd
  apply isUnit_unop.mp
  apply (Module.End.isUnit_iff _).mpr
  suffices Function.Injective (action S d).unop from
    ⟨this, LinearMap.injective_iff_surjective.mp this⟩
  apply LinearMap.ker_eq_bot.mp
  refine le_bot_iff.mp fun s hs => ?_
  have hkill : s.val.unop * d = 0 := by
    rw [← action_apply S, LinearMap.mem_ker.mp hs]
    rfl
  have hmem : s.val.unop ∈ leftAnnihilator {d} := mem_leftAnnihilator_singleton.mpr hkill
  rw [hbot] at hmem
  exact (Submodule.mem_bot _).mpr (Subtype.ext (unop_injective ((Submodule.mem_bot R).mp hmem)))

private theorem fixedIdeal_has_central_identity [IsBezout R] [IsDedekindFiniteMonoid R]
    (hacc : P_89.right R) {A : Type u} [Ring A] [IsDedekindFiniteMonoid A]
    (f : R →+* A) (hf : Function.Surjective f)
    (hnil : ∀ z, f z = 0 → ∃ n : ℕ, z ^ n ∈ fixedIdeal f hf) :
    ∃ k ∈ fixedIdeal f hf, k ∈ Set.center R ∧
      ∀ x ∈ fixedIdeal f hf, k * x = x := by
  let K := fixedIdeal (R := R) (A := A) f hf
  let q := Ideal.Quotient.mk K
  obtain ⟨t, ht, hkill⟩ := fixedIdeal_eq_rann hacc f hf
  have hunit : IsUnit (q t) := by
    obtain ⟨n, hn⟩ := hnil (t - 1) (by simp [ht])
    have hn' : IsNilpotent (q t - 1) := by
      refine ⟨n, ?_⟩
      rw [← map_one q, ← map_sub, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa [add_comm, sub_add_cancel] using hn'.isUnit_one_add
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := K) (↑hunit.unit⁻¹)
  have hts : q t * q s = 1 := by
    change q s = _ at hs
    rw [hs]
    conv_lhs => arg 1; rw [← hunit.unit_spec]
    exact Units.mul_inv _
  let k := 1 - t * s
  have hk : k ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change q (1 - t * s) = 0
    rw [map_sub, map_one, map_mul, hts, sub_self])
  have hfix (x : R) (hx : x ∈ K) : k * x = x := by
    change (1 - t * s) * x = x
    rw [sub_mul, one_mul, mul_assoc, (hkill _).mp (K.mul_mem_left s hx), sub_zero]
  exact ⟨k, hk, BezoutSemiperfect.center_of_left_identity hk hfix, hfix⟩

/-- A left Bézout ring with ACC on right annihilators is right mininjective. -/
@[dart_ring_theorem]
theorem T_102140 : P_67.left R ∧ P_89.right R → P_179.right R := by
  rintro ⟨hb, hacc⟩
  let : IsBezout R := hb
  have hdcc := T_120.mp hacc
  let : IsDedekindFiniteMonoid R := directlyFinite_of_dcc hdcc
  refine P_179_right_of_elem fun k y hk hmin hann => ?_
  let S : Ideal Rᵐᵒᵖ := Ideal.span {op k}
  let : IsSimpleModule Rᵐᵒᵖ S := isSimpleModule_iff_isAtom.mpr (isAtom_span_op hk hmin)
  let D := Module.End Rᵐᵒᵖ S
  let : DivisionRing D := Module.End.instDivisionRing
  let : Module.Finite D S := finite_over_end_of_finiteUniformDimension (finiteUniformDimension hdcc) S
  let A := (Module.End D S)ᵐᵒᵖ
  let : IsSemisimpleRing (Module.End D S) := IsSemisimpleRing.moduleEnd D S
  let : IsSemisimpleRing A := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  let : IsDedekindFiniteMonoid A := inferInstance
  let f : R →+* A := action S
  have hf : Function.Surjective f := action_surjective_of_finite S
  let P : Ideal R := RingHom.ker f
  let K := fixedIdeal (R := R) (A := A) f hf
  have hKP : K ≤ P := fixedIdeal_le_ker (R := R) (A := A) f hf
  have hkP : ∀ a ∈ P, k * a = 0 :=
    fun a ha => (mem_action_ker S).mp ha ⟨op k, Ideal.mem_span_singleton_self _⟩
  have hnil (z : R) (hz : f z = 0) : ∃ n : ℕ, z ^ n ∈ K :=
    exists_pow_mem_fixers (A := A) hdcc f hf (leftAnn_ne_bot_of_not_unit_action S) (hkP z hz) hz
  obtain ⟨e, he, hec, hef⟩ := fixedIdeal_has_central_identity (A := A) hacc f hf hnil
  let H := leftAnnihilator (P : Set R)
  have hHK ⦃x : R⦄ (hx : x ∈ H) (hxK : x ∈ K) : x = 0 := by
    rw [← hef x hxK, ← Semigroup.mem_center_iff.mp hec x]
    exact hx _ (hKP he)
  have hkH : k ∈ H := hkP
  have hyH : y ∈ H := fun a ha => hann a (hkP a ha)
  let B := R ⧸ K
  let q : R →+* B := Ideal.Quotient.mk K
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let g : B →+* A := Ideal.Quotient.lift K f (fun x hx => hKP hx)
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x, hx⟩ := hf a
    exact ⟨q x, hx⟩
  obtain ⟨h25, h22⟩ := semiperfect_nil_of_surjective (A := A) (B := B) g hg (by
    rintro a ha
    obtain ⟨x, rfl⟩ := hq a
    obtain ⟨n, hn⟩ := hnil x ha
    exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩)
  have hmi : P_179.right B := BezoutMininjective.P_179_right_of_semiperfect_bezout_nil
    h25 (IsBezout.of_surjective q hq) h22
  exact mul_eq_of_quotient_mininjective K H hk hmin hann hkH hyH
    (fun a r hr => by rw [mul_assoc, hkP _ (P.mul_mem_left a hr)]) hHK hmi

/-- A right Bézout ring with ACC on left annihilators is left mininjective. -/
theorem T_102140_mirror : P_67.right R ∧ P_89.left R → P_179.left R :=
  fun h => (RingProperty.left_iff_right_op R).mpr (T_102140 (R := Rᵐᵒᵖ)
    ⟨h.1, (RingProperty.left_iff_right_op R).mp h.2⟩)

end DartLean
