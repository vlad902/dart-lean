module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Socle.ModuleSocle
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

/-! # A finitely generated nonzero right socle gives a nonzero left socle under left ACCP

In a nonzero bimodule of finite right length, choose a minimal nonzero sub-bimodule and
a nonzero left-multiplication image of minimum right length. Further nonzero left
multiplications on this image are injective. For a nonzero vector in the image, applying
left ACCP to successive preimages under such an automorphism shows that its nonzero
left multiples regenerate its principal left ideal. No published source for this rule
was found.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem exists_min_rank {A : Type*} (rank : A → ℕ∞) (p : A → Prop)
    (h : ∃ a, p a) : ∃ a, p a ∧ ∀ b, p b → rank a ≤ rank b := by
  obtain ⟨m, hm⟩ := WellFoundedLT.exists_minimal (inferInstance : WellFoundedLT ℕ∞)
    {k | ∃ a, p a ∧ rank a = k} (by
      obtain ⟨a, ha⟩ := h
      exact ⟨rank a, a, ha, rfl⟩)
  obtain ⟨a, ha, rfl⟩ := hm.prop
  exact ⟨a, ha, fun b hb => le_of_not_gt fun hlt => hlt.not_ge (hm.le_of_le ⟨b, hb, rfl⟩ hlt.le)⟩

private abbrev image (I : Ideal R) (a : R) : Ideal R := Submodule.map (LinearMap.mulRight R a) I

private theorem image_le (I : Ideal R) [I.IsTwoSided] (a : R) : image I a ≤ I := by
  rintro _ ⟨x, hx, rfl⟩
  exact Ideal.mul_mem_right _ _ hx

private theorem image_image (I : Ideal R) (a b : R) : image (image I a) b = image I (a * b) := by
  change Submodule.map (LinearMap.mulRight R b) (Submodule.map (LinearMap.mulRight R a) I) = _
  rw [← Submodule.map_comp]
  apply congrArg (fun f : R →ₗ[R] R => Submodule.map f I)
  apply LinearMap.ext
  intro x
  exact mul_assoc _ _ _

private theorem injective_minimal_image (I : Ideal R) {a b : R}
    (hfin : IsFiniteLength R (image I a))
    (hmin : ∀ c, image I c ≠ ⊥ → Order.height (image I a) ≤ Order.height (image I c))
    (hb : image (image I a) b ≠ ⊥) :
    Function.Injective fun x : image I a => x.val * b := by
  let f : image I a →ₗ[R] R := (LinearMap.mulRight R b).comp (image I a).subtype
  have hrange : f.range = image (image I a) b := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hlen : Module.length R (image I a) ≤ Module.length R f.range := by
    rw [Module.length_submodule, Module.length_submodule, hrange, image_image]
    exact hmin _ (image_image I a b ▸ hb)
  have he := Module.length_eq_add_of_exact f.rangeRestrict.ker.subtype f.rangeRestrict
    f.rangeRestrict.ker.injective_subtype f.surjective_rangeRestrict
    (LinearMap.exact_subtype_ker_map f.rangeRestrict)
  have hle : Module.length R f.range ≤ Module.length R (image I a) :=
    Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have heq : Module.length R (image I a) = Module.length R f.range := le_antisymm hlen hle
  have hker : f.rangeRestrict.ker = ⊥ := by
    have htop : Module.length R f.range ≠ ⊤ := (hle.trans_lt (Module.length_ne_top_iff.mpr hfin).lt_top).ne
    have hz : Module.length R f.rangeRestrict.ker = 0 := WithTop.add_right_cancel htop
      (he.symm.trans (heq.trans (zero_add _).symm))
    exact Submodule.subsingleton_iff_eq_bot.mp (Module.length_eq_zero_iff.mp hz)
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp (f.ker_rangeRestrict ▸ hker)
  exact hf

private theorem exists_atom_op {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊥)
    (hfin : IsFiniteLength R I) (hacc : P_88.right R) :
    ∃ V : Ideal Rᵐᵒᵖ, IsAtom V := by
  classical
  obtain ⟨W, ⟨hWI, hW⟩, hWmin⟩ := exists_min_rank
    (fun W : TwoSidedIdeal R => Order.height W.asIdeal)
    (fun W => W.asIdeal ≤ I ∧ W.asIdeal ≠ ⊥) ⟨I.toTwoSided, by simp, by simpa using hI⟩
  have hWfin : IsFiniteLength R W.asIdeal :=
    hfin.of_injective (Submodule.inclusion_injective hWI)
  have hgenerates {v : R} (hv : v ∈ W) (hv0 : v ≠ 0) : TwoSidedIdeal.span {v} = W := by
    let V := TwoSidedIdeal.span ({v} : Set R)
    have hle : V ≤ W := TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    have hvle : V.asIdeal ≤ W.asIdeal := hle
    have hvne : V.asIdeal ≠ ⊥ := fun h =>
      hv0 (by
        have hmem : v ∈ V.asIdeal := TwoSidedIdeal.subset_span (Set.mem_singleton v)
        rwa [h, Submodule.mem_bot] at hmem)
    have hvfin : IsFiniteLength R V.asIdeal :=
      hWfin.of_injective (Submodule.inclusion_injective hvle)
    have hvis : V.asIdeal = W.asIdeal := by
      by_contra hn
      have hlt : V.asIdeal < W.asIdeal := lt_of_le_of_ne hvle hn
      have ht : Order.height V.asIdeal < ⊤ := by
        rw [← Module.length_submodule]
        exact (Module.length_ne_top_iff.mpr hvfin).lt_top
      exact (Order.height_strictMono hlt ht).not_ge (hWmin V ⟨hvle.trans hWI, hvne⟩)
    exact le_antisymm hle (show W.asIdeal ≤ V.asIdeal from hvis.ge)
  have himage1 : image W.asIdeal 1 = W.asIdeal := by
    have hmap : LinearMap.mulRight R (1 : R) = LinearMap.id :=
      LinearMap.ext fun x => mul_one x
    change Submodule.map (LinearMap.mulRight R (1 : R)) W.asIdeal = W.asIdeal
    rw [hmap, Submodule.map_id]
  obtain ⟨a, ha, hamin⟩ := exists_min_rank (fun a => Order.height (image W.asIdeal a))
    (fun a => image W.asIdeal a ≠ ⊥) ⟨1, by rwa [himage1]⟩
  let U := image W.asIdeal a
  have hUW : U ≤ W.asIdeal := image_le _ _
  have hUfin : IsFiniteLength R U := hWfin.of_injective (Submodule.inclusion_injective hUW)
  have : IsArtinian R U := (isFiniteLength_iff_isNoetherian_isArtinian.mp hUfin).2
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  refine ⟨Ideal.span {op w}, isAtom_span_singleton_of_regenerates (op_injective.ne hw0) ?_⟩
  intro v hv hv0
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.mp hv
  let b := unop b'
  have hvb : w * b = unop v := congrArg unop hb'
  have hvW : unop v ∈ W := hvb ▸ W.mul_mem_right w b (hUW hw)
  have hcv : ∃ c : R, unop v * c * a ≠ 0 := by
    by_contra hn
    have hall (c : R) : unop v * c * a = 0 := not_not.mp (not_exists.mp hn c)
    have hz (x : R) (hx : x ∈ TwoSidedIdeal.span ({unop v} : Set R)) :
        ∀ r : R, x * r * a = 0 := by
      refine TwoSidedIdeal.span_induction (p := fun y _ => ∀ r : R, y * r * a = 0)
        ?_ ?_ ?_ ?_ ?_ ?_ hx
      · intro y hy r
        rw [Set.mem_singleton_iff.mp hy]
        exact hall r
      · intro r; simp
      · intro x y _ _ hx hy r; rw [add_mul, add_mul, hx, hy, add_zero]
      · intro x _ hx r; rw [neg_mul, neg_mul, hx, neg_zero]
      · intro s x _ hx r; rw [mul_assoc, mul_assoc, ← mul_assoc x, hx, mul_zero]
      · intro s x _ hx r; simpa only [mul_assoc] using hx (s * r)
    apply ha
    refine eq_bot_iff.mpr ?_
    rintro y ⟨x, hx, rfl⟩
    rw [LinearMap.mulRight_apply, ← one_mul a, ← mul_assoc,
      hz x ((hgenerates hvW (unop_injective.ne hv0)).symm ▸ hx) 1]
    exact zero_mem _
  obtain ⟨c, hc⟩ := hcv
  let d := b * c * a
  have hwd : w * d ≠ 0 := by simpa only [d, ← mul_assoc, hvb] using hc
  have hdU (x : U) : x.val * d ∈ U := by
    refine ⟨x.val * (b * c), Ideal.mul_mem_right _ _ (hUW x.property), ?_⟩
    exact mul_assoc _ _ _
  let f : U →ₗ[R] U := ((LinearMap.mulRight R d).comp U.subtype).codRestrict U hdU
  have hmapne : image U d ≠ ⊥ := fun h => hwd (by
    have hm : w * d ∈ image U d := ⟨w, hw, rfl⟩
    rwa [h, Submodule.mem_bot] at hm)
  have hfinj : Function.Injective f := fun x y h =>
    injective_minimal_image W.asIdeal hUfin hamin hmapne (congrArg Subtype.val h)
  let e := LinearEquiv.ofBijective f ⟨hfinj, IsArtinian.surjective_of_injective_endomorphism f hfinj⟩
  let x : ℕ → U := Nat.rec ⟨w, hw⟩ (fun _ z => e.symm z)
  have he (n : ℕ) : f (x (n + 1)) = x n := e.apply_symm_apply _
  have hx (n : ℕ) : x n ≠ 0 := by
    induction n with
    | zero => exact fun h => hw0 (congrArg Subtype.val h)
    | succ n ih =>
      intro h
      apply ih
      rw [← he n, h, map_zero]
  let y (n : ℕ) := op (x n).val
  have hy (n : ℕ) : y n = op d * y (n + 1) :=
    (congrArg (fun z : U => op z.val) (he n)).symm
  let chain : ℕ →o {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {y n}, ⟨y n, rfl⟩⟩, monotone_nat_of_le_succ fun n => by
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨op d, (hy n).symm⟩)⟩
  let : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hacc
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
  have hspan : Ideal.span {y n} = Ideal.span {y (n + 1)} := congrArg Subtype.val
    (hn (n + 1) (Nat.le_succ n))
  have hm : y (n + 1) ∈ Ideal.span {y n} := hspan ▸ Ideal.mem_span_singleton_self _
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.mp hm
  let t := unop t'
  have key (z : U) : z.val * (d * t - 1) = 0 := by
    by_contra hz
    have hmapne' : image U (d * t - 1) ≠ ⊥ := fun h => hz (by
      have hmem : z.val * (d * t - 1) ∈ image U (d * t - 1) := ⟨z.val, z.property, rfl⟩
      rwa [h, Submodule.mem_bot] at hmem)
    have hinj := injective_minimal_image W.asIdeal hUfin hamin hmapne'
    apply hx (n + 1)
    apply hinj
    have ht : (x n).val * t = (x (n + 1)).val := congrArg unop ht'
    have hstep : (x (n + 1)).val * d = (x n).val := congrArg Subtype.val (he n)
    change (x (n + 1)).val * (d * t - 1) = 0 * (d * t - 1)
    rw [mul_sub, ← mul_assoc, hstep, ht, mul_one, sub_self, zero_mul]
  have hwback := key ⟨w, hw⟩
  change w * (d * t - 1) = 0 at hwback
  rw [mul_sub, mul_one, sub_eq_zero] at hwback
  refine Ideal.mem_span_singleton'.mpr ⟨op (c * a * t), ?_⟩
  apply unop_injective
  change unop v * (c * a * t) = w
  rw [← hvb]
  simpa only [d, mul_assoc] using hwback

@[dart_ring_theorem]
theorem T_101837 : P_88.left R ∧ P_99.right R ∧ P_100.right R → P_100.left R := by
  rintro ⟨hacc, hfg, hne⟩
  have : Module.Finite Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) := Module.Finite.iff_fg.mpr hfg
  have hfin : IsFiniteLength Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) :=
    ((IsSemisimpleModule.finite_tfae (R := Rᵐᵒᵖ) (M := Ring.socle Rᵐᵒᵖ)).out 1 4).mp this
  obtain ⟨V, hV⟩ := exists_atom_op hne hfin ((RingProperty.left_iff_right_op R).mp hacc)
  have hVS : V ≤ Ring.socle Rᵐᵒᵖᵐᵒᵖ := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup hV
  have hn : P_100.left Rᵐᵒᵖᵐᵒᵖ := fun h => hV.1 (le_bot_iff.mp (h ▸ hVS))
  exact P_100.well_defined (RingEquiv.opOp R).symm hn

/-- The opposite-ring form of `T_101837`. -/
theorem T_101837_right : P_88.right R ∧ P_99.left R ∧ P_100.left R → P_100.right R :=
  fun ⟨hacc, hfg, hne⟩ => T_101837 (R := Rᵐᵒᵖ)
    ⟨hacc, (RingProperty.left_iff_right_op R).mp hfg, (RingProperty.left_iff_right_op R).mp hne⟩

end DartLean
