module

public import DartLean.Slop.RingTheorems.T_101389.Regularity
public import DartLean.Slop.RingTheorems.T_521
public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.Slop.CSContinuous.KaschCSSemiperfect
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

/-! # `T_101946` — left FPF, left linear compactness and right mininjectivity imply right
simple-injectivity

**Statement.** *ring is finitely pseudo-Frobenius on the left AND ring is linearly compact on the
left AND ring is mininjective on the right ===> ring is simple-injective on the right*
(`T_101946/LOG.yaml`).

**Proof.**  No published source is known; the proof is this project's own.  Left linear
compactness gives
semiperfectness (`T_521`/`p25_of_isLinearlyCompact`), hence a complete orthogonal family of local
idempotents `εᵢ` with uniform principal left ideals `R εᵢ` (`PageFPF.exists_decomposition`).
Write `Z = Soc(R_R) = l(J(R))`.

1. *`Z e` is simple on the left* (`exists_eq_mul`).  For a local idempotent `e` and
   `0 ≠ x ∈ Z e`, `r(x)` contains the maximal right ideal `{m | e m ∈ J}`, so equals it; hence
   `xR ≅ R / r(x)` is simple and `r(x) ⊆ r(y)` for every `y ∈ Z e`.  Right mininjectivity gives
   `y ∈ R x`.
2. *Active columns are injective* (`injective_of_active`).  If `Z e ≠ 0` and
   `R e ⊆ U ⊆ E(R e)` is finitely generated, Page's splitting theorem gives `U ≅ R e`; the
   composite `R e → U ≅ R e` is right multiplication by a corner element, which cannot lie in `J`
   (it would kill `Z e ≠ 0`), so it is onto and `U = R e`.  Hence `R e = E(R e)`.
3. *Separation* (`exists_ann_mul_ne_zero`).  For a f.g. right ideal `F = Σ kⱼ R` and
   `t ∈ R e \ F`, `l(F) t = 0` would make `r (k₁, … , kₙ) ↦ r t` well defined; extending it to
   `Rⁿ` by injectivity of `R e` writes `t ∈ F`, a contradiction.
4. *Gluing by left linear compactness.*  For `f : T → R_R` with simple image pick `t ∈ T e` with
   `s = f(t) ≠ 0`, so `T = ker f + t R`.  For f.g. `F ⊆ ker f`, `l(F) t` is a nonzero left ideal
   of the uniform `R e`, so it meets `R s ⊆ Z e`, and by (1) contains `s`.  The congruence system
   `{a ≡ a₀ mod l(t)} ∪ {a ∈ l(k) : k ∈ ker f}` is therefore finitely solvable, and left linear
   compactness supplies a common multiplier extending `f`. -/

universe u

namespace DartLean

namespace T101946

open MulOpposite SemiperfectFPFRegularity

variable {R : Type u} [Ring R]

/-- **Step 1**: under right mininjectivity, if `x, y ∈ Z e` (`e` local) and `x ≠ 0`, then
`y ∈ R x`. -/
private theorem exists_eq_mul (hmi : P_179.right R) {e : R} (he : IsLocalIdempotent e) {x y : R}
    (hx : x ∈ Dieudonne.socleRight R) (hxe : x * e = x) (hx0 : x ≠ 0)
    (hy : y ∈ Dieudonne.socleRight R) (hye : y * e = y) : ∃ c, y = c * x := by
  have hM (m : R) : op m ∈ topKernel Rᵐᵒᵖ (op e) ↔ e * m ∈ Ring.jacobson R := by
    rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, op_mul]; rfl
  have hmax := isMaximal_topKernel_of_isLocalIdempotent (KaschCS.isLocalIdempotent_op he)
  have hT : topKernel Rᵐᵒᵖ (op e) = Ideal.torsionOf Rᵐᵒᵖ Rᵐᵒᵖ (op x) := by
    refine hmax.eq_of_le (fun h => hx0 (by simpa using (Ideal.torsionOf_eq_top_iff _ _).1 h))
      fun z hz => ?_
    obtain ⟨z, rfl⟩ := op_surjective z
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← op_mul, ← hxe, mul_assoc,
      Dieudonne.mem_socleRight.1 hx _ ((hM _).1 hz), op_zero]
  have := isSimpleModule_iff_isCoatom.2 (hT ▸ hmax.out)
  have : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ∙ op x) :=
    .congr (Ideal.quotTorsionOfEquivSpanSingleton _ _ _).symm
  refine MinInjArtinian.exists_eq_mul_of_P_179_right hmi x y
    (isSimpleModule_iff_isAtom.1 this) fun m hm => ?_
  have : op m ∈ Ideal.torsionOf Rᵐᵒᵖ Rᵐᵒᵖ (op x) := by
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← op_mul, hm, op_zero]
  rw [← hye, mul_assoc, Dieudonne.mem_socleRight.1 hy _ ((hM m).1 (hT ▸ this))]

/-- **Step 2**: if `Z εᵢ ∋ s ≠ 0`, then the principal left ideal `R εᵢ` is injective. -/
private theorem injective_of_active (hfpf : P_79.{u}.left R) {n : ℕ} {ε : Fin n → R}
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i))
    (huni : ∀ i, IsUniformSubmodule (principal (ε i))) (i : Fin n) {s : R}
    (hs : s ∈ Dieudonne.socleRight R) (hse : s * ε i = s) (hs0 : s ≠ 0) :
    Module.Injective R (principal (ε i)) := by
  have hei := (hloc i).isIdempotentElem
  obtain ⟨E, _, _, j, hE⟩ := exists_isInjectiveHull (R := R) (principal (ε i))
  suffices Function.Surjective j from injective_of_linearEquiv
    (LinearEquiv.ofBijective j ⟨hE.injective_map, this⟩).symm hE.injective_module
  intro y
  let U := LinearMap.range j ⊔ Submodule.span R {y}
  obtain ⟨f⟩ := exists_equiv_of_fg hfpf hc hloc huni i hE ((LinearMap.range_eq_map j ▸
    Module.Finite.fg_top.map j).sup (Submodule.fg_span_singleton y)) le_sup_left
  let jU := LinearMap.codRestrict U j fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  let θ := f.toLinearMap ∘ₗ jU
  have hθ : Function.Injective θ :=
    f.injective.comp fun _ _ h => hE.injective_map (congrArg Subtype.val h)
  have hmem (z : R) := TauCeti.mem_span_singleton_iff_mul_eq_self hei (x := z)
  have hb := FaithPage.apply_eq_mul_cornerRep hei θ
  obtain hJ | ⟨c, -, hce, -, hcb⟩ := (hloc i).mem_jacobson_or_isUnit _
    (FaithPage.cornerRep_left_mul θ hei) (FaithPage.cornerRep_right_mul θ hei)
  · refine (hs0 (congrArg Subtype.val (hθ (a₁ := ⟨s, (hmem _).2 hse⟩) (a₂ := 0)
      (Subtype.ext ?_)))).elim
    rw [map_zero, hb]
    exact Dieudonne.mem_socleRight.1 hs _ hJ
  have hyU : y ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  refine ⟨⟨f ⟨y, hyU⟩ * c, (hmem _).2 (by rw [mul_assoc, hce])⟩, congrArg Subtype.val
    (f.injective (a₂ := ⟨y, hyU⟩) (Subtype.ext ((hb _).trans ?_)) : jU _ = _)⟩
  change (f ⟨y, hyU⟩ : R) * c * _ = _
  rw [mul_assoc, hcb, (hmem _).1 (f ⟨y, hyU⟩).property]

/-- **Step 3**: if `R e` is injective, `F` is a f.g. right ideal and `t ∈ R e \ F`, then
`l(F) t ≠ 0`. -/
private theorem exists_ann_mul_ne_zero {e : R} (he : IsIdempotentElem e)
    (hinj : Module.Injective R (principal e)) {F : Ideal Rᵐᵒᵖ} (hF : F.FG) {t : R}
    (ht : t * e = t) (htF : op t ∉ F) : ∃ a : R, (∀ z ∈ F, a * z.unop = 0) ∧ a * t ≠ 0 := by
  classical
  obtain ⟨m, k, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hF
  by_contra! hno
  let w := LinearMap.toSpanSingleton R (Fin m → R) fun j => (k j).unop
  let ψ := LinearMap.toSpanSingleton R (principal e)
    ⟨t, (TauCeti.mem_span_singleton_iff_mul_eq_self he).2 ht⟩
  have hker : LinearMap.ker w ≤ LinearMap.ker ψ := fun r hr => Subtype.ext <| hno r fun z hz => by
    have := (Submodule.span_le (p := leftAnnihilator {op r})).2 (by
      rintro _ ⟨j, rfl⟩; simpa [w] using congrArg op (congrFun (LinearMap.mem_ker.1 hr) j)) hz
    simpa using congrArg unop (mem_leftAnnihilator_singleton.1 this)
  obtain ⟨G, hG⟩ := hinj.out _ (LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot _ w le_rfl le_rfl)) ((LinearMap.ker w).liftQ ψ hker)
  have h1 : G (w 1) = ψ 1 := hG (Submodule.Quotient.mk 1)
  rw [LinearMap.pi_apply_eq_sum_univ G] at h1
  have h2 : ∑ j, op (G fun l => if j = l then 1 else 0 : R) * k j = op t := by
    simpa [w, ψ] using congrArg (op ∘ Subtype.val) h1
  exact htF (h2 ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, rfl⟩))

end T101946

open MulOpposite T101946 SemiperfectFPFRegularity in
/-- **T_101946** (side codes `2:79 ∧ 2:170 ∧ 3:179 ⟹ 3:107`): *left FPF ∧ left linearly compact ∧
right mininjective ⟹ right simple-injective.* -/
@[dart_ring_theorem]
theorem T_101946 {R : Type u} [Ring R] :
    P_79.{u}.left R ∧ P_170.left R ∧ P_179.right R → P_107.right R := by
  classical
  rintro ⟨hfpf, hlc, hmi⟩
  obtain ⟨n, ε, hc, hloc, huni⟩ := PageFPF.exists_decomposition
    (p25_of_isLinearlyCompact ((p170_left_iff_isLinearlyCompact R).mp hlc)) hfpf
  intro T f hsimple
  have hZ (x : T) : (f x).unop ∈ Dieudonne.socleRight R := fun j hj => by
    simpa using congrArg (unop ∘ Subtype.val) (Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator Rᵐᵒᵖ (LinearMap.range f)
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)) ⟨f x, x, rfl⟩)
  have := IsSimpleModule.nontrivial Rᵐᵒᵖ (LinearMap.range f)
  obtain ⟨⟨_, x0, rfl⟩, hx0⟩ := exists_ne (0 : LinearMap.range f)
  obtain ⟨i, hi⟩ : ∃ i, (f x0).unop * ε i ≠ 0 := by
    by_contra! h
    have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => h i
    rw [← Finset.mul_sum, hc.complete, mul_one, unop_eq_zero_iff] at this
    exact hx0 (Subtype.ext this)
  have hei := (hloc i).isIdempotentElem
  set t : T := op (ε i) • x0
  set s := (f t).unop
  have hse : s * ε i = s := by simp [s, t, mul_assoc, hei.eq]
  have htR : (t : Rᵐᵒᵖ).unop * ε i = (t : Rᵐᵒᵖ).unop := by simp [t, mul_assoc, hei.eq]
  have hs0 : s ≠ 0 := by simpa [s, t] using hi
  have hinj := injective_of_active hfpf hc hloc huni i (hZ t) hse hs0
  -- every finite subsystem `F ⊆ ker f` is solvable
  have solve (F : Ideal Rᵐᵒᵖ) (hF : F.FG) (hFK : F ≤ (LinearMap.ker f).map T.subtype) :
      ∃ a : R, (∀ z ∈ F, a * z.unop = 0) ∧ a * (t : Rᵐᵒᵖ).unop = s := by
    obtain ⟨a0, ha0, ha0t⟩ := exists_ann_mul_ne_zero hei hinj hF htR fun h => by
      obtain ⟨w, hw, hwt⟩ := hFK h
      obtain rfl : w = t := Subtype.ext hwt
      exact hs0 (by simpa [s] using hw)
    let N := Submodule.map (LinearMap.mulRight R (t : Rᵐᵒᵖ).unop)
      (leftAnnihilator (unop '' (F : Set Rᵐᵒᵖ)))
    have hmem (z : R) := TauCeti.mem_span_singleton_iff_mul_eq_self hei (x := z)
    obtain ⟨_, ⟨⟨a, ha, rfl⟩, hx⟩, hx0⟩ := (Submodule.ne_bot_iff _).1 <| (huni i).2 N
      (Ideal.span {s}) (by rintro _ ⟨a, -, rfl⟩; exact (hmem _).2 (by simp [mul_assoc, htR]))
      ((Ideal.span_singleton_le_iff_mem _).2 ((hmem _).2 hse))
      ((Submodule.ne_bot_iff _).2 ⟨_, ⟨a0, by simpa using ha0, rfl⟩, ha0t⟩) (by simpa using hs0)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
    obtain ⟨d, hd⟩ := exists_eq_mul hmi (hloc i)
      (hc ▸ (Dieudonne.socleRight R).mul_mem_left c (hZ t))
      (by simp [mul_assoc, htR]) hx0 (hZ t) hse
    refine ⟨d * a, fun z hz => ?_, by simpa [mul_assoc] using hd.symm⟩
    rw [mul_assoc, (mem_leftAnnihilator.1 ha) _ ⟨z, hz, rfl⟩, mul_zero]
  obtain ⟨a0, -, ha0⟩ := solve ⊥ Submodule.fg_bot bot_le
  obtain ⟨a, ha⟩ := hlc (Option (LinearMap.ker f))
    (fun o => leftAnnihilator {o.elim (t : Rᵐᵒᵖ).unop fun k => (k.val : Rᵐᵒᵖ).unop})
    (fun o => o.elim a0 0) fun S => by
      obtain ⟨b, hb, hbt⟩ := solve (Submodule.span Rᵐᵒᵖ
        (S.image fun o => o.elim 0 fun k => (k.val : Rᵐᵒᵖ))) (Submodule.fg_span (Finset.finite_toSet _))
        (Submodule.span_le.2 fun z hz => by
          obtain ⟨_ | k, -, rfl⟩ := Finset.mem_image.mp hz
          exacts [Submodule.zero_mem _, Submodule.mem_map_of_mem k.property])
      refine ⟨b, fun o ho => ?_⟩
      cases o with
      | none => simp [sub_mul, hbt, ha0]
      | some k => simpa using hb _ (Submodule.subset_span (Finset.mem_image_of_mem _ ho))
  have hat : a * (t : Rᵐᵒᵖ).unop = s := by simpa [sub_mul, sub_eq_zero, ha0] using ha none
  refine ⟨LinearMap.mulRight Rᵐᵒᵖ (op a), fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ (m := ⟨f t, t, rfl⟩)
    (fun h => hs0 (by simpa [s] using congrArg Subtype.val h))
    (⟨f ⟨x, hx⟩, _, rfl⟩ : LinearMap.range f)
  have hc' : c * f t = f ⟨x, hx⟩ := congrArg Subtype.val hc
  have hk : a * (x - c * t).unop = 0 := by
    simpa using ha (some ⟨⟨x, hx⟩ - c • t, by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hc', sub_self]⟩)
  change x * op a = _
  calc x * op a = op (a * (x - c * t).unop) + c * op (a * (t : Rᵐᵒᵖ).unop) := by
        simp [mul_sub, mul_assoc]
    _ = f ⟨x, hx⟩ := by rw [hk, hat, op_zero, zero_add, ← hc']; rfl

/-- The opposite-ring mirror of `T_101946`: *right FPF ∧ right linearly compact ∧ left
mininjective ⟹ left simple-injective.* -/
theorem T_101946_mirror {R : Type u} [Ring R] :
    P_79.{u}.right R ∧ P_170.right R ∧ P_179.left R → P_107.left R := by
  rintro ⟨h79, h170, h179⟩
  have h179' : P_179.right Rᵐᵒᵖ := P_179.well_defined (RingEquiv.opOp R) h179
  exact P_107.well_defined (RingEquiv.opOp R).symm
    (T_101946 (R := Rᵐᵒᵖ) ⟨h79, h170, h179'⟩)

end DartLean
