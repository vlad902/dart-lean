module

public import DartLean.Slop.FPF.PageSemiperfectFPF
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingTheorems.T_602
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_77.Meta
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Abelian serial rings with opposite-side FPF are serial on both sides

For a local left FPF ring with linearly ordered right ideals, Page's theorem on finitely
generated essential extensions (Page, *Semiperfect FPF rings*, Theorem 2.1) makes a suitable
colon left ideal faithful. Left FPF also
ensures every nonzero left ideal contains a nonzero two-sided ideal. These two facts compare
any pair of principal left ideals, using a common nonzero two-sided ideal to control the
annihilator of the comparison coefficient. For an Abelian serial ring the uniserial
summands are central direct factors, where the local argument applies. The local comparison
is proved here. The semiperfect FPF literature gives seriality in the semiprime case.
-/

namespace DartLean

open MulOpposite

universe u

namespace SerialOppositeFPF

variable {R : Type u} [Ring R]

private theorem core_ne_bot [IsLocalRing R] (hFPF : P_79.left R)
    {L : Ideal R} (hL : L ≠ ⊥) : FPFSocle.core L ≠ ⊥ := by
  intro hcore
  have hk : ∀ x : R, (∀ s, x * s ∈ L) → x = 0 := by
    intro x hx
    have hx' : x ∈ FPFSocle.core L := hx
    rwa [hcore, Submodule.mem_bot] at hx'
  obtain ⟨n, a, b, hb, hsum⟩ := FPFSocle.exists_one_eq_sum hFPF L hk
  have hbJ : ∀ i, b i ∈ Ring.jacobson R := by
    intro i
    rcases IsLocalRing.isUnit_or_mem_jacobson (b i) with hu | hj
    · exfalso
      apply hL (eq_bot_iff.mpr fun x hx => ?_)
      exact (Submodule.mem_bot _).mpr (hu.mul_right_cancel (by rw [hb i x hx, zero_mul]))
    · exact hj
  have hone : (1 : R) ∈ Ring.jacobson R := by
    rw [← hsum]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (hbJ i)
  exact (Ring.jacobson_lt_top R).ne (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

private def rightAnnOp (x : R) : Ideal Rᵐᵒᵖ :=
  { carrier := {y | x * y.unop = 0}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change x * a.unop = 0 at ha
      change x * b.unop = 0 at hb
      change x * (a + b).unop = 0
      rw [unop_add, mul_add, ha, hb, add_zero]
    smul_mem' := fun r y hy => by
      change x * (y.unop * r.unop) = 0
      rw [← mul_assoc, hy, zero_mul] }

private theorem colon_faithful (h25 : P_25 R) (hFPF : P_79.left R) {a b w : R}
    (hann : ∀ t : R, a * t = 0 → b * t = 0)
    (hw : ∀ c : R, c * b ∈ Ideal.span ({a} : Set R) → c * w = 0) : w = 0 := by
  let f : R × R →ₗ[R] R := (LinearMap.mulRight R a).coprod (LinearMap.mulRight R b)
  let g : R × R →ₗ[R] R := (0 : R →ₗ[R] R).coprod (LinearMap.mulRight R w)
  have hf : ∀ x : R × R, f x = x.1 * a + x.2 * b := fun _ => rfl
  have hg : ∀ x : R × R, g x = x.2 * w := by intro x; simp [g]
  have hfkl : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker, hg]
    have hfx : x.1 * a + x.2 * b = 0 := by
      simpa [hf] using congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    refine hw _ (Ideal.mem_span_singleton'.mpr ⟨-x.1, ?_⟩)
    rw [neg_mul, neg_eq_iff_add_eq_zero]
    exact hfx
  obtain ⟨E, _, _, j, hj⟩ := exists_isInjectiveHull (R := R) R
  let l : LinearMap.range f →ₗ[R] R :=
    (f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict) ⟨g, hfkl⟩
  have hl : ∀ x, l (f.rangeRestrict x) = g x := fun _ =>
    LinearMap.equivOfSurjective_apply _ hfkl
  obtain ⟨e, he⟩ := hj.injective_module.out (LinearMap.range f).subtype
    (Submodule.injective_subtype _) (j.comp l)
  let d : E := e 1
  have hd : ∀ x : R, x • d = e x := fun x => by
    rw [show d = e 1 from rfl, ← map_smul, smul_eq_mul, mul_one]
  have ha : a • d = 0 := by
    have h := he (f.rangeRestrict (1, 0))
    change e (f (1, 0)) = j (l (f.rangeRestrict (1, 0))) at h
    simp only [hl, hf, hg, one_mul, zero_mul, add_zero, map_zero] at h
    rwa [hd]
  have hb : b • d = j w := by
    have h := he (f.rangeRestrict (0, 1))
    change e (f (0, 1)) = j (l (f.rangeRestrict (0, 1))) at h
    simp only [hl, hf, hg, zero_mul, one_mul, zero_add] at h
    rwa [hd]
  let N := LinearMap.range j ⊔ Submodule.span R ({d} : Set E)
  have hN : N.FG :=
    (Submodule.fg_range j).sup (Submodule.fg_span_singleton d)
  let j' : R →ₗ[R] N :=
    j.codRestrict N (fun x => show _ ∈ N from (le_sup_left : LinearMap.range j ≤ N) ⟨x, rfl⟩)
  have hj' : Function.Injective j' := fun _ _ h => hj.injective_map (congrArg Subtype.val h)
  let d' : N := ⟨d, (le_sup_right : Submodule.span R ({d} : Set E) ≤ N) (Submodule.subset_span rfl)⟩
  let : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  obtain ⟨ψ⟩ := PageFPF.nonempty_linearEquiv_of_isEssential h25 hFPF
    (j := j') hj'
    (PageFPF.isEssential_range_codRestrict hj.essential_range N le_sup_left)
  have hda : a • d' = 0 := Subtype.ext ha
  have hdb : b • d' = j' w := Subtype.ext hb
  have ha' : a * ψ.symm d' = 0 := by
    rw [← smul_eq_mul, ← map_smul, hda, map_zero]
  have hb' : b • d' = 0 := by
    apply ψ.symm.injective
    rw [map_zero, map_smul]
    exact hann _ ha'
  apply hj.injective_map
  rw [map_zero]
  exact congrArg Subtype.val (hdb.symm.trans hb')

private theorem chain_of_principal {R : Type u} [Ring R]
    (h : ∀ x y : R, (∃ c, c * x = y) ∨ (∃ c, c * y = x)) : P_76.left R := by
  intro I J
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  · obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
    right
    intro y hy
    rcases h x y with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact hc ▸ I.mul_mem_left c hxI
    · exact False.elim (hxJ (hc ▸ J.mul_mem_left c hy))

/-- Left FPF rings whose right ideals form a chain have linearly ordered left ideals. -/
theorem leftChain_of_rightChain (hchain : P_76.right R) (hFPF : P_79.left R) : P_76.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact chain_of_principal fun x y => Or.inl ⟨0, Subsingleton.elim _ _⟩
  have hl : P_23 R := T_602 hchain
  let : IsLocalRing R := hl
  have h25 := T_96 hl
  apply chain_of_principal
  suffices h : ∀ a b : R, a ≠ 0 → b ≠ 0 → rightAnnOp a ≤ rightAnnOp b →
      (∃ c, c * a = b) ∨ (∃ c, c * b = a) by
    intro a b
    by_cases ha : a = 0
    · exact Or.inr ⟨0, by simp [ha]⟩
    by_cases hb : b = 0
    · exact Or.inl ⟨0, by simp [hb]⟩
    rcases hchain (rightAnnOp a) (rightAnnOp b) with hab | hba
    · exact h a b ha hb hab
    · exact (h b a hb ha hba).symm
  intro a b ha hb hann
  let A := Ideal.span ({a} : Set R)
  let B := Ideal.span ({b} : Set R)
  have hA : FPFSocle.core A ≠ ⊥ :=
    core_ne_bot hFPF (fun hz => ha (Ideal.span_singleton_eq_bot.mp hz))
  have hB : FPFSocle.core B ≠ ⊥ :=
    core_ne_bot hFPF (fun hz => hb (Ideal.span_singleton_eq_bot.mp hz))
  let IA := Dieudonne.opOfTwoSided (FPFSocle.core A) (FPFSocle.rightClosed_core A)
  let IB := Dieudonne.opOfTwoSided (FPFSocle.core B) (FPFSocle.rightClosed_core B)
  let H := IA ⊓ IB
  have hop {I : Ideal R} (hI : FPFSocle.core I ≠ ⊥) :
      Dieudonne.opOfTwoSided (FPFSocle.core I) (FPFSocle.rightClosed_core I) ≠ ⊥ := by
    intro hz
    apply hI (eq_bot_iff.mpr fun x hx => ?_)
    have hx' : op x ∈ Dieudonne.opOfTwoSided (FPFSocle.core I) (FPFSocle.rightClosed_core I) := hx
    rw [hz, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot _).mpr (op_injective (by simpa using hx'))
  have hH : H ≠ ⊥ := by
    rcases hchain IA IB with h | h
    · rw [show H = IA from inf_eq_left.mpr h]
      exact hop hA
    · rw [show H = IB from inf_eq_right.mpr h]
      exact hop hB
  obtain ⟨z, hzH, hz⟩ := Submodule.ne_bot_iff H |>.mp hH
  obtain ⟨c, hc, hcz⟩ : ∃ c : R, c * b ∈ A ∧ c * z.unop ≠ 0 := by
    by_contra! hs
    apply hz
    have hw := colon_faithful h25 hFPF (a := a) (b := b) (w := z.unop)
      (fun t ht => show op t ∈ rightAnnOp b from hann (show op t ∈ rightAnnOp a from ht)) hs
    exact unop_injective (by simpa using hw)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hc
  have hcR : ¬ H ≤ rightAnnOp c := fun h => hcz (h hzH)
  have commonA : ∀ {x : Rᵐᵒᵖ}, x ∈ H → x.unop ∈ A :=
    fun hx => FPFSocle.core_le A (show _ ∈ FPFSocle.core A from hx.1)
  have commonB : ∀ {x : Rᵐᵒᵖ}, x ∈ H → x.unop ∈ B :=
    fun hx => FPFSocle.core_le B (show _ ∈ FPFSocle.core B from hx.2)
  have hmulH : ∀ t : R, op (t * z.unop) ∈ H := fun t =>
    ⟨(FPFSocle.core A).mul_mem_left t hzH.1, (FPFSocle.core B).mul_mem_left t hzH.2⟩
  rcases hchain (Ideal.span {op c}) (Ideal.span {op d}) with hcd | hdc
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hcd (Ideal.mem_span_singleton_self _))
    have htc : d * t.unop = c := congrArg unop ht
    have hdR : ¬ H ≤ rightAnnOp d := by
      intro h
      apply hcz
      rw [← htc, mul_assoc]
      exact h (hmulH t.unop)
    have hle := (hchain (rightAnnOp d) H).resolve_right hdR
    have hdiff : op (a - t.unop * b) ∈ rightAnnOp d := by
      change d * (a - t.unop * b) = 0
      rw [mul_sub, ← mul_assoc, htc, hd, sub_self]
    have hmem : a ∈ B := by
      have hs := B.add_mem (commonB (hle hdiff)) (B.mul_mem_left t.unop (Ideal.mem_span_singleton_self b))
      simpa using hs
    exact Or.inr (Ideal.mem_span_singleton'.mp hmem)
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hdc (Ideal.mem_span_singleton_self _))
    have htd : c * t.unop = d := congrArg unop ht
    have hle := (hchain (rightAnnOp c) H).resolve_right hcR
    have hdiff : op (b - t.unop * a) ∈ rightAnnOp c := by
      change c * (b - t.unop * a) = 0
      rw [mul_sub, ← mul_assoc, htd, hd, sub_self]
    have hmem : b ∈ A := by
      have hs := A.add_mem (commonA (hle hdiff)) (A.mul_mem_left t.unop (Ideal.mem_span_singleton_self a))
      simpa using hs
    exact Or.inl (Ideal.mem_span_singleton'.mp hmem)

/-- An Abelian right serial left FPF ring is left serial. -/
theorem leftSerial_of_rightSerial (hserial : P_77.right R) (hFPF : P_79.left R)
    (habelian : P_40 R) : P_77.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hle : ∀ I J : Ideal R, I ≤ J :=
      fun _ J x _ => (Subsingleton.elim x 0).symm ▸ J.zero_mem
    exact ⟨ULift.{u} Unit, fun _ => ⊤, fun _ => disjoint_iff_inf_le.mpr (hle _ _),
      le_antisymm le_top (hle _ _), fun _ I J _ _ => Or.inl (hle I J)⟩
  obtain ⟨n, e, he, hlocal⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (T_75 (Or.inr hserial))
  have hcent : ∀ i, IsMulCentral (e i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (habelian (e i) (he.idem i) z).symm
  have : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_77
    (fun i => (he.idem i).Corner) (he.ringEquivOfIsMulCentral hcent) fun i => ?_
  let ei := he.idem i
  obtain ⟨_, hl⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let : IsLocalRing ei.Corner := hl
  have hlocop : P_23 ei.Cornerᵐᵒᵖ := inferInstanceAs (IsLocalRing ei.Cornerᵐᵒᵖ)
  have hserialop : P_77.left ei.Cornerᵐᵒᵖ :=
    P_77.well_defined (RingRelationMeta.cornerOp ei).symm
      (MP_7_P_77 (RingRelationMeta.idemOp ei) hserial)
  have hchainop : P_76.right ei.Corner := (T_71 (R := ei.Cornerᵐᵒᵖ)).mpr ⟨hlocop, hserialop⟩
  have hFPFc : P_79.left ei.Corner := FPFNoetherianSemiprime.P_79_left_corner ei (hcent i) hFPF
  exact ((T_71 (R := ei.Corner)).mp (leftChain_of_rightChain hchainop hFPFc)).2

end SerialOppositeFPF

variable {R : Type u} [Ring R]

/-- Abelian left serial right FPF rings are right serial. -/
@[dart_ring_theorem]
theorem T_101426 : P_77.left R ∧ P_79.right R ∧ P_40 R → P_77.right R := by
  rintro ⟨hs, hf, ha⟩
  exact SerialOppositeFPF.leftSerial_of_rightSerial
    ((RingProperty.left_iff_right_op R).mp hs) hf (P_40.symmetric ha)

/-- Abelian right serial left FPF rings are left serial. -/
theorem T_101426_mirror : P_77.right R ∧ P_79.left R ∧ P_40 R → P_77.left R :=
  fun ⟨hs, hf, ha⟩ => SerialOppositeFPF.leftSerial_of_rightSerial hs hf ha

end DartLean
