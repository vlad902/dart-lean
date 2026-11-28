module

public import DartLean.Slop.RingTheorems.T_101384
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_74.Def

@[expose] public section

namespace DartLean

open MulOpposite

/-! # Finite socle detectors for the Jacobson radical

With the ACC on left annihilators and right principal injectivity, the radical is an
intersection of finitely many annihilators of minimal left ideals.
-/

namespace FiniteSocleDetectors

variable {R : Type*} [Ring R]

private def minimalGenerators (R : Type*) [Ring R] : Set R :=
  {a | IsAtom (Ideal.span ({a} : Set R))}

private theorem exists_minimal_mul (hacc : P_89.left R) (hinj : P_95.right R)
    {a : R} (ha : a ≠ 0) : ∃ t : R, a * t ∈ minimalGenerators R := by
  let key (x : R) : LeftAnnihilatorPoset R := ⟨leftAnnihilator {x}, {x}, rfl⟩
  let candidates := {I | ∃ t : R, a * t ≠ 0 ∧ I = key (a * t)}
  obtain ⟨_, ⟨t, ht, rfl⟩, hmax⟩ :=
    (wellFoundedGT_leftAnnihilatorPoset hacc).has_min candidates
      ⟨key (a * 1), 1, by simpa using ha, rfl⟩
  refine ⟨t, MinInjKasch.isAtom_span_of_forall ht fun b hb => ?_⟩
  suffices h : ∃ c, a * t = c * (b * (a * t)) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.symm⟩
  refine exists_eq_mul_of_rightAnn_le hinj fun v hv => ?_
  by_contra hne
  have hle : key (a * t) ≤ key (a * (t * v)) := by
    intro x hx
    exact mem_leftAnnihilator_singleton.mpr (by
      rw [← mul_assoc a t v, ← mul_assoc x (a * t) v,
        mem_leftAnnihilator_singleton.mp hx, zero_mul])
  have hge : key (a * (t * v)) ≤ key (a * t) := by
    by_contra hn
    exact hmax _ ⟨t * v, by rwa [← mul_assoc], rfl⟩ (lt_of_le_not_ge hle hn)
  have hbmem : b ∈ leftAnnihilator {a * (t * v)} :=
    mem_leftAnnihilator_singleton.mpr (by simpa only [mul_assoc] using hv)
  exact hb (mem_leftAnnihilator_singleton.mp (hge hbmem))

private theorem jacobson_of_kills_minimal (hacc : P_89.left R) (hinj : P_95.right R)
    {a : R} (ha : ∀ s ∈ minimalGenerators R, a * s = 0) :
    a ∈ Ring.jacobson R := by
  apply TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp
  apply mem_jacobson_of_isEssential_leftAnnihilator_pInjective (R := Rᵐᵒᵖ) hinj
  intro K hK
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
  obtain ⟨t, ht⟩ := exists_minimal_mul hacc hinj (a := x.unop) (by simpa using hx0)
  refine (Submodule.ne_bot_iff _).mpr ⟨op (x.unop * t), ⟨?_, ?_⟩, ?_⟩
  · exact mem_leftAnnihilator_singleton.mpr (by rw [← op_mul, ha _ ht, op_zero])
  · rw [op_mul, op_unop]
    exact K.smul_mem _ hx
  · intro hz
    have hzero : x.unop * t = 0 := by simpa using congrArg MulOpposite.unop hz
    exact ht.1 (by rw [hzero]; simp)

private theorem exists_finite_rightAnnihilator (hacc : P_89.left R) (S : Set R) :
    ∃ F : Finset R, ↑F ⊆ S ∧ rightAnnihilator (F : Set R) = rightAnnihilator S := by
  classical
  let key (T : Set R) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator (rightAnnihilator T : Set R), _, rfl⟩
  let candidates := {I | ∃ F : Finset R, ↑F ⊆ S ∧ I = key ↑F}
  obtain ⟨_, ⟨F, hFS, rfl⟩, hmax⟩ :=
    (wellFoundedGT_leftAnnihilatorPoset hacc).has_min candidates
      ⟨key ∅, ∅, by simp, by simp⟩
  refine ⟨F, hFS, le_antisymm ?_ (rightAnnihilator_antitone hFS)⟩
  intro u hu s hs
  have hsub : (↑F : Set R) ⊆ ↑(insert s F) := by simp
  have hle : key ↑F ≤ key ↑(insert s F) :=
    leftAnnihilator_antitone (rightAnnihilator_antitone hsub)
  have hge : key ↑(insert s F) ≤ key ↑F := by
    by_contra hn
    exact hmax _ ⟨insert s F, (Finset.coe_insert s F).symm ▸ Set.insert_subset hs hFS, rfl⟩
      (lt_of_le_not_ge hle hn)
  exact hge (subset_leftAnnihilator_rightAnnihilator _ (by simp : s ∈ (↑(insert s F) : Set R))) _ hu

private theorem mul_mem_kills (hinj : P_95.right R) (F : Finset R) (a : R)
    (hkill : ∀ s ∈ F, a ∈ Module.annihilator R (Ideal.span ({s} : Set R))) :
    ∀ x ∈ minimalGenerators R,
      (∀ u ∈ rightAnnihilator (F : Set R), x * u = 0) → a * x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro x _ hx
    have := hx 1 (by simp)
    simp [show x = 0 by simpa using this]
  | @insert s F hs ih =>
    intro x hx hxF
    by_cases htail : ∀ u ∈ rightAnnihilator (F : Set R), x * u = 0
    · exact ih (fun t ht => hkill t (Finset.mem_insert_of_mem ht)) x hx htail
    push Not at htail
    obtain ⟨u, hu, hxu⟩ := htail
    obtain ⟨c, hc⟩ := exists_eq_mul_of_rightAnn_le hinj (a := s * u) (b := x * u) fun v hv => by
      rw [mul_assoc]
      apply hxF
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simpa only [mul_assoc] using hv
      · rw [← mul_assoc, hu _ ht, zero_mul]
    have haz : (a * x) * u = 0 := by
      rw [mul_assoc a x u, hc, ← mul_assoc c s u, ← mul_assoc a (c * s) u]
      have hsc := Module.mem_annihilator.mp (hkill s (Finset.mem_insert_self s F))
        (⟨c * s, (Ideal.span {s}).mul_mem_left c (Ideal.subset_span (by simp))⟩ :
          Ideal.span ({s} : Set R))
      have hsc' : a * (c * s) = 0 := congrArg Subtype.val hsc
      rw [hsc', zero_mul]
    by_contra hn
    have hax : a * x ∈ Ideal.span ({x} : Set R) :=
      (Ideal.span {x}).mul_mem_left a (Ideal.subset_span (by simp))
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (MinInjKasch.mem_span_of_isAtom hx hax hn)
    exact hxu (by rw [← hd, mul_assoc, haz, mul_zero])

/-- A finite family of minimal left ideals detects the entire Jacobson radical. -/
theorem exists_detectors (hacc : P_89.left R) (hinj : P_95.right R) :
    ∃ F : Finset R, (∀ s ∈ F, IsAtom (Ideal.span ({s} : Set R))) ∧
      Ring.jacobson R = ⨅ s : F, Module.annihilator R (Ideal.span ({s.val} : Set R)) := by
  obtain ⟨F, hF, hAnn⟩ := exists_finite_rightAnnihilator hacc (minimalGenerators R)
  refine ⟨F, hF, le_antisymm ?_ ?_⟩
  · intro a ha
    apply (Submodule.mem_iInf _).mpr
    intro s
    have : IsSimpleModule R (Ideal.span ({s.val} : Set R)) :=
      isSimpleModule_iff_isAtom.mpr (hF s.property)
    exact IsSemisimpleModule.jacobson_le_annihilator R _ ha
  · intro a ha
    apply jacobson_of_kills_minimal hacc hinj
    intro x hx
    exact mul_mem_kills hinj F a (fun s hs => (Submodule.mem_iInf _).mp ha ⟨s, hs⟩) x hx
      (fun u hu => (hAnn ▸ hu) x hx)

/-- The top is Artinian if the primitive factors corresponding to minimal left ideals are
Artinian. Embed the top, as a left module, into a finite product of these factors. -/
theorem isSemiprimaryRing_of_artinian_factors (hacc : P_89.left R) (hinj : P_95.right R)
    (hfactor : ∀ s : R, IsAtom (Ideal.span ({s} : Set R)) →
      IsArtinianRing (R ⧸ Module.annihilator R (Ideal.span ({s} : Set R)))) :
    IsSemiprimaryRing R := by
  classical
  obtain ⟨F, hF, hJ⟩ := exists_detectors hacc hinj
  let I (s : F) := Module.annihilator R (Ideal.span ({s.val} : Set R))
  let f : R →ₗ[R] (∀ s : F, R ⧸ I s) := LinearMap.pi fun s => Submodule.mkQ (I s)
  have hker : LinearMap.ker f = Ring.jacobson R := by
    ext x
    rw [hJ, LinearMap.mem_ker, Submodule.mem_iInf]
    simp only [f, funext_iff, LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, I]
  have hArt (s : F) : IsArtinian R (R ⧸ I s) := by
    let σ := Ideal.Quotient.mk (I s)
    let : RingHomSurjective σ := ⟨Ideal.Quotient.mk_surjective⟩
    let g : (R ⧸ I s) →ₛₗ[σ] (R ⧸ I s) :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (g.isArtinian_iff_of_bijective Function.bijective_id).mpr (hfactor s.val (hF _ s.property))
  have htop : IsArtinian R (R ⧸ LinearMap.ker f) :=
    isArtinian_of_linearEquiv (f.quotKerEquivRange).symm
  rw [hker] at htop
  let : IsArtinianRing (R ⧸ Ring.jacobson R) := isArtinian_of_tower R htop
  exact ⟨IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R),
    T_101384 ⟨hacc, hinj⟩⟩

/-- The annihilator quotient of a simple module is left primitive. -/
theorem quotient_annihilator_primitive {M : Type u} {A : Type u} [Ring A] [AddCommGroup M]
    [Module A M] [IsSimpleModule A M] : P_74.left (A ⧸ Module.annihilator A M) := by
  let Q := A ⧸ Module.annihilator A M
  let _ : Module Q M := Module.quotientAnnihilator
  have : RingHomSurjective (Ideal.Quotient.mk (Module.annihilator A M)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  have hsimple : IsSimpleModule Q M :=
    (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator A M).semilinearMap Function.bijective_id).mp inferInstance
  refine ⟨M, inferInstance, inferInstance, hsimple, ⟨fun {a b} hab => ?_⟩⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
  have hm := hab m
  change a • m = b • m at hm
  rw [sub_smul, hm, sub_self]

end FiniteSocleDetectors

end DartLean
