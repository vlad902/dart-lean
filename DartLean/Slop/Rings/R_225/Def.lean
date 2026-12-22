module

public import DartLean.Slop.Rings.R_155.Def
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

/-! # Continuous real germs at zero (`RING_000225`) -/

namespace DartLean
open Filter Topology

namespace R_225

/-- Functions continuous on a neighbourhood of zero. -/
def ContinuousNearZero (f : ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : ℝ), ContinuousAt f x

def functions : Subring (ℝ → ℝ) where
  carrier := {f | ContinuousNearZero f}
  zero_mem' := Eventually.of_forall fun _ => continuousAt_const
  one_mem' := Eventually.of_forall fun _ => continuousAt_const
  add_mem' hf hg := (hf.and hg).mono fun _ h => h.1.add h.2
  mul_mem' hf hg := (hf.and hg).mono fun _ h => h.1.mul h.2
  neg_mem' hf := hf.mono fun _ h => h.neg

noncomputable def germs : Subring (Germ (𝓝 (0 : ℝ)) ℝ) :=
  functions.map (Germ.coeRingHom _)

end R_225

@[implicit_reducible]
noncomputable def R_225 := ↥R_225.germs

noncomputable instance : CommRing R_225 := inferInstanceAs (CommRing ↥R_225.germs)
instance : Nontrivial R_225 := inferInstanceAs (Nontrivial ↥R_225.germs)
attribute [dart_ring] R_225

namespace R_225

noncomputable abbrev val : R_225 →+* Germ (𝓝 (0 : ℝ)) ℝ := germs.subtype

noncomputable def mk (f : ℝ → ℝ) (hf : ContinuousNearZero f) : R_225 :=
  ⟨↑f, f, hf, rfl⟩

theorem exists_rep (a : R_225) : ∃ f : ℝ → ℝ, ContinuousNearZero f ∧ val a = ↑f := by
  obtain ⟨f, hf, he⟩ := a.property
  exact ⟨f, hf, he.symm⟩

theorem val_injective : Function.Injective val := Subtype.val_injective

/-- Evaluation at zero is well defined on all germs at zero. -/
def evalGerm : Germ (𝓝 (0 : ℝ)) ℝ →+* ℝ where
  toFun g := g.liftOn (fun f => f 0) fun _ _ h => h.self_of_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

noncomputable def eval : R_225 →+* ℝ := evalGerm.comp val

@[simp] theorem eval_mk (f : ℝ → ℝ) (hf : ContinuousNearZero f) :
    eval (mk f hf) = f 0 := rfl

theorem isUnit_of_eval_ne_zero {f : R_225} (hf : eval f ≠ 0) : IsUnit f := by
  obtain ⟨F, hF, hrep⟩ := exists_rep f
  have hF0 : F 0 ≠ 0 := by
    change evalGerm (val f) ≠ 0 at hf
    rwa [hrep] at hf
  have hn := hF.self_of_nhds.eventually_ne hF0
  have hi : ContinuousNearZero (fun x => (F x)⁻¹) :=
    (hF.and hn).mono fun _ h => h.1.inv₀ h.2
  refine isUnit_iff_exists_inv.mpr ⟨mk _ hi, val_injective ?_⟩
  rw [map_mul, map_one, hrep]
  change ((↑F : Germ (𝓝 (0 : ℝ)) ℝ) * ↑(fun x => (F x)⁻¹)) = ↑(1 : ℝ → ℝ)
  exact Germ.coe_eq.mpr (hn.mono fun x hx => mul_inv_cancel₀ hx)

instance : IsLocalRing R_225 where
  isUnit_or_isUnit_of_add_one {a b} h := by
    have he : eval a + eval b = 1 := by rw [← map_add, h, map_one]
    by_cases ha : eval a = 0
    · exact Or.inr (isUnit_of_eval_ne_zero (by simp [ha] at he; simp [he]))
    · exact Or.inl (isUnit_of_eval_ne_zero ha)

theorem mem_maximalIdeal_iff (a : R_225) :
    a ∈ IsLocalRing.maximalIdeal R_225 ↔ eval a = 0 := by
  rw [IsLocalRing.mem_maximalIdeal]
  exact ⟨fun h => not_not.mp (mt isUnit_of_eval_ne_zero h),
    fun h hu => by simpa [h] using hu.map eval⟩

/-- Forgetting smoothness gives an embedding of smooth germs. -/
noncomputable def ofSmooth : R_155 →+* R_225 :=
  Subring.inclusion (by
    rintro g ⟨f, hf, rfl⟩
    exact ⟨f, SmoothNear0.eventually_continuousAt hf, rfl⟩)

theorem ofSmooth_injective : Function.Injective ofSmooth := Subring.inclusion_injective _

end R_225
end DartLean
