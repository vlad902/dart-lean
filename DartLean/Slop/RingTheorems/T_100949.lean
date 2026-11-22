module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_100104
public import DartLean.Slop.Socle.VRingSimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100949` — hereditary ∧ FI-injective ⟹ V ring (one side)

**Citation.** None; the proof below is this project's own.

**Proof** (left modules throughout).
1. *`R` is von Neumann regular.*  Hereditary ⟹ Rickart (`T_58`, `T_59`), FI-injective ⟹
   P-injective (`T_160`), and P-injective ∧ Rickart ⟹ regular (`T_100104`).
2. *Baer's criterion for a simple `R ⧸ J`.*  Let `L` be a left ideal and `g : L → R ⧸ J` nonzero,
   say `g x ≠ 0`.  Write `x = x y x` and `f = y x`: an idempotent in `L` with `x = x f`, so
   `g f ≠ 0`.  Pick `d` with `π d = g f` and put `d' = f d`; then `π d' = g f` too.
3. *Lift.*  `r ↦ r • g f` maps `R` onto the simple `R ⧸ J`, and `L` is projective (hereditary), so
   `g = π(p(-) d')` for some `p : L → R`.
4. *Make the lift have cyclic image.*  Put `h y = (p(y - y f) + y) d'`.  Then
   `π (h y) = g(y - y f) + y • g f = g y`, and `h y ∈ R d'` with `h f = f d' = d'`, so
   `h(L) = R d'` is finitely generated.
5. *Extend.*  FI-injectivity extends `h` to `G : R → R`, and `π ∘ G` extends `g`.  So every simple
   left module satisfies Baer's criterion, and `R` is a left V ring
   (`sInf_coatoms_eq_bot_of_baer_quotient`).

Neither hypothesis can be weakened within DaRT's property list: hereditary ∧ P-injective,
semihereditary ∧ FI-injective and regular ∧ FI-injective all fail to imply V (ring-table
counterexamples). -/

namespace HereditaryFIVRing

variable {R : Type u} [Ring R]

/-- **Core of T_100949.** Over a left hereditary, left FI-injective ring, every simple cyclic left
module `R ⧸ J` satisfies Baer's criterion. -/
theorem baer_quotient (h70 : P_70.left R) (h108 : P_108.left R) (J : Ideal R)
    (hJ : J.IsMaximal) : Module.Baer R (R ⧸ J) := by
  have hreg : P_14 R := P_14_of_P_95_left_of_P_72_left (T_160 h108) (T_59 (T_58 h70))
  have : IsSimpleModule R (R ⧸ J) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ)
  intro L g
  by_cases hg : g = 0
  · exact ⟨0, fun x hx => by simp [hg]⟩
  obtain ⟨x, hx⟩ : ∃ x : L, g x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (LinearMap.ext hcon)
  obtain ⟨y, hy⟩ := hreg (x : R)
  set f : R := y * (x : R) with hfdef
  have hfL : f ∈ L := L.mul_mem_left y x.property
  have hff : f * f = f := by
    rw [hfdef, mul_assoc, ← mul_assoc (x : R) y, ← hy]
  have hxf : (x : R) * f = x := by rw [hfdef, ← mul_assoc, ← hy]
  -- `g (y * f) = y • g f` for `y ∈ L`.
  have hgmul : ∀ z : L, g ⟨(z : R) * f, L.mul_mem_left _ hfL⟩ = (z : R) • g ⟨f, hfL⟩ := by
    intro z
    rw [← map_smul]
    rfl
  have hgf : g ⟨f, hfL⟩ ≠ 0 := by
    intro h0
    apply hx
    have := hgmul x
    simp only [hxf, h0, smul_zero] at this
    exact this
  obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective J (g ⟨f, hfL⟩)
  set d' : R := f * d with hd'def
  have hd'f : f * d' = d' := by rw [hd'def, ← mul_assoc, hff]
  have hπmul : ∀ r : R, Submodule.mkQ J (r * d') = r • g ⟨f, hfL⟩ := by
    intro r
    have h1 : Submodule.mkQ J (r * d') = (r * f) • Submodule.mkQ J d := by
      rw [hd'def, ← mul_assoc]; rfl
    rw [h1, Submodule.mkQ_apply, hd, mul_smul]
    congr 1
    have := hgmul ⟨f, hfL⟩
    simp only [hff] at this
    exact this.symm
  -- The surjection `r ↦ r • g f` and the lift of `g` through it.
  set ψ : R →ₗ[R] R ⧸ J := LinearMap.toSpanSingleton R _ (g ⟨f, hfL⟩) with hψ
  have hψs : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, hψ, ← LinearMap.span_singleton_eq_range]
    exact (eq_bot_or_eq_top (Submodule.span R {g ⟨f, hfL⟩})).resolve_left
      (by simpa using hgf)
  have : Module.Projective R L := h70 L
  obtain ⟨p, hp⟩ := Module.projective_lifting_property ψ g hψs
  have hpg : ∀ z : L, (p z) • g ⟨f, hfL⟩ = g z := fun z => by
    have := LinearMap.congr_fun hp z
    simpa [hψ] using this
  -- `u y = y - y f`.
  set v : L →ₗ[R] L := (LinearMap.mulRight R f).restrict (p := L) (q := L)
    (fun z _ => L.mul_mem_left z hfL) with hv
  set h : L →ₗ[R] R := LinearMap.mulRight R d' ∘ₗ (p ∘ₗ (LinearMap.id - v) + L.subtype) with hh
  have happ : ∀ z : L, h z = (p (z - v z) + z) * d' := fun z => rfl
  have hvf : v ⟨f, hfL⟩ = ⟨f, hfL⟩ := Subtype.ext (by change f * f = f; exact hff)
  have hrange : LinearMap.range h = Submodule.span R {d'} := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [happ]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨⟨f, hfL⟩, ?_⟩
      rw [happ, hvf, sub_self, map_zero, zero_add]
      exact hd'f
  obtain ⟨G, hG⟩ := h108 L h (hrange ▸ Submodule.fg_span_singleton d')
  refine ⟨(Submodule.mkQ J).comp G, fun z hz => ?_⟩
  rw [LinearMap.comp_apply, hG z hz, Submodule.mkQ_apply]
  change Submodule.mkQ J (h ⟨z, hz⟩) = _
  rw [happ, add_mul, map_add, hπmul, hπmul, hpg, map_sub]
  have hvz : v ⟨z, hz⟩ = ⟨z * f, L.mul_mem_left _ hfL⟩ := rfl
  rw [hvz, hgmul ⟨z, hz⟩, sub_add_cancel]

/-- Left hereditary ∧ left FI-injective ⟹ left V ring. -/
theorem P_75_left (h70 : P_70.left R) (h108 : P_108.left R) : P_75.left R :=
  fun M _ _ => sInf_coatoms_eq_bot_of_baer_quotient (baer_quotient h70 h108) M

end HereditaryFIVRing

variable {R : Type u} [Ring R]

/-- **T_100949** (matching `T_100949/LOG.yaml`, side codes `2:70 ∧ 2:108 ⟹ 2:75`):
*hereditary (L) ∧ FI-injective (L) ⟹ V ring (L).* -/
@[dart_ring_theorem]
theorem T_100949 : P_70.left R ∧ P_108.left R → P_75.left R :=
  fun ⟨h70, h108⟩ => HereditaryFIVRing.P_75_left h70 h108

/-- Mirror of **T_100949**: *hereditary (R) ∧ FI-injective (R) ⟹ V ring (R).* -/
theorem T_100949_right : P_70.right R ∧ P_108.right R → P_75.right R :=
  T_100949 (R := Rᵐᵒᵖ)

end DartLean
