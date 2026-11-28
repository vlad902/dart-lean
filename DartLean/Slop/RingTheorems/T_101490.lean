module

public import DartLean.Slop.QuasiFrobenius.CountableCogeneratorMax
public import DartLean.Slop.RingTheorems.T_388

@[expose] public section

namespace DartLean

/-! # Left cogenerator rings with left T-nilpotent radical are left max

In a left cogenerator ring, the injective hulls of simple modules are summands of the
regular module. A module without a simple quotient gives a sequence of nonzero images in
these hulls. Each transition kills the simple socle and extends to right multiplication
by a radical element. The products of these elements stay nonzero, contradicting left
T-nilpotence.

The forward implication has a direct proof below. The reverse implication is the
Second Max Theorem (Faith, *Rings whose modules have maximal submodules*,
p. 203), formalized as `T_388_mirror`. Together they give the equivalence under left
cogeneration.
-/

namespace CogeneratorMax

open CogenSemilocal

variable {R : Type*} [Ring R]

/-- A nonzero element maps nontrivially to a split injective hull of a simple module. -/
private theorem exists_hull_map (hcog : P_102.left R) {M : Type*} [AddCommGroup M] [Module R M]
    (x : M) (hx : x ≠ 0) :
    ∃ (m : Ideal R) (I : Submodule R R) (f u : R), m.IsMaximal ∧ HullData m I f u ∧
      ∃ g : M →ₗ[R] I, g x ≠ 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R M x)
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  obtain ⟨I, f, u, hD⟩ := exists_hullData hcog hm
  obtain ⟨g, hg⟩ := CountCogMax.exists_linearMap_apply_eq (Module.Baer.of_injective hD.injective)
    x (⟨u, hD.u_mem⟩ : I) (fun r hr => Subtype.ext ((hD.ann r).2
      (hle ((Ideal.mem_torsionOf_iff _ _).2 hr))))
  exact ⟨m, I, f, u, hm, hD, g, fun h => hD.u_ne_zero hm (congrArg Subtype.val (hg.symm.trans h))⟩

private theorem noCoatom_of_surjective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {g : M →ₗ[R] N} (hg : Function.Surjective g)
    (h : ∀ K : Submodule R M, ¬ IsCoatom K) (K : Submodule R N) : ¬ IsCoatom K :=
  fun hK => h (K.comap g) ((Submodule.isCoatom_comap_iff hg).2 hK)

private def states (R : Type*) [Ring R] : Set (Submodule R R) :=
  {X | X ≠ ⊥ ∧ (∀ K : Submodule R X, ¬ IsCoatom K) ∧
    ∃ (m : Ideal R) (I : Submodule R R) (f u : R), m.IsMaximal ∧ HullData m I f u ∧ X ≤ I}

private theorem step (hcog : P_102.left R) {X : Submodule R R} (hX : X ∈ states R) :
    ∃ j ∈ Ring.jacobson R, X.map (LinearMap.toSpanSingleton R R j) ∈ states R := by
  obtain ⟨hne, hnc, m, I, f, u, hm, hD, hXI⟩ := hX
  let S : Submodule R R := R ∙ u
  have hS : S ≤ X := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff X).1 hne
    obtain ⟨r, s, hrx, heq⟩ := hD.ess x (hXI hx) hx0
    obtain ⟨p, hp⟩ := hD.exists_eq_mul hm (heq ▸ hrx) 1
    apply (Submodule.span_singleton_le_iff_mem u X).mpr
    rw [one_mul, ← heq] at hp
    rw [hp]
    exact X.smul_mem p (X.smul_mem r hx)
  let K := S.comap X.subtype
  have hK : K ≠ ⊤ := by
    intro he
    have hXS : X ≤ S := fun x hx => (show (⟨x, hx⟩ : X) ∈ K from he ▸ Submodule.mem_top)
    let : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hne
    apply hnc ⊥
    refine ⟨bot_ne_top, fun L hL => ?_⟩
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff L).1 hL.ne'
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hXS y.property)
    have hs0 : s * u ≠ 0 := fun h => hy0 (Subtype.ext (hs.symm.trans h))
    apply top_unique
    intro z _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hXS z.property)
    obtain ⟨b, hb⟩ := hD.exists_eq_mul hm hs0 a
    have hz : z = b • y := Subtype.ext (by
      change (z : R) = b * (y : R)
      rw [← hs]
      exact ha.symm.trans hb)
    rw [hz]
    exact L.smul_mem b hy
  have hQ : Nontrivial (X ⧸ K) := Submodule.Quotient.nontrivial_iff.2 hK
  obtain ⟨q, hq⟩ := exists_ne (0 : X ⧸ K)
  obtain ⟨m', I', f', u', hm', hD', g, hg⟩ := exists_hull_map hcog q hq
  let t : X →ₗ[R] I' := g ∘ₗ K.mkQ
  obtain ⟨v, hv⟩ := (Module.Baer.of_injective hD'.injective).extension_property
    (Submodule.inclusion hXI) (Submodule.inclusion_injective hXI) t
  let j := (v ⟨f, hD.f_mem⟩ : R)
  have hmul (x : I) : (v x : R) = (x : R) * j := by
    have he : x = (x : R) • (⟨f, hD.f_mem⟩ : I) := Subtype.ext
      (hD.mul_f x x.property).symm
    conv_lhs => rw [he, map_smul]
    rfl
  have ht (x : X) : (t x : R) = (x : R) * j := by
    rw [← LinearMap.congr_fun hv x]
    exact hmul (Submodule.inclusion hXI x)
  have hfj : f * j = j := (hmul ⟨f, hD.f_mem⟩).symm
  have huK : (⟨u, hS (Submodule.mem_span_singleton_self u)⟩ : X) ∈ K :=
    Submodule.mem_span_singleton_self u
  have huj : u * j = 0 := by
    rw [← ht ⟨u, hS (Submodule.mem_span_singleton_self u)⟩]
    change (g (K.mkQ _) : R) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 huK, map_zero]
    rfl
  refine ⟨j, hD.mem_jacobson hfj huj, ?_, ?_, m', I', f', u', hm', hD', ?_⟩
  · obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    apply (Submodule.ne_bot_iff _).2
    exact ⟨(x : R) * j, Submodule.mem_map_of_mem x.property, fun h => hg (Subtype.ext ((ht x).trans h))⟩
  · let w : X →ₗ[R] R := (LinearMap.toSpanSingleton R R j) ∘ₗ X.subtype
    have hw : LinearMap.range w = X.map (LinearMap.toSpanSingleton R R j) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hw]
    exact noCoatom_of_surjective w.surjective_rangeRestrict hnc
  · rintro _ ⟨x, hx, rfl⟩
    change x * j ∈ I'
    rw [← ht ⟨x, hx⟩]
    exact (t ⟨x, hx⟩).property

private theorem left_max (hcog : P_102.left R) (hT : P_97.left R) : P_148.left R := by
  classical
  intro M _ _ hM
  by_contra! hnone
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨m, I, f, u, hm, hD, g, hg⟩ := exists_hull_map hcog x hx
  let t := I.subtype ∘ₗ g
  have ht : LinearMap.range t ∈ states R := by
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨t x, ⟨x, rfl⟩, fun h => hg (Subtype.ext h)⟩,
      noCoatom_of_surjective t.surjective_rangeRestrict hnone, m, I, f, u, hm, hD, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (g y).property
  let next (X : states R) := (step hcog X.property).choose
  have hnext (X : states R) := (step hcog X.property).choose_spec
  let chain : ℕ → states R := Nat.rec ⟨LinearMap.range t, ht⟩
    (fun _ X => ⟨X.val.map (LinearMap.toSpanSingleton R R (next X)), (hnext X).2⟩)
  let j : ℕ → R := fun n => next (chain n)
  obtain ⟨n, hn⟩ := hT j (fun k => (hnext (chain k)).1)
  let prodPrefix (k : ℕ) := (List.ofFn (fun i : Fin k => j i)).prod
  have hchain (k : ℕ) : (chain k).val =
      (LinearMap.range t).map (LinearMap.toSpanSingleton R R (prodPrefix k)) := by
    induction k with
    | zero =>
      have h : LinearMap.toSpanSingleton R R (1 : R) = LinearMap.id := by ext; simp
      simp [chain, prodPrefix, h]
    | succ k ih =>
      change (chain k).val.map (LinearMap.toSpanSingleton R R (j k)) = _
      rw [ih, ← Submodule.map_comp]
      have hprod : prodPrefix (k + 1) = prodPrefix k * j k := by
        unfold prodPrefix
        rw [List.ofFn_succ']
        simp
      rw [hprod]
      congr 1
      apply LinearMap.ext
      intro a
      exact mul_assoc _ _ _
  have hbot : (chain (n + 1)).val = ⊥ := by rw [hchain (n + 1), show prodPrefix (n + 1) = 0 from hn]; simp
  exact (chain (n + 1)).property.1 hbot

end CogeneratorMax

/-- In a left cogenerator ring, left max is equivalent to left T-nilpotence of the radical. -/
@[dart_ring_theorem]
theorem T_101490 {R : Type*} [Ring R] :
    P_102.left R ∧ P_97.left R ↔ P_102.left R ∧ P_148.left R :=
  and_congr_right_iff.mpr fun h => ⟨CogeneratorMax.left_max h, T_388_mirror⟩

/-- The right-sided form of the cogenerator characterization. -/
theorem T_101490_mirror {R : Type*} [Ring R] :
    P_102.right R ∧ P_97.right R ↔ P_102.right R ∧ P_148.right R :=
  T_101490 (R := Rᵐᵒᵖ)

end DartLean
