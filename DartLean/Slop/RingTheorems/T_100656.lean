module

public import DartLean.Slop.RingProperties.P_28.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.RingProperties.P_63.Def
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

universe u

namespace DartLean

/-! # `T_100656` — primary ∧ left coherent ⟹ left Artinian

**Proof** (left modules; this project's own argument, no published source is known).
`R` is semiprimary with `R ⧸ J` simple Artinian.  By Hopkins–Levitzki for semiprimary rings
(`IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg`, `isNoetherian_iff_isArtinian`) it
suffices to show that `J` is a finitely generated left ideal.
1. `J` is nilpotent; if `R ≠ 0`, take the last nonzero power `J^{n-1}`: the left ideal
   `Y = r(J) = {y | J y = 0}` is nonzero.
2. `l(Y)` is a two-sided ideal containing `J` and not containing `1`, so `l(Y) = J` because
   `R ⧸ J` is simple.
3. Left ideals containing `J` satisfy DCC (`R ⧸ J` is Artinian), so `J = l(y₁) ∩ ⋯ ∩ l(yₘ)` for
   finitely many `yᵢ ∈ Y` (`isFinitelyCogenerated`-style minimality).
4. Coherence: `l(y) = ker(R ↠ R y)` is finitely generated (`R y` is finitely presented), and
   the intersection of two finitely generated left ideals is finitely generated
   (`I ∩ K` is the image of the kernel of `I ⊕ K ↠ I + K`, and `I + K` is finitely presented).

The argument above avoids Morita theory.
-/

namespace PrimaryCoherent

variable {R : Type u} [Ring R]

/-- Over a left coherent ring the left annihilator of an element is finitely generated. -/
theorem fg_leftAnnihilator (h : P_87.left R) (b : R) :
    (leftAnnihilator ({b} : Set R)).FG := by
  have hI : (Ideal.span ({b} : Set R)).FG := ⟨{b}, by simp⟩
  have hfp : Module.FinitePresentation R (Ideal.span ({b} : Set R)) := h _ hI
  set f : R →ₗ[R] (Ideal.span ({b} : Set R)) :=
    LinearMap.codRestrict (Ideal.span ({b} : Set R)) (LinearMap.toSpanSingleton R R b)
      (fun r => by
        simpa [LinearMap.toSpanSingleton_apply, smul_eq_mul] using
          Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩) with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨a, by ext; simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
  have hker : (LinearMap.ker f).FG := Module.FinitePresentation.fg_ker f hsurj
  have : LinearMap.ker f = leftAnnihilator ({b} : Set R) := by
    ext r
    simp [hf, LinearMap.ker_codRestrict, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      smul_eq_mul]
  rwa [this] at hker

/-- Over a left coherent ring finite intersections of finitely generated left ideals are
finitely generated. -/
theorem fg_inf (h : P_87.left R) {I K : Ideal R} (hI : I.FG) (hK : K.FG) : (I ⊓ K).FG := by
  have hfp : Module.FinitePresentation R ↥(I ⊔ K) := h _ (Submodule.FG.sup hI hK)
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  let g : (I × K) →ₗ[R] ↥(I ⊔ K) :=
    LinearMap.codRestrict (I ⊔ K)
      (I.subtype ∘ₗ LinearMap.fst R I K + K.subtype ∘ₗ LinearMap.snd R I K)
      (fun p => Submodule.add_mem_sup p.1.property p.2.property)
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hker : (LinearMap.ker g).FG := Module.FinitePresentation.fg_ker g hg
  have heq : (LinearMap.ker g).map (I.subtype ∘ₗ LinearMap.fst R I K) = I ⊓ K := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h0 : (p.1 : R) + p.2 = 0 := congrArg Subtype.val hp
      refine ⟨p.1.property, ?_⟩
      have : (p.1 : R) = -p.2 := eq_neg_of_add_eq_zero_left h0
      change (p.1 : R) ∈ K
      rw [this]; exact K.neg_mem p.2.property
    · rintro ⟨hxI, hxK⟩
      refine ⟨(⟨x, hxI⟩, ⟨-x, K.neg_mem hxK⟩), ?_, rfl⟩
      exact Subtype.ext (by simp [g])
  rw [← heq]
  exact hker.map _

/-- Left ideals of `R` containing `J(R)`, `R` semiprimary, satisfy DCC: `R ⧸ J` is an Artinian
`R`-module. -/
theorem isArtinian_quotient [IsSemiprimaryRing R] : IsArtinian R (R ⧸ Ring.jacobson R) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := inferInstance
  let F : Submodule R (R ⧸ Ring.jacobson R) →
      Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) := fun N =>
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := by
        intro c x hx
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact N.smul_mem c hx }
  have hF : StrictMono F := fun a b h => by
    change (a : Set (R ⧸ Ring.jacobson R)) < b
    exact h
  exact hF.wellFoundedLT

/-- **Steps 1–4.** In a primary left coherent ring the Jacobson radical is finitely generated as
a left ideal. -/
theorem fg_jacobson (h28 : P_28 R) (h87 : P_87.left R) : (Ring.jacobson R).FG := by
  classical
  obtain ⟨hsp, hs⟩ := h28
  have : IsSemiprimaryRing R := hsp
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨∅, Subsingleton.elim _ _⟩
  set J := Ring.jacobson R with hJ
  -- Step 1: a nonzero `y` with `J y = 0`.
  obtain ⟨k, hk⟩ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  have hex : ∃ n, J ^ n = ⊥ := ⟨k, by rw [hk]; rfl⟩
  set n := Nat.find hex with hn
  have hJn : J ^ n = ⊥ := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    have : J ^ 0 = ⊥ := h0 ▸ hJn
    rw [Submodule.pow_zero, Ideal.one_eq_top] at this
    exact top_ne_bot this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hJm : J ^ m ≠ ⊥ := Nat.find_min hex (by omega)
  obtain ⟨y₀, hy₀m, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJm
  set Y : Set R := {y | ∀ j ∈ J, j * y = 0} with hY
  have hy₀Y : y₀ ∈ Y := fun j hj => by
    have : j * y₀ ∈ J ^ n := by
      rw [hm]
      rcases eq_or_ne m 0 with h0 | h0
      · subst h0; rw [Submodule.pow_one]; exact Ideal.mul_mem_right _ J hj
      · rw [Nat.succ_eq_add_one, Submodule.pow_succ' J h0]; exact Ideal.mul_mem_mul hj hy₀m
    rwa [hJn, Ideal.mem_bot] at this
  -- Step 2: `l(Y) = J`.
  set L := leftAnnihilator Y with hL
  have hJL : J ≤ L := fun j hj y hy => hy j hj
  have hLJ : L ≤ J := by
    let π := Ideal.Quotient.mk J
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    have htwo : (L.map π).IsTwoSided := by
      refine ⟨fun b ha => ?_⟩
      obtain ⟨a, haL, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp ha
      obtain ⟨b, rfl⟩ := hπ b
      rw [← map_mul]
      refine Ideal.mem_map_of_mem π fun y hy => ?_
      rw [mul_assoc]
      exact haL _ (fun j hj => by rw [← mul_assoc]; exact hy _ (Ideal.mul_mem_right b J hj))
    rcases (isSimpleRing_iff_isTwoSided_imp.mp hs).2 _ htwo with h | h
    · intro x hx
      have : π x ∈ L.map π := Ideal.mem_map_of_mem π hx
      rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    · exfalso
      have : (1 : R ⧸ J) ∈ L.map π := h ▸ Submodule.mem_top
      obtain ⟨a, ha, hae⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp this
      have h1a : 1 - a ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hae, sub_self]
      obtain ⟨u, hu⟩ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson h1a
      have hu' : (u : R) = a := by rw [hu]; abel
      apply hy₀
      have := ha y₀ hy₀Y
      rw [← hu'] at this
      simpa using congrArg (fun z => (↑u⁻¹ : R) * z) this
  have hLeq : L = J := le_antisymm hLJ hJL
  -- Step 3: finitely many `yᵢ` suffice.
  have := isArtinian_quotient (R := R)
  let N : Y → Submodule R (R ⧸ J) := fun y =>
    Submodule.map J.mkQ (leftAnnihilator {(y : R)} : Submodule R R)
  have hN : (⨅ y, N y) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J z
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hLeq]
    intro y hy
    have hxy := (Submodule.mem_iInf _).mp hz ⟨y, hy⟩
    have : x ∈ (N ⟨y, hy⟩).comap J.mkQ := hxy
    rw [Submodule.comap_map_mkQ] at this
    obtain ⟨j, hj, l, hl, rfl⟩ := Submodule.mem_sup.mp this
    rw [add_mul, hy j hj, zero_add]
    exact mem_leftAnnihilator_singleton.mp hl
  obtain ⟨t, ht⟩ : ∃ t : Finset Y, (⨅ y ∈ t, N y) = ⊥ := by
    obtain ⟨-, ⟨t, rfl⟩, hmin⟩ :=
      IsArtinian.set_has_minimal (Set.range (fun t : Finset Y => ⨅ y ∈ t, N y)) ⟨_, ⟨∅, rfl⟩⟩
    refine ⟨t, le_bot_iff.mp ?_⟩
    rw [← hN]
    refine le_iInf fun j => ?_
    have hle : (⨅ i ∈ insert j t, N i) ≤ ⨅ i ∈ t, N i :=
      le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_insert_of_mem hi)
    have heq : (⨅ i ∈ insert j t, N i) = ⨅ i ∈ t, N i :=
      hle.eq_of_not_lt (hmin _ ⟨insert j t, rfl⟩)
    rw [← heq]
    exact iInf₂_le j (Finset.mem_insert_self j t)
  -- Step 4: `J = ⨅ l(yᵢ)` (together with `J` itself) is finitely generated.
  have hJeq : J = ⨅ y ∈ t, leftAnnihilator {(y : R)} := by
    refine le_antisymm (le_iInf₂ fun y _ => hJL.trans
      (leftAnnihilator_antitone (Set.singleton_subset_iff.mpr y.property))) ?_
    intro x hx
    have hx' : J.mkQ x ∈ ⨅ y ∈ t, N y :=
      Submodule.mem_iInf _ |>.mpr fun y => Submodule.mem_iInf _ |>.mpr fun hy =>
        Submodule.mem_map_of_mem (((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx y)) hy)
    rw [ht, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
    exact hx'
  have hfin : ∀ s : Finset Y, (⨅ y ∈ s, leftAnnihilator {(y : R)}).FG := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨅ y ∈ (∅ : Finset Y), leftAnnihilator {(y : R)}) = ⊤ by simp]
      exact ⟨{1}, by simp⟩
    | insert a s ha ih =>
      rw [Finset.iInf_insert]
      exact fg_inf h87 (fg_leftAnnihilator h87 _) ih
  rw [hJeq]
  exact hfin t

/-- **T_100656, core.** -/
theorem isArtinianRing (h28 : P_28 R) (h87 : P_87.left R) : IsArtinianRing R := by
  have : IsSemiprimaryRing R := h28.1
  have : IsNoetherianRing R :=
    IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg.mpr (fg_jacobson h28 h87)
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

end PrimaryCoherent

variable {R : Type u} [Ring R]

/-- **T_100656** (matching `T_100656/LOG.yaml`, side codes `0:28 ∧ 2:87 ⟹ 2:63`):
*primary ∧ left coherent ⟹ left Artinian.* -/
@[dart_ring_theorem]
theorem T_100656 : P_28 R ∧ P_87.left R → P_63.left R :=
  fun ⟨h28, h87⟩ => PrimaryCoherent.isArtinianRing h28 h87

/-- **T_100656, right-handed mirror** (`0:28 ∧ 3:87 ⟹ 3:63`). -/
theorem T_100656_right : P_28 R ∧ P_87.right R → P_63.right R := fun ⟨h28, h87⟩ =>
  T_100656 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_28).mp h28, h87⟩

end DartLean
