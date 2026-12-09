module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingTheorems.T_100191
public import DartLean.Slop.RingTheorems.T_101700

@[expose] public section

universe u

namespace DartLean

/-! # `T_101702`: semipotent CS McCoy rings are quasi-continuous

The proof gives a slight generalization: semipotence is used only to put the left singular ideal
inside the Jacobson radical. The CS and left McCoy hypotheses make the left regular module square
free. For disjoint summands, the two projection maps then have essential kernels; consequently the
diagonal error in their sum is singular. Its Jacobson-radical membership makes the corrected
projection invertible, giving the C3 condition.

The C3 argument is the left-module version of Mazurek–Nielsen–Ziembowski,
*Commuting idempotents, square-free modules, and the exchange property*, Proposition 5.4. The
paper states it for right modules; applying it over the opposite ring gives this orientation.
-/

open Polynomial QCTypes QCNonIBN

variable {R : Type u} [Ring R]

private theorem essential_restricted_right_mul (hSq : SqFree (⊤ : Ideal R))
    {A B : Ideal R} (hAB : Disjoint A B) (f : R)
    (hfB : Ideal.span {f} ≤ B) :
    IsEssentialIn (A ⊓ leftAnnihilator {f}) A := by
  refine ⟨inf_le_left, ?_⟩
  intro L hLA hL0 hdisj
  let g : L →ₗ[R] R := LinearMap.mulRight R f ∘ₗ L.subtype
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hdiff : (x : R) - y ∈ L := L.sub_mem x.property y.property
    have hkill : ((x : R) - y) * f = 0 := by
      change (x : R) * f = (y : R) * f at hxy
      calc
        ((x : R) - y) * f = (x : R) * f - (y : R) * f := by rw [sub_mul]
        _ = 0 := by rw [hxy, sub_self]
    have hmem : (x : R) - y ∈ A ⊓ leftAnnihilator {f} := by
      refine ⟨hLA hdiff, ?_⟩
      exact mem_leftAnnihilator_singleton.mpr hkill
    have hzero : (x : R) - y = 0 := by
      have hm : (x : R) - y ∈ (A ⊓ leftAnnihilator {f}) ⊓ L := ⟨hmem, hdiff⟩
      rw [hdisj, Submodule.mem_bot] at hm
      exact hm
    exact sub_eq_zero.mp hzero
  have hrangeB : g.range ≤ B := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    exact hfB (Submodule.mem_span_singleton.mpr ⟨(x : R), by
      simp [g, LinearMap.comp_apply, LinearMap.mulRight_apply, smul_eq_mul]⟩)
  have hrangeDisj : Disjoint L g.range :=
    hAB.mono hLA hrangeB
  let e : L ≃ₗ[R] g.range := LinearEquiv.ofInjective g hginj
  have hLbot := hSq L g.range le_top le_top hrangeDisj ⟨e⟩
  exact hL0 hLbot

private theorem singular_peirce_corner (hSq : SqFree (⊤ : Ideal R))
    {e f : R} (he : IsIdempotentElem e)
    (horth : Disjoint (Ideal.span {e}) (Ideal.span {f})) :
    IsEssential (leftAnnihilator {e * f * e}) := by
  let A : Ideal R := Ideal.span {e}
  let B : Ideal R := Ideal.span {f}
  let C : Ideal R := Ideal.span {1 - e}
  have hAC : IsCompl A C := IsIdempotentElem.isCompl_span_singleton_one_sub he
  have hK : IsEssentialIn (A ⊓ leftAnnihilator {f}) A :=
    essential_restricted_right_mul hSq (A := A) (B := B) horth f le_rfl
  have hEss : IsEssential (A ⊓ leftAnnihilator {f} ⊔ C) := by
    have h0 := hK.sup_right hAC.disjoint
    rw [hAC.sup_eq_top] at h0
    exact isEssentialIn_top_iff.mp h0
  apply IsEssential.mono _ hEss
  intro x hx
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
  apply mem_leftAnnihilator_singleton.mpr
  have hae : a * e = a := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha.1
    simp [mul_assoc, he.eq]
  have hcf : c * e = 0 := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    have hbase : (1 - e) * e = 0 := he.one_sub_mul_self
    calc
      r * (1 - e) * e = r * ((1 - e) * e) := by rw [mul_assoc]
      _ = r * 0 := by rw [hbase]
      _ = 0 := mul_zero _
  have haf : a * f = 0 := mem_leftAnnihilator_singleton.mp ha.2
  calc
    (a + c) * (e * f * e) = a * e * f * e + c * e * f * e := by noncomm_ring
    _ = 0 := by rw [hae, haf, hcf]; simp

private theorem c3_of_cs_mccoy_of_singular_le_jacobson
    (hCS : P_110.left R) (hMcCoy : P_156.left R)
    (hZ : ∀ x : R, x ∈ singularIdeal R → x ∈ Ring.jacobson R) :
    IsC3Ring R := by
  have hSq := sqFree_of_cs_mccoy hCS hMcCoy
  intro e f he hf horth
  let A : Ideal R := Ideal.span {e}
  let B : Ideal R := Ideal.span {f}
  have horth' : Disjoint (Ideal.span {f}) (Ideal.span {e}) := by
    rw [disjoint_iff, inf_comm, horth]
  have hsing := singular_peirce_corner hSq hf horth'
  have hJ : f * e * f ∈ Ring.jacobson R :=
    hZ _ (mem_singularIdeal.mpr hsing)
  have hu : IsUnit (1 - f * e * f) :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ
  have hunit := IsUnit.isUnit_iff_mulRight_bijective.mp hu
  let p : R →ₗ[R] A :=
    LinearMap.codRestrict A (LinearMap.mulRight R e) fun x =>
      Submodule.mem_span_singleton.mpr ⟨x, by simp [smul_eq_mul]⟩
  let q : R →ₗ[R] B :=
    LinearMap.codRestrict B (LinearMap.mulRight R f) fun x =>
      Submodule.mem_span_singleton.mpr ⟨x, by simp [smul_eq_mul]⟩
  let s : A × B →ₗ[R] R := LinearMap.coprod A.subtype B.subtype
  let r : R →ₗ[R] A × B := LinearMap.prod p q
  let H : A × B →ₗ[R] A × B := r.comp s
  have hae (a : A) : (a : R) * e = a := by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp a.property
    rw [← hx, mul_assoc, he.eq]
  have hbf (b : B) : (b : R) * f = b := by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp b.property
    rw [← hx, mul_assoc, hf.eq]
  have hHfst (a : A) (b : B) :
      ((H (a, b)).1 : R) = (a : R) + (b : R) * e := by
    change ((a : R) + (b : R)) * e = _
    rw [add_mul, hae]
  have hHsnd (a : A) (b : B) :
      ((H (a, b)).2 : R) = (a : R) * f + (b : R) := by
    change ((a : R) + (b : R)) * f = _
    rw [add_mul, hbf]
  have hHinj : Function.Injective H := by
    intro z w hzw
    obtain ⟨a, b⟩ := z
    obtain ⟨a', b'⟩ := w
    have hfirst : (a : R) + (b : R) * e = (a' : R) + (b' : R) * e := by
      simpa only [hHfst] using congrArg (fun z : A × B => (z.1 : R)) hzw
    have hsecond : (a : R) * f + b = (a' : R) * f + b' := by
      simpa only [hHsnd] using congrArg (fun z : A × B => (z.2 : R)) hzw
    have hbfix := hbf b
    have hbfix' := hbf b'
    have hfirstf : ((a : R) + b * e) * f = ((a' : R) + b' * e) * f :=
      congrArg (fun x : R => x * f) hfirst
    have hbeF : (b : R) * e * f = (b : R) * (f * e * f) := by
      calc
        (b : R) * e * f = ((b : R) * f) * e * f := by rw [hbfix]
        _ = (b : R) * (f * e * f) := by noncomm_ring
    have hbeF' : (b' : R) * e * f = (b' : R) * (f * e * f) := by
      calc
        (b' : R) * e * f = ((b' : R) * f) * e * f := by rw [hbfix']
        _ = (b' : R) * (f * e * f) := by noncomm_ring
    have hfirstf' : (a : R) * f + b * (f * e * f) =
        (a' : R) * f + b' * (f * e * f) := by
      calc
        (a : R) * f + b * (f * e * f) = (a : R) * f + b * e * f := by rw [hbeF]
        _ = ((a : R) + b * e) * f := by noncomm_ring
        _ = ((a' : R) + b' * e) * f := hfirstf
        _ = (a' : R) * f + b' * e * f := by noncomm_ring
        _ = (a' : R) * f + b' * (f * e * f) := by rw [hbeF']
    have hdiff₁ : (a : R) * f - (a' : R) * f = (b' : R) - b := by
      calc
        (a : R) * f - (a' : R) * f =
            ((a : R) * f + b) - ((a' : R) * f + b) := by noncomm_ring
        _ = ((a' : R) * f + b') - ((a' : R) * f + b) := by rw [hsecond]
        _ = (b' : R) - b := by noncomm_ring
    have hdiff₂ : (a : R) * f - (a' : R) * f =
        (b' : R) * (f * e * f) - (b : R) * (f * e * f) := by
      calc
        (a : R) * f - (a' : R) * f =
            ((a : R) * f + (b : R) * (f * e * f)) -
              ((a' : R) * f + (b : R) * (f * e * f)) := by noncomm_ring
        _ = ((a' : R) * f + (b' : R) * (f * e * f)) -
              ((a' : R) * f + (b : R) * (f * e * f)) := by
                rw [hfirstf']
        _ = (b' : R) * (f * e * f) - (b : R) * (f * e * f) := by noncomm_ring
    have hmul : ((b : R) - b') * (1 - f * e * f) = 0 := by
      have hzero : (b : R) - b' - b * (f * e * f) + b' * (f * e * f) = 0 := by
        calc
          (b : R) - b' - b * (f * e * f) + b' * (f * e * f) =
              -((b' : R) - b) +
                ((b' : R) * (f * e * f) - b * (f * e * f)) := by noncomm_ring
          _ = 0 := by
            rw [← (hdiff₁.symm.trans hdiff₂)]
            abel
      calc
        ((b : R) - b') * (1 - f * e * f) =
            (b : R) - b' - b * (f * e * f) + b' * (f * e * f) := by noncomm_ring
        _ = 0 := hzero
    have hb : (b : R) = b' := by
      have hmul' : ((b : R) - b') * (1 - f * e * f) =
          0 * (1 - f * e * f) := by simpa using hmul
      have hzero := hunit.1 hmul'
      exact sub_eq_zero.mp hzero
    have ha : (a : R) = a' := by
      rw [hb] at hfirst
      exact add_right_cancel hfirst
    apply Prod.ext
    · exact Subtype.ext ha
    · exact Subtype.ext hb
  have hHsurj : Function.Surjective H := by
    intro z
    obtain ⟨x, y⟩ := z
    have hxf : (x : R) * f ∈ B :=
      Submodule.mem_span_singleton.mpr ⟨(x : R), by simp [smul_eq_mul]⟩
    have hc : (y : R) - (x : R) * f ∈ B := B.sub_mem y.property hxf
    obtain ⟨b₀, hb₀⟩ := hunit.2 ((y : R) - (x : R) * f)
    change b₀ * (1 - f * e * f) = (y : R) - (x : R) * f at hb₀
    have hcomm : (1 - f * e * f) * f = f * (1 - f * e * f) := by
      have hx₁ : (f * e * f) * f = f * e * f := by
        calc
          (f * e * f) * f = f * e * (f * f) := by noncomm_ring
          _ = f * e * f := by rw [hf.eq]
      have hx₂ : f * (f * e * f) = f * e * f := by
        calc
          f * (f * e * f) = (f * f) * e * f := by noncomm_ring
          _ = f * e * f := by rw [hf.eq]
      rw [mul_sub, sub_mul, one_mul, mul_one, hx₁, hx₂]
    have hcf : (y : R) - (x : R) * f ∈ B := hc
    have hcfFix : ((y : R) - (x : R) * f) * f = (y : R) - (x : R) * f := by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hcf
      calc
        ((y : R) - (x : R) * f) * f = (t * f) * f := by rw [← ht]
        _ = t * f := by rw [mul_assoc, hf.eq]
        _ = (y : R) - (x : R) * f := ht
    have hmul₀ : (b₀ * f) * (1 - f * e * f) = b₀ * (1 - f * e * f) := by
      calc
        (b₀ * f) * (1 - f * e * f) = b₀ * (f * (1 - f * e * f)) := by rw [mul_assoc]
        _ = b₀ * ((1 - f * e * f) * f) := by rw [hcomm]
        _ = (b₀ * (1 - f * e * f)) * f := (mul_assoc b₀ (1 - f * e * f) f).symm
        _ = ((y : R) - (x : R) * f) * f := by
          exact congrArg (fun z : R => z * f) hb₀
        _ = (y : R) - (x : R) * f := hcfFix
        _ = b₀ * (1 - f * e * f) := hb₀.symm
    have hb₀f : b₀ * f = b₀ := hunit.1 hmul₀
    have hbmem : b₀ ∈ B := by
      rw [← hb₀f]
      exact Submodule.mem_span_singleton.mpr ⟨b₀, by simp [smul_eq_mul]⟩
    let b : B := ⟨b₀, hbmem⟩
    have hbe : b₀ * e ∈ A :=
      Submodule.mem_span_singleton.mpr ⟨b₀, by simp [smul_eq_mul]⟩
    let a : A := ⟨(x : R) - b₀ * e, A.sub_mem x.property hbe⟩
    refine ⟨(a, b), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      rw [hHfst]
      change ((x : R) - b₀ * e) + b₀ * e = (x : R)
      simp
    · apply Subtype.ext
      rw [hHsnd]
      change ((x : R) - b₀ * e) * f + b₀ = (y : R)
      have hsolve := hb₀
      have hbeF : b₀ * (e * f) = b₀ * (f * e * f) := by
        calc
          b₀ * (e * f) = (b₀ * e) * f := (mul_assoc b₀ e f).symm
          _ = (b₀ * f) * e * f := by rw [hb₀f]
          _ = b₀ * (f * e * f) := by noncomm_ring
      calc
        ((x : R) - b₀ * e) * f + b₀ =
            (x : R) * f - b₀ * (e * f) + b₀ := by noncomm_ring
        _ = (x : R) * f + (b₀ - b₀ * (f * e * f)) := by
          rw [hbeF]
          noncomm_ring
        _ = (x : R) * f + ((y : R) - (x : R) * f) := by
           have hdiff : b₀ - b₀ * (f * e * f) = (y : R) - (x : R) * f := by
             calc
               b₀ - b₀ * (f * e * f) = b₀ * (1 - f * e * f) := by noncomm_ring
               _ = (y : R) - (x : R) * f := hsolve
           rw [hdiff]
        _ = y := by noncomm_ring
  let Hinv := LinearEquiv.ofBijective H ⟨hHinj, hHsurj⟩
  let ell : R →ₗ[R] A × B := Hinv.symm.toLinearMap ∘ₗ r
  have hells : ell.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply Hinv.injective
    change Hinv (Hinv.symm (r (s z))) = Hinv z
    rw [Hinv.apply_symm_apply]
    rfl
  let proj : Module.End R R := s.comp ell
  have hproj : proj.comp proj = proj := by
    apply LinearMap.ext
    intro x
    change s (ell (s (ell x))) = s (ell x)
    have h := congrArg s (LinearMap.congr_fun hells (ell x))
    simpa using h
  have hcompl := LinearMap.IsIdempotentElem.isCompl hproj
  have hrange' : proj.range = A ⊔ B := by
    have hprojI : IsIdempotentElem proj := hproj
    have hs : proj.comp s = s := by
      change (s ∘ₗ ell) ∘ₗ s = s
      rw [LinearMap.comp_assoc, hells, LinearMap.comp_id]
    have h1 : LinearMap.range s ≤ LinearMap.range proj :=
      (LinearMap.IsIdempotentElem.comp_eq_right_iff hprojI s).mp hs
    have h2 : LinearMap.range proj ≤ LinearMap.range s :=
      LinearMap.range_comp_le_range ell s
    have hsAB : LinearMap.range s = A ⊔ B := by
      rw [show s = LinearMap.coprod A.subtype B.subtype from rfl, LinearMap.range_coprod,
        Submodule.range_subtype, Submodule.range_subtype]
    rw [← hsAB]
    exact le_antisymm h2 h1
  rw [hrange'] at hcompl
  exact ⟨proj.ker, hcompl⟩

/-- **Generalized form.** A left CS left McCoy ring whose left singular ideal is contained in its
Jacobson radical is left quasi-continuous. -/
theorem P_109_left_of_cs_mccoy_of_singular_le_jacobson
    (hCS : P_110.left R) (hMcCoy : P_156.left R)
    (hZ : ∀ x : R, x ∈ singularIdeal R → x ∈ Ring.jacobson R) :
    P_109.left R := by
  rw [p109_left_iff]
  have hCS' : IsCSRing R := by
    intro N
    rcases eq_or_ne N ⊥ with rfl | hN
    · exact ⟨⊥, ⟨⊤, isCompl_bot_top⟩, le_rfl,
        fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩
    · exact hCS N hN
  exact ⟨hCS', c3_of_cs_mccoy_of_singular_le_jacobson hCS hMcCoy hZ⟩

/-- **`T_101702`**: semipotent, left CS, and left McCoy imply left quasi-continuity. -/
@[dart_ring_theorem]
theorem T_101702 :
    P_48 R ∧ P_110.left R ∧ P_156.left R → P_109.left R := by
  rintro ⟨h48, hCS, hMcCoy⟩
  apply P_109_left_of_cs_mccoy_of_singular_le_jacobson hCS hMcCoy
  intro x hx
  exact singular_le_jacobson_of_P_48 h48 (mem_singularIdeal.mp hx)

end DartLean
