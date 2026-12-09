module

public import DartLean.Slop.RingTheorems.T_101700
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

namespace DartLean

/-! # `T_101872`: NI left CS left McCoy rings are left quasi-continuous

The left CS and left McCoy assumptions make the left regular module square-free
(as in `T_101700`). In an NI ring, the product of two square-zero endomorphism
corners is nilpotent. Applied to the two off-diagonal corners of projections onto
disjoint summands, this makes their sum a summand, giving condition C3; left CS
already supplies C1. No published source for this full implication is known.
-/

universe u

variable {R : Type u} [Ring R]

private theorem offDiagonalNilpotent {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (g : M →ₗ[R] N)
    (hfg : IsNilpotent (f ∘ₗ g)) :
    IsNilpotent (LinearMap.prod (f ∘ₗ LinearMap.snd R M N)
      (g ∘ₗ LinearMap.fst R M N)) := by
  obtain ⟨n, hn⟩ := hfg
  let T : Module.End R (M × N) :=
    LinearMap.prod (f ∘ₗ LinearMap.snd R M N) (g ∘ₗ LinearMap.fst R M N)
  let F : Module.End R M := f ∘ₗ g
  let G : Module.End R N := g ∘ₗ f
  have hT2 : T ^ 2 = F.prodMap G := by
    ext <;> simp [T, F, G, pow_two, LinearMap.comp_apply]
  have hrel (k : ℕ) : G ^ (k + 1) = g ∘ₗ (F ^ k) ∘ₗ f := by
    induction k with
    | zero => change g ∘ₗ f = g ∘ₗ LinearMap.id ∘ₗ f; rfl
    | succ k ih =>
        rw [pow_succ]
        rw [ih]
        ext x
        simp only [F, G, LinearMap.comp_apply]
        rw [pow_succ]
        rfl
  have hF : F ^ (n + 1) = 0 := by
    rw [pow_succ, hn]
    simp [F]
  have hG : G ^ (n + 1) = 0 := by
    rw [hrel n, hn]
    simp
  have hProd (k : ℕ) : (F.prodMap G) ^ k = (F ^ k).prodMap (G ^ k) := by
    simpa using (map_pow (LinearMap.prodMapRingHom (R := R) (M := M) (M₂ := N)) (F, G) k).symm
  have hProdZero' : (F.prodMap G) ^ (n + 1) = 0 := by
    rw [hProd]
    simp [hF, hG]
  refine ⟨2 * (n + 1), ?_⟩
  calc
    T ^ (2 * (n + 1)) = (T ^ 2) ^ (n + 1) := by rw [pow_mul]
    _ = (F.prodMap G) ^ (n + 1) := by rw [hT2]
    _ = 0 := hProdZero'

private theorem split_disjoint_summands_of_sqFree_ni
    (hNI : P_33 R) (hSq : QCTypes.SqFree (⊤ : Ideal R))
    (A B : Ideal R) (hA : QuasiContIC.IsSummand A) (hB : QuasiContIC.IsSummand B)
    (hAB : Disjoint A B) : QuasiContIC.IsSummand (A ⊔ B) := by
  obtain ⟨A', hA'⟩ := hA
  obtain ⟨B', hB'⟩ := hB
  let p : Module.End R R := A.projection A' hA'
  let q : Module.End R R := B.projection B' hB'
  have hp : p * p = p := Submodule.isIdempotentElem_projection hA'
  have hq : q * q = q := Submodule.isIdempotentElem_projection hB'
  let a : Module.End R R := p * q * p
  let u : Module.End R R := p * q * (1 - p)
  let v : Module.End R R := (1 - p) * q * p
  have hpI : IsIdempotentElem p := hp
  have hOneMinusP : (1 - p) * (1 - p) = 1 - p := hpI.one_sub.eq
  have hPOneMinus : p * (1 - p) = 0 := hpI.mul_one_sub_self
  have hOneMinusP_P : (1 - p) * p = 0 := hpI.one_sub_mul_self
  have hUzero : u * u = 0 := by
    calc
      u * u = p * q * ((1 - p) * p) * q * (1 - p) := by
        dsimp [u]
        noncomm_ring
      _ = 0 := by rw [hOneMinusP_P]; noncomm_ring
  have hVzero : v * v = 0 := by
    calc
      v * v = (1 - p) * q * (p * (1 - p)) * q * p := by
        dsimp [v]
        noncomm_ring
      _ = 0 := by rw [hPOneMinus]; noncomm_ring
  have hNIEnd : P_33 (Module.End R R) :=
    P_33.well_defined (RingEquiv.moduleEndSelf R) (P_33.symmetric hNI)
  have hUVnil : IsNilpotent (u * v) :=
    hNIEnd.2.2 u v ⟨2, by rw [pow_two, hUzero]⟩
  have hcorner : (1 - p) * q * p = q * p - p * q * p := by
    calc
      (1 - p) * q * p = ((1 - p) * q) * p := by noncomm_ring
      _ = (q - p * q) * p := by rw [sub_mul, one_mul]
      _ = q * p - p * q * p := by rw [sub_mul]
  have hprod : (p * q * p) * (p * q * p) = p * q * p * q * p := by
    calc
      (p * q * p) * (p * q * p) = p * q * (p * p) * q * p := by noncomm_ring
      _ = p * q * p * q * p := by rw [hp]
  have huv : u * v = (1 - a) * a := by
    calc
      u * v = p * q * ((1 - p) * (1 - p)) * q * p := by
        dsimp [u, v]
        noncomm_ring
      _ = p * q * ((1 - p) * q * p) := by rw [hOneMinusP]; noncomm_ring
      _ = p * q * (q * p - p * q * p) := by rw [hcorner]
      _ = p * q * q * p - p * q * p * q * p := by rw [mul_sub]; noncomm_ring
      _ = p * (q * q) * p - p * q * p * q * p := by noncomm_ring
      _ = p * q * p - p * q * p * q * p := by rw [hq]
      _ = a - a * a := by dsimp [a]; rw [hprod]
      _ = (1 - a) * a := by rw [sub_mul, one_mul]
  have hOneSubAComm : Commute (1 - a) a :=
    (Commute.one_left a).sub_left (Commute.refl a)
  have hOneSubAInj : Function.Injective (1 - a : Module.End R R) := by
    intro x y hxy
    have hzero : (1 - a) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hfix : a (x - y) = x - y := by
      change (x - y) - a (x - y) = 0 at hzero
      exact (sub_eq_zero.mp hzero).symm
    have hzA : x - y ∈ A := by
      have hxA : a (x - y) ∈ A := by
        dsimp [a]
        exact A.projection_apply_mem hA' _
      rw [hfix] at hxA
      exact hxA
    let U : Ideal R := Ideal.span {(x - y : R)}
    have hUA : U ≤ A := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzA)
    have hfixU : ∀ z : U, a (z : R) = z := by
      intro z
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp z.property
      rw [← hr, map_smul, hfix]
    let j₀ : U →ₗ[R] R := q ∘ₗ U.subtype
    have hj₀ : Function.Injective j₀ := by
      intro z₁ z₂ hz
      apply Subtype.ext
      have hz0 : q ((z₁ : U) - z₂) = 0 := by
        change q (z₁ : R) = q (z₂ : R) at hz
        rw [map_sub, hz, sub_self]
      have hzA' : ((z₁ : R) - z₂ : R) ∈ A := hUA (z₁ - z₂).property
      have hfix' := hfixU (z₁ - z₂)
      have hax0 : a ((z₁ : U) - z₂) = 0 := by
        change p (q (p ((z₁ : U) - z₂))) = 0
        rw [Submodule.projection_apply_of_mem_left hA' hzA', hz0, map_zero]
      exact sub_eq_zero.mp (hfix'.symm.trans hax0)
    let V : Ideal R := LinearMap.range j₀
    have hVB : V ≤ B := by
      rintro _ ⟨z, rfl⟩
      exact B.projection_apply_mem hB' _
    have hUVdisj : Disjoint U V := hAB.mono hUA hVB
    let j : U →ₗ[R] V := j₀.rangeRestrict
    have hj : Function.Injective j := by
      intro z₁ z₂ hz
      apply hj₀
      simpa [j] using congrArg Subtype.val hz
    have hjsurj : Function.Surjective j := j₀.surjective_rangeRestrict
    have hUbot := hSq U V le_top le_top hUVdisj
      ⟨LinearEquiv.ofBijective j ⟨hj, hjsurj⟩⟩
    have hzU : (x - y : R) ∈ U := Submodule.mem_span_singleton_self _
    have hz0 : x - y = 0 := by simpa [hUbot] using hzU
    exact sub_eq_zero.mp hz0
  obtain ⟨n, hn⟩ := hUVnil
  have hpow : ((1 - a) ^ n) * (a ^ n) = 0 := by
    calc
      ((1 - a) ^ n) * (a ^ n) = ((1 - a) * a) ^ n :=
        (hOneSubAComm.mul_pow n).symm
      _ = (u * v) ^ n := by rw [← huv]
      _ = 0 := hn
  have hOneSubAPowInj : ∀ k : ℕ, Function.Injective ((1 - a : Module.End R R) ^ k) := fun k => by
    simpa only [FunLike.coe_pow_eq_iterate] using hOneSubAInj.iterate k
  have haPow : a ^ n = 0 := by
    apply LinearMap.ext
    intro x
    have hx : ((1 - a) ^ n) ((a ^ n) x) = 0 := by
      have := congrArg (fun z : Module.End R R => z x) hpow
      change (((1 - a) ^ n) * (a ^ n)) x = 0
      simpa [LinearMap.comp_apply] using this
    exact hOneSubAPowInj n (by simpa using hx)
  let pA : R →ₗ[R] A := LinearMap.codRestrict A p (fun x => A.projection_apply_mem hA' x)
  let qB : R →ₗ[R] B := LinearMap.codRestrict B q (fun x => B.projection_apply_mem hB' x)
  let f : B →ₗ[R] A := pA ∘ₗ q ∘ₗ B.subtype
  let g : A →ₗ[R] B := qB ∘ₗ p ∘ₗ A.subtype
  have hqApply (z : R) : q (q z) = q z := by
    have h := congrArg (fun t : Module.End R R => t z) hq
    simpa [LinearMap.comp_apply] using h
  have hfgSub : A.subtype ∘ₗ (f ∘ₗ g) = a ∘ₗ A.subtype := by
    ext x
    change p (q (q (p x))) = p (q (p x))
    rw [Submodule.projection_apply_of_mem_left hA' x.property, hqApply]
  have hpowSub (k : ℕ) :
      A.subtype ∘ₗ ((f ∘ₗ g) ^ k) = (a ^ k) ∘ₗ A.subtype := by
    induction k with
    | zero => change A.subtype = A.subtype; rfl
    | succ k ih =>
        rw [pow_succ]
        calc
          A.subtype ∘ₗ ((f ∘ₗ g) ^ k * (f ∘ₗ g)) =
              (A.subtype ∘ₗ (f ∘ₗ g) ^ k) ∘ₗ (f ∘ₗ g) := rfl
          _ = ((a ^ k) ∘ₗ A.subtype) ∘ₗ (f ∘ₗ g) := by rw [ih]
          _ = (a ^ k) ∘ₗ (A.subtype ∘ₗ f ∘ₗ g) := by
            simp only [LinearMap.comp_assoc]
          _ = (a ^ k) ∘ₗ (a ∘ₗ A.subtype) := by rw [hfgSub]
          _ = (a ^ (k + 1)) ∘ₗ A.subtype := by rw [pow_succ]; rfl
  have hfgPow : (f ∘ₗ g) ^ n = 0 := by
    apply LinearMap.ext
    intro x
    apply A.injective_subtype
    have h := congrArg (fun t : A →ₗ[R] R => t x) (hpowSub n)
    rw [haPow] at h
    simpa [LinearMap.comp_apply] using h
  have hTnil : IsNilpotent
      (LinearMap.prod (f ∘ₗ LinearMap.snd R A B) (g ∘ₗ LinearMap.fst R A B)) :=
    offDiagonalNilpotent f g ⟨n, hfgPow⟩
  let T : Module.End R (A × B) :=
    LinearMap.prod (f ∘ₗ LinearMap.snd R A B) (g ∘ₗ LinearMap.fst R A B)
  let s : A × B →ₗ[R] R := LinearMap.coprod A.subtype B.subtype
  let r : R →ₗ[R] A × B := LinearMap.prod pA qB
  have hpAA (x : A) : pA (x : R) = x := by
    apply Subtype.ext
    exact Submodule.projection_apply_of_mem_left hA' x.property
  have hqBB (y : B) : qB (y : R) = y := by
    apply Subtype.ext
    exact Submodule.projection_apply_of_mem_left hB' y.property
  have hpAB (y : B) : pA (y : R) = f y := by
    change pA (y : R) = pA (q (y : R))
    rw [Submodule.projection_apply_of_mem_left hB' y.property]
  have hqBA (x : A) : qB (x : R) = g x := by
    change qB (x : R) = qB (p (x : R))
    rw [Submodule.projection_apply_of_mem_left hA' x.property]
  have hrs : r ∘ₗ s = LinearMap.id + T := by
    apply LinearMap.ext
    intro z
    rcases z with ⟨x, y⟩
    apply Prod.ext
    · dsimp [r, s, T]
      change pA ((x : R) + y) = x + f y
      rw [map_add, hpAA, hpAB]
    · dsimp [r, s, T]
      change qB ((x : R) + y) = y + g x
      rw [map_add, hqBA, hqBB]
      abel
  have hunit : IsUnit ((1 : Module.End R (A × B)) + T) :=
    hTnil.isUnit_one_add
  obtain ⟨w, hw⟩ := hunit
  let ℓ : R →ₗ[R] A × B := (↑(w⁻¹) : Module.End R (A × B)) ∘ₗ r
  have hℓ : ℓ ∘ₗ s = LinearMap.id := by
    calc
      ℓ ∘ₗ s = (↑(w⁻¹) : Module.End R (A × B)) ∘ₗ (r ∘ₗ s) := by
        simp [ℓ, LinearMap.comp_assoc]
      _ = (↑(w⁻¹) : Module.End R (A × B)) ∘ₗ (1 + T) := by
        have hid : (LinearMap.id : Module.End R (A × B)) = 1 := rfl
        rw [hrs, hid]
      _ = LinearMap.id := by
        change (↑(w⁻¹) : Module.End R (A × B)) * (1 + T) = 1
        rw [← hw]
        exact w.inv_mul
  let e : Module.End R R := s ∘ₗ ℓ
  have he : IsIdempotentElem e := by
    change s ∘ₗ (ℓ ∘ₗ s) ∘ₗ ℓ = s ∘ₗ ℓ
    rw [hℓ]
    simp
  have hrangeE : LinearMap.range e = LinearMap.range s := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range ℓ s
    · have hs : e.comp s = s := by
        change (s ∘ₗ ℓ) ∘ₗ s = s
        rw [LinearMap.comp_assoc, hℓ, LinearMap.comp_id]
      exact (LinearMap.IsIdempotentElem.comp_eq_right_iff he s).mp hs
  have hrangeS : LinearMap.range s = A ⊔ B := by
    rw [show s = LinearMap.coprod A.subtype B.subtype from rfl, LinearMap.range_coprod,
      Submodule.range_subtype, Submodule.range_subtype]
  refine ⟨LinearMap.ker e, ?_⟩
  have hcompl := LinearMap.IsIdempotentElem.isCompl he
  rw [hrangeE, hrangeS] at hcompl
  exact hcompl

/-- **T_101872, left-handed:** NI + left CS + left McCoy implies left quasi-continuity. -/
@[dart_ring_theorem]
theorem T_101872 :
    P_33 R ∧ P_110.left R ∧ P_156.left R → P_109.left R := by
  rintro ⟨hNI, hCS, hMcCoy⟩
  change IsCSRing R ∧ IsC3Ring R
  refine ⟨isCSRing_of_P_110 hCS, ?_⟩
  intro e f he hf hef
  let A : Ideal R := Ideal.span {e}
  let B : Ideal R := Ideal.span {f}
  have hAs : QuasiContIC.IsSummand A :=
    (P7.isCompl_iff_eq_span A).mpr ⟨e, he, rfl⟩
  have hBs : QuasiContIC.IsSummand B :=
    (P7.isCompl_iff_eq_span B).mpr ⟨f, hf, rfl⟩
  have hAB : Disjoint A B := disjoint_iff.mpr hef
  change QuasiContIC.IsSummand (A ⊔ B)
  exact split_disjoint_summands_of_sqFree_ni hNI
    (sqFree_of_cs_mccoy hCS hMcCoy) A B hAs hBs hAB

/-- **T_101872, right-handed mirror.** -/
theorem T_101872_right :
    P_33 R ∧ P_110.right R ∧ P_156.right R → P_109.right R := by
  rintro ⟨hNI, hCS, hMcCoy⟩
  change P_109.left (Rᵐᵒᵖ)
  exact T_101872 (R := Rᵐᵒᵖ)
    ⟨P_33.symmetric hNI, (RingProperty.right_iff_left_op R).mp hCS,
      (RingProperty.right_iff_left_op R).mp hMcCoy⟩

end DartLean
