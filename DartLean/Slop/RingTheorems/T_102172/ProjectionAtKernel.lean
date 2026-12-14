module

public meta import Lean.Elab.Tactic.ElabTerm
public import DartLean.Slop.RingTheorems.T_102172.PencilProjection
public import DartLean.Slop.RingTheorems.T_102172.SectionIntegrality
public import DartLean.Slop.RingTheorems.T_102172.SectionLocalization
public import DartLean.Slop.RingTheorems.T_102172.SectionRecovery
public import DartLean.Slop.RingTheorems.T_102172.PencilOrders

@[expose] public section

/-! # The pair projection at the specialization prime -/

section

/-! ## The pair projection for the pencil at its specialization prime -/

/- Assemble a proof application from already elaborated local terms. This avoids
repeated elaborator comparisons of the section algebra's instance expressions.
The kernel still checks the resulting application. -/
open Lean Elab Tactic in
elab "exact_local_application " f:ident args:ident* : tactic => do
  let fn := mkFVar (← getFVarId f.raw)
  let xs := (← getFVarIds (args.map (·.raw))).map mkFVar
  liftMetaTactic1 fun goal => do
    goal.assign (mkAppN fn xs)
    pure none

namespace DartLean.J2JapaneseSemiNoetherian

open J2JapaneseSection J2JapaneseDenominators LaurentPolynomial

variable {A T : Type*} [CommRing A] [IsDomain A] [CommRing T] [IsDomain T]
  [IsLocalRing T] [Algebra A T]

omit [IsDomain A] in
private theorem integral_of_integralClosure_map {U G : Type*} [CommRing U] [CommRing G]
    [Algebra A U] [Algebra A G] (f : U →ₐ[A] G) (x : integralClosure A U) :
    IsIntegral A (f x.val) := by
  have hx : IsIntegral A x.val := x.property
  exact IsIntegral.map (A := A) f hx

omit [IsDomain A] in
private theorem exists_lift_at_kernel {F : Type*} [Field F] (f : A →+* F)
    (r : Ideal A) [r.IsPrime] (hr : r = RingHom.ker f) :
    ∃ ψ : Localization.AtPrime r →+* F, ψ.comp (algebraMap A (Localization.AtPrime r)) = f := by
  let ψ : Localization.AtPrime r →+* F := IsLocalization.lift (M := r.primeCompl)
    (fun z : r.primeCompl => IsUnit.mk0 (f z) (fun h =>
      have hz : z.val ∈ RingHom.ker f := h
      z.property ((congrArg (fun I : Ideal A => z.val ∈ I) hr).mpr hz)))
  refine ⟨ψ, RingHom.ext fun a => ?_⟩
  change ψ (algebraMap A (Localization.AtPrime r) a) = f a
  exact IsLocalization.lift_eq _ a

omit [IsDomain A] in
private theorem isIntegral_of_specializeThrough
    {K R : Type*} [CommRing K] [CommRing R] [Algebra A K] [Algebra A R]
    {n : ℤ} (s : CoverSection A n) (κ : R →+* K)
    (hκ : κ.comp (algebraMap A R) = algebraMap A K)
    (hk : Function.Injective κ) (hn : 0 < n)
    (hu : Function.Injective (mulSection (s.map (algebraMap A R)).ε (s.map (algebraMap A R)).c
      (s.map (algebraMap A R)).g (s.map (algebraMap A R)).h))
    (hv : Function.Injective (mulSection (s.map (algebraMap A K)).ε (s.map (algebraMap A K)).c
      (s.map (algebraMap A K)).g (s.map (algebraMap A K)).h)) :
    let U : Type _ := (s.map (algebraMap A R)).Sections
    let G : Type _ := (s.map (algebraMap A K)).Sections
    letI : Algebra A U := Algebra.compHom U (algebraMap A R)
    letI : Algebra A G := Algebra.compHom G (algebraMap A K)
    ∀ x : s.Sections,
    IsIntegral A (s.specialize (algebraMap A K) x) →
      IsIntegral A (s.specialize (algebraMap A R) x) := by
  intro U G x hx
  let : CommRing U := inferInstanceAs (CommRing (s.map (algebraMap A R)).Sections)
  let : CommRing G := inferInstanceAs (CommRing (s.map (algebraMap A K)).Sections)
  let : Algebra A U := Algebra.compHom U (algebraMap A R)
  let : Algebra A G := Algebra.compHom G (algebraMap A K)
  let ι : U →ₐ[A] G := s.specializeThrough κ hκ
  have hι : Function.Injective ι := s.specializeThrough_injective κ hκ hk hn hu hv
  let y : U := s.specialize (algebraMap A R) x
  have h : ι y = s.specialize (algebraMap A K) x := s.specializeThrough_comp κ hκ x
  have hx' : IsIntegral A (ι y) := h ▸ hx
  change IsIntegral A y
  exact (isIntegral_algHom_iff ι hι).mp hx'

private theorem isIntegral_pencil_at_prime (r : Ideal A) [r.IsPrime] (hA : IsKrullDomainPred A)
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (a b : A) {n : ℕ} (hlen : cuts.length < n) (hb : b ≠ 0) :
    let R := Localization.AtPrime r
    let s := pencilSection ε c c₀ c₁ cuts a b hlen
    let U := (s.map (algebraMap A R)).Sections
    letI : Algebra A U := Algebra.compHom U (algebraMap A R)
    let G := (s.map (algebraMap A (FractionRing A))).Sections
    Module.Finite (FractionRing A) G → IsReduced G →
    ∀ x : s.Sections, IsIntegral A (s.specialize (algebraMap A R) x) := by
  intro R s U G hfinite hred x
  let : Algebra A U := Algebra.compHom U (algebraMap A R)
  let K := FractionRing A
  let g := algebraMap A K
  let v := s.map g
  let : Algebra A v.Sections := Algebra.compHom _ g
  let κ : R →+* K := IsLocalization.lift (M := r.primeCompl) (fun z : r.primeCompl =>
    IsUnit.mk0 (g z) (fun h => z.property (by
      have hz := (IsFractionRing.injective A K) (h.trans (map_zero g).symm)
      rw [hz]
      exact r.zero_mem)))
  have hκ : κ.comp (algebraMap A R) = g := by
    ext a
    change κ (algebraMap A R a) = g a
    exact IsLocalization.lift_eq _ a
  have hκi : Function.Injective κ :=
    (IsLocalization.injective_iff_map_algebraMap_eq r.primeCompl κ).mpr fun a b =>
      ⟨congrArg κ, fun h => congrArg (algebraMap A R) ((IsFractionRing.injective A K)
        ((DFunLike.congr_fun hκ a).symm.trans (h.trans (DFunLike.congr_fun hκ b))))⟩
  have hu := pencilSection_map_injective (algebraMap A R) ε c c₀ c₁ cuts a b hlen
    ((map_ne_zero_iff _ (IsLocalization.injective R r.primeCompl_le_nonZeroDivisors)).mpr hb)
  have hv := pencilSection_map_injective g ε c c₀ c₁ cuts a b hlen
    ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb)
  apply isIntegral_of_specializeThrough s κ hκ hκi (by exact_mod_cast (Nat.zero_lt_of_lt hlen)) hu hv x
  apply s.isIntegral_specialize_generic hA _ hfinite hred x
  intro Q
  have hQ : algebraMap A (heightOneOrder Q) b ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    change algebraMap A K b = 0 at he
    exact hb ((IsFractionRing.injective A K) (he.trans (map_zero _).symm))
  exact pencilSection_map_injective (algebraMap A (heightOneOrder Q)) ε c c₀ c₁
    cuts a b hlen hQ

omit [IsDomain A] in
private theorem SquarefreePencil.pencilCoordinates_at_heightOne {J : Ideal A} {n : ℕ}
    (P : SquarefreePencil (algebraMap A T) J n)
    (hT : IsKrullDomainPred T) (hn : Odd n) (hnT : IsUnit (n : T))
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (hlen : cuts.length < n)
    (hcut : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0)
    (hcase :
      (IsUnit (2 : T) ∧ ε = 0 ∧ c = (Polynomial.X ^ 3 - Polynomial.X : Polynomial A).toLaurent) ∨
      (¬ IsUnit (2 : T) ∧ ε = 1 ∧ c = (Polynomial.X ^ 3 : Polynomial A).toLaurent))
    (Q : KrullSections.HeightOne T) :
    let F := FractionRing T
    let f := algebraMap A F
    let s := pencilSection ε c c₀ c₁ cuts P.a P.b hlen
    let t := s.map f
    letI : Algebra A t.Sections := Algebra.compHom _ f
    ∀ (hj : Function.Injective (mulSection t.ε t.c t.g t.h))
      (x : t.Sections), IsIntegral A x →
      let p := pencilPairCoordinates n (t.coordinates hj x)
      p.1 ∈ heightOneOrder Q ∧ p.2 ∈ heightOneOrder Q := by
  intro F f s t hj x hx
  let V := KrullSections.Loc Q
  let j := algebraMap T V
  let i := j.comp (algebraMap A T)
  have hbV : i P.b ≠ 0 := by
    change j (algebraMap A T P.b) ≠ 0
    exact (map_ne_zero_iff _ (IsLocalization.injective V Q.val.primeCompl_le_nonZeroDivisors)).mpr P.b_ne
  have hV := pencilSection_map_injective i ε c c₀ c₁ cuts P.a P.b hlen hbV
  have hN := P.normal_local_orders hT hn hnT ε c c₀ c₁ cuts hlen hcut hcase Q
  exact s.coordinates_mem_heightOne hn.pos Q hV hj hN x hx

omit [IsDomain A] [IsLocalRing T] in
private theorem exists_projection_from_factor
    {R : Type*} [CommRing R] [Algebra A R] {n : ℕ}
    (hT : IsKrullDomainPred T)
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (a b : A) (hlen : cuts.length < n)
    (hcut : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0) :
    let F := FractionRing T
    let f := algebraMap A F
    let s := pencilSection ε c c₀ c₁ cuts a b hlen
    let U := (s.map (algebraMap A R)).Sections
    let t := s.map f
    letI : Algebra A U := Algebra.compHom U (algebraMap A R)
    letI : Algebra A t.Sections := Algebra.compHom _ f
    ∀ (ψ : R →+* F), ψ.comp (algebraMap A R) = f →
      (∀ x : s.Sections, IsIntegral A (s.specialize (algebraMap A R) x)) →
      Function.Injective (mulSection s.ε s.c s.g s.h) →
      ∀ (hj : Function.Injective (mulSection t.ε t.c t.g t.h)),
      (∀ (Q : KrullSections.HeightOne T) (x : t.Sections), IsIntegral A x →
        let p := pencilPairCoordinates n (t.coordinates hj x)
        p.1 ∈ heightOneOrder Q ∧ p.2 ∈ heightOneOrder Q) →
    ∃ project : integralClosure A U →ₗ[A] pairKernel (algebraMap A T a) (algebraMap A T b),
      ∀ x z : A, a * x + b * z ∈ Ideal.ofList cuts →
        ∃ m, (project m).val = (algebraMap A T x, algebraMap A T z) := by
  intro F f s U t ψ hψ hint hi hj loc
  let B : Type _ := U
  let ringB : CommRing B := SubringClass.toCommRing U
  let algB : Algebra A B := Algebra.compHom B (algebraMap A R)
  let E : Type _ := t.Sections
  let ringE : CommRing E := SubringClass.toCommRing t.Sections
  let algE : Algebra A E := Algebra.compHom E f
  let embed : s.Sections →ₐ[A] B := {
    s.specialize (algebraMap A R) with
      commutes' := s.specialize_algebraMap (algebraMap A R) }
  let spec : B →ₐ[A] E := s.specializeThrough ψ hψ
  have hcomp (x : s.Sections) : spec (embed x) = s.specialize f x :=
    s.specializeThrough_comp ψ hψ x
  have hl (x : integralClosure A B) (Q : KrullSections.HeightOne T) :
      let p := pencilPairCoordinates n (t.coordinates hj (spec x.val))
      p.1 ∈ heightOneOrder Q ∧ p.2 ∈ heightOneOrder Q := by
    have hx := @integral_of_integralClosure_map A _ B E ringB ringE algB algE spec x
    exact loc Q (spec x.val) hx
  let proj := @exists_pencilProjection A T B _ _ _ _ ringB algB hT
    ε c c₀ c₁ cuts a b n hlen hcut hi hj embed spec
  exact_local_application proj hcomp hint hl

private theorem SquarefreePencil.exists_projection_of_factor
    {R : Type*} [CommRing R] [Algebra A R] {J : Ideal A} {n : ℕ}
    (P : SquarefreePencil (algebraMap A T) J n)
    (hT : IsKrullDomainPred T) (hn : Odd n) (hnT : IsUnit (n : T))
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (hlen : cuts.length < n)
    (hcut : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0)
    (hcase :
      (IsUnit (2 : T) ∧ ε = 0 ∧ c = (Polynomial.X ^ 3 - Polynomial.X : Polynomial A).toLaurent) ∨
      (¬ IsUnit (2 : T) ∧ ε = 1 ∧ c = (Polynomial.X ^ 3 : Polynomial A).toLaurent)) :
    let F := FractionRing T
    let f := algebraMap A F
    let s := pencilSection ε c c₀ c₁ cuts P.a P.b hlen
    let U := (s.map (algebraMap A R)).Sections
    letI : Algebra A U := Algebra.compHom U (algebraMap A R)
    ∀ ψ : R →+* F, ψ.comp (algebraMap A R) = f →
      (∀ x : s.Sections, IsIntegral A (s.specialize (algebraMap A R) x)) →
    ∃ project : integralClosure A U →ₗ[A] pairKernel (algebraMap A T P.a) (algebraMap A T P.b),
      ∀ x z : A, P.a * x + P.b * z ∈ Ideal.ofList cuts →
        ∃ m, (project m).val = (algebraMap A T x, algebraMap A T z) := by
  intro F f s U ψ hψ hint
  let t := s.map f
  let : Algebra A t.Sections := Algebra.compHom _ f
  have hb : P.b ≠ 0 := fun h => P.b_ne (by rw [h, map_zero])
  have hi := pencilSection_injective ε c c₀ c₁ cuts P.a P.b hlen hb
  have hbF : f P.b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T F)).mpr P.b_ne
  have hj := pencilSection_map_injective f ε c c₀ c₁ cuts P.a P.b hlen hbF
  have loc (Q : KrullSections.HeightOne T) (x : t.Sections) (hx : IsIntegral A x) :
      let p := pencilPairCoordinates n (t.coordinates hj x)
      p.1 ∈ heightOneOrder Q ∧ p.2 ∈ heightOneOrder Q :=
    P.pencilCoordinates_at_heightOne hT hn hnT ε c c₀ c₁ cuts hlen hcut hcase Q hj x hx
  let proj := exists_projection_from_factor (T := T) (R := R)
    hT ε c c₀ c₁ cuts P.a P.b hlen hcut ψ hψ hint hi hj
  exact_local_application proj loc

/-- The order at the specialization prime carries the descended pair projection
with all relation lifts. -/
theorem SquarefreePencil.exists_projection_at_kernel {J : Ideal A} {n : ℕ}
    (P : SquarefreePencil (algebraMap A T) J n)
    (hA : IsKrullDomainPred A) (hT : IsKrullDomainPred T) (hn : Odd n) (hnT : IsUnit (n : T))
    (ε : A) (c : LaurentPolynomial A) (c₀ : c ∈ supported A (Set.Ici 0))
    (c₁ : c ∈ supported A (Set.Iic 3))
    (cuts : List A) (hlen : cuts.length < n)
    (hcut : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0)
    (hcase :
      (IsUnit (2 : T) ∧ ε = 0 ∧ c = (Polynomial.X ^ 3 - Polynomial.X : Polynomial A).toLaurent) ∨
      (¬ IsUnit (2 : T) ∧ ε = 1 ∧ c = (Polynomial.X ^ 3 : Polynomial A).toLaurent)) :
    let F := FractionRing T
    let f := algebraMap A F
    let r := RingHom.ker f
    letI : r.IsPrime := RingHom.ker_isPrime f
    let R := Localization.AtPrime r
    let s := pencilSection ε c c₀ c₁ cuts P.a P.b hlen
    let U := (s.map (algebraMap A R)).Sections
    letI : Algebra A U := Algebra.compHom U (algebraMap A R)
    let G := (s.map (algebraMap A (FractionRing A))).Sections
    Module.Finite (FractionRing A) G → IsReduced G →
    ∃ project : integralClosure A U →ₗ[A] pairKernel (algebraMap A T P.a) (algebraMap A T P.b),
      ∀ x z : A, P.a * x + P.b * z ∈ Ideal.ofList cuts →
        ∃ m, (project m).val = (algebraMap A T x, algebraMap A T z) := by
  intro F f r R s U G hfinite hred
  let : r.IsPrime := RingHom.ker_isPrime f
  obtain ⟨ψ, hψ⟩ := exists_lift_at_kernel f r rfl
  have hb : P.b ≠ 0 := fun h => P.b_ne (by rw [h, map_zero])
  let hint := isIntegral_pencil_at_prime r hA ε c c₀ c₁ cuts P.a P.b hlen hb hfinite hred
  let proj := SquarefreePencil.exists_projection_of_factor (A := A) (T := T) (R := R) P
    hT hn hnT ε c c₀ c₁ cuts hlen hcut hcase
  exact_local_application proj ψ hψ hint

end DartLean.J2JapaneseSemiNoetherian

end
