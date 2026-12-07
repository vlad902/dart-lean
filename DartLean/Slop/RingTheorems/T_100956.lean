module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Socle.SemiArtinianVRing
public import DartLean.RingProperties.P_149.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

universe u

namespace DartLean

/-! # `T_100956` — semiprime ∧ countable ⟹ (left simple-injective ⟹ right simple-injective)

**Strengthening.**  The rule was found as "left V ring ∧ countable ⟹ right simple-injective".
The proof only uses that a left V ring is semiprime (`J(R) = 0`) and left simple-injective
(Villamayor), so it is formalized with those weaker hypotheses; the original statement is
`T_100956_of_P_75`.

**Proof** (no literature source found; this project's own argument).  `R` semiprime, left SI and
countable; `f : T → R` a right-linear map from a right ideal with simple image `S`.
1. Brauer: `S = e R`, `e² = e`, and `R e` is a minimal left ideal.  Left SI makes `R e` injective
   (`baer_of_P_107_left`: a map into `R e` has image `0` or `R e`; extend it to `h`, then
   `r ↦ h(r) e`).
2. With `D = End(S_R)` (a division ring, acting on `S`), every `D`-linear functional `ζ` on `S` is
   `ζ(w)(s) = w v s` for one `v ∈ R` (`exists_eq_mul`): `Σ rᵢ e xᵢ ↦ Σ rᵢ ζ(e xᵢ)(e)` is a
   well-defined left map `R e R → R e` (semiprimeness), extended by Baer's criterion.
3. Countability: if `dim_D S` were infinite, the `2^ℵ₀` functionals that are `1` on a set of basis
   vectors and `0` elsewhere would give distinct `v`'s in the countable ring `R` (Cantor).  So `S`
   has a finite basis `mᵢ` with dual functionals given by `vᵢ`, and `p = Σ vᵢ mᵢ` satisfies
   `w p = w` for `w ∈ e R`.
4. Semiprimeness makes `p` a central idempotent (`isIdempotentElem_and_central`) with `p R`
   inside the (semisimple) right socle; then `f(t) = f(t p)` and the restriction of `f` to
   `T ∩ socle` extends (`extends_of_central`).

Countability is used only as `|R| < 2^ℵ₀`.  It cannot be dropped: the uncountable left V rings
`F(U) + A` with `U` of countable dimension are not right SI.
-/

namespace CountableSimpleInjective

open MulOpposite IdealHomExtension

variable {R : Type u} [Ring R]

/-- In a semiprime ring, `e R x = 0` forces `x R e = 0`. -/
theorem mul_mul_eq_zero (h11 : P_11 R) {e x : R} (hx : ∀ r, e * r * x = 0) (q : R) :
    x * q * e = 0 :=
  h11 _ fun a => by
    calc x * q * e * a * (x * q * e) = x * q * (e * a * x) * q * e := by simp only [mul_assoc]
      _ = 0 := by rw [hx, mul_zero, zero_mul, zero_mul]

/-- **Left simple-injective ⟹ minimal left ideals are injective.**  A map `g : I → R e` into a
minimal left ideal has image `0` or `R e`, so it extends to some `h : R → R`; then `r ↦ h r * e`
extends `g` with values in `R e`. -/
theorem baer_of_P_107_left (h107 : P_107.left R) {e : R} (he : IsIdempotentElem e)
    (hat : IsAtom (Ideal.span ({e} : Set R))) : Module.Baer R (Ideal.span ({e} : Set R)) := by
  intro I g
  by_cases hg : g = 0
  · exact ⟨0, fun x hx => by simp only [LinearMap.zero_apply, hg]⟩
  let f' : I →ₗ[R] R := (Ideal.span ({e} : Set R)).subtype ∘ₗ g
  have hle : LinearMap.range f' ≤ Ideal.span ({e} : Set R) := by
    rintro _ ⟨y, rfl⟩
    exact (g y).property
  have hne : LinearMap.range f' ≠ ⊥ := by
    intro hbot
    apply hg
    ext y
    have : f' y ∈ (⊥ : Ideal R) := hbot ▸ ⟨y, rfl⟩
    simpa only [LinearMap.zero_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_eq_zero,
      LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply, Submodule.mem_bot, f'] using this
  have heq : LinearMap.range f' = Ideal.span ({e} : Set R) :=
    (hat.le_iff.mp hle).resolve_left hne
  have hs : IsSimpleModule R (LinearMap.range f') := by
    rw [isSimpleModule_iff_isAtom, heq]; exact hat
  obtain ⟨h, hh⟩ := h107 I f' hs
  have hmem : ∀ r : R, h r * e ∈ Ideal.span ({e} : Set R) := fun r =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
  refine ⟨LinearMap.codRestrict _ (LinearMap.mulRight R e ∘ₗ h) hmem, fun x hx => ?_⟩
  apply Subtype.ext
  change h x * e = (g ⟨x, hx⟩ : R)
  rw [hh x hx]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (g ⟨x, hx⟩).property
  change (g ⟨x, hx⟩ : R) * e = _
  rw [← ha, mul_assoc, he.eq]

/-- **Key lemma (functionals on `e R` are right multiplications).**  Let `R` be semiprime, `e` an
idempotent with `R e` injective, and `ψ : R → e R e` additive with
`(e b e) ψ(x) = ψ(b e x)` (i.e. `w ↦ ψ` is an `e R e`-linear functional on `e R`).  Then
`ψ x = e x v` for one `v`.

The rule `Σ rᵢ (e xᵢ) ↦ Σ rᵢ ψ(xᵢ)` is a well-defined left `R`-map `R e R → R e`: if
`Σ rᵢ e xᵢ = 0` then `y = Σ rᵢ ψ(xᵢ) ∈ R e` has `e a y = ψ(a Σ rᵢ e xᵢ) = 0` for all `a`, so
`y R y = y e R y = 0` and `y = 0`.  Baer's criterion extends it to `R`, i.e. to right
multiplication by `v`. -/
theorem exists_eq_mul (h11 : P_11 R) {e : R} (he : IsIdempotentElem e)
    (hb : Module.Baer R (Ideal.span ({e} : Set R))) (ψ : R →+ R)
    (hψ1 : ∀ x, ψ x * e = ψ x) (hψ2 : ∀ x, e * ψ x = ψ x)
    (hψ3 : ∀ b x, e * b * e * ψ x = ψ (b * e * x)) : ∃ v : R, ∀ x, ψ x = e * x * v := by
  classical
  let Q : Ideal R := Ideal.span ({e} : Set R)
  have hQ : ∀ x, ψ x ∈ Q := fun x =>
    Ideal.mem_span_singleton'.mpr ⟨ψ x, hψ1 x⟩
  let π : (R →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun x => e * x)
  let γ : (R →₀ R) →ₗ[R] Q := Finsupp.linearCombination R (fun x => (⟨ψ x, hQ x⟩ : Q))
  -- the basic identity `e a γ(c) = ψ(a π(c))`
  have hid : ∀ (a : R) (c : R →₀ R), e * a * (γ c : R) = ψ (a * π c) := by
    intro a c
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero, mul_zero]
    | add c d hc hd => simp only [map_add, Submodule.coe_add, mul_add, hc, hd]
    | single x r =>
      simp only [γ, π, Finsupp.linearCombination_single, SetLike.val_smul, smul_eq_mul]
      calc e * a * (r * ψ x) = e * (a * r) * e * ψ x := by
            conv_lhs => rw [← hψ2 x]
            simp only [mul_assoc]
        _ = ψ (a * r * e * x) := hψ3 _ _
        _ = ψ (a * (r * (e * x))) := by simp only [mul_assoc]
  have hker : LinearMap.ker π ≤ LinearMap.ker γ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply Subtype.ext
    change (γ c : R) = 0
    have hy : ∀ a, e * a * (γ c : R) = 0 := fun a => by rw [hid, hc, mul_zero, map_zero]
    have hye : (γ c : R) * e = γ c := by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (γ c).property
      rw [← ht, mul_assoc, he.eq]
    refine h11 _ fun a => ?_
    calc (γ c : R) * a * (γ c : R) = ((γ c : R) * e) * a * (γ c : R) := by rw [hye]
      _ = (γ c : R) * (e * a * (γ c : R)) := by simp only [mul_assoc]
      _ = 0 := by rw [hy, mul_zero]
  let g₀ : ((R →₀ R) ⧸ LinearMap.ker π) →ₗ[R] Q := (LinearMap.ker π).liftQ γ hker
  let g : LinearMap.range π →ₗ[R] Q := g₀ ∘ₗ π.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g', hg'⟩ := hb (LinearMap.range π) g
  refine ⟨(g' 1 : R), fun x => ?_⟩
  let c : R →₀ R := Finsupp.single x 1
  have hπ : π c = e * x := by simp only [Finsupp.linearCombination_single, smul_eq_mul, one_mul, π, c]
  have h1 := hg' (π c) (LinearMap.mem_range_self π c)
  have h2 : g ⟨π c, (LinearMap.mem_range_self π c)⟩ = γ c := by
    simp only [g, g₀, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
    rw [LinearMap.quotKerEquivRange_symm_apply_image π c, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  have h3 : g' (π c) = (π c) • g' 1 := by rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  have h4 : ((π c) • g' 1 : Q) = π c * (g' 1 : R) := rfl
  rw [h1, h2] at h3
  have h5 : (γ c : R) = ψ x := by simp only [Finsupp.linearCombination_single, one_smul, γ, c]
  rw [← h5, h3, h4, hπ]

/-- **The identity of a socle block is a central idempotent.**  Let `p` act as a right identity on
`e R` (`e r p = e r`), and let `p` be killed on the right by `N = {x | e R x = 0}` and on the left
by `{x | x R e = 0}` (both hold when `p ∈ R e R`).  In a semiprime ring `p` is a central
idempotent: `r p - r`, `p p - p` and `r p - p r p` all lie in `N`, and `N` meets `R e R` in `0`. -/
theorem isIdempotentElem_and_central (h11 : P_11 R) {e p : R}
    (hep : ∀ r, e * r * p = e * r) (hN : ∀ x, (∀ r, e * r * x = 0) → p * x = 0)
    (hN' : ∀ x, (∀ r, x * r * e = 0) → x * p = 0) :
    IsIdempotentElem p ∧ ∀ r, p * r = r * p := by
  have hNR : ∀ x, (∀ r, e * r * x = 0) → ∀ q, x * q * p = 0 := fun x hx q =>
    hN' _ fun r => by rw [mul_assoc x q r]; exact mul_mul_eq_zero h11 hx _
  have hep' : ∀ r s, e * s * (r * p) = e * s * r := fun r s => by
    rw [← mul_assoc, mul_assoc e s r, hep (s * r)]
  constructor
  · have hx : ∀ r, e * r * (p * p - p) = 0 := fun r => by
      rw [mul_sub, hep' p r, hep, sub_self]
    have h0 : p * p - p = 0 := h11 _ fun a => by
      calc (p * p - p) * a * (p * p - p)
          = (p * p - p) * (a * p) * p - (p * p - p) * a * p := by noncomm_ring
        _ = 0 := by rw [hNR _ hx, hNR _ hx, sub_self]
    exact sub_eq_zero.mp h0
  · intro r
    have hy : ∀ s, e * s * (r * p - r) = 0 := fun s => by rw [mul_sub, hep' r s, sub_self]
    have h1 : p * r * p = p * r := by
      have := hN _ hy
      rw [mul_sub, sub_eq_zero, ← mul_assoc] at this
      exact this
    have hz : ∀ s, e * s * (r * p - p * r * p) = 0 := fun s => by
      rw [mul_sub, hep' r s, mul_assoc p r p, ← mul_assoc (e * s) p, hep, hep' r s, sub_self]
    have hz0 : r * p - p * r * p = 0 := h11 _ fun a => by
      calc (r * p - p * r * p) * a * (r * p - p * r * p)
          = (r * p - p * r * p) * (a * r) * p - (r * p - p * r * p) * (a * p * r) * p := by
            noncomm_ring
        _ = 0 := by rw [hNR _ hz, hNR _ hz, sub_self]
    rw [h1, sub_eq_zero] at hz0
    exact hz0.symm

/-- **Central block criterion** (variant of `SimpleInjectiveRules.P_107_left_of_central_socle`).
If `c` is a central idempotent with `A c` inside the left socle, every `f : T → A` with values in
`A c` extends: `f x = f (x c)` and `T ∩ socle` is complemented in the semisimple socle. -/
theorem extends_of_central {A : Type u} [Ring A] {c : A} (hc : IsIdempotentElem c)
    (hcen : ∀ r : A, c * r = r * c) (hsoc : Ideal.span ({c} : Set A) ≤ Ring.socle A)
    {T : Ideal A} (f : T →ₗ[A] A) (hran : LinearMap.range f ≤ Ideal.span ({c} : Set A)) :
    Extends f := by
  let S : Ideal A := Ring.socle A
  let L : Submodule A S := Submodule.comap S.subtype T
  let ι : L →ₗ[A] T := LinearMap.codRestrict T (S.subtype ∘ₗ L.subtype) (fun x => x.property)
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property (R := A) (M := S) L.subtype
    L.injective_subtype (f ∘ₗ ι)
  have hmulS : ∀ r : A, r * c ∈ S := fun r =>
    hsoc (Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self c))
  let μ : A →ₗ[A] S := LinearMap.codRestrict S (LinearMap.mulRight A c) hmulS
  refine ⟨h ∘ₗ μ, fun x hx => ?_⟩
  have hxc : x * c ∈ T := by rw [← hcen]; exact T.mul_mem_left c hx
  have hmemL : μ x ∈ L := hxc
  have h1 : h (μ x) = f ⟨x * c, hxc⟩ := by
    have := congrArg (fun φ => φ ⟨μ x, hmemL⟩) hh
    refine this.trans (congrArg f (Subtype.ext ?_))
    rfl
  have hrange : f ⟨x, hx⟩ ∈ Ideal.span ({c} : Set A) := hran ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hrange
  have h2 : f ⟨x * c, hxc⟩ = c * f ⟨x, hx⟩ := by
    have := f.map_smul c ⟨x, hx⟩
    simp only [smul_eq_mul] at this
    rw [← this]
    congr 1
    exact Subtype.ext (by simp only [SetLike.mk_smul_mk, smul_eq_mul, hcen x])
  rw [LinearMap.comp_apply, h1, h2, ← hy, ← mul_assoc, hcen y, mul_assoc, hc.eq]

/-- **Semiprime ∧ left simple-injective ∧ countable ⟹ right simple-injective.** -/
theorem P_107_right_of_countable (h11 : P_11 R) (h107 : P_107.left R) [Countable R] :
    P_107.right R := by
  classical
  intro T f hs
  have hSat : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hs
  obtain ⟨g, hg, -, hSg⟩ := exists_isIdempotentElem_of_isAtom (P_11.symmetric h11) hSat
  set S : Ideal Rᵐᵒᵖ := LinearMap.range f with hSdef
  let e : R := unop g
  have hge : g = op e := rfl
  have he : IsIdempotentElem e := by
    change unop g * unop g = unop g
    rw [← unop_mul, hg.eq]
  have hee : ∀ y, e * (e * y) = e * y := fun y => by rw [← mul_assoc, he.eq]
  have hat : IsAtom (Ideal.span ({e} : Set R)) :=
    SimpleInjectiveRules.isAtom_of_isAtom_op h11 he (by rw [← hge, ← hSg]; exact hSat)
  have hb := baer_of_P_107_left h107 he hat
  have hmemS : ∀ x : R, op (e * x) ∈ S := fun x => by
    rw [hSg, op_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
  have hSe : ∀ s ∈ S, e * unop s = unop s := fun s hs' => by
    rw [hSg] at hs'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hs'
    change e * unop (a * g) = unop (a * g)
    rw [unop_mul, hee]
  let eS : S := ⟨g, by rw [hSg]; exact Ideal.mem_span_singleton_self g⟩
  have hsmul : ∀ s : S, (s : Rᵐᵒᵖ) • eS = s := fun s => by
    apply Subtype.ext
    apply unop_injective
    change unop ((s : Rᵐᵒᵖ) * g) = _
    rw [unop_mul]
    exact hSe _ s.property
  let D := Module.End Rᵐᵒᵖ S
  -- every `D`-linear functional on `S = e R` is `w ↦ (s ↦ w v s)`
  have hrep : ∀ ζ : S →ₗ[D] D, ∃ v : R, ∀ w s : S,
      unop ((ζ w s : S) : Rᵐᵒᵖ) = unop (w : Rᵐᵒᵖ) * v * unop (s : Rᵐᵒᵖ) := by
    intro ζ
    let wx : R → S := fun x => ⟨op (e * x), hmemS x⟩
    have hwx_add : ∀ x y, wx (x + y) = wx x + wx y := fun x y =>
      Subtype.ext (by simp only [mul_add, op_add, op_mul, AddMemClass.mk_add_mk, wx])
    have hwx0 : wx 0 = 0 := Subtype.ext (by simp only [mul_zero, op_zero, ZeroMemClass.coe_zero, wx])
    let ψ : R →+ R :=
      { toFun := fun x => unop ((ζ (wx x) eS : S) : Rᵐᵒᵖ)
        map_zero' := by simp only [hwx0, map_zero]; rfl
        map_add' := fun x y => by
          rw [hwx_add, map_add, LinearMap.add_apply, Submodule.coe_add, unop_add] }
    have hψ : ∀ x, ψ x = unop ((ζ (wx x) eS : S) : Rᵐᵒᵖ) := fun _ => rfl
    have hψ1 : ∀ x, ψ x * e = ψ x := fun x => by
      rw [hψ]
      conv_rhs => rw [← hsmul eS]
      rw [map_smul]
      change _ = unop (g * ((ζ (wx x) eS : S) : Rᵐᵒᵖ))
      rw [unop_mul]
    have hψ2 : ∀ x, e * ψ x = ψ x := fun x => hSe _ (ζ (wx x) eS).property
    have hψ3 : ∀ b x, e * b * e * ψ x = ψ (b * e * x) := by
      intro b x
      have hmaps : ∀ s ∈ S, LinearMap.mulRight Rᵐᵒᵖ (op (e * b * e)) s ∈ S := fun s _ => by
        have h' : LinearMap.mulRight Rᵐᵒᵖ (op (e * b * e)) s = op (e * (b * e * unop s)) := by
          apply unop_injective
          simp only [mul_assoc, op_mul, LinearMap.mulRight_mul, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.mulRight_apply, unop_mul, unop_op, op_unop]
        rw [h']
        exact hmemS _
      let δ : D := (LinearMap.mulRight Rᵐᵒᵖ (op (e * b * e))).restrict hmaps
      have hδw : δ • wx x = wx (b * e * x) := by
        apply Subtype.ext
        apply unop_injective
        change unop (op (e * x) * op (e * b * e)) = unop (op (e * (b * e * x)))
        simp only [unop_mul, unop_op, mul_assoc, hee]
      have := congrArg (fun φ : D => ((φ eS : S) : Rᵐᵒᵖ)) (ζ.map_smul δ (wx x))
      simp only [hδw, smul_eq_mul] at this
      rw [hψ, hψ, this]
      change _ = unop (((ζ (wx x) eS : S) : Rᵐᵒᵖ) * op (e * b * e))
      rw [unop_mul, unop_op]
    obtain ⟨v, hv⟩ := exists_eq_mul h11 he hb ψ hψ1 hψ2 hψ3
    refine ⟨v, fun w s => ?_⟩
    have hw : w = wx (unop (w : Rᵐᵒᵖ)) := by
      apply Subtype.ext
      apply unop_injective
      exact (hSe _ w.property).symm
    conv_lhs => rw [← hsmul s, map_smul]
    change unop ((s : Rᵐᵒᵖ) * ((ζ w eS : S) : Rᵐᵒᵖ)) = _
    have hψw : unop ((ζ w eS : S) : Rᵐᵒᵖ) = ψ (unop (w : Rᵐᵒᵖ)) := by rw [hψ, ← hw]
    rw [unop_mul, hψw, hv, hSe _ w.property]
  -- countability: `S` is finite-dimensional over `D`
  let ι := Module.Basis.ofVectorSpaceIndex D S
  let b : Module.Basis ι D S := Module.Basis.ofVectorSpace D S
  have hfin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let j : ℕ ↪ ι := Infinite.natEmbedding ι
    let fA : Set ℕ → ι → D := fun A i => if ∃ n ∈ A, j n = i then 1 else 0
    let ζA : Set ℕ → S →ₗ[D] D := fun A =>
      Finsupp.linearCombination D (fA A) ∘ₗ b.repr.toLinearMap
    have hζ : ∀ A i, ζA A (b i) = fA A i := fun A i => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        Module.Basis.repr_self, Finsupp.linearCombination_single, smul_eq_mul, one_mul, ζA]
    choose v hv using fun A => hrep (ζA A)
    have hmemA : ∀ (A : Set ℕ) (n : ℕ), fA A (j n) = if n ∈ A then 1 else 0 := by
      intro A n
      by_cases hn : n ∈ A <;> simp only [j.injective.eq_iff, exists_eq_right, hn, ↓reduceIte, fA]
    have hinj : Function.Injective v := by
      intro A B hAB
      have hext : ζA A = ζA B := by
        refine LinearMap.ext fun w => LinearMap.ext fun s => ?_
        apply Subtype.ext
        apply unop_injective
        rw [hv A, hv B, hAB]
      ext n
      have h := congrArg (fun ζ : S →ₗ[D] D => ζ (b (j n))) hext
      simp only [hζ, hmemA] at h
      by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;>
        simp only [hA, hB, ↓reduceIte, one_ne_zero, zero_ne_one] at h ⊢
    obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat R
    exact Function.cantor_injective _ (hφ.comp hinj)
  have := Fintype.ofFinite ι
  -- the dual basis gives a right identity `p = Σ vᵢ mᵢ` of `e R`
  choose v hv using fun i => hrep (b.coord i)
  let m : ι → R := fun i => unop ((b i : S) : Rᵐᵒᵖ)
  let p : R := ∑ i, v i * m i
  have hwp : ∀ w : S, unop (w : Rᵐᵒᵖ) * p = unop (w : Rᵐᵒᵖ) := by
    intro w
    conv_rhs => rw [← b.sum_repr w]
    rw [Submodule.coe_sum, Finset.unop_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.smul_def, ← Module.Basis.coord_apply, hv i w (b i), mul_assoc]
  have hm : ∀ i, e * m i = m i := fun i => hSe _ (b i).property
  have hep : ∀ r, e * r * p = e * r := fun r => hwp ⟨op (e * r), hmemS r⟩
  have hN : ∀ x, (∀ r, e * r * x = 0) → p * x = 0 := fun x hx => by
    simp only [p, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, ← hm i, hx, mul_zero]
  have hN' : ∀ x, (∀ r, x * r * e = 0) → x * p = 0 := fun x hx => by
    simp only [p, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hm i, ← mul_assoc, ← mul_assoc, hx, zero_mul]
  obtain ⟨hpi, hpc⟩ := isIdempotentElem_and_central h11 hep hN hN'
  -- conclude with the central block criterion in `Rᵐᵒᵖ`
  have hcen : ∀ r : Rᵐᵒᵖ, op p * r = r * op p := fun r => by
    apply unop_injective
    simp only [unop_mul, unop_op, hpc]
  refine extends_of_central (A := Rᵐᵒᵖ) (c := op p) ?_ hcen ?_ f ?_
  · change op p * op p = op p
    rw [← op_mul, hpi.eq]
  · rw [Ideal.span_singleton_le_iff_mem]
    have hS : S ≤ Ring.socle Rᵐᵒᵖ := by
      rw [socle_eq_sSup_atoms]
      exact le_sSup hSat
    have hp : op p = ∑ i, ((b i : S) : Rᵐᵒᵖ) * op (v i) := by
      simp only [p, Finset.op_sum, op_mul, m, op_unop]
    rw [hp]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hS (b i).property)
  · rintro s hs'
    refine Ideal.mem_span_singleton'.mpr ⟨s, ?_⟩
    rw [← hcen]
    apply unop_injective
    rw [unop_mul, unop_op]
    exact hwp ⟨s, hs'⟩

end CountableSimpleInjective

variable {R : Type u} [Ring R]

/-- **T_100956**: a semiprime, countable, left simple-injective ring is right simple-injective. -/
@[dart_ring_theorem]
theorem T_100956 : P_11 R ∧ P_107.left R ∧ P_149 R → P_107.right R := fun ⟨h11, h107, h149⟩ =>
  haveI : Countable R := h149
  CountableSimpleInjective.P_107_right_of_countable h11 h107

/-- The rule as found: a countable left V ring is right simple-injective. -/
theorem T_100956_of_P_75 (h75 : P_75.left R) (h149 : P_149 R) : P_107.right R := by
  refine T_100956 ⟨fun a ha => ?_, SimpleInjectiveRules.P_107_left_of_P_75_left h75, h149⟩
  have := factorSemiprime_of_vRing h75 ⊥ inferInstance a (fun r => by simp only [ha r, zero_mem])
  simpa only [Submodule.mem_bot] using this

end DartLean
