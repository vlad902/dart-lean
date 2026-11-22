module

public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Localization.OreCentralMultiple
public import DartLean.Slop.Annihilators.SemiprimePIRBaer

@[expose] public section

/-! # Noetherian prime FPF rings: invertible ideals and hereditariness

Faith–Page, *FPF Ring Theory*, LMS LN 88 (1984), §4 (Theorems 4.4, 4.6, 4.15), done carefully on
the correct sides.  `Q` is the classical quotient ring (`GoldieQuotient`), `ι : R → Q`.

* `exists_trace_rightIdeal` — **right FPF**: for a right ideal `J` containing a regular element,
  `1 ∈ J*·J` where `J* = {p ∈ Q | p J ⊆ R}` (every right-linear map `J → R` is left
  multiplication by an element of `Q`).
* `isInvertibleIn_of_rightFPF` — **right FPF + left bounded** (+ Noetherian, prime): every nonzero
  two-sided ideal `I` is invertible in `Q`.  Left boundedness makes `I*` a finitely generated
  *right* module (`c I* ⊆ R`), so `O_l(I) = End(I_R)` satisfies `c O_l(I) ⊆ R`, and Faith–Page
  4.4 (`1 ∈ J*J` for `J = c O_l(I)`) gives `O_l(I) = R`; then `I* ⊆ I⁻¹`, and the idempotent
  ideal `I I*` is `R` by right FPF again.
* `isLeftBounded_of_leftFPF` — **left FPF** (+ left Noetherian, prime, nontrivial): every
  essential left ideal contains a nonzero two-sided ideal.
* `hereditary_of_rightFPF_of_leftBounded` — right FPF + left bounded + Noetherian + prime
  ⟹ hereditary on both sides (Lenagan, `DartLean/Slop/ChainConditions/InvertibleIdealLenagan.lean`, then Auslander).
* `hereditary_of_fpf_noetherian_prime` — the **two-sided FPF** version (Faith–Page 3.24/4.10).

The **one-sided** statement (right FPF alone) would need exactly left boundedness on top of
this; it is not proved (see `T_100253`'s docstring and `docs/errata.md`).
-/

namespace DartLean

namespace FPFNoetherianPrime

open MulOpposite OreLocalization

universe u

variable {R : Type u} [Ring R]

/-- The **right Ore condition** for a semiprime right Noetherian ring: `x u = s v`. -/
theorem exists_right_ore [IsNoetherianRing Rᵐᵒᵖ]
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (x : R) {s : R}
    (hs : s ∈ nonZeroDivisors R) : ∃ u ∈ nonZeroDivisors R, ∃ v : R, x * u = s * v := by
  obtain ⟨u, v, h⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing (DartLean.SemiprimePIRBaer.semiprime_op hsemi) (op x)
    ⟨op s, DartLean.OreCentralMultiple.op_mem_nonZeroDivisors hs⟩
  refine ⟨(u : Rᵐᵒᵖ).unop, DartLean.OreCentralMultiple.unop_mem_nonZeroDivisors u.property, v.unop, ?_⟩
  have := congrArg unop h
  simpa using this

section Quot

variable [OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* OreLocalization (nonZeroDivisors R) R)

/-- **Right-linear maps out of a right ideal are left multiplications** by elements of `Q`. -/
theorem exists_mul_eq_of_linearMap [IsNoetherianRing Rᵐᵒᵖ]
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (J : Ideal Rᵐᵒᵖ) {c : R}
    (hcJ : op c ∈ J) (hc : c ∈ nonZeroDivisors R) (g : J →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) :
    ∃ p : Q, ∀ y : J, p * ι (y : Rᵐᵒᵖ).unop = ι (g y).unop := by
  have hu : IsUnit (ι c) := GoldieQuotient.isUnit_ι ⟨c, hc⟩
  refine ⟨ι (g ⟨op c, hcJ⟩).unop * ↑hu.unit⁻¹, fun y => ?_⟩
  obtain ⟨u, hu', v, huv⟩ := exists_right_ore hsemi (y : Rᵐᵒᵖ).unop hc
  have hu2 : IsUnit (ι u) := GoldieQuotient.isUnit_ι ⟨u, hu'⟩
  refine hu2.mul_right_cancel ?_
  -- `y u = c v` in `J`, and `g` is right-linear.
  have hyuv : op u • y = op v • (⟨op c, hcJ⟩ : J) := Subtype.ext (by
    apply unop_injective; simpa using huv)
  have hg := congrArg (fun z : Rᵐᵒᵖ => z.unop) (congrArg g hyuv)
  simp only [map_smul, smul_eq_mul, unop_mul, unop_op] at hg
  rw [mul_assoc, ← map_mul, huv, map_mul, ← mul_assoc, mul_assoc _ _ (ι c),
    IsUnit.val_inv_mul, mul_one, ← map_mul, ← hg, map_mul]

/-- **Right FPF**: for a right ideal `J` containing a regular element, `1 ∈ J*·J` with
`J* = {p ∈ Q | p J ⊆ R}`. -/
theorem exists_trace_rightIdeal [IsNoetherianRing Rᵐᵒᵖ] (hfpf : P_79.{u}.right R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (J : Ideal Rᵐᵒᵖ) {c : R}
    (hcJ : op c ∈ J) (hc : c ∈ nonZeroDivisors R) :
    (1 : Q) ∈ AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y : Rᵐᵒᵖ, y ∈ J → p * ι y.unop ∈ Set.range ι) ∧ ∃ y ∈ J, z = p * ι y.unop} := by
  have hfin : Module.Finite Rᵐᵒᵖ J := inferInstance
  have hfaith : FaithfulSMul Rᵐᵒᵖ J := ⟨fun {a b} h => by
    have := congrArg (fun z : J => (z : Rᵐᵒᵖ).unop) (h ⟨op c, hcJ⟩)
    simp only [Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op] at this
    exact unop_injective ((mem_nonZeroDivisors_iff.mp hc).1 _ (by rw [mul_sub, this, sub_self])
      |> sub_eq_zero.mp)⟩
  obtain ⟨n, f, hf⟩ := hfpf J hfin hfaith
  obtain ⟨v, hv⟩ := hf 1
  have hsum : (1 : Rᵐᵒᵖ) = ∑ k, f (Pi.single k (v k)) := by
    rw [← hv, ← map_sum]; congr 1; exact (Finset.univ_sum_single v).symm
  choose p hp using fun k => exists_mul_eq_of_linearMap hsemi J hcJ hc
    (f ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => J) k)
  have h1 : (1 : Q) = ∑ k, p k * ι (v k : Rᵐᵒᵖ).unop := by
    have := congrArg (fun z : Rᵐᵒᵖ => ι z.unop) hsum
    simp only [unop_one, map_one, Finset.unop_sum, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hp k (v k)]
    rfl
  rw [h1]
  refine AddSubgroup.sum_mem _ fun k _ => AddSubgroup.subset_closure
    ⟨p k, fun y hy => ⟨_, (hp k ⟨y, hy⟩).symm⟩, v k, (v k).property, rfl⟩

/-- The right ideal of `R` (as a left ideal of `Rᵐᵒᵖ`) with underlying set `X`. -/
def rightIdealOf (X : Set R) (h0 : (0 : R) ∈ X) (hadd : ∀ a b, a ∈ X → b ∈ X → a + b ∈ X)
    (hmul : ∀ a t, a ∈ X → a * t ∈ X) : Ideal Rᵐᵒᵖ where
  carrier := {a | a.unop ∈ X}
  zero_mem' := h0
  add_mem' := fun ha hb => hadd _ _ ha hb
  smul_mem' := fun c a ha => by simpa using hmul _ c.unop ha

/-- `exists_trace_rightIdeal` for a right ideal given by its underlying set. -/
theorem one_mem_trace [IsNoetherianRing Rᵐᵒᵖ] (hfpf : P_79.{u}.right R)
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (X : Set R) (h0 : (0 : R) ∈ X)
    (hadd : ∀ a b, a ∈ X → b ∈ X → a + b ∈ X) (hmul : ∀ a t, a ∈ X → a * t ∈ X) {c : R}
    (hcX : c ∈ X) (hc : c ∈ nonZeroDivisors R) :
    (1 : Q) ∈ AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y ∈ X, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ X, z = p * ι y} := by
  refine AddSubgroup.closure_mono ?_ (exists_trace_rightIdeal hfpf hsemi
    (rightIdealOf X h0 hadd hmul) (c := c) hcX hc)
  rintro z ⟨p, hp, y, hy, rfl⟩
  exact ⟨p, fun y' hy' => hp (op y') hy', y.unop, hy, rfl⟩

/-- **Right FPF + left bounded ⟹ every nonzero ideal is invertible in `Q`.** -/
theorem isInvertibleIn_of_rightFPF [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hfpf : P_79.{u}.right R) (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    (I : Ideal R) [hI2 : I.IsTwoSided] (hI0 : I ≠ ⊥) : Lenagan.IsInvertibleIn ι I := by
  have hsemi := Goldie.semiprime_of_prime hprime
  have hι : Function.Injective ι := GoldieQuotient.ι_injective
  have hwf : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have hdim : HasFiniteUniformDimension R R := hasFiniteUniformDimension_of_wellFoundedGT hwf
  have hreg : ∀ K : Ideal R, K.IsTwoSided → K ≠ ⊥ → ∃ d ∈ K, d ∈ nonZeroDivisors R :=
    fun K hK hK0 => Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi
      inferInstance (Goldie.isEssential_of_prime hprime (fun a ha r => hK.mul_mem_of_left r ha) hK0)
  obtain ⟨d, hdI, hd⟩ := hreg I hI2 hI0
  -- Left boundedness: `c R ⊆ R d` for a regular `c`.
  obtain ⟨B, hB2, hB0, hBRd⟩ := hbdd _ (Goldie.isEssential_range_mulRight hdim
    (mem_nonZeroDivisors_iff.mp hd).2)
  obtain ⟨c, hcB, hc⟩ := hreg B hB2 hB0
  have hcR : ∀ r : R, ∃ e : R, e * d = c * r := fun r => hBRd (hB2.mul_mem_of_left r hcB)
  -- `I* = {p | p I ⊆ R}` and `c I* ⊆ R`.
  let dual : Set Q := {p | ∀ x ∈ I, p * ι x ∈ Set.range ι}
  have hcdual : ∀ p ∈ dual, ι c * p ∈ Set.range ι := by
    intro p hp
    obtain ⟨s, hs⟩ := hp d hdI
    obtain ⟨e, he⟩ := hcR s
    refine ⟨e, (GoldieQuotient.isUnit_ι ⟨d, hd⟩).mul_right_cancel ?_⟩
    rw [← map_mul, he, map_mul, mul_assoc, hs]
  -- `O = O_l(I) = End(I_R)`.
  let O : Set Q := {q | ∀ x ∈ I, ∃ x' ∈ I, q * ι x = ι x'}
  have hOdual : ∀ q ∈ O, q ∈ dual := fun q hq x hx => by
    obtain ⟨x', -, h⟩ := hq x hx; exact ⟨x', h.symm⟩
  have hOmul : ∀ q ∈ O, ∀ q' ∈ O, q * q' ∈ O := fun q hq q' hq' x hx => by
    obtain ⟨x', hx', h'⟩ := hq' x hx
    obtain ⟨x'', hx'', h''⟩ := hq x' hx'
    exact ⟨x'', hx'', by rw [mul_assoc, h', h'']⟩
  have hOι : ∀ q ∈ O, ∀ t : R, q * ι t ∈ O := fun q hq t x hx => by
    obtain ⟨x', hx', h⟩ := hq (t * x) (I.mul_mem_left t hx)
    exact ⟨x', hx', by rw [mul_assoc, ← map_mul, h]⟩
  -- Faith–Page 4.4 on the right ideal `c O`: `O ⊆ R`.
  let X : Set R := {r | ∃ q ∈ O, ι r = ι c * q}
  have hOR : ∀ q ∈ O, q ∈ Set.range ι := by
    have h0 : (0 : R) ∈ X := ⟨0, fun x hx => ⟨0, I.zero_mem, by simp⟩, by simp⟩
    have hadd : ∀ a b, a ∈ X → b ∈ X → a + b ∈ X := by
      rintro a b ⟨q, hq, ha⟩ ⟨q', hq', hb⟩
      refine ⟨q + q', fun x hx => ?_, by rw [map_add, ha, hb, mul_add]⟩
      obtain ⟨y, hy, h⟩ := hq x hx
      obtain ⟨y', hy', h'⟩ := hq' x hx
      exact ⟨y + y', I.add_mem hy hy', by rw [add_mul, h, h', map_add]⟩
    have hmul : ∀ a t, a ∈ X → a * t ∈ X := by
      rintro a t ⟨q, hq, ha⟩
      exact ⟨q * ι t, hOι q hq t, by rw [map_mul, ha, mul_assoc]⟩
    have htr := one_mem_trace hfpf hsemi X h0 hadd hmul (c := c)
      ⟨1, fun x hx => ⟨x, hx, by simp⟩, by simp⟩ hc
    intro q hq
    let K : AddSubgroup Q := ((RingHom.range ι).toAddSubgroup).comap (AddMonoidHom.mulRight q)
    have hle : AddSubgroup.closure {z : Q | ∃ p : Q,
        (∀ y ∈ X, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ X, z = p * ι y} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨p, hp, y, ⟨qy, hqy, hy⟩, rfl⟩
      obtain ⟨y', hy'⟩ := hcdual _ (hOdual _ (hOmul qy hqy q hq))
      obtain ⟨r, hr⟩ := hp y' ⟨qy * q, hOmul qy hqy q hq, hy'⟩
      change p * ι y * q ∈ RingHom.range ι
      rw [hy, mul_assoc p, mul_assoc (ι c), ← hy', ← hr]
      exact ⟨r, rfl⟩
    have := hle htr
    change 1 * q ∈ RingHom.range ι at this
    rwa [one_mul] at this
  -- `I* ⊆ I⁻¹`.
  have hdualinv : ∀ p ∈ dual, p ∈ Lenagan.invSet ι I := fun p hp => ⟨hp, fun x hx =>
    hOR _ fun x' hx' => by
      obtain ⟨s, hs⟩ := hp x' hx'
      exact ⟨x * s, I.mul_mem_right s hx, by rw [mul_assoc, ← hs, map_mul]⟩⟩
  have hI1 := one_mem_trace hfpf hsemi I I.zero_mem (fun a b => I.add_mem)
    (fun a t ha => I.mul_mem_right t ha) hdI hd
  refine ⟨?_, AddSubgroup.closure_mono ?_ hI1⟩
  swap
  · rintro _ ⟨p, hp, y, hy, rfl⟩
    exact ⟨p, hdualinv p hp, y, hy, rfl⟩
  -- The idempotent ideal `A = I I*` is all of `R`.
  set T := AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (I : Set R)
    (Lenagan.invSet ι I)) with hT
  have hTleft : ∀ t : R, ∀ z ∈ T, ι t * z ∈ T := fun t z hz => by
    have : T ≤ T.comap (AddMonoidHom.mulLeft (ι t)) := by
      rw [hT, AddSubgroup.closure_le]
      rintro _ ⟨x, hx, q, hq, rfl⟩
      exact AddSubgroup.subset_closure ⟨t * x, I.mul_mem_left t hx, q, hq, by
        change ι (t * x) * q = ι t * (ι x * q); rw [map_mul, mul_assoc]⟩
    exact this hz
  have hTright : ∀ t : R, ∀ z ∈ T, z * ι t ∈ T := fun t z hz => by
    have : T ≤ T.comap (AddMonoidHom.mulRight (ι t)) := by
      rw [hT, AddSubgroup.closure_le]
      rintro _ ⟨x, hx, q, hq, rfl⟩
      exact AddSubgroup.subset_closure ⟨x, hx, q * ι t, Lenagan.mul_right_mem_invSet hq t,
        by change ι x * (q * ι t) = ι x * q * ι t; rw [mul_assoc]⟩
    exact this hz
  let A : Ideal R :=
    { carrier := {r | ι r ∈ T}
      zero_mem' := by change ι 0 ∈ T; rw [map_zero]; exact T.zero_mem
      add_mem' := fun {a b} ha hb => by
        change ι (a + b) ∈ T; rw [map_add]; exact T.add_mem ha hb
      smul_mem' := fun t r hr => by
        change ι (t * r) ∈ T; rw [map_mul]; exact hTleft t _ hr }
  have hA2 : A.IsTwoSided := ⟨fun {a} t hr => by
    change ι (a * t) ∈ T; rw [map_mul]; exact hTright t _ hr⟩
  have hIA : I ≤ A := fun x hx =>
    AddSubgroup.subset_closure ⟨x, hx, 1, Lenagan.one_mem_invSet I, mul_one _⟩
  have hA1 := one_mem_trace hfpf hsemi A A.zero_mem (fun a b => A.add_mem)
    (fun a t ha => hA2.mul_mem_of_left t ha) (hIA hdI) hd
  -- every `p'' ∈ A*` maps `T` into `ι(A)`.
  have hTU : ∀ p'' : Q, (∀ y ∈ A, p'' * ι y ∈ Set.range ι) → ∀ z ∈ T,
      p'' * z ∈ A.toAddSubgroup.map (RingHom.toAddMonoidHom ι) := by
    intro p'' hp'' z hz
    let U : AddSubgroup Q :=
      (A.toAddSubgroup.map (RingHom.toAddMonoidHom ι)).comap (AddMonoidHom.mulLeft p'')
    have hTUle : T ≤ U := by
      rw [hT, AddSubgroup.closure_le]
      rintro _ ⟨x, hx, q, hq, rfl⟩
      let V : AddSubgroup Q :=
        U.comap ((AddMonoidHom.mulRight q).comp (AddMonoidHom.mulLeft (ι x)))
      have hV : AddSubgroup.closure {z : Q | ∃ p : Q,
          (∀ y ∈ I, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ I, z = p * ι y} ≤ V := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨p, hp, y, hy, rfl⟩
        obtain ⟨a, ha⟩ := (hdualinv p hp).2 x hx
        have haA : a ∈ A := by
          change ι a ∈ T; rw [ha]
          exact AddSubgroup.subset_closure ⟨x, hx, p, hdualinv p hp, rfl⟩
        obtain ⟨a', ha'⟩ := hq.2 y hy
        have ha'A : a' ∈ A := by
          change ι a' ∈ T; rw [ha']
          exact AddSubgroup.subset_closure ⟨y, hy, q, hq, rfl⟩
        obtain ⟨s, hs⟩ := hp'' a haA
        refine ⟨s * a', A.mul_mem_left s ha'A, ?_⟩
        change ι (s * a') = p'' * (ι x * (p * ι y) * q)
        rw [map_mul, hs, ha', mul_assoc p'', ← mul_assoc (ι a), ha]
        simp only [mul_assoc]
      have h := AddSubgroup.mem_comap.mp (hV hI1)
      have e : ((AddMonoidHom.mulRight q).comp (AddMonoidHom.mulLeft (ι x))) 1 = ι x * q := by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
          AddMonoidHom.coe_mulRight, mul_one]
      rwa [e] at h
    exact hTUle hz
  have hle : AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y ∈ A, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ A, z = p * ι y} ≤
      A.toAddSubgroup.map (RingHom.toAddMonoidHom ι) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, hp, y, hy, rfl⟩
    exact hTU p hp _ hy
  obtain ⟨a, ha, ha1⟩ := hle hA1
  have : a = 1 := hι (by rw [map_one]; exact ha1)
  rw [this] at ha
  change ι 1 ∈ T at ha
  rwa [map_one] at ha


/-- **Left-linear maps out of a left ideal are right multiplications** by elements of `Q`. -/
theorem exists_mul_eq_of_leftLinearMap [IsNoetherianRing R]
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (I : Ideal R) {c : R}
    (hcI : c ∈ I) (hc : c ∈ nonZeroDivisors R) (f : I →ₗ[R] R) :
    ∃ q : Q, ∀ y : I, ι (y : R) * q = ι (f y) := by
  have hu : IsUnit (ι c) := GoldieQuotient.isUnit_ι ⟨c, hc⟩
  refine ⟨↑hu.unit⁻¹ * ι (f ⟨c, hcI⟩), fun y => ?_⟩
  obtain ⟨u, v, huv⟩ := GoldieQuotient.exists_ore_of_isNoetherianRing hsemi (y : R) ⟨c, hc⟩
  have hu2 : IsUnit (ι (u : R)) := GoldieQuotient.isUnit_ι u
  refine hu2.mul_left_cancel ?_
  have hyuv : (u : R) • y = v • (⟨c, hcI⟩ : I) := Subtype.ext (by simpa using huv)
  have hf := congrArg f hyuv
  simp only [map_smul, smul_eq_mul] at hf
  rw [← mul_assoc, ← map_mul, huv, map_mul, mul_assoc, ← mul_assoc (ι c),
    IsUnit.mul_val_inv, one_mul, ← map_mul, ← hf, map_mul]

/-- **Two-sided generators are invertible** (Faith–Page 3.21.2 / McConnell–Robson 5.2.5): under
right FPF, an ideal which generates `R-Mod` is invertible in `Q`. -/
theorem isInvertibleIn_of_leftGenerator [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hfpf : P_79.{u}.right R) (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (I : Ideal R) [hI2 : I.IsTwoSided] (hI0 : I ≠ ⊥)
    (hgen : ∃ (n : ℕ) (f : (Fin n → I) →ₗ[R] R), Function.Surjective f) :
    Lenagan.IsInvertibleIn ι I := by
  have hsemi := Goldie.semiprime_of_prime hprime
  obtain ⟨d, hdI, hd⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi
    inferInstance (Goldie.isEssential_of_prime hprime (fun a ha r => I.mul_mem_right r ha) hI0)
  -- right trace: `1 = Σ pⱼ ι bⱼ`, `pⱼ I ⊆ R`.
  have hR := one_mem_trace hfpf hsemi I I.zero_mem (fun a b => I.add_mem)
    (fun a t ha => I.mul_mem_right t ha) hdI hd
  -- left trace: `1 = Σ ι aₖ qₖ`, `I qₖ ⊆ R`.
  obtain ⟨n, f, hf⟩ := hgen
  obtain ⟨v, hv⟩ := hf 1
  choose q hq using fun k => exists_mul_eq_of_leftLinearMap hsemi I hdI hd
    (f ∘ₗ LinearMap.single R (fun _ => I) k)
  have hsum : f v = ∑ k, f (Pi.single k (v k)) := by
    rw [← map_sum]; congr 1; exact (Finset.univ_sum_single v).symm
  have hL : (1 : Q) = ∑ k, ι (v k : R) * q k := by
    rw [← map_one ι, ← hv, hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq k (v k)]
    rfl
  -- `pⱼ` and `qₖ` lie in `I⁻¹`.
  have hqinv : ∀ k, q k ∈ Lenagan.invSet ι I := fun k => by
    refine ⟨fun x hx => ?_, fun x hx => ⟨_, (hq k ⟨x, hx⟩).symm⟩⟩
    let K : AddSubgroup Q := (RingHom.range ι).toAddSubgroup.comap
      ((AddMonoidHom.mulRight (ι x)).comp (AddMonoidHom.mulRight (q k)))
    have hle : AddSubgroup.closure {z : Q | ∃ p : Q,
        (∀ y ∈ I, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ I, z = p * ι y} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨p, hp, b, hb, rfl⟩
      obtain ⟨r, hr⟩ : ι b * q k ∈ Set.range ι := ⟨_, (hq k ⟨b, hb⟩).symm⟩
      obtain ⟨s, hs⟩ := hp (r * x) (I.mul_mem_left r hx)
      change p * ι b * q k * ι x ∈ RingHom.range ι
      rw [mul_assoc p, ← hr, mul_assoc p, ← map_mul, ← hs]
      exact ⟨s, rfl⟩
    have h := AddSubgroup.mem_comap.mp (hle hR)
    simpa using h
  have hpinv : ∀ p : Q, (∀ y ∈ I, p * ι y ∈ Set.range ι) → p ∈ Lenagan.invSet ι I := by
    intro p hp
    refine ⟨hp, fun x hx => ?_⟩
    have : ι x * p = ∑ k, ι x * p * ι (v k : R) * q k :=
      calc ι x * p = ι x * p * 1 := (mul_one _).symm
        _ = ι x * p * ∑ k, ι (v k : R) * q k := by rw [← hL]
        _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this]
    refine (RingHom.range ι).sum_mem fun k _ => ?_
    obtain ⟨t, ht⟩ := hp _ (v k).property
    obtain ⟨w, hw⟩ := (hqinv k).2 (x * t) (I.mul_mem_right t hx)
    rw [mul_assoc (ι x), ← ht, ← map_mul, ← hw]
    exact ⟨w, rfl⟩
  refine ⟨?_, AddSubgroup.closure_mono ?_ hR⟩
  · rw [hL]
    exact AddSubgroup.sum_mem _ fun k _ =>
      AddSubgroup.subset_closure ⟨_, (v k).property, q k, hqinv k, rfl⟩
  · rintro _ ⟨p, hp, y, hy, rfl⟩
    exact ⟨p, hpinv p hp, y, hy, rfl⟩


end Quot

/-- **Left FPF ⟹ left bounded** (Faith–Page Prop. 1.3B, cited in the book as 1.13B; left-handed): over a nontrivial prime left
Noetherian left FPF ring, every essential left ideal contains a nonzero two-sided ideal.  If
`R ⧸ L` is faithful it generates, but every map `R ⧸ L → R` vanishes (`L` contains a regular
element); otherwise its annihilator, the core of `L`, is a nonzero ideal inside `L`. -/
theorem isLeftBounded_of_leftFPF [IsNoetherianRing R] [Nontrivial R] (hfpf : P_79.{u}.left R)
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) (L : Ideal R)
    (hL : IsEssential L) : ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L := by
  have hsemi := Goldie.semiprime_of_prime hprime
  obtain ⟨c, hcL, hc⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi inferInstance hL
  by_cases hfaith : FaithfulSMul R (R ⧸ L)
  · exfalso
    obtain ⟨n, f, hf⟩ := hfpf (R ⧸ L) inferInstance hfaith
    have hk : ∀ k, f (Pi.single k (Submodule.Quotient.mk 1 : R ⧸ L) : Fin n → R ⧸ L) = 0 :=
      fun k => by
      have h0 : c • (Pi.single k (Submodule.Quotient.mk 1 : R ⧸ L) : Fin n → R ⧸ L) = 0 := by
        rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero L).mpr hcL, Pi.single_zero]
      have := congrArg f h0
      rw [map_smul, map_zero, smul_eq_mul] at this
      exact (mem_nonZeroDivisors_iff.mp hc).1 _ this
    have hzero : ∀ k (x : R ⧸ L), f (Pi.single k x : Fin n → R ⧸ L) = 0 := fun k x => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective L x
      have : (Pi.single k (Submodule.Quotient.mk w : R ⧸ L) : Fin n → R ⧸ L) =
          w • (Pi.single k (Submodule.Quotient.mk 1 : R ⧸ L) : Fin n → R ⧸ L) := by
        rw [← Pi.single_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, hk, smul_zero]
    obtain ⟨v, hv⟩ := hf 1
    rw [← Finset.univ_sum_single v, map_sum] at hv
    simp only [hzero, Finset.sum_const_zero] at hv
    exact zero_ne_one hv
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b : R, (∀ m : R ⧸ L, a • m = b • m) ∧ a ≠ b := by
      by_contra h
      push Not at h
      exact hfaith ⟨fun {a b} hab => h a b hab⟩
    refine ⟨Lenagan.core L, inferInstance, fun h => hne ?_, Lenagan.core_le L⟩
    have hmem : a - b ∈ Lenagan.core L := fun t => by
      have := hab (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq, smul_eq_mul, smul_eq_mul, ← sub_mul] at this
      exact this
    rw [h, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem

/-- Over a trivial ring every left ideal is projective. -/
theorem projective_of_subsingleton {A : Type*} [Ring A] [Subsingleton A] (I : Ideal A) :
    Module.Projective A I :=
  Module.projective_def.mpr ⟨0, fun _ => Subsingleton.elim _ _⟩


/-- **Lenagan on the right**: transported through `Rᵐᵒᵖ` (overring `Sᵐᵒᵖ`). -/
theorem isRightHereditary_of_isInvertibleIn [IsNoetherianRing Rᵐᵒᵖ] {S : Type*} [Ring S]
    (ι : R →+* S) (hι : Function.Injective ι)
    (hinv : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ → Lenagan.IsInvertibleIn ι I)
    (hbdd : ∀ L : Ideal Rᵐᵒᵖ, IsEssential L → ∃ B : Ideal Rᵐᵒᵖ, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L)
    (J : Ideal Rᵐᵒᵖ) : Module.Projective Rᵐᵒᵖ J := by
  have hop : ∀ x : Rᵐᵒᵖ, RingHom.op ι x = op (ι x.unop) := fun _ => rfl
  refine Lenagan.isLeftHereditary_of_isInvertibleIn (ι := RingHom.op ι) ?_ ?_ hbdd J
  · intro a b h
    rw [hop, hop] at h
    exact unop_injective (hι (op_injective h))
  intro J hJ hJ0
  let I : Ideal R :=
    { carrier := {x | op x ∈ J}
      zero_mem' := J.zero_mem
      add_mem' := fun ha hb => J.add_mem ha hb
      smul_mem' := fun r x hx => by
        change op (r * x) ∈ J; rw [op_mul]; exact hJ.mul_mem_of_left (op r) hx }
  have hI2 : I.IsTwoSided := ⟨fun t hx => by
    change op (_ * t) ∈ J; rw [op_mul]; exact J.mul_mem_left (op t) hx⟩
  have hI0 : I ≠ ⊥ := by
    obtain ⟨a, haJ, ha0⟩ := (Submodule.ne_bot_iff J).mp hJ0
    refine (Submodule.ne_bot_iff I).mpr ⟨a.unop, haJ, fun h => ha0 ?_⟩
    rw [← op_unop a, h, op_zero]
  obtain ⟨h1, h2⟩ := hinv I hI2 hI0
  have hinvset : ∀ q ∈ Lenagan.invSet ι I, op q ∈ Lenagan.invSet (RingHom.op ι) J := by
    intro q hq
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, hr⟩ := hq.2 y.unop hy
      exact ⟨op r, by rw [hop, unop_op, hr, op_mul]; rfl⟩
    · obtain ⟨r, hr⟩ := hq.1 y.unop hy
      exact ⟨op r, by rw [hop, unop_op, hr, op_mul]; rfl⟩
  let e : S →+ Sᵐᵒᵖ := (opAddEquiv : S ≃+ Sᵐᵒᵖ).toAddMonoidHom
  refine ⟨?_, ?_⟩
  · have hle : AddSubgroup.closure (Set.image2 (fun q x => q * ι x) (Lenagan.invSet ι I)
        (I : Set R)) ≤ (AddSubgroup.closure (Set.image2 (fun x q => RingHom.op ι x * q)
        (J : Set Rᵐᵒᵖ) (Lenagan.invSet (RingHom.op ι) J))).comap e := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨q, hq, x, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨op x, hx, op q, hinvset q hq, by
        change op (ι x) * op q = op (q * ι x); rw [op_mul]⟩
    have := hle h2
    simpa [e] using this
  · have hle : AddSubgroup.closure (Set.image2 (fun x q => ι x * q) (I : Set R)
        (Lenagan.invSet ι I)) ≤ (AddSubgroup.closure (Set.image2 (fun q x => q * RingHom.op ι x)
        (Lenagan.invSet (RingHom.op ι) J) (J : Set Rᵐᵒᵖ))).comap e := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, hx, q, hq, rfl⟩
      exact AddSubgroup.subset_closure ⟨op q, hinvset q hq, op x, hx, by
        change op q * op (ι x) = op (ι x * q); rw [op_mul]⟩
    have := hle h1
    simpa [e] using this

/-- **Right FPF + left bounded + Noetherian + prime ⟹ hereditary on both sides.**  Left
hereditary by Lenagan's theorem (ideals are invertible by `isInvertibleIn_of_rightFPF`), right
hereditary by Auslander's symmetry of global dimension. -/
theorem hereditary_of_rightFPF_of_leftBounded (hfpf : P_79.{u}.right R) (hNl : P_64.left R)
    (hNr : P_64.right R) (hprime : P_9 R)
    (hbdd : ∀ L : Ideal R, IsEssential L → ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L) :
    P_70.left R ∧ P_70.right R := by
  have : IsNoetherianRing R := hNl
  have : IsNoetherianRing Rᵐᵒᵖ := hNr
  have hsemi := Goldie.semiprime_of_prime hprime
  let := GoldieQuotient.oreSet hsemi
  have hleft : P_70.left R := Lenagan.isLeftHereditary_of_isInvertibleIn
    GoldieQuotient.ι_injective (fun I hI hI0 => isInvertibleIn_of_rightFPF hfpf hprime hbdd I hI0)
    hbdd
  refine ⟨hleft, ?_⟩
  have h1 := (globalDimension_le_one_iff R).mpr hleft
  rw [globalDimension_eq_globalDimension_op R] at h1
  exact (globalDimension_le_one_iff Rᵐᵒᵖ).mp h1


/-- **Right FPF + "every nonzero ideal generates `R-Mod`" + Noetherian + prime ⟹ hereditary on
both sides.**  The ideals are then invertible (`isInvertibleIn_of_leftGenerator`), `R` is right
bounded (Faith–Page Prop. 1.3B, cited in the book as 1.13B), so Lenagan's theorem makes `R` right hereditary, and Auslander's
symmetry of global dimension makes it left hereditary.  This is exactly the route of Faith–Page
4.6, whose missing step is "`I I' = R`" (`hgen`). -/
theorem hereditary_of_rightFPF_of_leftGenerator (hfpf : P_79.{u}.right R) (hNl : P_64.left R)
    (hNr : P_64.right R) (hprime : P_9 R)
    (hgen : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊥ →
      ∃ (n : ℕ) (f : (Fin n → I) →ₗ[R] R), Function.Surjective f) :
    P_70.left R ∧ P_70.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨fun I => projective_of_subsingleton I, fun I => projective_of_subsingleton I⟩
  have : IsNoetherianRing R := hNl
  have : IsNoetherianRing Rᵐᵒᵖ := hNr
  have hsemi := Goldie.semiprime_of_prime hprime
  let := GoldieQuotient.oreSet hsemi
  have hprimeop : ∀ a b : Rᵐᵒᵖ, (∀ r : Rᵐᵒᵖ, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    rcases hprime b.unop a.unop (fun r => by
      have := congrArg unop (hab (op r)); simpa [mul_assoc] using this) with h | h
    · exact Or.inr (unop_injective h)
    · exact Or.inl (unop_injective h)
  have hright : P_70.right R := isRightHereditary_of_isInvertibleIn GoldieQuotient.ι
    GoldieQuotient.ι_injective
    (fun I hI hI0 => isInvertibleIn_of_leftGenerator hfpf hprime I hI0 (hgen I hI hI0))
    (isLeftBounded_of_leftFPF (R := Rᵐᵒᵖ) hfpf hprimeop)
  refine ⟨?_, hright⟩
  have h1 := (globalDimension_le_one_iff Rᵐᵒᵖ).mpr hright
  rw [← globalDimension_eq_globalDimension_op R] at h1
  exact (globalDimension_le_one_iff R).mp h1

/-- **A Noetherian prime ring that is FPF on both sides is hereditary on both sides**
(Faith–Page, *FPF Ring Theory*, Theorems 3.24 and 4.15 for two-sided FPF). -/
theorem hereditary_of_fpf_noetherian_prime (hl : P_79.{u}.left R) (hr : P_79.{u}.right R)
    (hNl : P_64.left R) (hNr : P_64.right R) (hprime : P_9 R) :
    P_70.left R ∧ P_70.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨fun I => projective_of_subsingleton I, fun I => projective_of_subsingleton I⟩
  have : IsNoetherianRing R := hNl
  exact hereditary_of_rightFPF_of_leftBounded hr hNl hNr hprime
    (isLeftBounded_of_leftFPF hl hprime)


end FPFNoetherianPrime

end DartLean
