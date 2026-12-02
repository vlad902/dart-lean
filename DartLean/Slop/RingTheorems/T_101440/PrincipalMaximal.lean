module

public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.Matrix.MatrixUnitsCorner
public import DartLean.Slop.FPF.FPFRadicalAbsorption

@[expose] public section

/-! # Principal maximal ideals in semilocal FPF rings

A generator ideal that is the kernel of one simple matrix coordinate admits a single
surjection onto the ring. At that coordinate we pack matrix columns using the trace of the
ideal modulo its square. At the other coordinates the inclusion already surjects. As a
consequence, a regular principal maximal ideal in a semilocal FPF ring is normal. -/

universe u

/-! ## The trace map at a maximal semisimple coordinate -/

namespace DartLean.SemilocalFPFNoetherian

open _root_.Matrix

variable {R : Type u} [Ring R]
variable {κ : Type}
variable {d : κ → ℕ} {D : κ → Type u} [∀ i, DivisionRing (D i)]

local notation "A" => fun i : κ => Matrix (Fin (d i)) (Fin (d i)) (D i)

/-- The coordinate ring homomorphism of a product-valued ring homomorphism. -/
def coord (p : R →+* ∀ i, A i) (i : κ) : R →+* A i :=
  (Pi.evalRingHom A i).comp p

theorem coord_surjective (p : R →+* ∀ i, A i) (hp : Function.Surjective p) (i : κ) :
    Function.Surjective (coord p i) := fun x => by
  classical
  obtain ⟨r, hr⟩ := hp (Pi.single i x)
  exact ⟨r, by
    change p r i = x
    rw [hr, Pi.single_eq_same]⟩

/-- A left ideal containing a lift of every supported diagonal matrix unit is the unit ideal. -/
theorem eq_top_of_supported_diagonals [Finite κ] [DecidableEq κ] (p : R →+* ∀ i, A i)
    (hpK : RingHom.ker p = Ring.jacobson R) (I : Ideal R)
    (hdiag : ∀ i (j : Fin (d i)), ∃ a ∈ I, p a = Pi.single i (Matrix.single j j 1)) :
    I = ⊤ := by
  classical
  let := Fintype.ofFinite κ
  choose a ha hp' using hdiag
  let z := ∑ i, ∑ j, a i j
  have hz : z ∈ I := I.sum_mem fun i _ => I.sum_mem fun j _ => ha i j
  have hzp : p z = 1 := by
    funext i
    change p z i = (1 : A i)
    simp only [z, map_sum, Finset.sum_apply, hp']
    rw [Finset.sum_eq_single i]
    · simpa only [Pi.single_eq_same] using (Matrix.sum_single_one (m := Fin (d i)) (α := D i))
    · intro j _ hj
      simp only [Pi.single_eq_of_ne (Ne.symm hj), Finset.sum_const_zero]
    · simp
  have hJ : z - 1 ∈ Ring.jacobson R := by
    rw [← hpK]
    exact (p.map_sub z 1).trans (by rw [hzp, map_one, sub_self])
  have hu : IsUnit z := by
    have hu' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ 1
    simpa only [one_mul, add_sub_cancel] using hu'
  exact I.eq_top_of_isUnit_mem hz hu

/-- A nonzero two-sided ideal in a prime ring is faithful over the ring. -/
theorem faithful_ideal_of_prime (h9 : P_9 R) (I : Ideal R) [I.IsTwoSided] (hI0 : I ≠ ⊥) :
    FaithfulSMul R I := by
  refine ⟨fun {a b} hab => sub_eq_zero.mp ?_⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine (h9 (a - b) x fun r => ?_).resolve_right hx0
  have hh := congrArg Subtype.val (hab ⟨r * x, I.mul_mem_left r hx⟩)
  change a * (r * x) = b * (r * x) at hh
  rw [mul_assoc, sub_mul, hh, sub_self]

/-- At a matrix coordinate, the trace produces a map that is onto that coordinate.
The other coordinates are supplied by the inclusions of the ideal. -/
theorem exists_surjective_linearMap_ker_coord [IsNoetherianRing R] [Finite κ]
    (h9 : P_9 R) (hF : P_79.{u}.left R) (p : R →+* ∀ i, A i)
    (hp : Function.Surjective p) (hpK : RingHom.ker p = Ring.jacobson R)
    (k : κ) [NeZero (d k)] (h0 : RingHom.ker (coord p k) ≠ ⊥) :
    ∃ g : RingHom.ker (coord p k) →ₗ[R] R, Function.Surjective g := by
  classical
  let := Fintype.ofFinite κ
  let M := RingHom.ker (coord p k)
  let π := coord p k
  have hπ := coord_surjective p hp k
  have hfaith : FaithfulSMul R M := faithful_ideal_of_prime h9 M h0
  obtain ⟨f, t, ht⟩ : ∃ (f : M →ₗ[R] R) (t : M), π (f t) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := FPFKasch.one_mem_of_trace (N := M) hF M h
    have : Nontrivial (A k) := inferInstance
    exact one_ne_zero ((π.map_one).symm.trans h1)
  let rMul (s : R) : M →ₗ[R] M :=
    LinearMap.codRestrict M ((LinearMap.mulRight R s).domRestrict M)
      (fun x => M.mul_mem_right s x.property)
  have f_congr (x : M) (r s : R) (hr : π r = π s) :
      π (f (rMul r x)) = π (f (rMul s x)) := by
    apply sub_eq_zero.mp
    have hm : r - s ∈ M := by
      change π (r - s) = 0
      rw [map_sub, hr, sub_self]
    have h' : rMul r x - rMul s x = x.val • (⟨r - s, hm⟩ : M) :=
      Subtype.ext (mul_sub _ _ _).symm
    rw [← map_sub, ← map_sub, h', map_smul, smul_eq_mul, map_mul]
    change π x.val * _ = 0
    rw [show π x.val = 0 from x.property, zero_mul]
  choose w hw using fun i j : Fin (d k) =>
    hp (Pi.single k (Matrix.single i j 1))
  have hwk (i j) : π (w i j) = Matrix.single i j 1 := by
    change p (w i j) k = _
    rw [hw, Pi.single_eq_same]
  obtain ⟨a, ha⟩ : ∃ a : Fin (d k), π (f (rMul (w a a) t)) ≠ 0 := by
    by_contra h
    push Not at h
    apply ht
    have hsum : π (∑ a, w a a) = π 1 := by simp only [map_sum, hwk, sum_single_one, map_one]
    rw [← show rMul 1 t = t from Subtype.ext (mul_one _), ← f_congr t _ _ hsum]
    have hr : rMul (∑ a, w a a) t = ∑ a, rMul (w a a) t := by
      apply Subtype.ext
      change t.val * (∑ a, w a a) = _
      rw [Finset.mul_sum]
      exact (Submodule.coe_sum M (fun a => rMul (w a a) t) Finset.univ).symm
    rw [hr, map_sum, map_sum]
    exact Finset.sum_eq_zero fun a' _ => h a'
  let v := π (f (rMul (w a a) t))
  obtain ⟨b, c, hbc⟩ : ∃ b c, v b c ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Matrix.ext h)
  obtain ⟨q, hq⟩ := hp (1 - Pi.single k (1 : A k))
  let g : M →ₗ[R] R :=
    (LinearMap.mulRight R q) ∘ₗ M.subtype +
      ∑ i, (LinearMap.mulRight R (w c i)) ∘ₗ f ∘ₗ rMul (w i a)
  have hg (x : M) : g x = x.val * q + ∑ i, f (rMul (w i a) x) * w c i := by
    simp only [g, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hgk (j : Fin (d k)) : π (g (rMul (w a j) t)) = v * Matrix.single c j 1 := by
    rw [hg, map_add, map_mul, map_sum, show π q = 0 by
      change p q k = 0; rw [hq]; simp only [Pi.sub_apply, Pi.one_apply, Pi.single_eq_same, sub_self],
      mul_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · rw [map_mul, hwk]
      congr 1
      have hh : π (w a j * w j a) = π (w a a) := by
        rw [map_mul, hwk, hwk, hwk, Matrix.single_mul_single_same, one_mul]
      have h := f_congr t _ _ hh
      have hh' : rMul (w j a) (rMul (w a j) t) = rMul (w a j * w j a) t :=
        Subtype.ext (mul_assoc _ _ _)
      rwa [hh']
    · intro i _ hi
      have hh : π (w a j * w i a) = π 0 := by
        rw [map_mul, hwk, hwk, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hi), map_zero]
      have hh' : rMul (w i a) (rMul (w a j) t) = rMul (w a j * w i a) t :=
        Subtype.ext (mul_assoc _ _ _)
      have hh0 : rMul 0 t = 0 := Subtype.ext (mul_zero _)
      rw [map_mul, hh', f_congr t _ _ hh, hh0, map_zero, map_zero, zero_mul]
    · simp
  have hlo (i : κ) (hi : i ≠ k) (x : M) : p (g x) i = p x.val i := by
    rw [hg, map_add, map_mul, map_sum]
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
    rw [hq, Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero, Pi.one_apply, mul_one]
    suffices h : (∑ j, p (f (rMul (w j a) x) * w c j) i) = 0 by rw [h, add_zero]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_mul, Pi.mul_apply, hw, Pi.single_eq_of_ne hi, mul_zero]
  have htop : LinearMap.range g = ⊤ := by
    apply eq_top_of_supported_diagonals p hpK
    intro i j
    by_cases hi : i = k
    · subst i
      obtain ⟨r, hr⟩ := hp (Pi.single k (Matrix.single j b (v b c)⁻¹))
      let x := r • rMul (w a j) t
      refine ⟨g x, ⟨x, rfl⟩, ?_⟩
      have h : p (g x) = p r * p (g (rMul (w a j) t)) := by
        change p (g (r • _)) = _
        rw [map_smul, smul_eq_mul, map_mul]
      rw [h, hr]
      funext i
      by_cases hi : i = k
      · subst i
        simp only [Pi.mul_apply, Pi.single_eq_same]
        change Matrix.single j b (v b c)⁻¹ * π (g (rMul (w a j) t)) = _
        rw [hgk, ← mul_assoc, Matrix.single_mul_mul_single, mul_one, inv_mul_cancel₀ hbc]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne hi, zero_mul]
    · obtain ⟨r, hr⟩ := hp (Pi.single i (Matrix.single j j 1))
      have hrM : r ∈ M := by
        change p r k = 0
        rw [hr, Pi.single_eq_of_ne (Ne.symm hi)]
      obtain ⟨s, hs⟩ := hp (Pi.single i (1 : A i))
      let x : M := s • ⟨r, hrM⟩
      refine ⟨g x, ⟨x, rfl⟩, ?_⟩
      have h : p (g x) = p s * p (g (⟨r, hrM⟩ : M)) := by
        change p (g (s • _)) = _
        rw [map_smul, smul_eq_mul, map_mul]
      rw [h, hs]
      funext l
      by_cases hl : l = i
      · subst l
        simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
        rw [hlo i hi, hr, Pi.single_eq_same]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne hl, zero_mul]
  exact ⟨g, LinearMap.range_eq_top.mp htop⟩

end DartLean.SemilocalFPFNoetherian

/-! ## A regular principal maximal ideal in a semilocal FPF ring is normal -/

namespace DartLean.SemilocalFPFNoetherian

open MulOpposite

variable {R : Type u} [Ring R]
variable {κ : Type} [Finite κ]
variable {d : κ → ℕ} {D : κ → Type u} [∀ i, DivisionRing (D i)]
variable [∀ i, NeZero (d i)]

local notation "A" => fun i : κ => Matrix (Fin (d i)) (Fin (d i)) (D i)

/-- A regular left generator of the kernel of one simple matrix coordinate also generates it
on the right. Faithful finite presentations force the associated endomorphism to be surjective. -/
theorem normal_of_principal_ker_coord (hF : P_79.{u}.left R)
    (p : R →+* ∀ i, A i) (hp : Function.Surjective p)
    (hpK : RingHom.ker p = Ring.jacobson R) (k : κ)
    (c : R) (hc : c ∈ nonZeroDivisors R)
    (hgen : RingHom.ker (coord p k) = Ideal.span {c}) :
    ∀ a : R, a ∈ RingHom.ker (coord p k) ↔ ∃ b, c * b = a := by
  classical
  let := Fintype.ofFinite κ
  let M := RingHom.ker (coord p k)
  have hM : M = Ideal.span {c} := hgen
  have hcM : c ∈ M := hM ▸ Ideal.mem_span_singleton_self c
  have hc' : Function.Injective (fun r : R => r * c) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hc).2
    change a * c = b * c at hab
    rw [sub_mul, hab, sub_self]
  have hσ (r : R) : ∃ s, s * c = c * r := by
    have hr := M.mul_mem_right r hcM
    change c * r ∈ M at hr
    rw [hM, Ideal.mem_span_singleton'] at hr
    exact hr
  let σ : R →+* R :=
    { toFun := fun r => (hσ r).choose
      map_zero' := hc' (by
        change (hσ 0).choose * c = 0 * c
        rw [(hσ 0).choose_spec, mul_zero, zero_mul])
      map_one' := hc' (by
        change (hσ 1).choose * c = 1 * c
        rw [(hσ 1).choose_spec, mul_one, one_mul])
      map_add' := fun r s => hc' (by
        change (hσ (r + s)).choose * c = ((hσ r).choose + (hσ s).choose) * c
        rw [(hσ (r + s)).choose_spec, add_mul, (hσ r).choose_spec, (hσ s).choose_spec, mul_add])
      map_mul' := fun r s => hc' (by
        change (hσ (r * s)).choose * c = ((hσ r).choose * (hσ s).choose) * c
        rw [(hσ (r * s)).choose_spec, mul_assoc (hσ r).choose,
          (hσ s).choose_spec, ← mul_assoc (hσ r).choose, (hσ r).choose_spec, mul_assoc]) }
  have hσc (r : R) : σ r * c = c * r := (hσ r).choose_spec
  have hcU (i : κ) (hi : i ≠ k) : IsUnit (coord p i c) := by
    obtain ⟨r, hr⟩ := hp (Pi.single i (1 : A i))
    have hrM : r ∈ M := by
      change p r k = 0
      rw [hr, Pi.single_eq_of_ne (Ne.symm hi)]
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hM ▸ hrM)
    have hsc : coord p i s * coord p i c = 1 := by
      rw [← map_mul, hs]
      change p r i = _
      rw [hr, Pi.single_eq_same]
    let m := LinearMap.mulRight (A i) (coord p i c)
    have hs : Function.Surjective m := fun a => ⟨a * coord p i s, by
      change (a * coord p i s) * coord p i c = a
      rw [mul_assoc, hsc, mul_one]⟩
    have hj := IsNoetherian.injective_of_surjective_endomorphism m hs
    have hcs : coord p i c * coord p i s = 1 := hj (by
      change (coord p i c * coord p i s) * coord p i c = 1 * coord p i c
      rw [mul_assoc, hsc, mul_one, one_mul])
    exact ⟨⟨coord p i c, coord p i s, hcs, hsc⟩, rfl⟩
  have hpres (i : κ) (r : R) (hr : coord p i r = 0) : coord p i (σ r) = 0 := by
    by_cases hi : i = k
    · subst i
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hM ▸ (show r ∈ M from hr))
      have h : σ r = c * s := hc' (by
        change σ r * c = (c * s) * c
        rw [hσc, ← hs, mul_assoc])
      rw [h, map_mul, show coord p k c = 0 from hcM, zero_mul]
    · have h := congrArg (coord p i) (hσc r)
      rw [map_mul, map_mul, hr, mul_zero] at h
      exact (hcU i hi).mul_right_cancel (h.trans (zero_mul _).symm)
  let α (i : κ) : A i →+* A i :=
    (Ideal.Quotient.lift (RingHom.ker (coord p i)) ((coord p i).comp σ)
      (fun r hr => hpres i r hr)).comp
      (RingHom.quotientKerEquivOfSurjective (f := coord p i) (coord_surjective p hp i)).symm.toRingHom
  have hα (i : κ) (r : R) : α i (coord p i r) = coord p i (σ r) := by
    simp only [α, RingHom.comp_apply]
    have h : (RingHom.quotientKerEquivOfSurjective (f := coord p i)
        (coord_surjective p hp i)).symm.toRingHom (coord p i r) =
          Ideal.Quotient.mk (RingHom.ker (coord p i)) r :=
      RingHom.quotientKerEquivOfSurjective_symm_apply (coord_surjective p hp i) r
    rw [h]
    rfl
  have hαinj (i : κ) : Function.Injective (α i) := (α i).injective
  have hσsur : Function.Surjective σ := by
    intro x
    let L : Ideal Rᵐᵒᵖ :=
      { carrier := {a | x * σ a.unop ∈ Set.range σ}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {a b} ha hb => by
          obtain ⟨u, hu⟩ := ha
          obtain ⟨v, hv⟩ := hb
          exact ⟨u + v, by rw [map_add, hu, hv, unop_add, map_add, mul_add]⟩
        smul_mem' := fun r a ha => by
          obtain ⟨u, hu⟩ := ha
          exact ⟨u * r.unop, by rw [map_mul, hu, smul_eq_mul, unop_mul, map_mul, mul_assoc]⟩ }
    let ι := (i : κ) × (Fin (d i) × Fin (d i))
    let e := Fintype.equivFin ι
    choose w hw using fun i : ι =>
      hp (Pi.single i.1 (Matrix.single i.2.1 i.2.2 1))
    let b := fun j : Fin (Fintype.card ι) => (x * σ (w (e.symm j))) * c
    have hnonzero (i : κ) :
        ∃ v : R, ∃ u : Fin (Fintype.card ι) → R,
          (∀ j, c * u j = b j * v) ∧ coord p i v ≠ 0 := by
      by_contra h
      push Not at h
      let N := RingHom.ker (coord p i)
      have htop := FPFRelationTrace.eq_top_of_relationValues hF
        (mem_nonZeroDivisors_iff.mp hc).2 b N (fun v u hu => by
          have hv : coord p i v = 0 := h v u hu
          refine ⟨hv, fun j => ?_⟩
          have hj : σ (u j) = (x * σ (w (e.symm j))) * σ v := hc' (by
            change σ (u j) * c = (_ * σ v) * c
            rw [hσc, hu, mul_assoc _ (σ v), hσc, ← mul_assoc])
          have hj' := congrArg (coord p i) hj
          rw [← hα, map_mul, ← hα, hv, map_zero, mul_zero] at hj'
          exact hαinj i (hj'.trans ((α i).map_zero).symm))
      have h1 : (1 : R) ∈ N := (Ideal.eq_top_iff_one N).mp htop
      exact one_ne_zero ((coord p i).map_one.symm.trans h1)
    have hdiag (i : κ) (j : Fin (d i)) :
        ∃ a : R, op a ∈ L ∧ p a = Pi.single i (Matrix.single j j 1) := by
      obtain ⟨v, u, hu, hv⟩ := hnonzero i
      obtain ⟨a, a', ha⟩ : ∃ a a', coord p i v a a' ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (Matrix.ext h)
      let k₀ : ι := ⟨i, j, a⟩
      let l := e k₀
      have hl : op (w k₀ * v) ∈ L := by
        change x * σ (w k₀ * v) ∈ Set.range σ
        refine ⟨u l, hc' ?_⟩
        change σ (u l) * c = (x * σ (w k₀ * v)) * c
        rw [hσc, hu, map_mul, ← mul_assoc, mul_assoc (x * σ (w k₀)),
          hσc, ← mul_assoc]
        simp only [b, l, Equiv.symm_apply_apply]
      obtain ⟨r, hr⟩ := hp (Pi.single i (Matrix.single a' j (coord p i v a a')⁻¹))
      refine ⟨(w k₀ * v) * r, L.smul_mem (op r) hl, ?_⟩
      rw [map_mul, map_mul, hw, hr]
      funext i'
      by_cases hi' : i' = i
      · subst i'
        simp only [Pi.mul_apply, k₀, Pi.single_eq_same]
        rw [Matrix.single_mul_mul_single, one_mul]
        change Matrix.single j j (coord p i v a a' * (coord p i v a a')⁻¹) = _
        rw [mul_inv_cancel₀ ha]
      · simp only [Pi.mul_apply, k₀, Pi.single_eq_of_ne hi', zero_mul]
    choose a ha hp' using hdiag
    let z := ∑ i, ∑ j, a i j
    have hz : op z ∈ L := by
      simp only [z, Finset.op_sum]
      exact L.sum_mem fun i _ => L.sum_mem fun j _ => ha i j
    have hzp : p z = 1 := by
      funext i
      change p z i = (1 : A i)
      simp only [z, map_sum, Finset.sum_apply, hp']
      rw [Finset.sum_eq_single i]
      · simpa only [Pi.single_eq_same] using (Matrix.sum_single_one (m := Fin (d i)) (α := D i))
      · intro j _ hj
        simp only [Pi.single_eq_of_ne (Ne.symm hj), Finset.sum_const_zero]
      · simp
    have hJ : z - 1 ∈ Ring.jacobson R := by
      rw [← hpK]
      exact (p.map_sub z 1).trans (by rw [hzp, map_one, sub_self])
    have hu : IsUnit z := by
      have hu' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ 1
      simpa only [one_mul, add_sub_cancel] using hu'
    obtain ⟨y, hy⟩ := hz
    refine ⟨y * ↑hu.unit⁻¹, ?_⟩
    change σ y = x * σ z at hy
    rw [map_mul, hy, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
  intro a
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hgen ▸ ha)
    obtain ⟨x, rfl⟩ := hσsur b
    exact ⟨x, (hσc x).symm.trans hb⟩
  · rintro ⟨b, rfl⟩
    exact M.mul_mem_right b hcM

end DartLean.SemilocalFPFNoetherian
