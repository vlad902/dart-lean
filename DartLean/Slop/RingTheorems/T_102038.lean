module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.Injectivity.ReversibleDuoSelfInjective
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_102038` — reversible ∧ left self-injective ⟹ right self-injective

**Statement.** *"ring is reversible AND ring is self-injective on the left ===> ring is
self-injective on the right"* (`T_102038/LOG.yaml`, `symmetric: false`).

**Proof.** No published source is known; the proof is this project's own. Let `R` be
reversible and left self-injective, write `l(a)`, `r(a)` for annihilators, and fix `a ∈ R`.

1. Left P-injectivity and semicommutativity give `R a ⊆ a R` (`SemicommPInjDuo.exists_mul_eq`).
   Reversibility gives `I := l(a) = r(a)`, a two-sided ideal. Put `A := R ⧸ I`, so that
   `A ≅ R a` (via `u ↦ u a`) and `A ≅ a R` additively (via `u ↦ a u`).
2. *`A` is left self-injective* (`baer_quot`). For a left ideal `J` of `A` and an `A`-linear
   `g : J → A`, let `L ⊇ I` be its preimage in `R`. The map `a x ↦ a · g(x)` on the left ideal
   `a L` is well defined (`r(a) = I`) and left `R`-linear (because `r a = a u` for some `u`).
   Baer's criterion over `R` makes it right multiplication by some `c`, so `a x c = a g(x)`,
   i.e. `g(x) = x c` in `A`.
3. *Splitting.* `E := a R` is a left ideal killed by `I`, hence an `A`-module, and
   `f : A → E`, `u ↦ u a`, is an `A`-linear embedding (its image is `R a`). Injectivity of `A`
   gives `π : E → A` with `π ∘ f = id`. The left `R`-linear map `Q : E → R`, `y ↦ π(y) a`, has
   image in `R a` and `Q(a) = a`. Baer over `R` gives `Q(y) = y c`; then `a c = a`, so
   `a (c - 1) = 0` and by semicommutativity `a t (c - 1) = 0`, whence
   `a t = Q(a t) ∈ R a` (`exists_mul_eq_left`).
4. So `a R ⊆ R a` for all `a`: every left ideal is two-sided (`P_84.left`). The reversible duo
   transfer `ReversibleDuoInjective.right_iff_left` (reversible ∧ left duo ∧ left
   self-injective ⟹ right self-injective) finishes.

Step 3 is the "restriction along an embedding" argument: the injective ring endomorphism `θ`
of `A` defined by `s a = a θ(s)` is onto, which is exactly `a R = R a`.
-/

namespace ReversibleLeftSelfInjective

variable {R : Type u} [Ring R]

/-- The left annihilator `l(a) = {x | x a = 0}` as a left ideal. -/
def lann (a : R) : Ideal R := LinearMap.ker (LinearMap.mulRight R a)

theorem mem_lann {a x : R} : x ∈ lann a ↔ x * a = 0 := LinearMap.mem_ker

/-- In a semicommutative ring the left annihilator of an element is two-sided. -/
theorem lann_isTwoSided (h32 : P_32 R) (a : R) : (lann a).IsTwoSided :=
  ⟨fun b hx => mem_lann.mpr (h32 _ _ (mem_lann.mp hx) b)⟩

variable (hrev : P_35 R) (hinj : Module.Injective R R) (a : R)
include hrev

theorem mem_lann_iff_mul {x : R} : x ∈ lann a ↔ a * x = 0 :=
  mem_lann.trans ⟨hrev _ _, hrev _ _⟩

variable [(lann a).IsTwoSided]

/-- Left multiplication by `a` only depends on the class modulo `l(a) = r(a)`. -/
theorem mul_eq_of_mk_eq {w w' : R}
    (h : Ideal.Quotient.mk (lann a) w = Ideal.Quotient.mk (lann a) w') : a * w = a * w' := by
  rw [Ideal.Quotient.eq, mem_lann_iff_mul hrev] at h
  rwa [mul_sub, sub_eq_zero] at h

theorem mk_eq_of_mul_eq {w w' : R} (h : a * w = a * w') :
    Ideal.Quotient.mk (lann a) w = Ideal.Quotient.mk (lann a) w' := by
  rw [Ideal.Quotient.eq, mem_lann_iff_mul hrev, mul_sub, h, sub_self]

include hinj

/-- `R ⧸ l(a)` is left self-injective (Baer form). -/
theorem baer_quot : Module.Baer (R ⧸ lann a) (R ⧸ lann a) := by
  classical
  have hdual (r : R) : ∃ u, r * a = a * u :=
    SemicommPInjDuo.exists_mul_eq (T_179 hrev) (pInjective_of_injective hinj) a r
  intro J g
  set mk := Ideal.Quotient.mk (lann a)
  let L : Ideal R := J.comap mk
  let lift (q : R ⧸ lann a) : R := (Ideal.Quotient.mk_surjective q).choose
  have hlift (q : R ⧸ lann a) : mk (lift q) = q := (Ideal.Quotient.mk_surjective q).choose_spec
  -- `ma q = a * (any lift of q)`
  let ma (q : R ⧸ lann a) : R := a * lift q
  have ma_mk (w : R) : ma (mk w) = a * w := mul_eq_of_mk_eq hrev a (hlift _)
  let aL : Ideal R :=
    { carrier := {y | ∃ x ∈ L, a * x = y}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        exact ⟨x + x', L.add_mem hx hx', mul_add _ _ _⟩
      zero_mem' := ⟨0, L.zero_mem, mul_zero _⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        obtain ⟨u, hu⟩ := hdual r
        exact ⟨u * x, L.mul_mem_left u hx, by rw [smul_eq_mul, ← mul_assoc r, hu, mul_assoc]⟩ }
  have hmemL {x : R} (hx : x ∈ L) : mk x ∈ J := hx
  let G0 (y : aL) : R := ma (g ⟨mk y.property.choose, hmemL y.property.choose_spec.1⟩)
  have hG0 (x : R) (hx : x ∈ L) (hy : a * x ∈ aL) :
      G0 ⟨a * x, hy⟩ = ma (g ⟨mk x, hmemL hx⟩) := by
    have hy' := (show ∃ z ∈ L, a * z = a * x from hy).choose_spec
    have : mk hy.choose = mk x := mk_eq_of_mul_eq hrev a hy'.2
    simp only [G0]
    congr 3
  have hma_add (p q : R ⧸ lann a) : ma (p + q) = ma p + ma q := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_add, ma_mk, ma_mk, ma_mk, mul_add]
  let G : aL →ₗ[R] R :=
    { toFun := G0
      map_add' := by
        rintro ⟨_, x, hx, rfl⟩ ⟨_, x', hx', rfl⟩
        have e : (⟨a * x, ⟨x, hx, rfl⟩⟩ + ⟨a * x', ⟨x', hx', rfl⟩⟩ : aL) =
            ⟨a * (x + x'), ⟨x + x', L.add_mem hx hx', rfl⟩⟩ := Subtype.ext (mul_add _ _ _).symm
        rw [e, hG0 _ (L.add_mem hx hx'), hG0 _ hx, hG0 _ hx', ← hma_add, ← map_add]
        congr 2
      map_smul' := by
        rintro r ⟨_, x, hx, rfl⟩
        obtain ⟨u, hu⟩ := hdual r
        have hux : u * x ∈ L := L.mul_mem_left u hx
        have e : (r • ⟨a * x, ⟨x, hx, rfl⟩⟩ : aL) = ⟨a * (u * x), ⟨u * x, hux, rfl⟩⟩ :=
          Subtype.ext (by
            change r * (a * x) = a * (u * x)
            rw [← mul_assoc, hu, mul_assoc])
        rw [e, hG0 _ hux, hG0 _ hx, RingHom.id_apply, smul_eq_mul]
        have e2 : (⟨mk (u * x), hmemL hux⟩ : J) = mk u • ⟨mk x, hmemL hx⟩ :=
          Subtype.ext (map_mul mk u x)
        rw [e2, map_smul]
        obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (g ⟨mk x, hmemL hx⟩)
        rw [← hw, smul_eq_mul, ← map_mul, ma_mk, ma_mk, ← mul_assoc, ← hu, mul_assoc] }
  obtain ⟨G', hG'⟩ := Module.Baer.of_injective hinj aL G
  set c := G' 1
  refine ⟨LinearMap.toSpanSingleton _ _ (mk c), fun q hq => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx : x ∈ L := hq
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (g ⟨mk x, hq⟩)
  have h1 : a * x * c = a * w := by
    have := hG' (a * x) ⟨x, hx, rfl⟩
    rw [show G' (a * x) = a * x * c by
      simpa [c] using G'.map_smul (a * x) 1] at this
    rw [this]
    change G0 _ = _
    rw [hG0 _ hx, ← hw, ma_mk]
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← map_mul, ← hw]
  exact mk_eq_of_mul_eq hrev a (by rw [← mul_assoc, h1])

/-- In a reversible left self-injective ring, `a R ⊆ R a`. -/
theorem exists_mul_eq_left (t : R) : ∃ s : R, a * t = s * a := by
  classical
  have h32 : P_32 R := T_179 hrev
  have hdual (r : R) : ∃ u, r * a = a * u :=
    SemicommPInjDuo.exists_mul_eq h32 (pInjective_of_injective hinj) a r
  set mk := Ideal.Quotient.mk (lann a)
  -- `E = a R` as a left ideal
  let E : Ideal R :=
    { carrier := {y | ∃ t, a * t = y}
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
        exact ⟨x + x', mul_add _ _ _⟩
      zero_mem' := ⟨0, mul_zero _⟩
      smul_mem' := by
        rintro r _ ⟨x, rfl⟩
        obtain ⟨u, hu⟩ := hdual r
        exact ⟨u * x, by rw [smul_eq_mul, ← mul_assoc r, hu, mul_assoc]⟩ }
  have haE : a ∈ E := ⟨1, mul_one a⟩
  have hE : Module.IsTorsionBySet R E (lann a : Set R) := by
    rintro ⟨_, x, rfl⟩ ⟨i, hi⟩
    exact Subtype.ext (by
      change i * (a * x) = 0
      rw [← mul_assoc, mem_lann.mp hi, zero_mul])
  let _ : Module (R ⧸ lann a) E := hE.module
  -- `f : A → E`, `u ↦ u a`
  let ℓ : (R ⧸ lann a) →ₗ[R] E :=
    Submodule.liftQ (lann a) (LinearMap.toSpanSingleton R E ⟨a, haE⟩) fun x hx =>
      Subtype.ext (by
        change x * a = 0
        exact mem_lann.mp hx)
  have hℓ (u : R) : ℓ (mk u) = u • (⟨a, haE⟩ : E) := rfl
  have hsmulA (r : R) (q : R ⧸ lann a) : mk r • q = r • q := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [smul_eq_mul, ← map_mul]
    rfl
  let f : (R ⧸ lann a) →ₗ[R ⧸ lann a] E :=
    { toFun := ℓ
      map_add' := ℓ.map_add
      map_smul' := by
        intro p q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective p
        rw [RingHom.id_apply, hsmulA, ℓ.map_smul]
        rfl }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    have : u * a = 0 := congrArg Subtype.val hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_lann.mpr this)
  obtain ⟨π, hπ⟩ := Module.Baer.extension_property (baer_quot hrev hinj a) f hf LinearMap.id
  have hπf (q : R ⧸ lann a) : π (f q) = q := LinearMap.congr_fun hπ q
  -- `Q : E → R`, `y ↦ π(y) a`
  let mr : (R ⧸ lann a) →ₗ[R] R := Submodule.liftQ (lann a) (LinearMap.mulRight R a) le_rfl
  have hmr (w : R) : mr (mk w) = w * a := rfl
  let Q : E →ₗ[R] R :=
    { toFun := fun y => mr (π y)
      map_add' := fun y y' => by rw [map_add, map_add]
      map_smul' := fun r y => by
        rw [RingHom.id_apply, ← mr.map_smul, ← hsmulA]
        congr 1
        exact π.map_smul (mk r) y }
  obtain ⟨Q', hQ'⟩ := Module.Baer.of_injective hinj E Q
  set c := Q' 1
  have hQc (y : R) (hy : y ∈ E) : Q ⟨y, hy⟩ = y * c := by
    rw [← hQ' y hy]
    simpa [c] using Q'.map_smul y 1
  have hac : a * c = a := by
    rw [← hQc a haE]
    have e : (⟨a, haE⟩ : E) = f 1 := by
      change _ = ℓ (mk 1)
      rw [hℓ, one_smul]
    change mr (π ⟨a, haE⟩) = a
    rw [e, hπf, ← map_one mk, hmr, one_mul]
  have hat : a * t * (c - 1) = 0 :=
    h32 a (c - 1) (by rw [mul_sub, hac, mul_one, sub_self]) t
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (π ⟨a * t, t, rfl⟩)
  refine ⟨w, ?_⟩
  have := hQc (a * t) ⟨t, rfl⟩
  change mr (π ⟨a * t, t, rfl⟩) = _ at this
  rw [← hw, hmr] at this
  rw [mul_sub, mul_one, sub_eq_zero] at hat
  exact hat.symm.trans this.symm

end ReversibleLeftSelfInjective

open ReversibleLeftSelfInjective in
/-- A reversible left self-injective ring is left duo: every left ideal is two-sided
(in fact `a R = R a` for every `a`). -/
theorem P_84_left_of_reversible_of_P_80_left {R : Type u} [Ring R] (hrev : P_35 R)
    (hinj : P_80.left R) : P_84.left R := by
  intro J
  refine ⟨fun {x} b hx => ?_⟩
  have := lann_isTwoSided (T_179 hrev) x
  obtain ⟨s, hs⟩ := exists_mul_eq_left hrev hinj x b
  rw [hs]
  exact J.mul_mem_left s hx

/-- **T_102038** (`0:35 ∧ 2:80 ⟹ 3:80`): *a reversible left self-injective ring is right
self-injective.* The mirror (`0:35 ∧ 3:80 ⟹ 2:80`) is `T_102038_mirror`. -/
@[dart_ring_theorem]
theorem T_102038 {R : Type u} [Ring R] : P_35 R ∧ P_80.left R → P_80.right R :=
  fun ⟨hrev, hinj⟩ =>
    (ReversibleDuoInjective.right_iff_left.mpr ⟨hrev, P_84_left_of_reversible_of_P_80_left hrev hinj, hinj⟩).2.2

/-- **T_102038, mirror** (`0:35 ∧ 3:80 ⟹ 2:80`). -/
theorem T_102038_mirror {R : Type u} [Ring R] : P_35 R ∧ P_80.right R → P_80.left R :=
  fun ⟨hrev, hinj⟩ =>
    (RingProperty.left_iff_right_op R).mpr (T_102038 (R := Rᵐᵒᵖ) ⟨P_35.symmetric hrev, hinj⟩)

end DartLean
